import Gap.Angular
import Gap.Cross

namespace Gap.Torus.Period.SectionData
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Set Finset
variable {P : Period} {β : Type*} [Fintype β] (U : P.SectionData β)

/-- A local power series in an arbitrary unit gauge, with no integral
    assumptions. The same coefficients are used for both radial laws. -/
structure SeriesData where
  jet : ℕ → C(P.Cell, β → ℂ)
  images : ∀ t, ∃ phase : Lattice → ℂ, phase 0 = 1 ∧ (∀ k, ‖phase k‖ = 1) ∧
    kernel (U.u t) (U.u t) = ∑' k, P.imageTerm k (phase k)
  localSeries : ∀ z : P.Cell, ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧
    HasSum (fun j => wave j θ • ((√(pdf j (r^2)) : ℂ) • jet j z))
      (c • U.u (P.point z + polarCoord.symm (r,θ)))

variable {U} (S : U.SeriesData)
def scalar (U : P.SectionData β) (z : P.Cell) (L : (β → ℂ) →ₗ[ℂ] ℂ) (d : Plane) :=
  ‖L (U.u (P.point z + d))‖^2

lemma scalar_cont (z : P.Cell) (L : (β → ℂ) →ₗ[ℂ] ℂ) : Continuous (U.scalar z L) :=
  (L.continuous_of_finiteDimensional.comp
    (U.u.continuous.comp (continuous_const.add continuous_id))).norm.pow 2

lemma scalar_bounded (z : P.Cell) (L : (β → ℂ) →ₗ[ℂ] ℂ) : ∃ C, ∀ d, U.scalar z L d ≤ C := by
  have hc : Continuous (fun t => ‖L (U.moved z t)‖^2) :=
    (L.continuous_of_finiteDimensional.comp (U.moved z).continuous).norm.pow 2
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun d => ?_⟩
  rw [scalar, ← U.invariant L z d]
  exact (le_abs_self _).trans (h (P.fold d) (Set.mem_univ _))

lemma angular_scalar (z : P.Cell) (L : (β → ℂ) →ₗ[ℂ] ℂ) :
    AngularSeries (U.scalar z L) (fun j => ‖L (S.jet j z)‖^2) := by
  apply circle_series (v := fun j => L (S.jet j z))
  intro r hr
  choose c hc hs using S.localSeries z r hr
  refine ⟨fun θ => L (c θ • U.u (P.point z + polarCoord.symm (r,θ))), ?_, ?_⟩
  · intro θ
    simp only [scalar,map_smul,norm_smul,hc,one_mul]
  · intro θ
    simpa only [Function.comp_def, map_smul] using
      (hs θ).map L L.continuous_of_finiteDimensional

def analytic : U.Analytic where
  jet := S.jet
  images := S.images
  disk z L := disk_parseval (scalar_cont _ _) (fun _ => sq_nonneg _) (angular_scalar S z L)
  gaussian z L := gaussian_bessel (scalar_cont _ _) (fun _ => sq_nonneg _)
    (scalar_bounded z L) (fun _ => sq_nonneg _) (angular_scalar S z L)

variable [DecidableEq β]
def SeriesData.toFrame (n : ℕ) : Frame β n P.rho P.mu P.gammaM := frame (analytic S) n

#print axioms SeriesData.toFrame
end
end Gap.Torus.Period.SectionData
