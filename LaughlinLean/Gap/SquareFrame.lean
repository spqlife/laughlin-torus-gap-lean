import Gap.Lattice

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock Filter Topology MeasureTheory Finset Real
open scoped ENNReal
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β]

def readout {n : ℕ} (y : Space β (n+1)) (i : Config β n) : (β → ℂ) →ₗ[ℂ] ℂ where
  toFun u := annihilate n u y i
  map_add' u v := by
    simp only [annihilate_eval, Pi.add_apply, add_smul, sum_add_distrib, PiLp.add_apply]
  map_smul' c u := by rw [ann_scalar, PiLp.smul_apply]; rfl

lemma norm_readout {n : ℕ} (y : Space β (n+1)) (u : β → ℂ) :
    ‖annihilate n u y‖^2 = ∑ i, ‖readout y i u‖^2 := PiLp.norm_sq_eq_of_L2 _ _

def diskPlane : Measure Plane := ENNReal.ofReal π⁻¹ • volume.restrict region
def gaussianPlane : Measure Plane :=
  ENNReal.ofReal (5/4 * π⁻¹) • volume.withDensity (product gauss)

namespace SectionData
variable (U : P.SectionData β)

omit [DecidableEq β] in
lemma invariant (L : (β → ℂ) →ₗ[ℂ] ℂ) (z : P.Cell) (v : Plane) :
    ‖L (U.moved z (P.fold v))‖^2 = ‖L (U.u (P.point z + v))‖^2 := by
  let f := fun x y => ‖L (U.u (x,y))‖^2
  have hx (y) : Function.Periodic (fun x => f x y) P.p := by
    intro x
    obtain ⟨c,hc,e⟩ := U.horizontal x y
    simp only [f,e,map_smul,norm_smul,hc,one_mul]
  have hy (x) : Function.Periodic (fun y => f x y) P.p := by
    intro y
    obtain ⟨c,hc,e⟩ := U.vertical x y
    simp only [f,e,map_smul,norm_smul,hc,one_mul]
  have h (x t : ℝ) : t + (P.wrap x).val + toIocDiv P.pos P.a x • P.p = t + x := by
    rw [add_assoc, wrap, toIocMod_add_toIocDiv_zsmul]
  change f (z.1.val + (P.wrap v.1).val) (z.2.val + (P.wrap v.2).val) =
      f (z.1.val + v.1) (z.2.val + v.2)
  rw [← h v.1 z.1.val, ← h v.2 z.2.val]
  exact ((hx _).zsmul _ _ |>.trans ((hy _).zsmul _ _)).symm

omit [DecidableEq β] in
lemma plane_int (L : (β → ℂ) →ₗ[ℂ] ℂ) (z : P.Cell) (m : Measure Plane) (a : ℝ≥0∞) :
    (∫ d, ‖L (U.moved z d)‖^2 ∂(a • m.map P.fold)) =
    ∫ d, ‖L (U.u (P.point z + d))‖^2 ∂(a • m) := by
  have hc : Continuous (fun d => ‖L (U.moved z d)‖^2) :=
    (L.continuous_of_finiteDimensional.comp (U.moved z).continuous).norm.pow 2
  rw [integral_smul_measure, integral_smul_measure,
    integral_map P.fold_meas.aemeasurable hc.aestronglyMeasurable]
  simp only [U.invariant]

lemma fock_int {n : ℕ} (y : Space β (n+1)) (z : P.Cell)
    (m : Measure Plane) (a : ℝ≥0∞) [IsFiniteMeasure (a • m.map P.fold)] :
    (∫ d, ‖annihilate n (U.moved z d) y‖^2 ∂(a • m.map P.fold)) =
      ∑ i, ∫ d, ‖readout y i (U.u (P.point z + d))‖^2 ∂(a • m) := by
  simp only [norm_readout]
  rw [integral_finset_sum]
  · exact sum_congr rfl fun i _ => U.plane_int (readout y i) z m a
  · intro i _
    exact cint _ (((readout y i).continuous_of_finiteDimensional.comp
      (U.moved z).continuous).norm.pow 2)

/-- Scalar tests on the unfolded plane. Neither test mentions a Fock space,
    a particle cutoff, a quotient representative or a folded measure. -/
structure Analytic where
  jet : ℕ → C(P.Cell, β → ℂ)
  images : ∀ t, ∃ phase : Lattice → ℂ, phase 0 = 1 ∧ (∀ k, ‖phase k‖ = 1) ∧
    kernel (U.u t) (U.u t) = ∑' k, P.imageTerm k (phase k)
  disk : ∀ z (L : (β → ℂ) →ₗ[ℂ] ℂ),
    Tendsto (fun N => ∑ j ∈ range N, radial j * ‖L (jet j z)‖^2)
      atTop (𝓝 (∫ d, ‖L (U.u (P.point z + d))‖^2 ∂diskPlane))
  gaussian : ∀ z (L : (β → ℂ) →ₗ[ℂ] ℂ) N,
    (∑ j ∈ range N, (4/5:ℝ)^j * ‖L (jet j z)‖^2) ≤
      ∫ d, ‖L (U.u (P.point z + d))‖^2 ∂gaussianPlane

variable {U} (A : U.Analytic)
include A in
omit [DecidableEq β] in
lemma bound (t : Plane) : |density (U.u t) - 1| ≤ 1/10^9 := by
  obtain ⟨p,h0,hp,hk⟩ := A.images t
  exact P.diagonal _ p h0 hp hk

def frame (n : ℕ) : Frame β n P.rho P.mu P.gammaM where
  u := U.base
  v := U.moved
  jet := A.jet
  massD := P.massD
  massG := P.massG
  coverD := P.coverD
  coverG := P.coverG
  lo z d := by
    change _ ≤ density (U.u (P.point z + P.point d))
    linarith [(abs_le.mp (bound A (P.point z + P.point d))).1]
  up z d := by
    change density (U.u (P.point z + P.point d)) ≤ _
    linarith [(abs_le.mp (bound A (P.point z + P.point d))).2]
  shift := U.pair_shift (n+1)
  parseval z y := by
    letI : IsFiniteMeasure (ENNReal.ofReal π⁻¹ • (volume.restrict region).map P.fold) :=
      inferInstanceAs (IsFiniteMeasure P.mu)
    rw [mu, U.fock_int]
    simp only [norm_readout, Finset.mul_sum]
    conv => arg 1; ext N; rw [sum_comm]
    exact tendsto_finset_sum _ fun i _ => A.disk z (readout y i)
  bessel z y N := by
    letI : IsFiniteMeasure (ENNReal.ofReal (5/4 * π⁻¹) •
        (volume.withDensity (product gauss)).map P.fold) :=
      inferInstanceAs (IsFiniteMeasure P.gammaM)
    rw [gammaM, weighted, U.fock_int]
    simp only [norm_readout, Finset.mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun i _ => A.gaussian z (readout y i) N

#print axioms frame
end SectionData
end
end Gap.Torus.Period
