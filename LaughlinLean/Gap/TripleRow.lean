import Gap.SliceLaw
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))

def block (T p : ℕ) := (weightRoot T:ℂ) • L.piece x p (T-p)
def rowEnergy (T p : ℕ) := ∫ z, ‖triple L.S x p (T-p) z‖^2 ∂P.rho
lemma row_norm (T p : ℕ) (hp : p ∈ range (T+1)) (r : ℝ) :
    (∫ z, ‖(r:ℂ)^p • L.block x T p z‖^2 ∂P.rho) =
      (T.choose p:ℝ) * (2*r^2)^p * L.rowEnergy x T p := by
  have he := piece_norm p (T-p) (r:ℂ)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hp)),Complex.norm_real,Real.norm_eq_abs,
    sq_abs,mul_comm (weightRoot T:ℂ),mul_assoc] at he
  simp only [block,piece,ContinuousMap.smul_apply,smul_smul,norm_smul,mul_pow,he,
    integral_const_mul,rowEnergy]

def rowPoly (T : ℕ) (s : ℝ) :=
  ∑ p ∈ range (T+1), (T.choose p:ℝ) * (2*s)^p * L.rowEnergy x T p

lemma row_average (T) (r : ℝ) :
    (2*π)⁻¹ * (∫ θ in angles, modeEnergy (L.sliceMode x (orbit r θ)) T) = L.rowPoly x T (r^2) := by
  let f := fun (z : P.Cell) θ => ‖L.sliceMode x (orbit r θ) T z‖^2
  have hf : Continuous f.uncurry := by
    simp only [f,Function.uncurry,sliceMode,partT,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
    exact (continuous_const.smul (continuous_finset_sum _ fun i _ =>
      (((orbit_cont r).comp continuous_snd).pow i).smul
        ((L.piece x i (T-i)).continuous.comp continuous_fst))).norm.pow 2
  have hi : Integrable f.uncurry (P.rho.prod (volume.restrict angles)) := by
    have h : IntegrableOn f.uncurry (Set.univ ×ˢ angles) (P.rho.prod volume) :=
      (hf.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.Subset.refl _) Set.Ioo_subset_Icc_self)
    rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  have he (z) : (∫ θ in angles, f z θ) =
      2*π * ∑ p ∈ range (T+1), ‖(r:ℂ)^p • L.block x T p z‖^2 := by
    rw [← wave_finite (fun p => (r:ℂ)^p • L.block x T p z) (T+1)]
    simp only [f,sliceMode,partT,block,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      polyWave,orbit_pow,smul_sum,smul_smul]
    simp only [mul_assoc,mul_left_comm (weightRoot T:ℂ),mul_comm (weightRoot T:ℂ)]
  change (2*π)⁻¹ * (∫ θ in angles, ∫ z, f z θ ∂P.rho) = _
  rw [← integral_integral_swap hi]
  simp only [he,integral_const_mul,inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]
  rw [integral_finset_sum _ (fun p _ => cint P.rho
    ((continuous_const.smul (L.block x T p).continuous).norm.pow 2))]
  exact sum_congr rfl (fun p hp => L.row_norm x T p hp r)
end Landau
end
end Gap.Torus.Period
