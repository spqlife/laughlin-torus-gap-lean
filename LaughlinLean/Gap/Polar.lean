import Gap.SquareFrame
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Gap.Torus.Period
noncomputable section
open MeasureTheory Real Filter Set Finset

def ball (R : ℝ) : Set Plane := Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball 0 R
def angles := Ioo (-π) π
def angular (f : Plane → ℝ) (r : ℝ) :=
  (2*π)⁻¹ * ∫ θ in angles, f (polarCoord.symm (r,θ))

lemma polar_disk {f : Plane → ℝ} (hf : Continuous f) (R : ℝ) :
    π⁻¹ * (∫ z in ball R, f z) = ∫ r in Ioo 0 R, 2*r * angular f r := by
  have hm : MeasurableSet (ball R) :=
    Complex.measurableEquivRealProd.symm.measurable Metric.isOpen_ball.measurableSet
  let g := fun p : Plane => p.1 * f (polarCoord.symm p)
  have hg : Continuous g := continuous_fst.mul (hf.comp continuous_polarCoord_symm)
  have hi : IntegrableOn g (Ioo 0 R ×ˢ angles) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have he : (∫ z in ball R, f z) = ∫ p in Ioo 0 R ×ˢ angles, g p := by
    rw [← integral_indicator hm, ← integral_comp_polarCoord_symm,
      ← show polarCoord.target ∩ (Ioo 0 R ×ˢ angles) = Ioo 0 R ×ˢ angles from
        inter_eq_right.mpr (fun p hp => by rw [polarCoord_target]; exact ⟨hp.1.1,hp.2⟩),
      ← setIntegral_indicator (t := Ioo 0 R ×ˢ angles) (measurableSet_Ioo.prod measurableSet_Ioo)]
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have ht : 0 < p.1 := hp.1
    have ha : p.2 ∈ angles := hp.2
    have e : polarCoord.symm p ∈ ball R ↔ p.1 < R := by
      rw [ball, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,
        Complex.norm_polarCoord_symm, abs_of_pos ht]
    dsimp only
    by_cases h : p.1 < R
    · rw [indicator_of_mem (e.mpr h), indicator_of_mem (show p ∈ Ioo 0 R ×ˢ angles from ⟨⟨ht,h⟩,ha⟩)]
      rfl
    · rw [indicator_of_not_mem (mt e.mp h), indicator_of_not_mem
        (show p ∉ Ioo 0 R ×ˢ angles from fun v => h v.1.2), smul_zero]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [g, angular, integral_const_mul]
  ring

def pdf (j : ℕ) (x : ℝ) := exp (-x)*x^j / j.factorial
def weight (R : ℝ) (j : ℕ) := 1 - series (j+1) (R^2) / exp (R^2)
lemma pdf_cont (j) : Continuous (pdf j) := by unfold pdf; fun_prop

lemma radial_mass (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    (∫ r in Ioo 0 R, 2*r * pdf j (r^2)) = weight R j := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (f := fun r => r^2) (f' := fun r => 2*r)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (by fun_prop) (pdf_cont j)
  dsimp only at h
  rw [show (0:ℝ)^2 = 0 by norm_num] at h
  rw [weight, ← radial_integral, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hR]
  have he (x : ℝ) : 2*x * pdf j (x^2) = pdf j (x^2) * (2*x) := mul_comm _ _
  simp only [he]
  exact h

lemma finite_radial (R : ℝ) (hR : 0 ≤ R) (X : ℕ → ℝ) (N : ℕ) :
    (∫ r in Ioo 0 R, 2*r * ∑ j ∈ range N, pdf j (r^2)*X j) =
      ∑ j ∈ range N, weight R j * X j := by
  simp only [mul_sum, ← mul_assoc]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro j _
    rw [integral_mul_const, radial_mass _ hR]
  · intro j _
    have hc : Continuous (fun r : ℝ => 2*r * pdf j (r^2)*X j) :=
      ((continuous_const.mul continuous_id).mul ((pdf_cont j).comp (continuous_id.pow 2))).mul
        continuous_const
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma weight5 (j : ℕ) (hj : j ≤ 15) : 0.977 ≤ weight 5 j := by
  have hh : 163/60 ≤ exp 1 := by
    have a := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
    norm_num [sum_range_succ, Nat.factorial] at a
    linarith
  have he : (163/60:ℝ)^25 ≤ exp 25 := by
    simpa using pow_le_pow_left₀ (by norm_num) hh 25
  rw [weight, show (5:ℝ)^2 = 25 by norm_num, le_sub_comm, div_le_iff₀ (exp_pos _)]
  have hh' : series (j+1) 25 ≤ series 16 25 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => by positivity
  refine hh'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num)))
  norm_num [series, sum_range_succ, Nat.factorial]

#print axioms polar_disk
#print axioms finite_radial
#print axioms weight5
end
end Gap.Torus.Period
