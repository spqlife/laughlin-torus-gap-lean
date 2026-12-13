import Gap.Radial
import Mathlib.Tactic.LinearCombination

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Set Finset
open scoped ENNReal

def cdf (j : ℕ) (s : ℝ) := 1 - series (j+1) s / exp s

lemma cdf_limit (j : ℕ) : Tendsto (cdf j) atTop (𝓝 1) := by
  have h := tendsto_finset_sum (s := range (j+1))
    (f := fun i (x : ℝ) => x^i * exp (-x) / i.factorial)
    (a := fun i => (0:ℝ) / i.factorial)
    (fun i _ => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const _)
  have he (x : ℝ) : cdf j x =
      1 - ∑ i ∈ range (j+1), x^i * exp (-x) / i.factorial := by
    rw [cdf, series, Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Real.exp_neg]
    ring
  simp only [div_eq_mul_inv, zero_mul, sum_const_zero] at h
  simp only [funext he, div_eq_mul_inv]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub h

def damping (z : Plane) := exp (-(1/4:ℝ)*z.1^2) * exp (-(1/4:ℝ)*z.2^2)
lemma damping_cont : Continuous damping := by unfold damping; fun_prop
lemma damping_pos (z) : 0 < damping z := mul_pos (exp_pos _) (exp_pos _)
lemma damping_int : Integrable damping := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  exact h.mul_prod h

lemma damped_integral (f : Plane → ℝ) :
    (∫ z, f z ∂gaussianPlane) = (5/4*π⁻¹) * ∫ z, damping z * f z := by
  have h (z) : product gauss z = ENNReal.ofReal (damping z) :=
    (ENNReal.ofReal_mul (exp_pos _).le).symm
  rw [gaussianPlane, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    funext h, integral_withDensity_eq_integral_toReal_smul
      damping_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (damping_pos _).le]

lemma angular_damping (f : Plane → ℝ) (r : ℝ) :
    angular (fun z => damping z * f z) r = exp (-(1/4:ℝ)*r^2) * angular f r := by
  have e (θ : ℝ) : damping (polarCoord.symm (r,θ)) = exp (-(1/4:ℝ)*r^2) := by
    change exp (-(1/4:ℝ)*(r*cos θ)^2) * exp (-(1/4:ℝ)*(r*sin θ)^2) = _
    rw [← Real.exp_add, mul_pow, mul_pow]
    congr 1
    linear_combination -r^2/4 * Real.cos_sq_add_sin_sq θ
  simp only [angular, e, integral_const_mul]
  ring

lemma scaled_mass (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    (∫ r in Ioo 0 R, (5/4:ℝ)* (2*r * (exp (-(1/4:ℝ)*r^2) * pdf j (r^2)))) =
      cdf j (5/4*R^2) * (4/5:ℝ)^j := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (f := fun r => 5/4*r^2) (f' := fun r => 5/4*(2*r))
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).const_mul (5/4:ℝ))
    (by fun_prop) (pdf_cont j)
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at h
  have he (r : ℝ) : (5/4:ℝ)* (2*r * (exp (-(1/4:ℝ)*r^2) * pdf j (r^2))) =
      pdf j (5/4*r^2) * (5/4*(2*r)) * (4/5)^j := by
    have hx : exp (-(5/4*r^2)) = exp (-(1/4:ℝ)*r^2) * exp (-(r^2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp : (5/4*r^2)^j * (4/5:ℝ)^j = (r^2)^j := by
      rw [← mul_pow, show 5/4*r^2*(4/5) = r^2 by ring]
    unfold pdf
    rw [hx]
    linear_combination -exp (-(1/4:ℝ)*r^2) * exp (-(r^2)) / j.factorial * (5/4*(2*r)) * hp
  simp only [he, integral_mul_const]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR,
    h, cdf, ← radial_integral]
  rfl

def scaled (X : ℕ → ℝ) (N : ℕ) (r : ℝ) :=
  (5/4:ℝ)* (2*r * (exp (-(1/4:ℝ)*r^2) * ∑ j ∈ range N, pdf j (r^2)*X j))
lemma scaled_cont (X N) : Continuous (scaled X N) := by unfold scaled pdf; fun_prop

lemma scaled_sum (R : ℝ) (hR : 0 ≤ R) (X : ℕ → ℝ) (N : ℕ) :
    (∫ r in Ioo 0 R, scaled X N r) =
      ∑ j ∈ range N, cdf j (5/4*R^2)*(4/5:ℝ)^j * X j := by
  have he (r) : scaled X N r =
      ∑ j ∈ range N, (5/4:ℝ)* (2*r * (exp (-(1/4:ℝ)*r^2) * pdf j (r^2))) * X j := by
    simp only [scaled, mul_sum, mul_assoc]
  simp only [he]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro j _
    rw [integral_mul_const, scaled_mass R hR]
  · intro i _
    apply range_int
    unfold pdf
    fun_prop

theorem gaussian_bessel {f : Plane → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hbd : ∃ C, ∀ z, f z ≤ C) {X : ℕ → ℝ} (hx : ∀ j, 0 ≤ X j)
    (ha : AngularSeries f X) (N : ℕ) :
    (∑ j ∈ range N, (4/5:ℝ)^j * X j) ≤ ∫ z, f z ∂gaussianPlane := by
  obtain ⟨C,hC⟩ := hbd
  let g := fun z => damping z * f z
  have hg : Continuous g := damping_cont.mul hf
  have hp (z) : 0 ≤ g z := mul_nonneg (damping_pos z).le (hn z)
  have hi : Integrable g := by
    apply (damping_int.mul_const C).mono' hg.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_left (hC z) (damping_pos z).le
  have lim : Tendsto (fun R : ℝ => 5/4*R^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  have hlim := tendsto_finset_sum (s := range N)
    (f := fun j R => cdf j (5/4*R^2) * (4/5:ℝ)^j * X j)
    (a := fun j => (4/5:ℝ)^j * X j) (fun j _ => by
      simpa using (((cdf_limit j).comp lim).mul_const ((4/5:ℝ)^j)).mul_const (X j))
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← scaled_sum R hR, damped_integral, mul_assoc]
  have hsub : (∫ z in ball R, g z) ≤ ∫ z, g z :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hp) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsub (inv_pos.mpr pi_pos).le) (by norm_num : (0:ℝ) ≤ 5/4))
  rw [polar_disk hg, ← integral_const_mul]
  apply integral_mono_ae (range_int (scaled_cont X N))
    (range_int (continuous_const.mul ((continuous_const.mul continuous_id).mul (angular_cont hg))))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h := ha r hr.1
  have hle := (h.summable.sum_le_tsum (range N)
    (fun j _ => mul_nonneg (by unfold pdf; positivity) (hx j))).trans_eq h.tsum_eq
  dsimp only [scaled,g]
  rw [angular_damping]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (exp_pos _).le)
      (mul_nonneg (by norm_num) hr.1.le)) (by norm_num)

#print axioms gaussian_bessel
end
end Gap.Torus.Period
