import Gap.Gaussian
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Set Finset
open scoped InnerProductSpace

def wave (j : ℕ) (θ : ℝ) := Complex.exp (j*Complex.I*θ)
lemma wave_cont (j) : Continuous (wave j) := by unfold wave; fun_prop
lemma wave_norm (j θ) : ‖wave j θ‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp

lemma orthogonal (i j : ℕ) (h : i ≠ j) :
    (∫ θ in angles, (starRingEnd ℂ) (wave i θ) * wave j θ) = 0 := by
  let c := ((j:ℂ)-i)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) Complex.I_ne_zero
  have he (θ : ℝ) : (starRingEnd ℂ) (wave i θ) * wave j θ = Complex.exp (c*θ) := by
    simp only [wave, ← Complex.exp_conj, map_mul, map_natCast, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add, c]
    congr 1
    ring
  have ha : Complex.exp (c*π) = Complex.exp (c*↑(-π)) := by
    have e := Complex.exp_int_mul_two_pi_mul_I ((j:ℤ)-i)
    push_cast at e
    rw [show c*π = c*↑(-π) + ((j:ℂ)-i)*(2*π*Complex.I) by
      unfold c; push_cast; ring, Complex.exp_add, e, mul_one]
  simp only [he]
  rw [angles, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    integral_exp_mul_complex hc, ha, sub_self, zero_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma wave_inner (i j : ℕ) (x y : E) (h : i ≠ j) :
    (∫ θ in angles, test (wave i θ • x) (wave j θ • y)) = 0 := by
  have hc : Continuous (fun θ => (starRingEnd ℂ) (wave i θ) * wave j θ * ⟪x,y⟫_ℂ) :=
    ((Complex.continuous_conj.comp (wave_cont i)).mul (wave_cont j)).mul continuous_const
  have hi : IntegrableOn _ angles (volume : Measure ℝ) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have e := integral_re hi
  rw [integral_mul_const, orthogonal i j h, zero_mul, map_zero] at e
  simp only [test_apply, inner_smul_left, inner_smul_right, RCLike.re_to_complex, mul_assoc] at *
  simpa only [mul_left_comm] using e

def polyWave (v : ℕ → E) (N : ℕ) (θ : ℝ) := ∑ j ∈ range N, wave j θ • v j
lemma poly_cont (v : ℕ → E) (N) : Continuous (polyWave v N) :=
  continuous_finset_sum _ fun j _ => (wave_cont j).smul continuous_const

lemma angle_int {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f angles :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma wave_finite (v : ℕ → E) (N : ℕ) :
    (∫ θ in angles, ‖polyWave v N θ‖^2) = 2*π * ∑ j ∈ range N, ‖v j‖^2 := by
  let b := fun i j θ => test (wave i θ • v i) (wave j θ • v j)
  have hb (i j) : IntegrableOn (b i j) angles := angle_int
    (Complex.continuous_re.comp (((wave_cont i).smul continuous_const).inner (𝕜 := ℂ)
      ((wave_cont j).smul continuous_const)))
  have he (θ) : ‖polyWave v N θ‖^2 = ∑ i ∈ range N, ∑ j ∈ range N, b i j θ := by
    rw [← test_self]
    simp only [polyWave, b, test_apply, sum_inner, inner_sum, Complex.re_sum]
    rw [sum_comm]
  simp only [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hb i j)), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ (fun j _ => hb i j), sum_eq_single_of_mem i hi
    (fun j _ h => wave_inner i j _ _ (Ne.symm h))]
  simp only [b, test_self, norm_smul, wave_norm, one_mul, setIntegral_const,
    angles, Real.volume_real_Ioo, smul_eq_mul, max_eq_left (by linarith [pi_pos] : 0 ≤ π - -π)]
  ring

theorem wave_parseval [FiniteDimensional ℂ E] (v : ℕ → E) (g : ℝ → E)
    (h : ∀ θ, HasSum (fun j => wave j θ • v j) (g θ)) :
    HasSum (fun j => ‖v j‖^2) ((2*π)⁻¹ * ∫ θ in angles, ‖g θ‖^2) := by
  have hs : Summable (fun j => ‖v j‖) := by
    simpa only [norm_smul, wave_norm, one_mul] using (h 0).summable.norm
  have hd := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict angles) (F := fun n θ => ‖polyWave v n θ‖^2)
    (f := fun θ => ‖g θ‖^2) (fun _ => (∑' j, ‖v j‖)^2)
    (fun n => ((poly_cont v n).norm.pow 2).aestronglyMeasurable)
    (angle_int continuous_const)
    (fun n => Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul, wave_norm, one_mul]
      exact hs.sum_le_tsum _ (fun _ _ => norm_nonneg _))
    (Eventually.of_forall fun θ => (h θ).tendsto_sum_nat.norm.pow 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _)]
  simpa only [wave_finite, inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]
    using hd.const_mul (2*π)⁻¹

/-- A power series in the normalized Bargmann basis on each circle.
    An arbitrary unit phase is invisible in this formulation. -/
def CircleExpansion (f : Plane → ℝ) (v : ℕ → E) :=
  ∀ r : ℝ, 0 < r → ∃ g : ℝ → E, (∀ θ, ‖g θ‖^2 = f (polarCoord.symm (r,θ))) ∧
    ∀ θ, HasSum (fun j => wave j θ • ((√(pdf j (r^2)) : ℂ) • v j)) (g θ)

lemma circle_series [FiniteDimensional ℂ E] {f : Plane → ℝ} {v : ℕ → E}
    (h : CircleExpansion f v) : AngularSeries f (fun j => ‖v j‖^2) := by
  intro r hr
  obtain ⟨g,hg,hs⟩ := h r hr
  have he := wave_parseval _ g hs
  have hp (j) : 0 ≤ pdf j (r^2) := by unfold pdf; positivity
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hp _), hg, angular] using he

#print axioms wave_parseval
#print axioms circle_series
end
end Gap.Torus.Period
