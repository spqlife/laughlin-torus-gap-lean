import Gap.Lattice
import Gap.Spectrum

/-! Schur estimate for the double contraction. Only one row estimate
is needed for a Hermitian error kernel. -/
namespace Gap.Fock
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma schur_point (c : ℂ) (u v : E) :
    -test u (c • v) ≤ (‖c‖*‖u‖^2 + ‖c‖*‖v‖^2)/2 := by
  rw [test_apply, inner_smul_right]
  have h := Complex.re_le_norm (-(c * ⟪u,v⟫_ℂ))
  rw [Complex.neg_re, norm_neg, norm_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans ?_)
  nlinarith [mul_nonneg (norm_nonneg c) (sq_nonneg (‖u‖-‖v‖))]

lemma twice_mono {f g : Z → Z → ℝ} (hf : Continuous f.uncurry) (hg : Continuous g.uncurry)
    (h : ∀ z w, f z w ≤ g z w) : twice ρ f ≤ twice ρ g := by
  have hi (a : Z → Z → ℝ) (ha : Continuous a.uncurry) :
      Integrable (fun z => ∫ w, a z w ∂ρ) ρ := by
    apply cint
    simpa using continuous_parametric_integral_of_continuous (μ := ρ) ha isCompact_univ
  apply integral_mono (hi f hf) (hi g hg)
  intro z
  exact integral_mono (cint ρ (hf.comp (continuous_const.prodMk continuous_id)))
    (cint ρ (hg.comp (continuous_const.prodMk continuous_id))) (h z)

set_option maxHeartbeats 1200000 in
theorem schur_error (R : Z → Z → ℂ) (hR : Continuous R.uncurry)
    (hs : ∀ z w, ‖R z w‖ = ‖R w z‖) {ε : ℝ} (hr : ∀ z, (∫ w, ‖R z w‖ ∂ρ) ≤ ε)
    {F : Z → E} (hf : Continuous F) :
    -(ε * ∫ z, ‖F z‖^2 ∂ρ) ≤ twice ρ (fun z w => test (F z) (R z w • F w)) := by
  let a := fun z w => ‖R z w‖ * ‖F z‖^2
  let b := fun z w => test (F z) (R z w • F w)
  have ha : Continuous (Function.uncurry a) := hR.norm.mul ((hf.comp continuous_fst).norm.pow 2)
  have hb : Continuous (Function.uncurry b) :=
    Complex.continuous_re.comp ((hf.comp continuous_fst).inner (𝕜 := ℂ)
      (hR.smul (hf.comp continuous_snd)))
  have hc : Continuous (Function.uncurry (fun z w => a w z)) := by
    exact ha.comp (continuous_swap (X := Z) (Y := Z))
  have swap : twice ρ a = twice ρ (fun z w => a w z) :=
    integral_integral_swap (f := a) (cint (ρ.prod ρ) ha)
  have ha' : twice ρ a ≤ ε * ∫ z, ‖F z‖^2 ∂ρ := by
    rw [twice, ← integral_const_mul]
    have ht : Continuous (fun z => ∫ w, a z w ∂ρ) := by
      simpa using continuous_parametric_integral_of_continuous (μ := ρ) ha isCompact_univ
    apply integral_mono (cint ρ ht) (cint ρ (continuous_const.mul (hf.norm.pow 2)))
    intro z
    dsimp only [a]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hr z) (sq_nonneg _)
  have h : twice ρ (fun z w => -b z w) ≤ twice ρ (fun z w => (a z w + a w z)/2) := by
    refine twice_mono ρ (f := fun z w => -b z w) (g := fun z w => (a z w + a w z)/2)
      hb.neg ((ha.add hc).div_const _) ?_
    intro z w
    dsimp only [a, b]
    rw [hs w z]
    exact schur_point _ _ _
  have he : twice ρ (fun z w => -b z w) = -twice ρ b := by simp only [twice, integral_neg]
  have hd : twice ρ (fun z w => (a z w + a w z)/2) =
      twice ρ (fun z w => a z w + a w z) / 2 := by simp only [twice, integral_div]
  rw [he, hd, twice_add ρ ha hc, ← swap] at h
  change _ ≤ twice ρ b
  linarith

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
open Gap.Torus
namespace Frame
variable {ρ} {μ γ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (P : Frame β n ρ μ γ)
def residual (B : Z → Z → ℂ) (z w : Z) := 2 * kernel (P.u z) (P.u w)^2 - B z w

theorem double_of_kernel (x : Space β (n+5)) (T : Period) (B : Z → Z → ℂ)
    (hc : Continuous B.uncurry)
    (hs : ∀ z w, B w z = (starRingEnd ℂ) (B z w))
    (repro : ∀ z, (∫ w, B z w • P.state x w ∂ρ) = P.state x z)
    (row : ∀ z, (∫ w, ‖P.residual B z w‖ ∂ρ) ≤ 2 * ∑' k, T.cross k) :
    (1-1/10^9) * (P.field x).h ≤ twice ρ (fun z w => doubleTerm (P.u z) (P.u w) x) := by
  have hF := P.state_cont x
  have hr : Continuous (P.residual B).uncurry :=
    (continuous_const.mul ((cont_kernel (P.u.continuous.comp continuous_fst)
      (P.u.continuous.comp continuous_snd)).pow 2)).sub hc
  have hs' (z w) : ‖P.residual B z w‖ = ‖P.residual B w z‖ := by
    have e : kernel (P.u w) (P.u z) = (starRingEnd ℂ) (kernel (P.u z) (P.u w)) := by
      simp only [kernel, map_sum, map_mul, starRingEnd_self_apply, mul_comm]
    rw [residual, residual, e, hs z w, ← map_pow, ← map_ofNat (starRingEnd ℂ) 2,
      ← map_mul, ← map_sub, Complex.norm_conj, map_ofNat]
  have h := schur_error ρ _ hr hs' (ε := 1/10^9) (fun z => (row z).trans T.cross_budget) hF
  let f := fun z w => test (P.state x z) (B z w • P.state x w)
  let g := fun z w => test (P.state x z) (P.residual B z w • P.state x w)
  have hf : Continuous (Function.uncurry f) :=
    Complex.continuous_re.comp ((hF.comp continuous_fst).inner (𝕜 := ℂ)
      (hc.smul (hF.comp continuous_snd)))
  have hg : Continuous (Function.uncurry g) :=
    Complex.continuous_re.comp ((hF.comp continuous_fst).inner (𝕜 := ℂ)
      (hr.smul (hF.comp continuous_snd)))
  have he : twice ρ f = (P.field x).h := by
    apply integral_congr_ae
    filter_upwards with z
    have hi : Integrable (fun w => B z w • P.state x w) ρ :=
      cint ρ ((hc.comp (continuous_const.prodMk continuous_id)).smul hF)
    exact ((test (P.state x z)).integral_comp_comm hi).trans
      (by rw [repro]; exact test_self _)
  have eq : (fun z w => doubleTerm (P.u z) (P.u w) x) = fun z w => f z w + g z w := by
    funext z w
    dsimp only [f, g]
    rw [← map_add, ← add_smul, residual, add_sub_cancel, test_apply, inner_smul_right]
    rfl
  rw [eq, twice_add ρ hf hg, he]
  change -(1/10^9 * (P.field x).h) ≤ twice ρ g at h
  linarith

#print axioms schur_error
#print axioms double_of_kernel
end Frame
end
end Gap.Fock
