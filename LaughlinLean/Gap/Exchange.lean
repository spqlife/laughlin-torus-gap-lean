import Gap.TorusGram

/-! Radial variable s = 4 |d|² / 3. The even and odd parts of the
translated relative series contribute with opposite signs. -/
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock Real MeasureTheory Set Finset Filter

lemma pdf_integrable (j : ℕ) : IntegrableOn (pdf j) (Ioi 0) := by
  have h := GammaIntegral_convergent (by positivity : 0 < (j:ℝ)+1)
  rw [add_sub_cancel_right] at h
  simpa only [pdf, Real.rpow_natCast] using h.div_const (j.factorial:ℝ)

lemma pdf_one (j : ℕ) : (∫ s in Ioi 0, pdf j s) = 1 := by
  have h := Real.Gamma_eq_integral (by positivity : 0 < (j:ℝ)+1)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp only [Real.rpow_natCast] at h
  unfold pdf
  rw [integral_div, ← h, div_self (by positivity)]

lemma pdf_pos (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pdf j s := by unfold pdf; positivity

lemma pdf_le (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : pdf j s ≤ 1 := by
  have h := (single_le_sum (f := fun i => s^i / i.factorial) (fun i _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (sum_le_exp_of_nonneg hs (j+1))
  rw [pdf, mul_div_assoc, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
  exact h

lemma signed_integral (a : ℕ → ℝ) (ha : Summable a) :
    (∫ s in Ioi 0, ∑' j, pdf j s * a j) = ∑' j, a j := by
  let F := fun j s => pdf j s * a j
  have hi (j) : IntegrableOn (F j) (Ioi 0) := (pdf_integrable j).mul_const _
  have he (j) : (∫ s in Ioi 0, ‖F j s‖) = ‖a j‖ := by
    have h : (∫ s in Ioi 0, ‖F j s‖) = ∫ s in Ioi 0, pdf j s * ‖a j‖ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only [F]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pdf_pos _ (le_of_lt hs))]
    rw [h, integral_mul_const, pdf_one, one_mul]
  have h := integral_tsum_of_summable_integral_norm hi (by simp only [he]; exact ha.norm)
  simpa only [F, integral_mul_const, pdf_one, one_mul] using h.symm

variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def modeEnergy (v : ℕ → C(P.Cell,E)) (j : ℕ) := ∫ z, ‖v j z‖^2 ∂P.rho

omit [InnerProductSpace ℂ E] in
lemma center_sum (v : ℕ → C(P.Cell,E)) (a : ℕ → ℝ)
    (ha : Summable (fun j => a j * modeEnergy v j)) :
    (∫ z, ∑' j, a j * ‖v j z‖^2 ∂P.rho) = ∑' j, a j * modeEnergy v j := by
  let F := fun j (z : P.Cell) => a j * ‖v j z‖^2
  have hi (j) : Integrable (F j) P.rho := cint _
    (continuous_const.mul ((v j).continuous.norm.pow 2))
  have he (j) : (∫ z, ‖F j z‖ ∂P.rho) = ‖a j * modeEnergy v j‖ := by
    have hp : 0 ≤ modeEnergy v j := integral_nonneg (fun _ => sq_nonneg _)
    simp only [F,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ)),abs_of_nonneg hp,
      integral_const_mul]
    rfl
  have h := integral_tsum_of_summable_integral_norm hi (by simp only [he]; exact ha.norm)
  simpa only [F,integral_const_mul,modeEnergy] using h.symm

/-- Positive and negative parts correspond to even and odd powers.
The amplitude contains the Gaussian and the Jacobian after rescaling. -/
def parityVec (v : ℕ → E) (s : ℝ) (parity j : ℕ) : E :=
  if j % 2 = parity then
    (√(3 * exp (-s) * (s/2)^j / j.factorial) : ℂ) • v j
  else 0

def ParityExpansion (v : ℕ → E) (s value : ℝ) :=
  ∃ plus minus : ℝ → E,
    (∀ θ, HasSum (fun j => wave j θ • parityVec v s 0 j) (plus θ)) ∧
    (∀ θ, HasSum (fun j => wave j θ • parityVec v s 1 j) (minus θ)) ∧
    value = (2*π)⁻¹ * (∫ θ in angles, ‖plus θ‖^2) -
            (2*π)⁻¹ * (∫ θ in angles, ‖minus θ‖^2)

lemma signed_angular [FiniteDimensional ℂ E] {v : ℕ → E} {s value : ℝ}
    (hs : 0 < s) (h : ParityExpansion v s value) :
    value = ∑' j, pdf j s * exchange j * ‖v j‖^2 := by
  obtain ⟨plus,minus,hp,hm,rfl⟩ := h
  have he (p j : ℕ) : ‖parityVec v s p j‖^2 =
      if j%2 = p then (3 * exp (-s) * (s/2)^j / j.factorial) * ‖v j‖^2 else 0 := by
    unfold parityVec
    split
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (by positivity)]
    · simp
  rw [← ((wave_parseval _ _ hp).sub (wave_parseval _ _ hm)).tsum_eq]
  apply tsum_congr
  intro j
  rw [he,he,pdf,exchange,show (-1/2:ℝ) = -(1/2:ℝ) by norm_num]
  rcases Nat.even_or_odd j with h|h
  · have h0 := Nat.even_iff.mp h
    rw [if_pos h0, if_neg (by omega), h.neg_pow, div_pow, div_pow]
    ring
  · have h1 := Nat.odd_iff.mp h
    rw [if_neg (by omega), if_pos h1, h.neg_pow, div_pow, div_pow]
    ring

theorem single_of_parity [FiniteDimensional ℂ E] (v : ℕ → C(P.Cell,E))
    (hc : Summable fun j => cost j * modeEnergy v j) (f : ℝ → P.Cell → ℝ)
    (hf : ∀ s : ℝ, 0 < s → ∀ z, ParityExpansion (fun j => v j z) s (f s z)) :
    (∫ s in Ioi 0, ∫ z, f s z ∂P.rho) = ∑' j, exchange j * modeEnergy v j := by
  have h := summable_exchange (modeEnergy v) (fun _ => integral_nonneg fun _ => sq_nonneg _) hc
  rw [← signed_integral _ h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have h' : Summable (fun j => pdf j s * exchange j * modeEnergy v j) := by
    refine Summable.of_norm_bounded _ h.norm (fun j => ?_)
    rw [mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pdf_pos _ (le_of_lt hs))]
    exact mul_le_of_le_one_left (norm_nonneg _) (pdf_le _ (le_of_lt hs))
  have he (z) := signed_angular hs (hf s hs z)
  dsimp only
  simp only [he]
  rw [center_sum v _ h']
  simp only [mul_assoc]

#print axioms signed_integral
#print axioms signed_angular
#print axioms single_of_parity
end
end Gap.Torus.Period
