import Gap.Comparison
namespace Gap

theorem sharp_tail (k : ℕ) : 3*(1/2:ℝ)^(11+k) ≤ 0.053606 * cost (11+k) := by
  induction k with
  | zero => norm_num [cost]
  | succ k ih =>
    unfold cost at *
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    linarith [show (0:ℝ) ≤ (8/11:ℝ)^(11+k) by positivity]

theorem sharp_bound (m : ℕ) (hn : m ≠ 1) :
    coeff m ≤ exchange m + 0.053606 * cost m := by
  by_cases h : m ≤ 10
  · have casesM : m=0 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
    have e10 : eNum 10 = 0 := by decide +kernel
    rcases casesM with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [coeff, e0, e2, e3, e4, e5, e6, e7, e8, e9, e10, exchange, cost, denom, scale, common] <;>
      norm_num [fact, Nat.factorial]
  · have ez : eNum m = 0 := if_pos (by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 11 ≤ m by omega)
    have low := neg_abs_le ((-1/2:ℝ)^m)
    rw [abs_pow, show |(-1/2 : ℝ)| = (1/2:ℝ) by norm_num] at low
    have upper : 3*(1/2:ℝ)^m ≤ 0.053606 * cost m := by rw [hk]; exact sharp_tail k
    simp only [coeff,ez,Int.cast_zero,zero_div,exchange]
    linarith

theorem sharp_sum (X : ℕ → ℝ) (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (ha : Summable fun m => coeff m * X m) (hb : Summable fun m => exchange m * X m)
    (hc : Summable fun m => cost m * X m) :
    (∑' m, coeff m * X m) ≤ (∑' m, exchange m * X m) + 0.053606 * (∑' m, cost m * X m) := by
  have hc' := hc.mul_left (0.053606:ℝ)
  rw [← tsum_mul_left, ← hb.tsum_add hc']
  apply ha.tsum_le_tsum _ (hb.add hc')
  intro m
  by_cases h : m = 1
  · simp [h,hx1]
  · have p := mul_le_mul_of_nonneg_right (sharp_bound m h) (hX m)
    simp only [add_mul,mul_assoc] at p
    exact p


theorem summable_coeff (X : ℕ → ℝ) : Summable fun m => coeff m * X m := by
  apply summable_of_ne_finset_zero (s := Finset.range 10)
  intro m hm
  have h : 9 < m := by simp at hm; omega
  simp [coeff, eNum, h]

theorem summable_exchange (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m)
    (hc : Summable fun m => cost m * X m) :
    Summable fun m => exchange m * X m := by
  apply Summable.of_norm_bounded _ (hc.mul_left 3)
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx m), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hx m)
  unfold exchange cost
  rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<3),
    show |(-1/2:ℝ)| = 1/2 by norm_num]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 8/11) m
  linarith [show (0:ℝ) ≤ (8/11:ℝ)^m by positivity]

theorem sharp_close (h h₂ Q Z₀ Z B err : ℝ) (X : ℕ → ℝ)
    (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (hc : Summable fun m => cost m * X m)
    (hh : 0 ≤ h) (hq : 0 ≤ Q)
    (single : (1-1/10^9)*h + (∑' m, exchange m * X m) + Q ≤ h₂)
    (disk : 1.954*Z₀ ≤ Q)
    (aux : 0 ≤ (etaNum:ℝ)/scale*h + (∑' m, coeff m * X m) + B + err)
    (err_le : err ≤ (1/10^5) * (∑' m, cost m * X m))
    (four : B ≤ 1.87 * Z₀ + (11/10^6) * Z)
    (Yle : (∑' m, cost m * X m) ≤ 5.001*h + 0.635*Q)
    (Zle : Z ≤ 1801*h + 225*Q) :
    0.1795*h + 0.00646*Q ≤ h₂ := by
  have tri := sharp_sum X hX hx1 (summable_coeff X) (summable_exchange X hX hc) hc
  rw [data_check.1] at aux
  norm_num [scale] at aux
  linarith only [hh,hq,single,disk,aux,err_le,four,Yle,Zle,tri]

theorem sharp_eigenvalue {lam Q : ℝ} (pos : 0 < lam) (hq : 0 ≤ Q)
    (bound : 0.1795*lam + 0.00646*Q ≤ lam^2) : (359:ℝ)/2000 ≤ lam := by
  apply le_of_mul_le_mul_right _ pos
  linarith

#print axioms sharp_bound
#print axioms sharp_close
#print axioms sharp_eigenvalue
end Gap
