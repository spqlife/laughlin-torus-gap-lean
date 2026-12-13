import Gap.Coeff
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Gap

noncomputable def coeff (m : ℕ) : ℝ := (eNum m : ℝ) / denom
noncomputable def exchange (m : ℕ) : ℝ := 3 * (-1/2 : ℝ)^m
noncomputable def cost (m : ℕ) : ℝ := (15/11 : ℝ) * (8/11 : ℝ)^m

theorem tail (k : ℕ) : 3*(1/2:ℝ)^(11+k) ≤ 3/50 * cost (11+k) := by
  induction k with
  | zero => norm_num [cost]
  | succ k ih =>
    unfold cost at *
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    linarith [show (0:ℝ) ≤ (8/11:ℝ)^(11+k) by positivity]

theorem three_bound (m : ℕ) (hn : m ≠ 1) :
    coeff m ≤ exchange m + 3/50 * cost m := by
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
    have upper : 3*(1/2:ℝ)^m ≤ 3/50 * cost m := by rw [hk]; exact tail k
    simp only [coeff,ez,Int.cast_zero,zero_div,exchange]
    linarith

theorem three_sum (X : ℕ → ℝ) (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (ha : Summable fun m => coeff m * X m) (hb : Summable fun m => exchange m * X m)
    (hc : Summable fun m => cost m * X m) :
    (∑' m, coeff m * X m) ≤ (∑' m, exchange m * X m) + 3/50 * (∑' m, cost m * X m) := by
  have hc' := hc.mul_left (3/50:ℝ)
  rw [← tsum_mul_left, ← hb.tsum_add hc']
  apply ha.tsum_le_tsum _ (hb.add hc')
  intro m
  by_cases h : m = 1
  · simp [h,hx1]
  · have p := mul_le_mul_of_nonneg_right (three_bound m h) (hX m)
    simp only [add_mul,mul_assoc] at p
    exact p
#print axioms three_sum
end Gap
