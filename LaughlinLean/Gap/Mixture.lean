import Gap.Three
import Mathlib.Analysis.SpecificLimits.Normed

/-! Binomial transform in §6.1, with no a priori summability.
Only upper bounds on finite sums of the weighted modes are needed. -/
namespace Gap
noncomputable section
open Finset Filter

def mix (m j : ℕ) : ℝ := (j.choose m : ℝ) * 2^m / 3^j

def mixture (X : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ range (j+1), mix m j * X m

theorem mix_sum (m : ℕ) :
    HasSum (fun j => (4/5:ℝ)^j * mix m j) (cost m) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one m
    (by norm_num : ‖(4/15:ℝ)‖ < 1)).mul_left ((8/15:ℝ)^m)
  rw [← hasSum_nat_add_iff' m]
  rw [sum_eq_zero (by
    intro j hj
    simp [mix,Nat.choose_eq_zero_of_lt (mem_range.mp hj)]), sub_zero]
  convert h using 1
  · funext j
    unfold mix
    rw [pow_add,pow_add,div_pow,div_pow,div_pow,div_pow]
    rw [show (15:ℝ) = 5*3 by norm_num, show (8:ℝ) = 4*2 by norm_num, mul_pow,mul_pow,mul_pow]
    field_simp
    ring
  · unfold cost
    rw [pow_succ, show (1:ℝ)-4/15=11/15 by norm_num, div_pow, div_pow, div_pow]
    field_simp
    ring

lemma mix_truncate (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m) (j n : ℕ) :
    (∑ m ∈ range n, (4/5:ℝ)^j * mix m j * X m) ≤ (4/5:ℝ)^j * mixture X j := by
  unfold mixture
  rw [mul_sum]
  simp only [← mul_assoc]
  rcases le_total n (j+1) with h|h
  · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro m _ _
    have := hx m
    unfold mix
    positivity
  · apply le_of_eq
    symm
    apply sum_subset (range_mono h)
    intro m _ hm
    have e : j < m := by simp at hm; omega
    simp [mix, Nat.choose_eq_zero_of_lt e]

theorem cost_of_modes (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m) (B : ℝ)
    (hb : ∀ N, (∑ j ∈ range N, (4/5:ℝ)^j * mixture X j) ≤ B) :
    Summable (fun m => cost m * X m) ∧ (∑' m, cost m * X m) ≤ B := by
  have hn (m : ℕ) : 0 ≤ cost m * X m := mul_nonneg (by unfold cost; positivity) (hx m)
  have bound (n : ℕ) : (∑ m ∈ range n, cost m * X m) ≤ B := by
    have e : HasSum (fun j => ∑ m ∈ range n, (4/5:ℝ)^j * mix m j * X m)
        (∑ m ∈ range n, cost m * X m) :=
      hasSum_sum (f := fun m j => (4/5:ℝ)^j * mix m j * X m)
        (a := fun m => cost m * X m) fun m _ => (mix_sum m).mul_right (X m)
    exact le_of_tendsto e.tendsto_sum_nat (Eventually.of_forall fun N =>
      le_trans (sum_le_sum (fun j _ => mix_truncate X hx j n)) (hb N))
  exact ⟨summable_of_sum_range_le hn bound,Real.tsum_le_of_sum_range_le hn bound⟩

#print axioms mix_sum
#print axioms cost_of_modes
end
end Gap
