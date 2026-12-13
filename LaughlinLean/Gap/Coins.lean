import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Gap

noncomputable def coin (d j : ℕ) : ℝ :=
  ((d+j).choose d : ℝ) * (1/2:ℝ)^(d+j+1)

noncomputable def partialCoin (d n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), coin d j

lemma coin_rec (d j : ℕ) :
    coin (d+1) (j+1) = (coin d (j+1) + coin (d+1) j) / 2 := by
  unfold coin
  rw [show d+1+(j+1) = d+j+1+1 by omega, show d+1+j = d+j+1 by omega,
      show d+(j+1) = d+j+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
  rw [pow_succ _ (d+j+1+1)]
  ring

lemma partial_zero (d : ℕ) : partialCoin d 0 = (1/2:ℝ)^(d+1) := by
  simp [partialCoin, coin]

lemma partial_succ (d j : ℕ) :
    partialCoin d (j+1) = partialCoin d j + coin d (j+1) := by
  unfold partialCoin
  exact Finset.sum_range_succ _ _

lemma partial_rec (d j : ℕ) :
    partialCoin (d+1) (j+1) = (partialCoin d (j+1) + partialCoin (d+1) j)/2 := by
  induction j with
  | zero =>
    have h0 : coin (d+1) 0 = (1/2:ℝ)^(d+2) := by simp [coin]
    linarith only [partial_succ (d+1) 0, coin_rec d 0, partial_succ d 0,
      partial_zero d, partial_zero (d+1), h0, pow_succ (1/2:ℝ) (d+1)]
  | succ j ih =>
    linarith only [partial_succ (d+1) (j+1), ih, coin_rec d (j+1),
        partial_succ d (j+1), partial_succ (d+1) j]

lemma boundary (j : ℕ) : partialCoin 0 j + partialCoin j 0 = 1 := by
  induction j with
  | zero => rw [partial_zero]; norm_num
  | succ j ih =>
    rw [partial_succ, partial_zero, pow_succ _ (j+1)]
    rw [partial_zero] at ih
    simp only [coin,zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul]
    rw [pow_succ _ (j+1)]
    linarith

lemma coin_complement (d j : ℕ) : partialCoin d j + partialCoin j d = 1 := by
  induction d generalizing j with
  | zero => exact boundary j
  | succ d ih =>
    induction j with
    | zero => rw [add_comm]; exact boundary _
    | succ j inner =>
      rw [partial_rec, partial_rec j d]
      linarith only [ih (j+1), inner]

theorem coin_identity (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), ((d+j).choose d : ℝ) * (1/2:ℝ)^(d+j)) = 1 := by
  have hh := coin_complement d d
  have eq : 2 * partialCoin d d =
      ∑ j ∈ Finset.range (d+1), ((d+j).choose d : ℝ) * (1/2:ℝ)^(d+j) := by
    unfold partialCoin
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold coin
    rw [pow_succ]
    ring
  linarith only [eq,hh]

#print axioms coin_identity
end Gap
