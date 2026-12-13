import Gap.Shift

namespace Gap.Torus.Period
noncomputable section
open Real Gap.Fock MeasureTheory Finset Filter Topology

abbrev Lattice := ℤ × ℤ
def q : ℝ := 1 / 50000000000
lemma q_pos : 0 < q := by norm_num [q]
lemma exp25 : exp (-25) ≤ q := by
  have h : 163/60 ≤ exp 1 := by
    have e := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    linarith
  rw [Real.exp_neg, q, one_div]
  apply inv_anti₀ (by norm_num)
  have e := pow_le_pow_left₀ (by norm_num) h 25
  rw [← Real.exp_nat_mul] at e
  norm_num at e
  linarith

def axis (i : ℤ) := q ^ i.natAbs
def total : ℝ := (1-q)⁻¹ + (1-q)⁻¹*q
lemma axis_sum : HasSum axis total := by
  have h := hasSum_geometric_of_lt_one q_pos.le (show q < 1 by norm_num [q])
  apply HasSum.of_nat_of_neg_add_one
  · simpa [axis] using h
  · have eq (n : ℕ) : axis (-(↑n + 1)) = q^n*q := by
      change q ^ (-(↑n + 1):ℤ).natAbs = _
      rw [Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast, pow_succ]
    simpa only [eq] using h.mul_right q

def major (k : Lattice) := axis k.1 * axis k.2 - if k = 0 then 1 else 0
lemma major_sum : HasSum major (total * total - 1) := by
  have hp (i) : 0 ≤ axis i := pow_nonneg q_pos.le _
  exact (axis_sum.mul axis_sum (axis_sum.summable.mul_of_nonneg axis_sum.summable hp hp)).sub
    (hasSum_ite_eq (0 : Lattice) (1:ℝ))
lemma major_budget : 2 * (∑' k, major k) ≤ 1/10^9 := by
  rw [major_sum.tsum_eq]
  norm_num [total,q]

variable (P : Period)
def lengthSq (k : Lattice) := (P.p * k.1)^2 + (P.p * k.2)^2

lemma axis_le (i : ℤ) : exp (-(P.p * i)^2/4) ≤ axis i := by
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le exp25 i.natAbs)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_pow]
  have h : (i.natAbs:ℝ) ≤ (i:ℝ)^2 := by
    rw [← sq_abs, ← Int.cast_abs, ← Int.cast_natAbs]
    exact_mod_cast (show i.natAbs ≤ i.natAbs ^ 2 from Nat.le_self_pow (by decide) _)
  have hl : 100 ≤ P.p^2 := by nlinarith [P.large]
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (i:ℝ))]

def cross (k : Lattice) : ℝ := if k = 0 then 0 else exp (-P.lengthSq k / 4)
lemma cross_le (k : Lattice) : P.cross k ≤ major k := by
  by_cases hk : k = 0
  · simp [hk, cross, major, axis]
  rw [cross, major, if_neg hk, if_neg hk, sub_zero, lengthSq, neg_add, add_div, Real.exp_add]
  exact mul_le_mul (P.axis_le _) (P.axis_le _) (exp_pos _).le (pow_nonneg q_pos.le _)

lemma cross_nonneg (k : Lattice) : 0 ≤ P.cross k := by
  unfold cross
  split <;> positivity

lemma cross_summable : Summable P.cross :=
  .of_nonneg_of_le P.cross_nonneg P.cross_le major_sum.summable

theorem cross_budget : 2 * (∑' k, P.cross k) ≤ 1/10^9 :=
  (mul_le_mul_of_nonneg_left (P.cross_summable.tsum_le_tsum P.cross_le major_sum.summable)
    (by norm_num : (0:ℝ) ≤ 2)).trans major_budget

variable {β : Type*} [Fintype β]
def imageTerm (k : Lattice) (c : ℂ) : ℂ := (exp (-P.lengthSq k/2) : ℂ) * c

theorem diagonal (u : β → ℂ) (phase : Lattice → ℂ) (h0 : phase 0 = 1)
    (hp : ∀ k, ‖phase k‖ = 1)
    (hk : kernel u u = ∑' k, P.imageTerm k (phase k)) :
    |density u - 1| ≤ 1/10^9 := by
  let e := fun k => P.imageTerm k (phase k) - if k = 0 then (1:ℂ) else 0
  have he (k) : ‖e k‖ ≤ P.cross k := by
    by_cases h : k = 0
    · simp [e, h, imageTerm, lengthSq, h0, cross]
    simp only [e, h, if_false, sub_zero, imageTerm, norm_mul, hp, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), cross]
    rw [Real.exp_le_exp]
    have : 0 ≤ P.lengthSq k := by unfold lengthSq; positivity
    linarith
  have hs : Summable (fun k => ‖e k‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) he P.cross_summable
  have ht := hs.of_norm.hasSum.add (hasSum_ite_eq (0:Lattice) (1:ℂ))
  simp only [e, sub_add_cancel] at ht
  have hku : (density u : ℂ) = kernel u u := by
    simp only [density, kernel, Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hval : (density u : ℂ) - 1 = ∑' k, e k := by
    rw [hku, hk, ht.tsum_eq, add_sub_cancel_right]
  have hnorm := (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum he P.cross_summable)
  rw [← hval, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  linarith [P.cross_budget]

#print axioms diagonal
#print axioms cross_budget
end
end Gap.Torus.Period
