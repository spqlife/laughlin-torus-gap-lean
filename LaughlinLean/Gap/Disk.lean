import Gap.Moment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A smaller disk in §6.2.  The closed-form weights and the finite
inequalities are proved here. Parseval and the operator estimates remain inputs. -/
namespace Gap
noncomputable section
open Finset
open scoped ComplexOrder
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def diskWeight (j : ℕ) : ℝ :=
  1 - (∑ i ∈ range (j+1), (36:ℝ)^i / i.factorial) / Real.exp 36

lemma weight_anti : Antitone diskWeight := by
  intro i j h
  unfold diskWeight
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le) _
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => by positivity

lemma exp36_lower : (163/60:ℝ)^36 ≤ Real.exp 36 := by
  have h : 163/60 ≤ Real.exp 1 := by
    have e := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
    norm_num [sum_range_succ, Nat.factorial] at e
    linarith
  have he : Real.exp 36 = (Real.exp 1)^36 := by
    simp
  rw [he]
  exact pow_le_pow_left₀ (by norm_num) h _

lemma weight15 : 0.999 ≤ diskWeight 15 := by
  unfold diskWeight
  rw [le_sub_comm, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left exp36_lower (by norm_num))
  norm_num [sum_range_succ, Nat.factorial]

lemma weight30 : 0.815 ≤ diskWeight 30 := by
  unfold diskWeight
  rw [le_sub_comm, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left exp36_lower (by norm_num))
  norm_num [sum_range_succ, Nat.factorial]

theorem disk_product (j k : ℕ) (h : j+k ≤ 30) :
    0.81 ≤ diskWeight j * diskWeight k := by
  have he (a b : ℕ) (ha : a ≤ 15) (hb : b ≤ 30) :
      0.81 ≤ diskWeight a * diskWeight b := by
    have e := weight15.trans (weight_anti ha)
    have f := weight30.trans (weight_anti hb)
    exact le_trans (by norm_num : (0.81:ℝ) ≤ 0.999 * 0.815)
      (mul_le_mul e f (by norm_num) (by linarith))
  by_cases hj : j ≤ 15
  · exact he j k hj (by omega)
  rw [mul_comm]
  exact he k j (by omega) (by omega)

def series (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i / i.factorial

lemma series_succ (n : ℕ) (x : ℝ) : series (n+1) x = series n x + x^n / n.factorial :=
  sum_range_succ _ _

lemma series_deriv (j : ℕ) (x : ℝ) : HasDerivAt (series (j+1)) (series j x) x := by
  induction j with
  | zero =>
    rw [show series (0+1) = fun _ => 1 by funext y; simp [series]]
    simpa [series] using hasDerivAt_const x (1:ℝ)
  | succ j ih =>
    have e : HasDerivAt (fun y : ℝ => y^(j+1) / (↑(j+1).factorial : ℝ))
        (x^j / j.factorial) x := by
      convert (hasDerivAt_pow (j+1) x).div_const ((j+1).factorial : ℝ) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hj : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp
      ring
    rw [show series (j+1+1) = fun y => series (j+1) y + y^(j+1) / (↑(j+1).factorial : ℝ)
        from funext (series_succ (j+1)), series_succ j x]
    exact ih.add e

theorem radial_integral (j : ℕ) (s : ℝ) :
    (∫ x in (0:ℝ)..s, Real.exp (-x) * x^j / j.factorial) =
      1 - series (j+1) s / Real.exp s := by
  let F := fun x : ℝ => 1 - Real.exp (-x) * series (j+1) x
  have hd (x : ℝ) : HasDerivAt F (Real.exp (-x) * x^j / j.factorial) x := by
    have e := (((hasDerivAt_id' x).neg.exp).mul (series_deriv j x)).const_sub (1:ℝ)
    convert e using 1
    rw [series_succ j x]
    ring
  have hc : Continuous (fun x : ℝ => Real.exp (-x) * x^j / j.factorial) :=
    ((Real.continuous_exp.comp continuous_id.neg).mul (continuous_id.pow j)).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  have hz : series (j+1) 0 = 1 := by simp [series, sum_range_succ']
  simp [F,hz,Real.exp_neg,div_eq_mul_inv,mul_comm]

theorem disk_integral (j : ℕ) :
    (∫ x in (0:ℝ)..36, Real.exp (-x) * x^j / j.factorial) = diskWeight j :=
  radial_integral j 36

#print axioms disk_product
#print axioms radial_integral
end
end Gap
