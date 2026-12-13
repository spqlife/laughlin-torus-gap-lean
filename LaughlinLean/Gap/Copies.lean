import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Gap.Torus
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

structure Period where
  p : ℝ
  large : 10 ≤ p

def square (M : ℕ) (h : 32 ≤ M) : Period where
  p := √(π * M)
  large := by
    have hm : (32 : ℝ) ≤ M := by exact_mod_cast h
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])

namespace Period
variable (P : Period)
lemma pos : 0 < P.p := lt_of_lt_of_le (by norm_num) P.large
def a := -P.p/2
def I := Ioc P.a (P.a + P.p)
abbrev Edge := ↥(Icc P.a (P.a + P.p))
abbrev Cell := P.Edge × P.Edge

def wrap (x : ℝ) : P.Edge :=
  ⟨toIocMod P.pos P.a x, Ioc_subset_Icc_self (toIocMod_mem_Ioc P.pos P.a x)⟩

lemma wrap_meas : Measurable P.wrap := by
  letI : Fact (0 < P.p) := ⟨P.pos⟩
  apply Measurable.subtype_mk
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc P.p P.a).measurable.comp AddCircle.measurable_mk')

lemma wrap_add (x : ℝ) (n : ℤ) : P.wrap (x+n • P.p) = P.wrap x :=
  Subtype.ext (toIocMod_add_zsmul P.pos _ _ _)

lemma wrap_val {x : ℝ} (hx : x ∈ P.I) : (P.wrap x).val = x :=
  (toIocMod_eq_self P.pos).mpr hx

lemma bounds {x : ℝ} (hx : x ∈ P.I) : -P.p/2 ≤ x ∧ x ≤ P.p/2 := by
  unfold I a at hx
  exact ⟨hx.1.le, by linarith [hx.2]⟩

def window (x : ℝ) : ℝ≥0∞ := if |x| ≤ 6 then 1 else 0
def gauss (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-(1/4:ℝ)*x^2))
lemma gauss_meas : Measurable gauss := by unfold gauss; fun_prop
lemma window_meas : Measurable window :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable : Measurable (fun x : ℝ => |x|)) measurable_const)
    measurable_const measurable_const

def Copies (w : ℝ → ℝ≥0∞) (b : ℝ) :=
  ∀ x ∈ P.I, (∑' n : ℤ, w (x + n • P.p)) ≤ ENNReal.ofReal b

lemma window_copies : P.Copies window 2 := by
  intro x hx
  let k : ℤ := if 0 ≤ x then -1 else 1
  let s : Finset ℤ := {0,k}
  rw [tsum_eq_sum (s := s)]
  · refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ≥0∞))
      (fun i _ => by unfold window; split <;> simp)) ?_
    have h : k ≠ 0 := by unfold k; split <;> decide
    norm_num [s, h, Ne.symm h]
  · intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [window, if_neg]
    intro h
    rw [zsmul_eq_mul, abs_le] at h
    have hb := P.bounds hx
    have hl := P.large
    unfold k at hi
    split at hi
    · rcases (show i ≤ -2 ∨ 1 ≤ i by omega) with l|r
      · have : (i:ℝ) ≤ -2 := by exact_mod_cast l
        nlinarith
      · have : (1:ℝ) ≤ i := by exact_mod_cast r
        nlinarith
    · rcases (show i ≤ -1 ∨ 2 ≤ i by omega) with l|r
      · have : (i:ℝ) ≤ -1 := by exact_mod_cast l
        nlinarith
      · have : (2:ℝ) ≤ i := by exact_mod_cast r
        nlinarith

lemma exp6 : exp (-6) ≤ 1/400 := by
  have h : 163/60 ≤ exp 1 := by
    have e := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    linarith
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by norm_num)
  have e := pow_le_pow_left₀ (by norm_num) h 6
  rw [← Real.exp_nat_mul] at e
  norm_num at e
  linarith

lemma tail (n : ℕ) (y : ℝ) (hy : 5*((n:ℝ)+1) ≤ |y|) :
    gauss y ≤ ENNReal.ofReal (1/400) ^ (n+1) := by
  rw [gauss, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/400)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le exp6 (n+1))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith [sq_le_sq' (by linarith : -( |y| ) ≤ 5*((n:ℝ)+1)) hy, sq_abs y]

lemma sum_tail (f : ℕ → ℝ≥0∞)
    (h : ∀ n, f n ≤ ENNReal.ofReal (1/400) ^ (n+1)) :
    (∑' n, f n) ≤ ENNReal.ofReal (1/399) := by
  refine (ENNReal.tsum_le_tsum h).trans_eq ?_
  simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0:ℝ) ≤ 1/400),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma gauss_copies : P.Copies gauss 1.006 := by
  intro x hx
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable,
    tsum_eq_zero_add' ENNReal.summable]
  have hb := P.bounds hx
  have hl := P.large
  have h0 : gauss (x + ((0:ℕ):ℤ) • P.p) ≤ ENNReal.ofReal 1 := by
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (x + ((0:ℕ):ℤ) • P.p)]
  refine le_trans (add_le_add (add_le_add h0 (sum_tail _ ?_)) (sum_tail _ ?_)) ?_
  · intro n
    apply tail
    rw [zsmul_eq_mul]
    push_cast
    exact le_trans (by nlinarith) (le_abs_self _)
  · intro n
    apply tail
    rw [zsmul_eq_mul]
    push_cast
    exact le_trans (by nlinarith) (neg_le_abs _)
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num

lemma unfold_line (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ x in P.I, ∑' n : ℤ, f (x + n • P.p) := by
  let e : ℤ ≃ AddSubgroup.zmultiples P.p :=
    Equiv.ofInjective (fun n : ℤ => n • P.p) (zsmul_left_strictMono P.pos).injective
  rw [(isAddFundamentalDomain_Ioc P.pos P.a volume).lintegral_eq_tsum'' f, ← e.tsum_eq,
      lintegral_tsum (μ := volume.restrict P.I) (f := fun (n : ℤ) x => f (x + n • P.p)) (fun n => (hf.comp (measurable_id.add_const (n • P.p))).aemeasurable)]
  apply tsum_congr
  intro n
  change (∫⁻ x in P.I, f (n • P.p + x)) = _
  simp only [add_comm (n • P.p)]

lemma line_bound {w : ℝ → ℝ≥0∞} {b : ℝ} (hw : Measurable w) (hc : P.Copies w b)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hp : ∀ x (n : ℤ), f (x + n • P.p) = f x) :
    (∫⁻ x, w x * f x) ≤ ENNReal.ofReal b * ∫⁻ x in P.I, f x := by
  rw [P.unfold_line _ (hw.mul hf), ← lintegral_const_mul _ hf]
  apply setLIntegral_mono' measurableSet_Ioc
  intro x hx
  simp only [hp, ENNReal.tsum_mul_right]
  exact mul_le_mul' (hc x hx) le_rfl

#print axioms window_copies
#print axioms gauss_copies
#print axioms line_bound

end Period
end
end Gap.Torus
