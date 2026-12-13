import Gap.SliceRotation
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

def rotPoly (T m : ℕ) (a : ℂ) := rr a ^ m * rc a ^ (T-m)
lemma rotPoly_diff (T m) : Differentiable ℂ (rotPoly T m) := by
  unfold rotPoly rr rc
  fun_prop

def rotMass (X : ℕ → ℝ) (a : ℂ) (T : ℕ) :=
  ∑ m ∈ range (T+1), (T.choose m:ℝ) * ‖rotPoly T m a‖^2 * X m

lemma rot_series {X : ℕ → ℝ} {a : ℂ} {s v : ℝ}
    (h : HasSum (generating X (‖rr a‖^2*s)) v) :
    HasSum (generating (rotMass X a) s) (v * exp (‖rc a‖^2*s)) := by
  have he := NormedSpace.expSeries_div_hasSum_exp ℝ (‖rc a‖^2*s)
  rw [← Real.exp_eq_exp_ℝ] at he
  have hu := hasSum_sum_range_mul_of_summable_norm h.summable.norm he.summable.norm
  rw [h.tsum_eq,he.tsum_eq] at hu
  refine hu.congr_fun fun j => ?_
  simp only [generating,rotMass,Finset.sum_div,mul_sum,rotPoly,norm_mul,norm_pow,mul_pow]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.le_of_lt_succ (mem_range.mp hm)
  have e : (j.choose m:ℝ) * m.factorial * (j-m).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
  have hn : (0:ℝ) < j.choose m := by exact_mod_cast Nat.choose_pos hmj
  rw [← e,show s^j = s^m*s^(j-m) by rw [← pow_add,Nat.add_sub_of_le hmj]]
  field_simp
  ring

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))
theorem slice_law (a : ℂ) :
    ∀ T, modeEnergy (L.sliceMode x a) T = rotMass (modeEnergy (L.threeBody x)) a T := by
  apply generating_unique
  intro s hs
  have h₁ := L.slice_series x a (√s)
  have h₂ := rot_series (a := a) (L.scaled_three x (rr a) (√s))
  simp only [averageNorm,slice_int,orbit_norm,sq_abs,integral_const_mul,Real.sq_sqrt hs.le] at h₁ h₂
  refine ⟨_,h₁,?_⟩
  convert h₂ using 1
  ring

def deficit (X : ℕ → ℝ) (T m : ℕ) := (T.choose m:ℝ) * (Commutator.low X - X m)
lemma deficit_pos {X : ℕ → ℝ} (hx : ∀ m, 0 ≤ X m) {T m : ℕ} (hT : T ≤ 9)
    (hm : m ∈ range (T+1)) : 0 ≤ deficit X T m :=
  mul_nonneg (by positivity) (sub_nonneg.mpr
    (single_le_sum (f := X) (fun k _ => hx k) (mem_range.mpr (by have := mem_range.mp hm; omega : m < 10))))
lemma balance (a : ℂ) (T) (X : ℕ → ℝ) :
    rotMass X a T + (∑ m ∈ range (T+1), deficit X T m * ‖rotPoly T m a‖^2) =
      (1+2*‖a‖^2)^T * Commutator.low X := by
  rw [← rot_norm,add_pow,sum_mul,rotMass,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [deficit,rotPoly,norm_mul,norm_pow,mul_pow]
  ring

lemma piece_norm (p j) (a : ℂ) :
    ‖(weightRoot (p+j):ℂ) * a^p * (↑(√(2^p:ℝ)) / (weightRoot p:ℂ) * (weightRoot j:ℂ)⁻¹)‖^2 =
    ((p+j).choose p:ℝ) * (2*‖a‖^2)^p := by
  simp only [weightRoot,norm_mul,norm_pow,norm_div,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,div_pow,inv_pow]
  repeat' rw [Real.sq_sqrt (by positivity)]
  have e : ((p+j).choose p:ℝ)*p.factorial*j.factorial = (p+j).factorial := by
    have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p j)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast he
  rw [← e]
  field_simp
  ring
#print axioms slice_law
end Landau
end
end Gap.Torus.Period
