import Gap.SliceLaw
import Gap.PolarGram
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open SymFour
def norm3 (T m : ℕ) : ℝ := 2^m / (3^T * fac T m)
lemma poly_norm (T m : ℕ) (hm : m ≤ T) (a : ℂ) :
    (T.choose m:ℝ) * ‖rotPoly T m a‖^2 =
      (T.factorial:ℝ) * norm3 T m * ‖(a-1)^m*(2*a+1)^(T-m)‖^2 := by
  have h : ‖rr a‖^2 = 2/3*‖a-1‖^2 := by
    rw [rr,norm_mul,mul_pow,norm_div,div_pow,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
    ring
  simp only [rotPoly,norm_mul,mul_pow,norm_pow,← pow_mul,mul_comm m 2,mul_comm (T-m) 2]
  rw [pow_mul,pow_mul ‖rc a‖,pow_mul ‖a-1‖,pow_mul ‖2*a+1‖,h,rc_norm,
    norm3,← fac_choose hm,mul_pow,div_pow,div_pow,
    show (3:ℝ)^T = 3^m*3^(T-m) by rw [← pow_add,Nat.add_sub_of_le hm]]
  have hf : 0 < fac T m := by unfold fac; positivity
  field_simp
  ring

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def ref3 (T m p : ℕ) := ((poly T m p:ℤ):ℂ) • L.threeBody x m
lemma ref3_eval (T m) (hm : m ≤ T) (a : ℂ) :
    SymFour.eval (range (T+1)) id (L.ref3 x T m) a =
      ((a-1)^m * (2*a+1)^(T-m)) • L.threeBody x m := by
  rw [poly_expansion T m hm,SymFour.eval]
  simp only [Finset.sum_smul,one_pow,mul_one,id_eq]
  apply ContinuousMap.ext
  intro z
  simp only [ref3,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_smul,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]

lemma three_balance (T) (a : ℂ) :
    SymFour.energy (SymFour.eval (range (T+1)) id (fun p => L.piece x p (T-p)) a) =
      ∑ m ∈ range (T+1), norm3 T m * SymFour.energy
        (SymFour.eval (range (T+1)) id (L.ref3 x T m) a) := by
  change SymFour.energy (L.partT x a T) = _
  have h := L.slice_law x a T
  simp only [modeEnergy,sliceMode,ContinuousMap.smul_apply,norm_smul,mul_pow,weightRoot,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity : 0 ≤ (T.factorial:ℝ)),
    integral_const_mul,rotMass] at h
  apply mul_left_cancel₀ (by positivity : (T.factorial:ℝ) ≠ 0)
  rw [SymFour.energy,h,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have he := Nat.le_of_lt_succ (mem_range.mp hm)
  rw [poly_norm T m he,ref3_eval _ _ _ _ he]
  simp only [SymFour.energy,modeEnergy,ContinuousMap.smul_apply,norm_smul,mul_pow,integral_const_mul,
    mul_assoc]

theorem three_gram {T p q : ℕ} (hp : p ≤ T) (hq : q ≤ T) :
    dotR (L.piece x p (T-p)) (L.piece x q (T-q)) =
      ∑ m ∈ range (T+1), norm3 T m *
        (poly T m p * (poly T m q:ℝ) * modeEnergy (L.threeBody x) m) := by
  have he : Set.InjOn id (↑(range (T+1)) : Set ℕ) := Set.injOn_id _
  have h := gram_from_mass he _ _ _ _ (L.three_balance x T)
    (mem_range.mpr (Nat.lt_succ_of_le hp)) (mem_range.mpr (Nat.lt_succ_of_le hq))
  refine h.trans (sum_congr rfl fun m _ => ?_)
  simp only [ref3,← Complex.ofReal_intCast,dotR_smul,dotR_self]
  rfl
#print axioms three_gram
end Landau
end
end Gap.Torus.Period
