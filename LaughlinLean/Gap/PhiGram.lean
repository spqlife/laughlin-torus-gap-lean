import Gap.PolarGram
import Gap.FlowShift
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

lemma phi_code {D T : ℕ} (hd : D ≤ T) (i : Idx D) (a : ℂ) :
    basis D i (2*a^(T+1)-a-1) (2*(a-1)) * (2*a^(T+1)+a+1)^(T-D) =
      ∑ v ∈ tri T, (phi D i v.1 v.2 (T-v.1-v.2):ℂ) * a^code T v := by
  obtain ⟨b,c,d,hg⟩ : ∃ b c d, (gens D).getD i (0,0,0) = (b,c,d) := ⟨_,_,_,rfl⟩
  rw [basis,← gen_expansion i.isLt hg,phi_expansion i.isLt hd hg,tri,sum_sigma]
  simp only [code,pow_add,pow_mul,one_pow,mul_one,mul_assoc]

def norm4 (T D : ℕ) : ℝ := 2 / (4^(T-D) * (T-D).factorial)
end SymFour
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def ref4 (T D : ℕ) (i : IJ) :=
  ∑ b : Idx D, (phi D b i.1 i.2 (T-i.1-i.2):ℂ) • L.gens4 x D b

def jet4 (T : ℕ) (i : IJ) := L.piece4 x i.1 i.2 (T-i.1-i.2)

lemma ref4_eval {T D} (hd : D ≤ T) (a : ℂ) :
    (2*a^(T+1)+a+1)^(T-D) • L.coeff4 x D (2*a^(T+1)-a-1) (2*(a-1)) =
      (↑(√2:ℝ):ℂ) • SymFour.eval (tri T) (code T) (L.ref4 x T D) a := by
  apply ContinuousMap.ext
  intro z
  simp only [coeff4,SymFour.eval,ref4,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_sum,
    smul_smul]
  rw [sum_comm (s := tri T)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm _ ((↑(√2:ℝ):ℂ)*_),mul_assoc,phi_code hd,mul_sum,sum_smul]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  ring

lemma jet4_eval (T) (a : ℂ) :
    SymFour.eval (tri T) (code T) (L.jet4 x T) a = L.joint x (a^(T+1)) a 1 T := by
  simp only [SymFour.eval,jet4,joint,code,pow_add,pow_mul,one_pow,mul_one]

lemma four_balance (T : ℕ) (a : ℂ) :
    SymFour.energy (SymFour.eval (tri T) (code T) (L.jet4 x T) a) =
      ∑ D ∈ range (T+1), norm4 T D *
        SymFour.energy (SymFour.eval (tri T) (code T) (L.ref4 x T D) a) := by
  rw [jet4_eval]
  refine (L.joint_coeff x (a^(T+1)) a 1 T).trans ?_
  refine sum_congr rfl fun D hD => ?_
  have h := congrArg SymFour.energy (L.ref4_eval x (Nat.le_of_lt_succ (mem_range.mp hD)) a)
  simp only [SymFour.energy,ContinuousMap.smul_apply,norm_smul,mul_pow,integral_const_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    norm_pow,← pow_mul,mul_comm (T-D) 2,pow_mul] at h
  simp only [modeEnergy,norm_div,div_pow,Complex.norm_ofNat,SymFour.energy,norm4]
  rw [show (2:ℝ)^2=4 by norm_num]
  rw [← pow_mul,mul_comm 2 (T-D),pow_mul]
  field_simp
  rw [h,mul_comm (4^(T-D):ℝ)]

theorem four_gram {T p j k q l i : ℕ} (hp : p+j+k = T) (hq : q+l+i = T) :
    dotR (L.piece4 x p j k) (L.piece4 x q l i) =
      ∑ D ∈ range (T+1), norm4 T D *
      (∑ a : Idx D, ∑ b : Idx D, (phi D a p j k:ℝ) * phi D b q l i *
         (cellGram (L.gens4 x D) a b).re) := by
  have h := gram_from_mass (unique_code T) _ _ _ _ (L.four_balance x T)
    (mem_tri.mpr (show p+j ≤ T by omega)) (mem_tri.mpr (show q+l ≤ T by omega))
  simp only [jet4,ref4,show T-p-j = k by omega,show T-q-l = i by omega] at h
  refine h.trans (sum_congr rfl fun D _ => ?_)
  rw [dotR,ip_sum]
  simp only [Complex.re_sum]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast]
  exact dotR_smul (L.gens4 x D a) (L.gens4 x D b)
    (phi D a p j k) (phi D b q l i)
#print axioms four_gram
end Landau
end
end Gap.Torus.Period
