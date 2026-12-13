import Gap.Generators
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open SymFour
lemma basis_diag (D) (i : Idx D) : basis D i 2 0 = (gen D i 0:ℂ) * 2^D := by
  rw [basis,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  intro r _ hr
  simp [zero_pow (by omega : 2*r ≠ 0)]

lemma diag_scalar (D i : ℕ) :
    (weightRoot D:ℂ) * ((↑(√2:ℝ):ℂ) * (↑(gen D i 0) * 2^D)) = (diagWeight D i : ℂ) := by
  have e : √(2 * 2^(2*D) * (D.factorial:ℝ)) = √2 * 2^D * weightRoot D := by
    unfold weightRoot
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity),← pow_mul,mul_comm D]
  rw [diagWeight,e]
  push_cast
  ring

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

theorem generators (D : ℕ) (z : P.Cell) :
    L.diagonal x D z = diagCombination (L.gens4 x D) z := by
  have hu := L.relative4_series x z 2 0
  have hs : Series (fun T => L.coeff4 x T 2 0 z) (L.rel4 x (P.posC z)) := by
    simpa only [relative4,zero_mul,add_zero,sub_zero,show ∀ t : ℂ, 2*t/4 = t/2 from fun _ => by ring,
      neg_div,rel4,pair,LinearMap.comp_apply,quad] using hu
  have e := congrFun (Series.unique hs (taylor_sum (L.rel4_diff x _))) D
  change (weightRoot D:ℂ) • taylor (L.rel4 x (P.posC z)) D = _
  rw [← e,coeff4,ContinuousMap.sum_apply,smul_sum,diagCombination]
  exact sum_congr rfl fun i _ => by rw [ContinuousMap.smul_apply,smul_smul,basis_diag,diag_scalar]
#print axioms generators
end Landau
end
end Gap.Torus.Period
