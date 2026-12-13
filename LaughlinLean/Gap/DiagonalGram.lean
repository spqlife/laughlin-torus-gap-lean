import Gap.Torus
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace
variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {d : ℕ}
def diagWeight (d i : ℕ) : ℝ :=
  (gen d i 0:ℝ) * √(2 * 2^(2*d) * (d.factorial:ℝ))

lemma diag_product (d i j) :
    diagWeight d i * diagWeight d j = 2 * (fixedWeight d i j 0 : ℝ) := by
  unfold diagWeight fixedWeight fact
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  simp only [mul_zero,add_zero,tsub_zero,Nat.factorial_zero]
  push_cast
  ring

def diagCombination (g : Fin (gens d).length → C(P.Cell,E)) (z : P.Cell) :=
  ∑ i : Fin (gens d).length, (diagWeight d i:ℂ) • g i z

theorem diag_gram (g : Fin (gens d).length → C(P.Cell,E)) :
    (∫ z, ‖diagCombination g z‖^2 ∂P.rho) = 2 * zeroPart d (cellGram g) := by
  let F := fun i j z => 2 * (fixedWeight d (i:Fin (gens d).length) (j:Fin (gens d).length) 0 : ℝ) *
    (⟪g i z,g j z⟫_ℂ).re
  have hi (i j) : Integrable (F i j) P.rho :=
    cint _ (continuous_const.mul (Complex.continuous_re.comp
      ((g i).continuous.inner (𝕜 := ℂ) (g j).continuous)))
  have he (z) : ‖diagCombination g z‖^2 = ∑ i, ∑ j, F i j z := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),diagCombination,sum_inner]
    simp only [RCLike.re_to_complex, Complex.re_sum,inner_sum,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,F,← mul_assoc]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul, mul_comm (diagWeight d j.val),diag_product]
    simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  simp only [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j)),
    zeroPart,pull,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [F,integral_const_mul,cellGram,mul_assoc]
  have h : Integrable (fun z => ⟪g i z,g j z⟫_ℂ) P.rho := cint P.rho
    ((g i).continuous.inner (𝕜 := ℂ) (g j).continuous)
  exact congrArg (fun v => 2 * ((fixedWeight d i j 0:ℝ) * v)) (integral_re h)
#print axioms diag_gram
end
end Gap.Torus.Period
