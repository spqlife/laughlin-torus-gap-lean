import Gap.ChannelTrace
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

def dilation (T d r : ℕ) : ℝ := (-1)^(d-2*r) * 2^(2*r) / 2^(T-d)

lemma two_powers {T d r : ℕ} (hd : d ≤ T) (hr : 2*r ≤ d) :
    (2:ℝ)^T * dilation T d r ^ 2 = (1/2:ℝ)^(T-2*r) * 2^(2*d+2*r) := by
  unfold dilation
  rw [div_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm (d-2*r),pow_mul,
    show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul,div_pow,one_pow]
  field_simp
  simp only [← pow_add]
  congr 1
  omega

lemma weight_identity {T d r : ℕ} (hd : d ≤ T) (hr : 2*r ≤ d) :
    (1 / ((T-d).factorial:ℝ)) * (2^T * fac T (2*r) * dilation T d r ^ 2) =
      modeWeight d r T * gramFactor d r := by
  have h : ((T-2*r).choose (d-2*r):ℝ) * (d-2*r).factorial * (T-d).factorial =
      (T-2*r).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d-2*r ≤ T-2*r by omega)
    rw [show T-2*r-(d-2*r) = T-d by omega] at h
    exact_mod_cast h
  rw [mul_right_comm ((2:ℝ)^T),two_powers hd hr,modeWeight,if_pos hd,gramFactor,fac,fac,← h]
  field_simp
  ring

variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def rotated (T : ℕ) {d : ℕ} (g : Idx d → C(P.Cell,E)) :=
  combine T d (fun r => (dilation T d r:ℂ) • rawVec g r)

lemma rotated_trace {T d : ℕ} (hd : d ≤ T) (g : Idx d → C(P.Cell,E)) :
    (1 / ((T-d).factorial:ℝ)) * trace T (rotated T g) =
      2 * ∑ r ∈ range (d/2+1), modeWeight d r T * channel d r (cellGram g) := by
  rw [rotated,trace_combine hd,mul_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have he := weight_identity hd (show 2*r ≤ d by have := mem_range.mp hr; omega)
  simp only [modeEnergy,ContinuousMap.smul_apply,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,integral_const_mul]
  rw [← mul_assoc (2^T*_),← mul_assoc (1/_), he,mul_assoc]
  change modeWeight d r T * (gramFactor d r * modeEnergy (rawVec g) r) = _
  rw [raw_energy]
  ring

lemma scale_bin {T d r : ℕ} (hd : d ≤ T) (hr : 2*r ≤ d) (a : ℂ) :
    (dilation T d r : ℂ) * ((a-1)^(2*r) * (a+1)^(T-2*r)) =
      ((a+1)/2)^(T-d) * ((-(a+1))^(d-2*r) * (2*(a-1))^(2*r)) := by
  unfold dilation
  push_cast
  rw [div_pow,neg_pow (a+1) (d-2*r),mul_pow (2:ℂ),
    show (a+1)^(T-2*r) = (a+1)^(T-d)*(a+1)^(d-2*r) by rw [← pow_add,show T-d+(d-2*r)=T-2*r by omega]]
  ring

lemma rotated_ray {T d : ℕ} (hd : d ≤ T) (g : Idx d → C(P.Cell,E)) (a : ℂ) (z : P.Cell) :
    ray T (rotated T g) a z = ((a+1)/2)^(T-d) •
      ∑ r ∈ range (d/2+1), ((-(a+1))^(d-2*r) * (2*(a-1))^(2*r)) • rawVec g r z := by
  simp only [ray,rotated,combine,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_sum,
    smul_smul,Complex.ofReal_intCast]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hm : 2*r ≤ d := by have := mem_range.mp hr; omega
  rw [← sum_smul,← scale_bin hd hm,bin_expansion T (2*r) (hm.trans hd),mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [one_pow]; ring

#print axioms rotated_trace
#print axioms rotated_ray
end SymFour
end
end Gap.Torus.Period
