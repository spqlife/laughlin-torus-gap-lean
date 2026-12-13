import Gap.TwoSeries
import Gap.ChannelWeights
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

lemma coeff4_raw (d h v z) :
    L.coeff4 x d h v z =
      ∑ r ∈ range (d/2+1), (h^(d-2*r)*v^(2*r)) • rawVec (L.gens4 x d) r z := by
  simp only [coeff4,basis,rawVec,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    mul_sum,sum_smul,smul_sum,smul_smul,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  congr 1
  ring

lemma rotated_mass {T d} (hd : d ≤ T) (a : ℂ) :
    mass T (rotated T (L.gens4 x d)) a =
      (‖(a+1)/2‖^2)^(T-d) * modeEnergy (fun D => L.coeff4 x D (-(a+1)) (2*(a-1))) d := by
  rw [mass,modeEnergy,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [rotated_ray hd,← coeff4_raw,norm_smul,mul_pow,norm_pow,← pow_mul,mul_comm (T-d) 2,pow_mul]

theorem four_modes (T : ℕ) :
    (∑ j ∈ range (T+1), ((L.S.toFrame n).field x).two j (T-j)) =
      modeMass (fun d => cellGram (L.gens4 x d)) T := by
  have h (a) : mass T (L.splitMode x T) a =
      ∑ d ∈ range (T+1), (1/((T-d).factorial:ℝ)) * mass T (rotated T (L.gens4 x d)) a := by
    have hv : mass T (L.splitMode x T) a = modeEnergy (L.velocity x a) T := by
      simp only [mass,ray,modeEnergy,velocity,ContinuousMap.sum_apply,ContinuousMap.smul_apply]
    rw [hv]
    rw [L.four_coeff x,convolutionExp]
    exact sum_congr rfl fun d hd => by rw [L.rotated_mass x (Nat.le_of_lt_succ (mem_range.mp hd))]
  rw [← split_trace,trace_identity T (L.splitMode x T) (fun d => rotated T (L.gens4 x d))
    (fun d => 1/((T-d).factorial:ℝ)) h,modeMass,mul_sum]
  exact sum_congr rfl fun d hd => rotated_trace (Nat.le_of_lt_succ (mem_range.mp hd)) _
#print axioms four_modes
end Landau
end
end Gap.Torus.Period
