import Gap.PolynomialTrace
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

open scoped InnerProductSpace
variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def combine (T d : ℕ) (v : ℕ → C(P.Cell,E)) (j : ℕ) : C(P.Cell,E) :=
  ∑ r ∈ range (d/2+1), ((bin T (2*r) j:ℝ):ℂ) • v r

lemma combine_sq (T d : ℕ) (v : ℕ → C(P.Cell,E)) (j : ℕ) (z) :
    ‖combine T d v j z‖^2 =
      ∑ r ∈ range (d/2+1), ∑ s ∈ range (d/2+1),
        (bin T (2*r) j:ℝ) * bin T (2*s) j * (⟪v r z, v s z⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),combine,ContinuousMap.sum_apply,sum_inner]
  simp only [RCLike.re_to_complex,Complex.re_sum,inner_sum,ContinuousMap.smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma weighted_sq {T d : ℕ} (hd : d ≤ T) (v : ℕ → C(P.Cell,E)) (z) :
    (∑ j ∈ range (T+1), fac T j * ‖combine T d v j z‖^2) =
      ∑ r ∈ range (d/2+1), 2^T * fac T (2*r) * ‖v r z‖^2 := by
  simp only [combine_sq,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have h : 2*r ≤ T := by have := mem_range.mp hr; omega
  rw [sum_comm,sum_eq_single_of_mem r hr]
  · rw [← sum_mul,bin_row h h,if_pos rfl,← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  intro s hs hsr
  have h' : 2*s ≤ T := by have := mem_range.mp hs; omega
  rw [← sum_mul,bin_row h h',if_neg (by omega),zero_mul]

lemma trace_combine {T d : ℕ} (hd : d ≤ T) (v : ℕ → C(P.Cell,E)) :
    trace T (combine T d v) =
      ∑ r ∈ range (d/2+1), 2^T * fac T (2*r) * modeEnergy v r := by
  have h (w : ℕ → C(P.Cell,E)) (c : ℕ → ℝ) (s : Finset ℕ) :
      (∑ i ∈ s, c i * modeEnergy w i) = ∫ z, ∑ i ∈ s, c i * ‖w i z‖^2 ∂P.rho := by
    rw [integral_finset_sum _ fun i _ => cint P.rho (continuous_const.mul ((w i).continuous.norm.pow 2))]
    simp only [modeEnergy,integral_const_mul]
  rw [trace,h,h v (fun r => 2^T * fac T (2*r))]
  exact integral_congr_ae (Eventually.of_forall (weighted_sq hd v))

def rawVec {d : ℕ} (g : Idx d → C(P.Cell,E)) (r : ℕ) : C(P.Cell,E) :=
  ∑ i : Idx d, ((√2 * (gen d i r:ℝ) : ℝ) : ℂ) • g i

def gramFactor (d r : ℕ) : ℝ := 2^(2*d+2*r) * fac d (2*r)

lemma raw_energy {d : ℕ} (g : Idx d → C(P.Cell,E)) (r : ℕ) :
    gramFactor d r * modeEnergy (rawVec g) r = 2 * channel d r (cellGram g) := by
  let F := fun i j z => 2 * (fixedWeight d (i : Idx d) (j : Idx d) r : ℝ) *
    (⟪g i z,g j z⟫_ℂ).re
  have hi (i j) : Integrable (F i j) P.rho :=
    cint _ (continuous_const.mul (Complex.continuous_re.comp
      ((g i).continuous.inner (𝕜 := ℂ) (g j).continuous)))
  have he (z) : gramFactor d r * ‖rawVec g r z‖^2 = ∑ i, ∑ j, F i j z := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),rawVec,ContinuousMap.sum_apply,sum_inner]
    simp only [RCLike.re_to_complex,Complex.re_sum,inner_sum,inner_smul_left,inner_smul_right,
      ContinuousMap.smul_apply,Complex.conj_ofReal,mul_sum,F]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    unfold gramFactor fac fixedWeight fact
    push_cast
    rw [show √2 * (gen d j r:ℝ) * (√2 * (gen d i r:ℝ) * (⟪g i z,g j z⟫_ℂ).re) =
        (√2)^2 * gen d j r * gen d i r * (⟪g i z,g j z⟫_ℂ).re by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  rw [modeEnergy,← integral_const_mul]
  simp only [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j)),
    channel,pull,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [F,integral_const_mul,cellGram,mul_assoc]
  have h : Integrable (fun z => ⟪g i z,g j z⟫_ℂ) P.rho := cint P.rho
    ((g i).continuous.inner (𝕜 := ℂ) (g j).continuous)
  exact congrArg (fun v => 2 * ((fixedWeight d i j r:ℝ) * v)) (integral_re h)
#print axioms trace_combine
#print axioms raw_energy
end SymFour
end
end Gap.Torus.Period
