import Gap.CoefficientPolarization
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

open scoped InnerProductSpace
variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {ι : Type*}
def ip (u v : C(P.Cell,E)) := ∫ z, ⟪u z,v z⟫_ℂ ∂P.rho
def dotR (u v : C(P.Cell,E)) := (ip u v).re
def energy (u : C(P.Cell,E)) := ∫ z, ‖u z‖^2 ∂P.rho

lemma ip_smul (u v : C(P.Cell,E)) (a b : ℂ) :
    ip (a • u) (b • v) = conj a * (b * ip u v) := by
  simp only [ip,ContinuousMap.smul_apply,inner_smul_left,inner_smul_right,integral_const_mul,mul_assoc]
  ring
lemma ip_self (u : C(P.Cell,E)) : ip u u = (energy u:ℂ) := by
  simp only [ip,inner_self_eq_norm_sq_to_K,energy]
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]
  rfl
lemma dotR_self (u : C(P.Cell,E)) : dotR u u = energy u := by rw [dotR,ip_self,Complex.ofReal_re]
lemma ip_int (u v : C(P.Cell,E)) : Integrable (fun z => ⟪u z,v z⟫_ℂ) P.rho :=
  cint _ (u.continuous.inner (𝕜 := ℂ) v.continuous)
lemma dotR_eq (u v : C(P.Cell,E)) : dotR u v = ∫ z, (⟪u z,v z⟫_ℂ).re ∂P.rho :=
  (integral_re (ip_int u v)).symm
lemma dotR_symm (u v : C(P.Cell,E)) : dotR u v = dotR v u := by
  rw [dotR_eq,dotR_eq]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact (congrArg Complex.re (inner_conj_symm (u z) (v z))).symm.trans (Complex.conj_re _)
lemma dotR_smul (u v : C(P.Cell,E)) (a b : ℝ) :
    dotR ((a:ℂ) • u) ((b:ℂ) • v) = a*b*dotR u v := by
  simp only [dotR,ip_smul,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

lemma ip_sum {κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → C(P.Cell,E)) (v : κ → C(P.Cell,E)) :
    ip (∑ i ∈ s, u i) (∑ j ∈ t, v j) = ∑ i ∈ s, ∑ j ∈ t, ip (u i) (v j) := by
  simp only [ip,ContinuousMap.sum_apply,sum_inner,inner_sum]
  rw [sum_comm,integral_finset_sum t fun j _ => integrable_finset_sum s fun i _ => ip_int (u i) (v j)]
  exact sum_congr rfl fun j _ => integral_finset_sum _ fun i _ => ip_int (u i) (v j)

def eval (s : Finset ι) (e : ι → ℕ) (u : ι → C(P.Cell,E)) (z : ℂ) :=
  ∑ i ∈ s, z^(e i) • u i
lemma eval_norm (s : Finset ι) (e : ι → ℕ) (u : ι → C(P.Cell,E)) (z : ℂ) :
    (energy (eval s e u z):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, conj z^(e i) * (z^(e j) * ip (u i) (u j)) := by
  rw [← ip_self,eval,ip_sum]
  simp only [ip_smul,map_pow]

theorem gram_from_mass {s : Finset ι} {e : ι → ℕ} (he : Set.InjOn e s)
    {κ : Type*} (t : Finset κ) (c : κ → ℝ) (u : ι → C(P.Cell,E))
    (w : κ → ι → C(P.Cell,E))
    (h : ∀ z, energy (eval s e u z) = ∑ k ∈ t, c k * energy (eval s e (w k) z))
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    dotR (u i) (u j) = ∑ k ∈ t, c k * dotR (w k i) (w k j) := by
  let b := fun i j => ip (u i) (u j) - ∑ k ∈ t, (c k:ℂ) * ip (w k i) (w k j)
  have hb (z : ℂ) : (∑ i ∈ s, ∑ j ∈ s, conj z^(e i) * (z^(e j) * b i j)) = 0 := by
    have hh := congrArg Complex.ofReal (h z)
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,eval_norm,mul_sum] at hh
    simp only [b,mul_sub,sum_sub_distrib,mul_sum]
    rw [sub_eq_zero,hh,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have hv := sub_eq_zero.mp (bi_zero he b hb i hi j hj)
  simp only [dotR,hv,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
#print axioms gram_from_mass
end SymFour
end
end Gap.Torus.Period
