import Gap.Fock

namespace Gap.Fock
noncomputable section
open Finset
open scoped InnerProductSpace
variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

-- z is the coefficient vector of annihilation. Creation conjugates z.
def annihilate (n : ℕ) (z : β → ℂ) : Space β (n+1) →ₗ[ℂ] Space β n :=
  ∑ i, z i • lower n i

def create (n : ℕ) (z : β → ℂ) : Space β n →ₗ[ℂ] Space β (n+1) :=
  ∑ i, (starRingEnd ℂ) (z i) • raise n i

lemma annihilate_eval (z : β → ℂ) (x : Space β (n+1)) :
    annihilate n z x = ∑ i, z i • lower n i x := by
  simp only [annihilate, LinearMap.sum_apply, LinearMap.smul_apply]

lemma create_eval (z : β → ℂ) (x : Space β n) :
    create n z x = ∑ i, (starRingEnd ℂ) (z i) • raise n i x := by
  simp only [create, LinearMap.sum_apply, LinearMap.smul_apply]

theorem mixed_adjoint (z : β → ℂ) (x : Space β n) (y : Space β (n+1)) :
    ⟪create n z x,y⟫_ℂ = ⟪x,annihilate n z y⟫_ℂ := by
  rw [create_eval,annihilate_eval,sum_inner,inner_sum]
  simp only [inner_smul_left,inner_smul_right,starRingEnd_self_apply,adjoint]

theorem mixed_adjoint' (z : β → ℂ) (x : Space β n) (y : Space β (n+1)) :
    ⟪y,create n z x⟫_ℂ = ⟪annihilate n z y,x⟫_ℂ := by
  rw [← inner_conj_symm, mixed_adjoint, inner_conj_symm]

theorem mixed_comm (z w : β → ℂ) (x : Space β (n+2)) :
    annihilate n w (annihilate (n+1) z x) = annihilate n z (annihilate (n+1) w x) := by
  rw [annihilate_eval w,annihilate_eval z x,annihilate_eval z,annihilate_eval w x]
  simp only [map_sum, map_smul, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [lower_comm i j, smul_comm]

def kernel (z w : β → ℂ) := ∑ i, z i * (starRingEnd ℂ) (w i)
def density (z : β → ℂ) : ℝ := ∑ i, ‖z i‖^2

theorem mixed_ccr (z w : β → ℂ) (x : Space β (n+1)) :
    annihilate (n+1) z (create (n+1) w x) =
    create n w (annihilate n z x) + kernel z w • x := by
  rw [annihilate_eval, create_eval w x, create_eval, annihilate_eval z x]
  simp only [map_sum, map_smul, smul_sum, basis_ccr, smul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  · simp only [kernel, sum_smul, mul_smul, smul_ite, smul_zero]
    simp

omit [DecidableEq β] in
lemma kernel_self (z : β → ℂ) : kernel z z = (density z : ℂ) := by
  simp [kernel,density,Complex.mul_conj',Complex.normSq_eq_norm_sq]

lemma self_ccr (z : β → ℂ) (x : Space β (n+1)) :
    annihilate (n+1) z (create (n+1) z x) =
    create n z (annihilate n z x) + (density z : ℂ) • x := by
  rw [mixed_ccr,kernel_self]

def ladder (n : ℕ) (z : β → ℂ) :
    Ladder (Space β (n+3)) (Space β (n+2)) (Space β (n+1)) (Space β n) where
  κ := density z
  a := annihilate (n+2) z
  b := annihilate (n+1) z
  c := annihilate n z
  r := create (n+2) z
  s := create (n+1) z
  t := create n z
  adjA := mixed_adjoint z
  adjB := mixed_adjoint z
  adjC := mixed_adjoint z
  ccrA := self_ccr z
  ccrB := self_ccr z

def modes {ι : Type*} (n : ℕ) (z : ι → β → ℂ) :
    Modes ι β (Space β (n+3)) (Space β (n+2)) (Space β (n+1)) where
  a i := annihilate (n+2) (z i)
  b i := annihilate (n+1) (z i)
  r i := create (n+2) (z i)
  s i := create (n+1) (z i)
  c i l := (starRingEnd ℂ) (z i l)
  adjA i := mixed_adjoint (z i)
  adjB i u v := mixed_adjoint' (z i) v u
  commute i j := mixed_comm (z i) (z j)
  ccr i j v := by
    simp only [starRingEnd_self_apply]
    exact mixed_ccr _ _ _

theorem fock_occupation (z : β → ℂ) (hz : 0 < density z) (x : Space β (n+3)) :
    density z * ‖annihilate (n+2) z x‖^2 ≤ density z ^ 2 * ‖x‖^2 +
      ‖annihilate (n+1) z (annihilate (n+2) z x)‖^2 / 2 :=
  (ladder n z).occupation hz x

theorem fock_normal {ι : Type*} (z : ι → β → ℂ) (w : ι → ℝ) (I : Finset ι)
    (x : Space β (n+3)) :
    (∑ i ∈ I, ∑ j ∈ I, w i * w j *
      ‖annihilate (n+1) (z i) (annihilate (n+2) (z j) x)‖^2) ≤
    ‖∑ i ∈ I, (w i : ℂ) • create (n+2) (z i) (annihilate (n+2) (z i) x)‖^2 :=
  (modes n z).normal_le I w x

#print axioms mixed_ccr
#print axioms fock_normal
#print axioms fock_occupation
end
end Gap.Fock
