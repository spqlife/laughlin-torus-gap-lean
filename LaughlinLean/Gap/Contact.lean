import Gap.Orbitals

/-! Pointwise algebra for the square of the contact operator (§3). -/
namespace Gap.Fock
noncomputable section
open scoped InnerProductSpace
variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

def pair (n : ℕ) (z : β → ℂ) : Space β (n+2) →ₗ[ℂ] Space β n :=
  (annihilate n z).comp (annihilate (n+1) z)

def pairRaise (n : ℕ) (z : β → ℂ) : Space β n →ₗ[ℂ] Space β (n+2) :=
  (create (n+1) z).comp (create n z)

def vertex (n : ℕ) (z : β → ℂ) : Space β (n+2) →ₗ[ℂ] Space β (n+2) :=
  (pairRaise n z).comp (pair n z)

theorem pair_adjoint (z : β → ℂ) (x : Space β n) (y : Space β (n+2)) :
    ⟪pairRaise n z x,y⟫_ℂ = ⟪x,pair n z y⟫_ℂ := by
  simp only [pairRaise, pair, LinearMap.comp_apply, mixed_adjoint]

theorem pair_adjoint' (z : β → ℂ) (x : Space β n) (y : Space β (n+2)) :
    ⟪y,pairRaise n z x⟫_ℂ = ⟪pair n z y,x⟫_ℂ := by
  rw [← inner_conj_symm,pair_adjoint,inner_conj_symm]

theorem pair_comm (z w : β → ℂ) (x : Space β (n+4)) :
    pair n w (pair (n+2) z x) = pair n z (pair (n+2) w x) := by
  simp only [pair,LinearMap.comp_apply]
  rw [mixed_comm z w (annihilate (n+3) z x), mixed_comm z w x,
    mixed_comm (n := n) z w, mixed_comm (n := n+1) z w]

theorem single_pair (z w : β → ℂ) (y : Space β (n+1)) :
    annihilate (n+2) z (pairRaise (n+1) w y) =
    pairRaise n w (annihilate n z y) + (2*kernel z w) • create (n+1) w y := by
  simp only [pairRaise, LinearMap.comp_apply, mixed_ccr, map_add, map_smul]
  rw [add_assoc, two_mul, add_smul]

theorem pair_ccr (z w : β → ℂ) (y : Space β (n+2)) :
    pair (n+2) z (pairRaise (n+2) w y) =
    pairRaise n w (pair n z y) +
    (4*kernel z w) • create (n+1) w (annihilate (n+1) z y) + (2*kernel z w^2) • y := by
  change annihilate (n+2) z (annihilate (n+3) z (pairRaise (n+2) w y)) = _
  rw [single_pair, map_add, map_smul, single_pair, mixed_ccr, smul_add, smul_smul,
      ← add_assoc, add_assoc (pairRaise _ _ _), ← add_smul,
      show 2*kernel z w+2*kernel z w=4*kernel z w by ring,
      show 2*kernel z w*kernel z w=2*kernel z w^2 by ring]
  rfl

def direct (z w : β → ℂ) (x : Space β (n+4)) : ℝ :=
  ‖pair n w (pair (n+2) z x)‖^2

def singleTerm (z w : β → ℂ) (x : Space β (n+4)) : ℝ :=
  ((4*kernel z w) *
    ⟪annihilate (n+1) w (pair (n+2) z x), annihilate (n+1) z (pair (n+2) w x)⟫_ℂ).re

def doubleTerm (z w : β → ℂ) (x : Space β (n+4)) : ℝ :=
  ((2*kernel z w^2) * ⟪pair (n+2) z x, pair (n+2) w x⟫_ℂ).re

theorem contact_square (z w : β → ℂ) (x : Space β (n+4)) :
    (⟪vertex (n+2) z x, vertex (n+2) w x⟫_ℂ).re =
      direct z w x + singleTerm z w x + doubleTerm z w x := by
  rw [vertex,vertex,LinearMap.comp_apply,LinearMap.comp_apply,pair_adjoint,pair_ccr,
    inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    pair_adjoint',mixed_adjoint',Complex.add_re,Complex.add_re]
  unfold direct singleTerm doubleTerm
  rw [← pair_comm z w x, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

#print axioms pair_ccr
#print axioms contact_square
end
end Gap.Fock
