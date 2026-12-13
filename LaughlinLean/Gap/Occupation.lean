import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Single-mode estimates across successive sectors. No assumed spectrum or
occupation basis. In small particle numbers the lower sectors may be zero. -/
namespace Gap
noncomputable section
open scoped InnerProductSpace
variable (E F G H : Type*)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Ladder where
  κ : ℝ
  a : E →ₗ[ℂ] F
  b : F →ₗ[ℂ] G
  c : G →ₗ[ℂ] H
  r : F →ₗ[ℂ] E
  s : G →ₗ[ℂ] F
  t : H →ₗ[ℂ] G
  adjA : ∀ u v, ⟪r u,v⟫_ℂ = ⟪u,a v⟫_ℂ
  adjB : ∀ u v, ⟪s u,v⟫_ℂ = ⟪u,b v⟫_ℂ
  adjC : ∀ u v, ⟪t u,v⟫_ℂ = ⟪u,c v⟫_ℂ
  ccrA : ∀ v, a (r v) = s (b v) + (κ:ℂ) • v
  ccrB : ∀ v, b (s v) = t (c v) + (κ:ℂ) • v

namespace Ladder
variable {E F G H}
variable (L : Ladder E F G H)

def number (x : E) := L.r (L.a x)
def contact (x : E) := ‖L.b (L.a x)‖^2

lemma norm_raise (y : F) :
    ‖L.r y‖^2 = ‖L.b y‖^2 + L.κ * ‖y‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (L.r y), L.adjA, L.ccrA, inner_add_right,
    inner_smul_right, map_add, inner_re_symm y (L.s (L.b y)), L.adjB,
    inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

lemma normal_number (x : E) :
    ‖L.number x‖^2 = L.contact x + L.κ * ‖L.a x‖^2 := L.norm_raise _

lemma shifted_square {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) (k : ℝ) :
    ‖u + (k:ℂ) • v‖^2 = ‖u‖^2 + 2*k*(⟪u,v⟫_ℂ).re + k^2 * ‖v‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_to_complex,
    Complex.re_ofReal_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma raised_a (y : F) :
    ‖L.a (L.r y)‖^2 =
      ‖L.s (L.b y)‖^2 + 2*L.κ*‖L.b y‖^2 + L.κ^2*‖y‖^2 := by
  rw [L.ccrA, shifted_square, L.adjB, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

lemma raised_b (y : F) :
    L.contact (L.r y) =
      ‖L.b (L.s (L.b y))‖^2 + 2*L.κ*‖L.s (L.b y)‖^2 + L.κ^2*‖L.b y‖^2 := by
  rw [contact, L.ccrA, map_add, map_smul, shifted_square, ← RCLike.re_to_complex,
    inner_re_symm, ← L.adjB, inner_self_eq_norm_sq]

-- On a created vector the deficit is the sum of two manifest squares.
theorem created_identity (y : F) :
    L.contact (L.r y) + 2 * L.κ^2 * ‖L.r y‖^2 - 2 * L.κ * ‖L.a (L.r y)‖^2 =
      ‖L.t (L.c (L.b y))‖^2 + 2 * L.κ * ‖L.c (L.b y)‖^2 := by
  rw [L.raised_b, L.norm_raise, L.raised_a, L.ccrB, shifted_square, L.adjC,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  ring

variable [FiniteDimensional ℂ F]

lemma decompose (hk : 0 < L.κ) (x : E) :
    ∃ y : F, L.a (L.r y) = L.a x ∧ ‖L.r y‖^2 ≤ ‖x‖^2 := by
  have inj : Function.Injective (L.a.comp L.r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    change L.a (L.r y) = 0 at hy
    have h : ‖L.r y‖^2 = 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L.adjA, hy, inner_zero_right, map_zero]
    rw [L.norm_raise] at h
    by_contra hn
    have hp : 0 < L.κ * ‖y‖^2 := mul_pos hk (pow_pos (norm_pos_iff.mpr hn) _)
    linarith [sq_nonneg ‖L.b y‖]
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj (L.a x)
  change L.a (L.r y) = L.a x at hy
  refine ⟨y,hy,?_⟩
  have h := sq_nonneg ‖L.r y - x‖
  rw [norm_sub_sq (𝕜 := ℂ), L.adjA, ← hy, ← L.adjA, inner_self_eq_norm_sq] at h
  linarith

theorem occupation (hk : 0 < L.κ) (x : E) :
    L.κ * ‖L.a x‖^2 ≤ L.κ^2 * ‖x‖^2 + L.contact x / 2 := by
  obtain ⟨y,he,hl⟩ := L.decompose hk x
  have h := L.created_identity y
  have e : L.contact (L.r y) = L.contact x := by unfold contact; rw [he]
  rw [e,he] at h
  linarith only [h, mul_le_mul_of_nonneg_left hl (sq_nonneg L.κ),
    sq_nonneg ‖L.t (L.c (L.b y))‖, mul_nonneg hk.le (sq_nonneg ‖L.c (L.b y)‖)]

theorem number_bound (hk : 0 < L.κ) (x : E) :
    ‖L.number x‖^2 ≤ 3/2 * L.contact x + L.κ^2 * ‖x‖^2 := by
  rw [L.normal_number]
  linarith only [L.occupation hk x]

#print axioms created_identity
#print axioms occupation
#print axioms number_bound
end Ladder
end
end Gap
