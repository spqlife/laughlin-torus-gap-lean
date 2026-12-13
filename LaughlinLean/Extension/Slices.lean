import Extension.Onto
import Mathlib.LinearAlgebra.Vandermonde
namespace Gap.Fock.Wave
noncomputable section
open Finset Matrix
variable {β Z : Type*} [Fintype β] [DecidableEq β] {n : ℕ} {u : Z → β → ℂ}

def Slices (u : Z → β → ℂ) (F : List Z → ℂ) :=
  ∀ l, ∃ v : β → ℂ, ∀ z, F (z::l) = ∑ i, u z i * v i

theorem slices_tensor (a : β → Z) (hs : Function.Injective
    (Matrix.mulVec (Matrix.of fun j i => u (a j) i))) {F : List Z → ℂ}
    (h0 : ∀ l : List Z, l.length ≠ n → F l = 0) (hp : Symmetric F) (hf : Slices u F) :
    Tensor u n F := by
  let B := Matrix.of fun j i => u (a j) i
  have hi := Matrix.vecMul_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hs)
  induction n generalizing F with
  | zero => exact fun z l => h0 _ (by simp)
  | succ m ih =>
    choose v hv using hf
    refine ⟨h0 _ (by simp),fun i l => v l i,fun i => ?_,fun z l => hv l z⟩
    obtain ⟨b,hb⟩ := hi (Pi.single i 1)
    have he (l : List Z) : v l i = ∑ j, b j * F (a j::l) := by
      simp only [hv]
      change _ = b ⬝ᵥ B.mulVec (v l)
      change b ᵥ* B = Pi.single i 1 at hb
      rw [Matrix.dotProduct_mulVec,hb,_root_.single_dotProduct,one_mul]
    apply ih
    · intro l hl
      dsimp only
      rw [he]
      exact sum_eq_zero fun j _ => by rw [h0 _ (by simpa using hl),mul_zero]
    · intro l k h
      dsimp only
      rw [he,he]
      exact sum_congr rfl fun j _ => by rw [hp (h.cons _)]
    · intro l
      refine ⟨fun k => ∑ j, b j * v (a j::l) k,fun z => ?_⟩
      dsimp only
      rw [he]
      simp only [mul_sum]
      rw [sum_comm (f := fun i j => u z i * (b j * v (a j::l) i))]
      refine sum_congr rfl fun j _ => ?_
      rw [hp (List.Perm.swap z (a j) l),hv,mul_sum]
      exact sum_congr rfl fun k _ => mul_left_comm _ _ _

end
end Gap.Fock.Wave
