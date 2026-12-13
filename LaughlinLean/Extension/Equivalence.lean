import Extension.Unitary
import Extension.Conclusion

namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock MeasureTheory
open scoped InnerProductSpace
variable {M n : ℕ} (h : 32 ≤ M) (he : Even M)

def normForm (n : ℕ) (F : List ℂ → ℂ) :=
  Wave.mass (square M h).rho n (fun l => F (l.map (square M h).posC))

def unorderedForm (n : ℕ) (F : List ℂ → ℂ) :=
  (((n:ℝ)+2)*(n+1)/2) * ∫ z, normForm h n
    (fun l => F ((square M h).posC z :: (square M h).posC z :: l)) ∂(square M h).rho

include he in
theorem unitary_norm (x : sector (Fin M) n n) :
    normForm h n (toWave h n x) = ‖x‖^2 := by
  unfold normForm
  simp only [restrict_cell h he]
  exact norm_identity h he x

theorem strict_contact (x : sector (Fin M) (n+2) (n+2)) :
    (⟪x,restricted h he n x⟫_ℂ).re = 2 * unorderedForm h n (toWave h (n+2) x) := by
  have hr (z : (square M h).Cell) (l : List (square M h).Cell) :
      toWave h (n+2) x ((square M h).posC z :: (square M h).posC z :: l.map (square M h).posC) =
      Wave.psi (model h he).U.base x.val (z::z::l) := restrict_cell h he x (z::z::l)
  rw [pair_identity h he]
  simp only [unorderedForm,normForm,hr]
  ring

theorem strict_equivalence (n : ℕ) :
    (∀ F, Many h (n+2) F ↔ ∃! x, toWave h (n+2) x = F) ∧
    (∀ x, normForm h (n+2) (toWave h (n+2) x) = ‖x‖^2) ∧
    (∀ x, (⟪x,restricted h he n x⟫_ℂ).re =
      2 * unorderedForm h n (toWave h (n+2) x)) :=
  ⟨unitary_iff h he,unitary_norm h he,strict_contact h he⟩

theorem physical_factor (x : sector (Fin M) (n+2) (n+2))
    (g b : ℝ) (hg : 0 < g) (hb : 0 < b) :
    4*Real.pi*b^2/g * (g/(2*Real.pi*b^2) * unorderedForm h n (toWave h (n+2) x)) =
      (⟪x,restricted h he n x⟫_ℂ).re := by
  rw [strict_contact h he]
  have := Real.pi_pos
  field_simp
  ring

end
end Gap.Torus.Period.Theta
