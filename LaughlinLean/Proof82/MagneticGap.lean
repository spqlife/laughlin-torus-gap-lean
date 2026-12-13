import Proof82.Ladder
import Proof82.Quotients
import Proof82.Physical

namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock Real
section
variable {M : ℕ} (h : 32 ≤ M)

/-- Every one-body slice satisfies the first-order magnetic equation, in
z=(X+iY)/(sqrt(2)b). Values at incorrect list lengths are fixed to zero. -/
def MagneticMany (m : ℕ) (F : List ℂ → ℂ) : Prop :=
  (∀ l, l.length ≠ m → F l = 0) ∧ Wave.Symmetric F ∧
  ∀ l, MagneticZero (boundary h) (fun z => F (z::l))

lemma magnetic_many_iff (m : ℕ) (F : List ℂ → ℂ) : MagneticMany h m F ↔ Many h m F := by
  unfold MagneticMany Many
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro l
  rw [magnetic_zero_iff]
  exact exists_congr fun f => and_congr_right (fun _ => funext_iff)

/-- Weak spectral problem with first-order magnetic constraints only. -/
def MagneticEigen (m : ℕ) (g b : ℝ) (e : ℂ) : Prop :=
  ∃ F : List ℂ → ℂ, MagneticMany h (m+2) F ∧ F ≠ 0 ∧
    ∀ P : List ℂ → ℂ, MagneticMany h (m+2) P →
      polarForm ((square M h).physicalContact g b m) P F =
        e * polarForm ((square M h).physicalNorm b (m+2)) P F

lemma magnetic_eigen_iff (m : ℕ) (g b : ℝ) (e : ℂ) :
    MagneticEigen h m g b e ↔ PhysicalEigen h m g b e := by
  simp only [MagneticEigen,PhysicalEigen,magnetic_many_iff]

end

def magneticSpec (N : ℕ) (hn : 16 ≤ N) (g b : ℝ) : Set ℂ :=
  {e | MagneticEigen (M := 2*N) (by omega) (N-2) g b e}

theorem magnetic_spectrum_iff (N : ℕ) (hn : 16 ≤ N) {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    (e : ℂ) : e ∈ magneticSpec N hn g b ↔
      ((4*π*b^2/g : ℝ):ℂ) * e ∈ spectrum ℂ (halfFilling N hn) := by
  have hscale : 4*π*b^2/g = 2*unitArea b/g := by unfold unitArea; ring
  rw [hscale]
  exact (magnetic_eigen_iff _ _ _ _ _).trans (physical_spectrum_iff _ (even_two_mul N) hg hb e)

theorem magnetic_ground_gap (N : ℕ) (hn : 16 ≤ N) {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    (0:ℂ) ∈ magneticSpec N hn g b ∧
    (∃ e ∈ magneticSpec N hn g b, 0 < e.re) ∧
    ∀ e ∈ magneticSpec N hn g b,
      e.im = 0 ∧ (e = 0 ∨ (381:ℝ)/(8000*π) * (g/b^2) ≤ e.re) := by
  have bound (e : ℂ) (he : e ∈ magneticSpec N hn g b) :=
    physical_wave_gap N hn hg hb ((magnetic_eigen_iff _ _ _ _ _).mp he)
  obtain ⟨hz,_,⟨z,hs,hp⟩,_⟩ := half_exact_ground_gap N hn
  refine ⟨(magnetic_spectrum_iff N hn hg hb 0).mpr (by rwa [mul_zero]),?_,bound⟩
  let a : ℂ := ↑(4*π*b^2/g : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : z/a ∈ magneticSpec N hn g b := by
    apply (magnetic_spectrum_iff N hn hg hb _).mpr
    change a * (z/a) ∈ _
    rwa [mul_div_cancel₀ _ ha]
  have hne : z/a ≠ 0 := div_ne_zero (by
    intro e
    rw [e,Complex.zero_re] at hp
    norm_num at hp) ha
  exact ⟨_,he,lt_of_lt_of_le (by positivity) ((bound _ he).2.resolve_left hne)⟩

end
end Gap.Torus.Period.Theta
