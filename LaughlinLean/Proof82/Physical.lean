import Proof82.Area
import Extension.Polarized

namespace Gap.Torus.Period.Theta
set_option maxHeartbeats 1800000
noncomputable section
open Gap.Fock Real MeasureTheory
open scoped InnerProductSpace

section
variable {M n : ℕ} (h : 32 ≤ M) (he : Even M)

/-- A weak eigenvalue on the holomorphic magnetic space.
Both forms use Lebesgue measure pulled back from the physical square. -/
def PhysicalEigen (n : ℕ) (g b : ℝ) (e : ℂ) : Prop :=
  ∃ F : List ℂ → ℂ, Many h (n+2) F ∧ F ≠ 0 ∧
    ∀ P : List ℂ → ℂ, Many h (n+2) P →
      polarForm ((square M h).physicalContact g b n) P F =
        e * polarForm ((square M h).physicalNorm b (n+2)) P F

lemma polar_scale {q r : (List ℂ → ℂ) → ℝ} {a : ℝ}
    (hq : ∀ F, q F = a * r F) (P F : List ℂ → ℂ) :
    polarForm q P F = (a:ℂ) * polarForm r P F := by
  simp only [polarForm,hq,Complex.ofReal_mul]
  ring

lemma cancel_area (a g : ℂ) (ha : a ≠ 0) (hg : g ≠ 0) (n : ℕ) (e c d : ℂ) :
    (g * a^(n+1)) * c = e * (a^(n+2) * d) ↔
    2 * c = (2 * a / g * e) * d := by
  rw [show n+2 = n+1+1 by omega,pow_succ a (n+1)]
  have hm : g * a^(n+1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hg (pow_ne_zero _ ha)) (by norm_num)
  rw [← mul_right_inj' hm (b := 2 * c)]
  rw [show g * a^(n+1) / 2 * (2 * c) = g * a^(n+1) * c by ring,
    show g * a^(n+1) / 2 * (2 * a / g * e * d) = e * (a^(n+1) * a * d) by field_simp; ring]

include he in
lemma physical_pull {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (e : ℂ)
    (x y : sector (Fin M) (n+2) (n+2)) :
    polarForm ((square M h).physicalContact g b n) (toWave h _ y) (toWave h _ x) =
      e * polarForm ((square M h).physicalNorm b (n+2)) (toWave h _ y) (toWave h _ x)
    ↔ ⟪y,restricted h he n x⟫_ℂ = ⟪y,(((2 * unitArea b / g : ℝ):ℂ) * e) • x⟫_ℂ := by
  have hq : ∀ F, (square M h).physicalContact g b n F =
      (g * unitArea b ^ (n+1)) * unorderedForm h n F := contact_change _ g hb n
  have hr : ∀ F, (square M h).physicalNorm b (n+2) F =
      unitArea b ^ (n+2) * normForm h (n+2) F := norm_change _ hb _
  rw [polar_scale hq,polar_scale hr,norm_polar h he,contact_matrix h he,inner_smul_right (𝕜 := ℂ) y x (((2 * unitArea b / g : ℝ):ℂ) * e)]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  exact cancel_area _ _ (Complex.ofReal_ne_zero.mpr (unitArea_pos hb).ne')
    (Complex.ofReal_ne_zero.mpr hg.ne') n _ _ _

theorem physical_spectrum_iff {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (e : ℂ) :
    PhysicalEigen h n g b e ↔
      ((2 * unitArea b / g : ℝ):ℂ) * e ∈ spectrum ℂ (restricted h he n) := by
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨F,hF,hne,hw⟩
    obtain ⟨x,rfl,_⟩ := (unitary_iff h he F).mp hF
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun hx => hne (hx ▸ map_zero _)⟩
    apply ext_inner_left ℂ
    exact fun y => (physical_pull h he hg hb e x y).mp (hw _ (toWave_many h he y))
  · intro hz
    obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
    have hf := toWave_many h he x
    refine ⟨_,hf,?_,?_⟩
    · intro h0
      exact hx.2 (((unitary_iff h he _).mp hf).unique rfl ((map_zero _).trans h0.symm))
    · intro P hP
      obtain ⟨y,rfl,_⟩ := (unitary_iff h he P).mp hP
      apply (physical_pull h he hg hb e x y).mpr
      rw [hx.apply_eq_smul]

end

theorem physical_wave_gap (N : ℕ) (hn : 16 ≤ N) {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    {e : ℂ} (heig : PhysicalEigen (M := 2*N) (by omega) (N-2) g b e) :
    e.im = 0 ∧ (e = 0 ∨ (381:ℝ)/(8000*π) * (g/b^2) ≤ e.re) := by
  have hs := (physical_spectrum_iff _ (even_two_mul N) hg hb e).mp heig
  obtain ⟨hi,hz⟩ := half_filling_gap N hn hs
  have hp : 0 < 2 * unitArea b / g := by have := unitArea_pos hb; positivity
  rw [Complex.im_ofReal_mul] at hi
  refine ⟨(mul_eq_zero.mp hi).resolve_left hp.ne',?_⟩
  rcases hz with h0 | hpos
  · exact Or.inl ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne'))
  right
  rw [Complex.re_ofReal_mul] at hpos
  apply (mul_le_mul_iff_of_pos_left hp).mp
  convert hpos using 1
  unfold unitArea
  field_simp
  ring
end
end Gap.Torus.Period.Theta
