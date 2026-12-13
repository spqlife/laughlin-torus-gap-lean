import Proof83.Spectral
import Proof83.Lift
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Gap.Fock Real Theta
set_option maxHeartbeats 400000

/-- Use the old one-cell result only for sizes where it is available. -/
theorem large_iff (N : ℕ) (hn : 16 ≤ N) {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    (e : ℂ) : e ∈ energies N g b ↔ e ∈ magneticSpec N hn g b := by
  let h : 32 ≤ 2*N := by omega
  have hp : (square (2*N) h).p = side N := by simp [square,side]
  have ht : (square (2*N) h).p = ((1:ℕ):ℝ)*side N := by simpa
  have he := compressed_iff (n := N-2) h (even_two_mul N) ht (by decide) hg hb e
  have hh := full_compression h (even_two_mul N) (N-2)
  rw [hp] at hh
  rw [hh,Nat.cast_one,one_pow,div_one,show 2 * unitArea b / g = 4*π*b^2/g by unfold unitArea; ring] at he
  exact he.trans (magnetic_spectrum_iff N hn hg hb e).symm

def flux (N : ℕ) := 2*(16*N)
lemma flux_bound {N : ℕ} (hn : 2 ≤ N) : 32 ≤ flux N := by unfold flux; omega
lemma flux_even (N : ℕ) : Even (flux N) := even_two_mul _
lemma cover_side {N : ℕ} (hn : 2 ≤ N) :
    (square (flux N) (flux_bound hn)).p = ((4:ℕ):ℝ) * side N := by
  unfold square flux side
  dsimp
  push_cast
  rw [show π * (2 * (16 * (N:ℝ))) = 4^2*(π*(2*N)) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]

def finiteSpec (N : ℕ) (hn : 2 ≤ N) :=
  compressed (flux_bound hn) (flux_even N) (side N) (N-2)

theorem finite_spec (N : ℕ) (hn : 2 ≤ N) : (finiteSpec N hn).Finite :=
  weak_finite _ _

theorem cover_iff (N : ℕ) (hn : 2 ≤ N) {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    (e : ℂ) : e ∈ energies N g b ↔
      ((π/4/(g/b^2):ℝ):ℂ) * e ∈ finiteSpec N hn := by
  have h := compressed_iff (n := N-2) (flux_bound hn) (flux_even N) (cover_side hn)
    (by decide) hg hb e
  rw [show 2 * (unitArea b / ((4:ℕ):ℝ)^2) / g = π/4/(g/b^2) by
    unfold unitArea; push_cast; field_simp; ring] at h
  exact h

def smallSet (N : ℕ) : Set ℝ :=
  if hn : 2 ≤ N then (fun z : ℂ => 4*z.re/π) '' (finiteSpec N hn \ {0}) else ∅

theorem small_finite (N : ℕ) (hn : 2 ≤ N) : (smallSet N).Finite := by
  rw [smallSet,dif_pos hn]
  exact ((finite_spec N hn).diff).image _

theorem small_pos (N : ℕ) (hn : 2 ≤ N) (x : ℝ) (hx : x ∈ smallSet N) : 0 < x := by
  rw [smallSet,dif_pos hn] at hx
  obtain ⟨z,⟨hz,hnz⟩,rfl⟩ := hx
  have hp := (compressed_pos _ _ hz).2.resolve_left hnz
  positivity

theorem normalized {N : ℕ} (hn : 2 ≤ N) {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
    {e : ℂ} (he : e ∈ energies N g b) (hne : e ≠ 0) :
    e.im = 0 ∧ e.re/(g/b^2) ∈ smallSet N := by
  have hs := (cover_iff N hn hg hb e).mp he
  have ha : 0 < π/4/(g/b^2) := by positivity
  have hi := (compressed_pos _ _ hs).1
  rw [Complex.im_ofReal_mul] at hi
  refine ⟨(mul_eq_zero.mp hi).resolve_left ha.ne',?_⟩
  rw [smallSet,dif_pos hn]
  refine ⟨_,⟨hs,mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hne⟩,?_⟩
  dsimp only
  rw [Complex.re_ofReal_mul]
  field_simp
  ring

/-- All physical particle numbers, no external finite spectrum data. -/
theorem uniform_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (g b : ℝ), 0 < g → 0 < b →
      ∀ e ∈ energies N g b, e.im = 0 ∧ (e = 0 ∨ c * (g/b^2) ≤ e.re) := by
  obtain ⟨c,hc,hlo,hhi⟩ := finite_prefix_gap smallSet
    (fun N hn => small_finite N hn.1) (fun N hn => small_pos N hn.1)
  refine ⟨c,hc,?_⟩
  intro N hn g b hg hb e he
  by_cases hz : e = 0
  · exact ⟨by simp [hz],Or.inl hz⟩
  obtain ⟨hi,hm⟩ := normalized hn hg hb he hz
  refine ⟨hi,Or.inr ?_⟩
  by_cases ht : 16 ≤ N
  · exact hhi N ht g b hg hb _ ((large_iff N ht hg hb _).mp he) hz
  · exact (le_div_iff₀ (by positivity : 0 < g/b^2)).mp (hlo N ⟨hn,by omega⟩ _ hm)
end
end Gap.Torus.Period.FiniteSquare
