import Proof83.Witness
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Gap.Fock MeasureTheory Real
open scoped InnerProductSpace
set_option maxHeartbeats 500000

lemma zero_of_zero_form {M n : ℕ} (h : 32 ≤ M) (he : Even M) (x : Whole M n)
    (hx : ⟪x,Theta.restricted h he n x⟫_ℂ = 0) : Theta.restricted h he n x = 0 := by
  let U := (Theta.model h he).U.base
  let ρ := (square M h).rho
  have heq := energy ρ U x.val
  change ⟪x.val,hamiltonian ρ U n x.val⟫_ℂ = 0 at hx
  rw [test_apply,hx,Complex.zero_re] at heq
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (cint ρ ((cont_pair U.continuous (continuous_const (y := x.val))).norm.pow 2))).mp heq.symm
  apply Submodule.coe_eq_zero.mp
  change (∫ z, vertex n (U z) x.val ∂ρ) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with z h0
  change ‖pair n (U z) x.val‖^2 = 0 at h0
  rw [vertex,LinearMap.comp_apply,norm_eq_zero.mp (sq_eq_zero_iff.mp h0),map_zero]
  rfl

variable {N : ℕ} (hn : 2 ≤ N)
theorem positive_cover : ∃ r ∈ finiteSpec N hn, r ≠ 0 := by
  obtain ⟨F,hF,hz⟩ := colliding hn
  obtain ⟨x,rfl⟩ := short_onto (flux_bound hn) (flux_even N) (cover_side hn) hF
  apply weak_nonzero _ _ (symmetric (flux_bound hn) (flux_even N))
  refine ⟨x,fun h => hz ?_⟩
  exact (Theta.wave_zero_iff _ _ x.val).mp (zero_of_zero_form _ _ x.val h) _ _

theorem zero_cover : 0 ∈ finiteSpec N hn := by
  have hm : many (side N) (N-2+2) (waveD N) := by
    rw [Nat.sub_add_cancel hn]
    exact laughlin_many hn
  obtain ⟨x,he⟩ := short_onto (flux_bound hn) (flux_even N) (cover_side hn) hm
  refine ⟨x,?_,fun y => ?_⟩
  · intro hx
    exact waveD_ne hn (he.symm.trans (by rw [hx,map_zero]))
  · have hz : Theta.restricted (flux_bound hn) (flux_even N) (N-2) x.val = 0 := by
      rw [Theta.wave_zero_iff,he]
      exact waveD_zero
    rw [hz,zero_smul]

variable {g b : ℝ} (hg : 0 < g) (hb : 0 < b)
include hn hg hb
theorem zero_energy : 0 ∈ energies N g b := by
  rw [cover_iff N hn hg hb,mul_zero]
  exact zero_cover hn

theorem positive_energy : ∃ e ∈ energies N g b, 0 < e.re := by
  obtain ⟨r,hr,hne⟩ := positive_cover hn
  let a := π/4/(g/b^2)
  have ha : 0 < a := by unfold a; positivity
  have hx : r/(a:ℂ) ∈ energies N g b := by
    rw [cover_iff N hn hg hb]
    change (a:ℂ) * (r/a) ∈ _
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  have hp := small_pos N hn _ (normalized hn hg hb hx
    (div_ne_zero hne (Complex.ofReal_ne_zero.mpr ha.ne'))).2
  have ht := (lt_div_iff₀ (show 0 < g/b^2 by positivity)).mp hp
  rw [zero_mul] at ht
  exact ⟨_,hx,ht⟩

theorem energies_finite : (energies N g b).Finite := by
  have ha : 0 < π/4/(g/b^2) := by positivity
  apply ((finite_spec N hn).image (fun z : ℂ => z / (↑(π/4/(g/b^2):ℝ):ℂ))).subset
  intro e he
  exact ⟨_,(cover_iff N hn hg hb e).mp he,
    mul_div_cancel_left₀ e (Complex.ofReal_ne_zero.mpr ha.ne')⟩

def positiveRe (N : ℕ) (g b : ℝ) := {x : ℝ | 0 < x ∧ ∃ e ∈ energies N g b, e.re = x}

theorem least_positive : ∃ Δ, IsLeast (positiveRe N g b) Δ := by
  classical
  have h : (positiveRe N g b).Finite := ((energies_finite hn hg hb).image Complex.re).subset
    (fun _ hx => hx.2)
  obtain ⟨e,he,hp⟩ := positive_energy hn hg hb
  have hne : h.toFinset.Nonempty := ⟨e.re,h.mem_toFinset.mpr ⟨hp,e,he,rfl⟩⟩
  exact ⟨_,h.mem_toFinset.mp (Finset.min'_mem _ hne),
    fun _ hx => Finset.min'_le _ _ (h.mem_toFinset.mpr hx)⟩

omit hn hg hb in
/-- The dimensionless constant is chosen before N, coupling and length.
The least positive eigenvalue is attained. The ground energy is zero. -/
theorem square_torus_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (g b : ℝ), 0 < g → 0 < b →
      (0:ℂ) ∈ energies N g b ∧ (energies N g b).Finite ∧
      (∀ e ∈ energies N g b, e.im = 0 ∧ 0 ≤ e.re) ∧
      ∃ Δ : ℝ, IsLeast (positiveRe N g b) Δ ∧ c * (g/b^2) ≤ Δ := by
  obtain ⟨c,hc,h⟩ := uniform_gap
  refine ⟨c,hc,?_⟩
  intro N hn g b hg hb
  have H := h N hn g b hg hb
  refine ⟨zero_energy hn hg hb,energies_finite hn hg hb,?_,?_⟩
  · intro e he
    refine ⟨(H e he).1,?_⟩
    rcases (H e he).2 with h0|hpos
    · simp [h0]
    · exact le_trans (by positivity) hpos
  · obtain ⟨Δ,hΔ⟩ := least_positive hn hg hb
    obtain ⟨hpos,e,he,heq⟩ := hΔ.1
    refine ⟨Δ,hΔ,?_⟩
    rw [← heq]
    exact (H e he).2.resolve_left (fun h0 => by rw [h0,Complex.zero_re] at heq; exact hpos.ne heq)

end
end Gap.Torus.Period.FiniteSquare
