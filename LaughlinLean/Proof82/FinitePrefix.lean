import Proof82.MagneticGap
namespace Gap.Torus.Period.Theta
noncomputable section
open Real

/-- Finite-size patching. S contains the dimensionless positive energies
E/(g/b²) for 2 ≤ N < 16. No explicit lower bound on these sets is needed. -/
theorem finite_prefix_gap (S : ℕ → Set ℝ)
    (hf : ∀ N ∈ Set.Ico 2 16, (S N).Finite)
    (hp : ∀ N ∈ Set.Ico 2 16, ∀ x ∈ S N, 0 < x) :
    ∃ c : ℝ, 0 < c ∧
      (∀ N ∈ Set.Ico 2 16, ∀ x ∈ S N, c ≤ x) ∧
      ∀ (N : ℕ) (hn : 16 ≤ N) (g b : ℝ), 0 < g → 0 < b →
        ∀ e ∈ magneticSpec N hn g b, e ≠ 0 → c * (g/b^2) ≤ e.re := by
  classical
  let a := (381:ℝ)/(8000*π)
  let T := insert a (⋃ N ∈ Set.Ico 2 16, S N)
  have ht : T.Finite := ((Set.finite_Ico 2 16).biUnion hf).insert a
  have ha : a ∈ ht.toFinset := ht.mem_toFinset.mpr (Set.mem_insert _ _)
  let hne : ht.toFinset.Nonempty := ⟨_,ha⟩
  let c := ht.toFinset.min' hne
  have hc : c ∈ T := ht.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmin (x : ℝ) (hx : x ∈ T) : c ≤ x := Finset.min'_le _ x (ht.mem_toFinset.mpr hx)
  refine ⟨c,?_,?_,?_⟩
  · rcases Set.mem_insert_iff.mp hc with h|h
    · rw [h]
      unfold a
      positivity
    · obtain ⟨N,hn,hx⟩ := Set.mem_iUnion₂.mp h
      exact hp N hn _ hx
  · exact fun N hn x hx => hmin _ (Set.mem_insert_iff.mpr (Or.inr (Set.mem_iUnion₂.mpr ⟨N,hn,hx⟩)))
  · intro N hn g b hg hb e he he'
    have h := ((magnetic_ground_gap N hn hg hb).2.2 e he).2.resolve_left he'
    exact le_trans (mul_le_mul_of_nonneg_right (hmin a (ht.mem_toFinset.mp ha)) (by positivity)) h
end
end Gap.Torus.Period.Theta
