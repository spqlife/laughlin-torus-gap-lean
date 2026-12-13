import Gap.Landau
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

namespace Boundary
variable {P : Period} (B : P.Boundary)
def D (z w : P.Cell) := ∑' k, B.term (P.posC z) (P.posC w) k ^ 2
lemma uniform_sq : ∃ u : Lattice → ℝ, Summable u ∧
    ∀ k z w, ‖B.term (P.posC z) (P.posC w) k ^ 2‖ ≤ u k := by
  have hc : Continuous (fun p : P.Cell × P.Cell => P.posC p.2 - P.posC p.1) :=
    (P.posC_cont.comp continuous_snd).sub (P.posC_cont.comp continuous_fst)
  obtain ⟨R,h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨fun k => exp (R^2) * exp (-P.lengthSq k/4),?_,?_⟩
  · apply Summable.mul_left
    have he (k) : exp (-P.lengthSq k/4) = P.cross k + (if k = 0 then 1 else 0) := by
      by_cases hk : k = 0
      · simp [cross,hk,lengthSq]
      simp [cross,hk,Ne.symm hk]
    simp only [he]
    exact P.cross_summable.add (hasSum_ite_eq (0:Lattice) (1:ℝ)).summable
  intro k z w
  dsimp only
  rw [norm_pow,term_norm,sq (exp _), ← Real.exp_add,add_halves,← Real.exp_add,Real.exp_le_exp,
    ← vec_sq]
  have ht : ‖P.vec k‖ ≤ ‖P.posC w + P.vec k - P.posC z‖ + R := by
    refine le_trans ?_ (add_le_add (le_refl _) (h (z,w) (Set.mem_univ _)))
    simpa [sub_sub_sub_cancel_right] using
      norm_sub_le (P.posC w + P.vec k - P.posC z) (P.posC w - P.posC z)
  nlinarith [sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans ht) |>.mpr ht,
    sq_nonneg (‖P.posC w + P.vec k - P.posC z‖ - R)]

lemma D_sum (z w) : HasSum (fun k => B.term (P.posC z) (P.posC w) k^2) (B.D z w) := by
  obtain ⟨_,hu,h⟩ := B.uniform_sq
  exact (Summable.of_norm_bounded _ hu (fun k => h k z w)).hasSum

lemma D_cont : Continuous B.D.uncurry := by
  obtain ⟨_,hu,h⟩ := B.uniform_sq
  exact continuous_tsum (fun k => ((B.term_cont k).comp
    ((P.posC_cont.comp continuous_fst).prodMk (P.posC_cont.comp continuous_snd))).pow 2)
    hu (fun k p => h k p.1 p.2)

lemma D_herm (z w) : B.D w z = conj (B.D z w) := by
  have h := (Equiv.neg Lattice).hasSum_iff.mpr (B.D_sum z w)
  have u := h.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.conjCLE.continuous
  change HasSum (fun k => conj (B.term (P.posC z) (P.posC w) (-k)^2)) (conj (B.D z w)) at u
  simp only [map_pow,B.term_symm] at u
  exact (B.D_sum w z).unique u
end Boundary
end
end Gap.Torus.Period
