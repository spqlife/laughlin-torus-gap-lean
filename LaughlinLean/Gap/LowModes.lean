import Gap.Relative
import Gap.DiagonalGram
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

lemma mix_cap (m j : ℕ) (hm : m ∈ range (j+1)) : mix m j ≤ 1 := by
  rw [mix,div_le_iff₀ (by positivity),one_mul]
  have h := single_le_sum (f := fun i => (2:ℝ)^i * 1^(j-i) * (j.choose i:ℝ))
    (fun i _ => by positivity) hm
  rw [← add_pow] at h
  simpa only [one_pow,one_mul,mul_one,show (2:ℝ)+1=3 by norm_num,mul_comm (2^m:ℝ)] using h

lemma low_mixture (X : ℕ → ℝ) (h : ∀ j, 0 ≤ X j) {j} (hj : j < 7) :
    mixture X j ≤ Commutator.low X := by
  refine le_trans (b := ∑ m ∈ range (j+1), X m) ?_ ?_
  · exact sum_le_sum fun m hm => mul_le_of_le_one_left (h m) (mix_cap m j hm)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : j+1 ≤ 10)) (fun i _ _ => h i)

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
structure Tensors (P : Period) (β : Type*) [Fintype β] (n : ℕ) where
  auxiliary : ∀ t, Fin ((inds t).length+1) → C(P.Cell, Space β (n+3))
  generators : ∀ d, Fin (gens d).length → C(P.Cell, Space β (n+1))

namespace Landau
variable (L : P.Landau β) (x : Space β (n+5)) (T : Tensors P β n)
def V : Coefficients P β n :=
  ⟨L.threeBody x,T.auxiliary,T.generators,L.diagonal x⟩

omit [DecidableEq β] in
lemma jet_zero (z) : L.S.jet 0 z = sectionAt L.f (P.posC z) := by
  change normal (germ L.f (P.posC z)) 0 = _
  simp [normal]

lemma three_zero :
    ((L.S.toFrame n).field x).one 0 = mixture (L.V x T).X 0 := by
  simp only [mixture,Nat.zero_add,sum_range_one,mix,Nat.choose_self,Nat.cast_one,pow_zero,mul_one,div_one,one_mul]
  unfold FieldData.one Coefficients.X
  apply integral_congr_ae
  filter_upwards with z
  change ‖annihilate (n+2) (L.S.jet 0 z) (pair (n+3) (sectionAt L.f (P.posC z)) x)‖^2 =
    ‖normal (L.rel3 x (P.posC z)) 0‖^2
  simp [jet_zero,normal,rel3]

lemma four_zero (hd : ∀ z, L.diagonal x 0 z = diagCombination (T.generators 0) z) :
    (∑ j ∈ range (0+1), ((L.S.toFrame n).field x).two j (0-j)) = modeMass (L.V x T).G 0 := by
  simp only [modeMass,Nat.zero_add,sum_range_one,Nat.zero_sub,Nat.zero_div,modeWeight,le_refl,if_true,
    mul_zero,Nat.choose_self,Nat.cast_one,pow_zero,mul_one,one_mul]
  change _ = 2 * zeroPart 0 (cellGram (T.generators 0))
  rw [← diag_gram]
  apply integral_congr_ae
  filter_upwards with z
  rw [← hd]
  change ‖annihilate (n+1) (L.S.jet 0 z) (annihilate (n+2) (L.S.jet 0 z)
    (pair (n+3) (sectionAt L.f (P.posC z)) x))‖^2 = ‖normal (L.rel4 x (P.posC z)) 0‖^2
  simp [jet_zero,normal,rel4,pair]

lemma triple_zero (j : ℕ) (hj : j < 7)
    (hm : ((L.S.toFrame n).field x).one j = mixture (L.V x T).X j) :
    (∫ z, ‖triple L.S x 0 j z‖^2 ∂P.rho) ≤ Commutator.low (L.V x T).X := by
  apply le_trans _ (low_mixture _ (L.V x T).X_nonneg hj)
  rw [← hm]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  have he : cluster L.S x 0 z = pair (n+3) (sectionAt L.f (P.posC z)) x := by
    simp [cluster,jet_zero,pair]
  change ‖annihilate (n+2) (L.S.jet j z) (cluster L.S x 0 z)‖^2 = _
  rw [he]
  rfl
#print axioms three_zero
#print axioms four_zero
#print axioms triple_zero
end Landau
end
end Gap.Torus.Period
