import Gap.JetBound
import Gap.LowModes
import Gap.SinglePlane
import Gap.ParityModes
import Gap.TripleBudget

/-! A conditional theorem for magnetic sections. The remaining assumptions concern
the generator and auxiliary vectors and positive four-body modes. -/
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n k : ℕ}
  (L : P.Landau β) (x : Space β (n+5)) (T : Tensors P β n)

structure Remaining : Prop where
  generators : ∀ d < 16, ∀ z, L.diagonal x d z = diagCombination (T.generators d) z
  aux : auxValue (L.V x T).A =
    (etaNum:ℝ)/scale*((L.S.toFrame n).field x).h + (∑' m, coeff m * (L.V x T).X m) +
      fourValue (L.V x T).G + jetError L.S x
  four : ∀ l, 0 < l → l ≤ 30 →
    (∑ j ∈ range (l+1), ((L.S.toFrame n).field x).two j (l-j)) = modeMass (L.V x T).G l

theorem identities (H : L.Remaining x T) : Identities L.S x (L.V x T) where
  first := L.first x
  translated := ⟨_,(L.single_unfold x).trans (L.transport x),
    fun _ hs z => parity_entire (L.rel3_diff x (P.posC z)) hs⟩
  diagonalSeries := L.diagonalSeries x
  diagonalNorm d hd := by
    change (∫ z, ‖L.diagonal x d z‖^2 ∂P.rho) = _
    simp only [H.generators d hd]
    exact diag_gram _
  aux := H.aux
  comm := L.comm
  tripleBound := L.tripleBound x
  three j := L.three_mix x j
  four l hl := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · exact L.four_zero x T (H.generators 0 (by decide))
    exact H.four l h hl

def toChannels (H : L.Remaining x T) : (L.S.toFrame n).Channels x :=
  channels L.S x (L.K x) _ (L.identities x T H)

theorem gap (y : sector β (n+5) (k+2)) (hy : y ≠ 0)
    (lam : ℝ) (hl : 0 < lam)
    (eig : fixedHamiltonian P.rho L.U.base (n+3) k y = (lam : ℂ) • y)
    (H : L.Remaining y.val T) : (381:ℝ)/2000 ≤ lam :=
  fixed_gap (L.S.toFrame n) y hy lam hl eig (L.toChannels y.val T H)
#print axioms identities
#print axioms toChannels
#print axioms gap
end Landau
end
end Gap.Torus.Period
