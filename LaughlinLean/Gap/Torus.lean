import Gap.Exchange
import Gap.Sector

/-! Assembly for the square cell. The data below are still required:
this is not an existence theorem for a Landau-level basis. -/
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Finset
open scoped ComplexOrder
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n k : ℕ}
    {U : P.SectionData β} (S : U.SeriesData)

/-- Distinct centre-of-mass coefficients. The auxiliary vectors include
the square roots of the matrix weights and the normalization of the bracket. -/
structure Coefficients (P : Period) (β : Type*) [Fintype β] (n : ℕ) where
  threeBody : ℕ → C(P.Cell, Space β (n+2))
  auxiliary : ∀ t, Fin ((inds t).length+1) → C(P.Cell, Space β (n+3))
  generators : ∀ d, Fin (gens d).length → C(P.Cell, Space β (n+1))
  diagonal : ℕ → C(P.Cell, Space β (n+1))

namespace Coefficients
variable (V : Coefficients P β n)
def X (m : ℕ) := ∫ z, ‖V.threeBody m z‖^2 ∂P.rho
def A (t : ℕ) : AuxGram t := cellGram (V.auxiliary t)
def G (d : ℕ) : GensGram d := cellGram (V.generators d)
omit [DecidableEq β] in
lemma X_nonneg (m : ℕ) : 0 ≤ V.X m := integral_nonneg fun _ => sq_nonneg _
omit [DecidableEq β] in
lemma X_one (h : V.threeBody 1 = 0) : V.X 1 = 0 := by simp [X,h]
end Coefficients

structure KernelData (x : Space β (n+5)) where
  D : P.Cell → P.Cell → ℂ
  cont : Continuous D.uncurry
  herm : ∀ z w, D w z = (starRingEnd ℂ) (D z w)
  images : ∀ z w, ∃ f : Lattice → ℂ, HasSum f (kernel (U.base z) (U.base w)) ∧
    HasSum (fun i => f i^2) (D z w) ∧ ∀ i, ‖f i‖ = exp (-P.distSq z w i / 2)
  repro : ∀ z, (∫ w, (2*D z w) • (S.toFrame n).state x w ∂P.rho) = (S.toFrame n).state x z

structure Identities (x : Space β (n+5)) (V : Coefficients P β n) : Prop where
  first : V.threeBody 1 = 0
  translated : ∃ f : ℝ → P.Cell → ℝ,
    twice P.rho (fun z w => singleTerm (U.base z) (U.base w) x) =
      (∫ s in Set.Ioi 0, ∫ z, f s z ∂P.rho) ∧
    ∀ s : ℝ, 0 < s → ∀ z, ParityExpansion (fun j => V.threeBody j z) s (f s z)
  diagonalSeries : ∀ z, CircleExpansion (U.centered x (P.point z)) (fun j => V.diagonal j z)
  diagonalNorm : ∀ j < 16, (∫ z, ‖V.diagonal j z‖^2 ∂P.rho) = 2 * zeroPart j (V.G j)
  aux : auxValue V.A =
    (etaNum:ℝ)/scale*((S.toFrame n).field x).h + (∑' m, coeff m * V.X m) +
      fourValue V.G + jetError S x
  comm : ∀ i < 7, ∀ k < 7, ∀ z, ‖deltaJet S i k z‖ ≤ 1/10^9
  tripleBound : ∀ p < 4, ∀ j < 7, (∫ z, ‖triple S x p j z‖^2 ∂P.rho) ≤ Commutator.low V.X
  three : ∀ j, ((S.toFrame n).field x).one j = mixture V.X j
  four : ∀ l ≤ 30, (∑ j ∈ range (l+1), ((S.toFrame n).field x).two j (l-j)) = modeMass V.G l

def channels (x : Space β (n+5)) (K : KernelData S x) (V : Coefficients P β n)
    (H : Identities S x V) : (S.toFrame n).Channels x where
  X := V.X
  A := V.A
  G := V.G
  err := jetError S x
  ha t _ := cellGram_psd (V.auxiliary t)
  hg d _ := cellGram_psd (V.generators d)
  hx := V.X_nonneg
  hx1 := V.X_one H.first
  single := by
    obtain ⟨f,e,hf⟩ := H.translated
    exact e.trans (single_of_parity V.threeBody
      (((S.toFrame n).field x).cost_bound V.X V.X_nonneg H.three).1 f hf)
  double := double_of_images (S.toFrame n) x K.D K.cont K.herm K.images K.repro
  disk := SectionData.disk_of_series S x V.G V.diagonal H.diagonalSeries H.diagonalNorm
  aux := H.aux
  small := small_of_modes S x V.X V.X_nonneg H.three H.comm H.tripleBound
  three := H.three
  four := H.four

theorem sector_gap (x : sector β (n+5) (k+2)) (hx : x ≠ 0)
    (lam : ℝ) (hl : 0 < lam)
    (eig : fixedHamiltonian P.rho U.base (n+3) k x = (lam : ℂ) • x)
    (K : KernelData S x.val) (V : Coefficients P β n)
    (H : Identities S x.val V) : (381:ℝ)/2000 ≤ lam :=
  fixed_gap (S.toFrame n) x hx lam hl eig (channels S x.val K V H)

#print axioms channels
#print axioms sector_gap
end
end Gap.Torus.Period
