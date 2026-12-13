import Gap.LandauGap
import Gap.FourModes
import Gap.AuxiliaryRow

/-! Canonical channel data for a given Landau family. -/
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def tensors : Tensors P β n where
  auxiliary t := extendVec t (cluster L.S x t) (L.auxVec x t)
  generators := L.gens4 x

lemma jet_sum :
    jetError L.S x = ∑ t ∈ range 4, ls (inds t) (fun a =>
      ls (inds t) (fun b => Commutator.factor t a b * L.errVec x a b)) := by
  rw [← ls_range]
  rfl

theorem auxiliary_identity :
    auxValue (L.V x (L.tensors x)).A =
      (etaNum:ℝ)/scale*((L.S.toFrame n).field x).h +
      (∑' m, Gap.coeff m * (L.V x (L.tensors x)).X m) +
      fourValue (L.V x (L.tensors x)).G + jetError L.S x := by
  change (∑ t ∈ range 4, Gap.pairing (Gap.raw t)
      (cellGram (extendVec t (cluster L.S x t) (L.auxVec x t))) / scale) =
    _ + (∑' m, Gap.coeff m * modeEnergy (L.threeBody x) m) +
      fourValue (fun D => cellGram (L.gens4 x D)) + jetError L.S x
  rw [etaNum,ls_int,ls_div,ls_mul,ls_range,three_blocks,scatter_sum,jet_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [table_split,cluster_mass,ls_congr (fun a ha => L.aux_row x (mem_range.mp ht) ha),
    ls_add,ls_add]
  ring

theorem remaining : L.Remaining x (L.tensors x) where
  generators d _ := L.generators x d
  aux := L.auxiliary_identity x
  four l _ _ := L.four_modes x l

def channels : (L.S.toFrame n).Channels x :=
  L.toChannels x (L.tensors x) (L.remaining x)

theorem fixed_landau_gap {k : ℕ} (y : sector β (n+5) (k+2)) (hy : y ≠ 0)
    (lam : ℝ) (hl : 0 < lam)
    (eig : fixedHamiltonian P.rho L.U.base (n+3) k y = (lam : ℂ) • y) :
    (381:ℝ)/2000 ≤ lam :=
  L.gap (L.tensors y.val) y hy lam hl eig (L.remaining y.val)
#print axioms auxiliary_identity
#print axioms remaining
#print axioms channels
#print axioms fixed_landau_gap
end Landau
end
end Gap.Torus.Period
