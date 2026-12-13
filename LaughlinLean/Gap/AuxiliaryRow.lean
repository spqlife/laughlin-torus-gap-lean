import Gap.ThreeBlock
import Gap.FourBlock
import Gap.ClusterMass
import Gap.NormalOrder
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

lemma three_terms {p j q l T : ℕ} (hp : p+j = T) (hq : q+l = T) :
    dotR (L.piece x p j) (L.piece x q l) =
      ∑ m ∈ range (T+1), norm3 T m *
        (poly T m p * (poly T m q:ℝ) * modeEnergy (L.threeBody x) m) := by
  simpa only [show T-p = j by omega,show T-q = l by omega] using
    L.three_gram x (T := T) (p := p) (q := q) (by omega) (by omega)

lemma star_entry (t) (a : Index) :
    dotR (cluster L.S x t) (L.auxVec x t a) =
      tr a * F t / base t * dotR (L.piece x t a.i) (L.piece x a.p a.j) := by
  have he : dotR (cluster L.S x t) (raised (L.S.jet a.i) (L.piece x a.p a.j)) =
      dotR (triple L.S x t a.i) (L.piece x a.p a.j) := by
    simp only [dotR,ip,raised,ContinuousMap.coe_mk,mixed_adjoint',triple]
  have hr (b c : C(P.Cell,Space β (n+3))) (u : ℝ) :
      dotR b ((u:ℂ) • c) = u * dotR b c := by
    simpa using dotR_smul b c 1 u
  have hl (b c : C(P.Cell,Space β (n+2))) (u : ℝ) :
      dotR ((u:ℂ) • b) c = u * dotR b c := by
    simpa using dotR_smul b c u 1
  rw [auxVec,hr,he,piece_sc _ _ t a.i,hl,← wt_cross,← mul_assoc,div_mul_cancel₀ _ (sc_pos _ _).ne']

def diagTerm (t) (a b : Index) :=
  (entry (Gap.raw t) a.id b.id:ℝ) / scale * (wt t a * wt t b) *
    ((if b.i = a.i then 1 else 0) * dotR (L.piece x a.p a.j) (L.piece x b.p b.j))

lemma diag_term {t a b} (ha : a ∈ inds t) (hb : b ∈ inds t) :
    L.diagTerm x t a b =
      ∑ m ∈ range (t+a.i+1), same3 (modeEnergy (L.threeBody x)) t a b m := by
  by_cases h : b.i = a.i
  · have he := (index_bounds hb).2.2.2
    rw [h] at he
    rw [diagTerm,if_pos h,one_mul,wt_same t a b h,three_terms _ _ (index_bounds ha).2.2.2 he,mul_sum]
    simp only [same3,h,if_true]
  simp [diagTerm,h,same3]

lemma aux_entry {t a b} (ht : t < 4) (ha : a ∈ inds t) (hb : b ∈ inds t) :
    (entry (Gap.raw t) a.id b.id:ℝ) / scale * dotR (L.auxVec x t a) (L.auxVec x t b) =
      L.diagTerm x t a b + block4 (fun D => cellGram (L.gens4 x D)) t a b +
        Commutator.factor t a b * L.errVec x a b := by
  rw [L.ordered,← L.four_block x ht ha hb,← wt_error ht,diagTerm]
  ring

theorem aux_row {t a} (ht : t < 4) (ha : a ∈ inds t) :
    2 * (entry (Gap.raw t) a.id 0:ℝ) / scale * dotR (cluster L.S x t) (L.auxVec x t a) +
      ls (inds t) (fun b => (entry (Gap.raw t) a.id b.id:ℝ) / scale *
        dotR (L.auxVec x t a) (L.auxVec x t b)) =
      block3 (modeEnergy (L.threeBody x)) t a +
      ls (inds t) (block4 (fun D => cellGram (L.gens4 x D)) t a) +
      ls (inds t) (fun b => Commutator.factor t a b * L.errVec x a b) := by
  rw [ls_congr (fun b hb => L.aux_entry x ht ha hb),ls_add,ls_add,
    ls_congr (fun b hb => L.diag_term x ha hb),star_entry,
    three_terms _ _ (show t+a.i=t+a.i from rfl) (index_bounds ha).2.2.2,block3,
    ← mul_assoc,mul_sum]
  simp only [cross3,add_assoc]
#print axioms aux_row
end Landau
end
end Gap.Torus.Period
