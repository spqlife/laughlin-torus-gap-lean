import Gap.TableSums
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

def block4 (G : ∀ D, GensGram D) (t : ℕ) (a b : Index) :=
  ∑ D ∈ range 16, ∑ i : Idx D, ∑ j : Idx D,
    (contract D (values D i) (values D j) t a b:ℝ) / (scale * (divisor D:ℝ)) * (G D i j).re

lemma scatter_sum (G : ∀ D, GensGram D) :
    fourValue G = ∑ t ∈ range 4, ls (inds t) (fun a => ls (inds t) (block4 G t a)) := by
  simp only [fourValue,interaction,pull,scatter,ls_int,ls_div,ls_mul,sum_ls]
  rw [ls_range]
  rfl

lemma contract_real {D t} (a b : Index) (ht : t < 4)
    (ha : a ∈ inds t) (hb : b ∈ inds t) (hd : D ≤ t+a.i+b.i) (i j : ℕ) :
    (entry (Gap.raw t) a.id b.id:ℝ) / scale * (factorials a b / base t) *
      norm4 (t+a.i+b.i) D * ((phi D i a.p a.j b.i:ℝ)*phi D j b.p b.j a.i) =
      (contract D (values D i) (values D j) t a b:ℝ) / (scale * (divisor D:ℝ)) := by
  have hs := congrArg (fun z : ℤ => (z:ℝ)) (contract_spec D i j t a b ht ha hb hd)
  have hd' := (good_scales D (by have := index_bounds ha; have := index_bounds hb; omega)).2
  have hn : (normalizer t (t+a.i+b.i-D):ℝ) =
      base t * (4^(t+a.i+b.i-D) * (t+a.i+b.i-D).factorial:ℝ) := by
    simp only [normalizer,base,F,fact,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  push_cast at hs
  rw [hn] at hs
  have ht' := base_pos t
  have hz : (0:ℝ) < scale := by norm_num [scale]
  unfold norm4
  field_simp
  linear_combination -(scale:ℝ) * hs

end SymFour
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

theorem four_block {t : ℕ} (ht : t < 4) {a b} (ha : a ∈ inds t) (hb : b ∈ inds t) :
    (entry (Gap.raw t) a.id b.id:ℝ) / scale * (wt t a * wt t b) *
      ((weightRoot b.i * weightRoot a.i) *
        dotR (L.piece4 x a.p a.j b.i) (L.piece4 x b.p b.j a.i)) =
      block4 (fun D => cellGram (L.gens4 x D)) t a b := by
  have := index_bounds ha
  have := index_bounds hb
  let T := t+a.i+b.i
  have he : T ≤ 15 := by dsimp [T]; omega
  rw [← mul_assoc, mul_assoc _ (wt t a * wt t b),wt_exchange,
    L.four_gram x (T := T) (by dsimp [T]; omega) (by dsimp [T]; omega),block4,mul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (by omega : T+1 ≤ 16)) ?_)
  · refine sum_congr rfl fun D hD => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← contract_real a b ht ha hb (Nat.le_of_lt_succ (mem_range.mp hD)) i j]
    dsimp [T]
    ring
  · intro D _ hD
    have h : t+a.i+b.i < D := by simp only [mem_range,T] at hD; omega
    simp [contract,h]
#print axioms four_block
end Landau
end
end Gap.Torus.Period
