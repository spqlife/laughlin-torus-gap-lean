import Gap.AnnihilationSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
variable (L : P.Landau β) (x : Space β (n+5))
def slice (a : ℂ) (z : P.Cell) (d : ℂ) :=
  annihilate (n+2) (germ L.f (P.posC z) d)
    (pair (n+3) (germ L.f (P.posC z) (a*d)) x)

def piece (p j : ℕ) : C(P.Cell,Space β (n+2)) :=
  ((↑(√(2^p:ℝ)):ℂ) / weightRoot p * (weightRoot j:ℂ)⁻¹) • triple L.S x p j

def partT (a : ℂ) (T : ℕ) : C(P.Cell,Space β (n+2)) :=
  ∑ p ∈ range (T+1), a^p • L.piece x p (T-p)

lemma slice_sum (a z d) :
    HasSum (fun T => d^T • L.partT x a T z) (L.slice x a z d) := by
  have h := ann_product (L.jets z d) (L.clusters x z (a*d))
  have hs := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h
  refine (collect hs).congr_fun fun T => ?_
  simp only [partT,ContinuousMap.sum_apply,smul_sum,Function.comp_def,Equiv.prodComm_apply,Prod.swap_prod_mk]
  refine sum_congr rfl fun p hp => ?_
  simp only [piece,triple,ContinuousMap.smul_apply,ContinuousMap.coe_mk,ann_scalar,map_smul,
    smul_smul,mul_pow]
  congr 1
  rw [show d^T = d^p * d^(T-p) by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hp))]]
  ring

lemma slice_cont (a) : Continuous (L.slice x a).uncurry := by
  have hc := germ_cont L.entire.continuous
  have h₁ := P.posC_cont.comp (continuous_fst (X := P.Cell) (Y := ℂ))
  have h₂ : Continuous (fun p : P.Cell × ℂ => a * p.2) := continuous_const.mul continuous_snd
  have h₃ := hc.comp (h₁.prodMk h₂)
  have h₄ := hc.comp (h₁.prodMk continuous_snd)
  exact cont_ann h₄ (cont_pair h₃ continuous_const)

def sliceMode (a : ℂ) (T : ℕ) : C(P.Cell, Space β (n+2)) :=
  (weightRoot T:ℂ) • L.partT x a T

lemma slice_series (a : ℂ) (r : ℝ) :
    HasSum (generating (modeEnergy (L.sliceMode x a)) (r^2))
      (averageNorm P fun z θ => L.slice x a z (orbit r θ)) := by
  apply total_parseval
  · have h := (L.slice_cont x a).comp ((continuous_fst (X := P.Cell) (Y := ℝ)).prodMk
      ((orbit_cont r).comp continuous_snd))
    exact h
  intro z θ
  refine (L.slice_sum x a z (orbit r θ)).congr_fun fun j => ?_
  rw [sliceMode,ContinuousMap.smul_apply,orbit_pow,mul_smul]
  change wave j θ • ((r:ℂ)^j • ((weightRoot j:ℂ)⁻¹ • ((weightRoot j:ℂ) • _))) = _
  rw [inv_smul_smul₀ (root_ne j)]
#print axioms slice_series
end Landau
end
end Gap.Torus.Period
