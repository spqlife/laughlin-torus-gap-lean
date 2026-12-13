import Gap.ThreeMix
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

lemma collect {E : Type*} [NormedAddCommGroup E] {f : ℕ × ℕ → E} {x : E} (h : HasSum f x) :
    HasSum (fun n => ∑ i ∈ range (n+1), f (i,n-i)) x := by
  have he := (sigmaAntidiagonalEquivProd.hasSum_iff).mpr h
  have hu := he.sigma (fun n => hasSum_fintype (fun k : ↥(antidiagonal n) => f k.val))
  refine hu.congr_fun fun n => ?_
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i,j)) n]
  exact (sum_finset_coe f _).symm

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
lemma smul_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {a : ℕ → ℂ} {u : ℂ} {b : ℕ → E} {x : E} (ha : HasSum a u) (hb : HasSum b x) :
    HasSum (fun p : ℕ × ℕ => a p.1 • b p.2) (u • x) := by
  apply ha.smul hb
  apply Summable.of_norm
  simp only [norm_smul]
  exact summable_mul_of_summable_norm (f := fun j => ‖a j‖) (g := fun j => ‖b j‖)
    ha.summable.norm.norm hb.summable.norm.norm

set_option maxHeartbeats 750000 in
lemma ann_product {a : ℕ → β → ℂ} {u : β → ℂ} {b : ℕ → Space β (n+1)} {x : Space β (n+1)}
    (ha : HasSum a u) (hb : HasSum b x) :
    HasSum (fun p : ℕ × ℕ => annihilate n (a p.1) (b p.2)) (annihilate n u x) := by
  simp only [annihilate_eval]
  refine hasSum_sum (f := fun i (p : ℕ × ℕ) => a p.1 i • lower n i (b p.2))
    (a := fun i => u i • lower n i x) ?_
  intro i _
  let pr : (β → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hi := ha.map pr pr.continuous
  have hj := hb.map (lower n i) (lower n i).continuous_of_finiteDimensional
  change HasSum (fun p => a p i) (u i) at hi
  change HasSum (fun p => lower n i (b p)) (lower n i x) at hj
  exact smul_product (a := fun j => a j i) (b := fun j => lower n i (b j)) hi hj

def weightRoot (p : ℕ) := √(p.factorial:ℝ)
lemma root_ne (p) : (weightRoot p:ℂ) ≠ 0 := by
  exact_mod_cast (by unfold weightRoot; positivity : weightRoot p ≠ 0)
lemma combine_root {i p : ℕ} (hi : i ≤ p) :
    ((weightRoot i:ℂ)⁻¹ * (weightRoot (p-i):ℂ)⁻¹) =
      ((↑(√(2^p:ℝ)):ℂ) / weightRoot p) * ↑(√((p.choose i:ℝ)/2^p)) := by
  have he : (p.choose i:ℝ) * i.factorial * (p-i).factorial = p.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  suffices h : (weightRoot i)⁻¹ * (weightRoot (p-i))⁻¹ =
      √(2^p:ℝ) / weightRoot p * √((p.choose i:ℝ)/2^p) by exact_mod_cast h
  unfold weightRoot
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,inv_pow,div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ i.factorial),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ (p-i).factorial),Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^p),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ p.factorial),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ p.choose i / 2^p)]
  field_simp
  rw [← he]
  ring

namespace Landau
variable {P : Period} (L : P.Landau β) (x : Space β (n+5))
omit [DecidableEq β] in
lemma jets (z d) :
    HasSum (fun j => (d^j * (weightRoot j:ℂ)⁻¹) • L.S.jet j z)
      (germ L.f (P.posC z) d) := by
  apply (taylor_sum (germ_diff L.entire _) d).congr_fun
  intro j
  change (d^j * (weightRoot j:ℂ)⁻¹) • ((weightRoot j:ℂ) • taylor (germ L.f (P.posC z)) j) = _
  rw [mul_smul,inv_smul_smul₀ (root_ne _)]

lemma clusters (z d) :
    HasSum (fun p => (d^p * ((↑(√(2^p:ℝ)):ℂ)/weightRoot p)) • cluster L.S x p z)
      (pair (n+3) (germ L.f (P.posC z) d) x) := by
  have h := (L.jets z d).map (annLine (n := n+4) x)
    (annLine (n := n+4) x).continuous_of_finiteDimensional
  refine (collect (ann_product (L.jets z d) h)).congr_fun fun p => ?_
  simp only [cluster,ContinuousMap.coe_mk,smul_sum,Function.comp_def]
  refine sum_congr rfl fun i hi => ?_
  have hei : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [annLine,LinearMap.coe_mk,AddHom.coe_mk,ann_scalar,map_smul,smul_smul]
  congr 1
  rw [mul_comm (d^(p-i)*_),mul_mul_mul_comm (d^i),← pow_add,Nat.add_sub_of_le hei,combine_root hei]
  ring
#print axioms clusters
end Landau
end
end Gap.Torus.Period
