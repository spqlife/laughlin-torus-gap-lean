import Gap.TwoSeries
import Gap.TripleSlice
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

abbrev IJ := Σ _ : ℕ, ℕ
def tri (T : ℕ) : Finset IJ := (range (T+1)).sigma fun p => range (T-p+1)
lemma mem_tri {T p j} : (⟨p,j⟩ : IJ) ∈ tri T ↔ p+j ≤ T := by
  simp only [tri,mem_sigma,mem_range]
  omega

def code (T : ℕ) (i : IJ) := (T+1)*i.1 + i.2
lemma unique_code (T) : Set.InjOn (code T) ↑(tri T) := by
  rintro ⟨p,j⟩ hp ⟨q,k⟩ hq eq
  have hp' := mem_tri.mp hp
  have hq' := mem_tri.mp hq
  simp only [code] at eq
  rcases lt_trichotomy p q with h|rfl|h
  · nlinarith [Nat.mul_le_mul_left (T+1) h]
  · rw [Nat.add_left_cancel eq]
  · nlinarith [Nat.mul_le_mul_left (T+1) h]

lemma tri_swap {E : Type*} [AddCommMonoid E] (T : ℕ) (f : ℕ → ℕ → ℕ → E) :
    (∑ i ∈ tri T, f i.1 i.2 (T-i.1-i.2)) =
      ∑ k ∈ range (T+1), ∑ j ∈ range (T-k+1), f (T-k-j) j k := by
  rw [sum_sigma' (f := fun k j => f (T-k-j) j k)]
  refine sum_bij (fun i _ => ⟨T-i.1-i.2,i.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p,j⟩ h
    have := mem_tri.mp h
    apply mem_tri.mpr; simp only; omega
  · rintro ⟨p,j⟩ h ⟨q,k⟩ h' he
    have := mem_tri.mp h
    have := mem_tri.mp h'
    simp at he
    obtain ⟨he,rfl⟩ := he
    rw [show p = q by omega]
  · rintro ⟨k,j⟩ hk
    have := mem_tri.mp hk
    refine ⟨⟨T-k-j,j⟩,mem_tri.mpr (by omega),?_⟩
    simp only
    rw [show T-(T-k-j)-j = k by omega]
  · rintro ⟨p,j⟩ h
    have := mem_tri.mp h
    simp only
    rw [show T-(T-p-j)-j = p by omega]
end SymFour
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def piece4 (p j k : ℕ) : C(P.Cell,Space β (n+1)) :=
  (weightRoot k:ℂ)⁻¹ • (⟨fun z => annihilate (n+1) (L.S.jet k z) (L.piece x p j z),
    cont_ann (L.S.jet k).continuous (L.piece x p j).continuous⟩ : C(P.Cell,Space β (n+1)))

def flow4 (z u y w : ℂ) :=
  quad x (germ L.f z w) (germ L.f z y) (germ L.f z u) (germ L.f z u)

def joint (u y w : ℂ) (T : ℕ) :=
  ∑ i ∈ tri T, (u^i.1*y^i.2*w^(T-i.1-i.2)) • L.piece4 x i.1 i.2 (T-i.1-i.2)

lemma joint_series (u y w : ℂ) (z : P.Cell) :
    Series (fun T => L.joint x u y w T z)
      (fun t => L.flow4 x (P.posC z) (u*t) (y*t) (w*t)) := by
  have ha (b : ℂ) : Series (fun j => (b^j * (weightRoot j:ℂ)⁻¹) • L.S.jet j z)
      (fun t => germ L.f (P.posC z) (b*t)) := by
    intro t
    simpa only [mul_pow,smul_smul,mul_assoc,mul_left_comm,mul_comm] using L.jets z (b*t)
  have hb : Series (fun p => (u^p * ((↑(√(2^p:ℝ)):ℂ)/weightRoot p)) • cluster L.S x p z)
      (fun t => pair (n+3) (germ L.f (P.posC z) (u*t)) x) := by
    intro t
    simpa only [mul_pow,smul_smul,mul_assoc,mul_left_comm,mul_comm] using L.clusters x z (u*t)
  intro t
  refine ((ha w).ann ((ha y).ann hb) t).congr_fun fun T => ?_
  change t^T • L.joint x u y w T z = _
  rw [joint,tri_swap T (fun p j k => (u^p*y^j*w^k) • L.piece4 x p j k)]
  simp only [ContinuousMap.sum_apply,map_sum,smul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  simp only [piece4,piece,triple,ContinuousMap.smul_apply,ContinuousMap.coe_mk,ann_scalar,
    map_smul,smul_smul]
  congr 1
  ring
#print axioms joint_series
end Landau
end
end Gap.Torus.Period
