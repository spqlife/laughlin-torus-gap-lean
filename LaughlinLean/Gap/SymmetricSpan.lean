import Gap.Expansion
import Gap.AnnihilationSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

abbrev Idx (D : ℕ) := Fin (gens D).length
def basis (D : ℕ) (i : Idx D) (h v : ℂ) :=
  ∑ r ∈ range (D/2+1), (gen D i r : ℂ) * h^(D-2*r) * v^(2*r)

lemma present {D a b c : ℕ} (he : 2*a+3*b+4*c = D) :
    ∃ i : Idx D, ∀ h v, basis D i h v = elementary a b c h v := by
  have hm : (a,b,c) ∈ gens D := by
    simp only [gens,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Prod.mk.injEq]
    exact ⟨a,by omega,b,⟨by omega,by omega,by omega⟩,rfl,rfl,by omega⟩
  obtain ⟨i,hi,hx⟩ := List.getElem_of_mem hm
  have hg : (gens D).getD i (0,0,0) = (a,b,c) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact hx
  exact ⟨⟨i,hi⟩, fun h v => (gen_expansion hi hg h v).symm⟩

lemma basis_product {d e : ℕ} (i : Idx d) (j : Idx e) :
    ∃ k : Idx (d+e), ∀ h v, basis (d+e) k h v = basis d i h v * basis e j h v := by
  obtain ⟨a,b,c,ha⟩ : ∃ a b c, (gens d).getD i (0,0,0) = (a,b,c) := ⟨_,_,_,rfl⟩
  obtain ⟨t,u,w,hb⟩ : ∃ t u w, (gens e).getD j (0,0,0) = (t,u,w) := ⟨_,_,_,rfl⟩
  have hd := gens_degree i.isLt ha
  have he := gens_degree j.isLt hb
  obtain ⟨k,hk⟩ := present (D := d+e) (a := a+t) (b := b+u) (c := c+w) (by omega)
  refine ⟨k,fun h v => ?_⟩
  rw [hk,basis,basis,← gen_expansion i.isLt ha,← gen_expansion j.isLt hb]
  simp only [elementary,pow_add]
  ring

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {d e : ℕ}
def InSpace (d : ℕ) (F : ℂ → ℂ → E) : Prop :=
  ∃ u : Idx d → E, ∀ h v, F h v = ∑ i, basis d i h v • u i
variable {F G : ℂ → ℂ → E}
lemma InSpace.sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ → E}
    (hs : ∀ i ∈ s, InSpace d (u i)) :
    InSpace d (fun h v => ∑ i ∈ s, u i h v) := by
  classical
  have h (i) : ∃ c : Idx d → E, i ∈ s → ∀ a b, u i a b = ∑ j, basis d j a b • c j := by
    by_cases hi : i ∈ s
    · obtain ⟨c,hc⟩ := hs i hi
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun hj => (hi hj).elim⟩
  choose c hc using h
  refine ⟨fun j => ∑ i ∈ s, c i j,fun a b => ?_⟩
  simp only [smul_sum]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun i hi => hc i hi _ _

lemma InSpace.sub (hf : InSpace d F) (hg : InSpace d G) :
    InSpace d (fun h v => F h v - G h v) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨fun j => u j - v j,fun a b => by simp only [hu,hv,smul_sub,sum_sub_distrib]⟩

lemma InSpace.scale (hf : InSpace d F) (c : ℂ) :
    InSpace d (fun h v => c • F h v) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨fun j => c • u j,fun a b => by simp only [hu,smul_sum,smul_comm c]⟩

lemma InSpace.vector {f : ℂ → ℂ → ℂ} (hf : InSpace d f) (x : E) :
    InSpace d (fun h v => f h v • x) := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨fun j => u j • x,fun a b => by simp only [hu,sum_smul,smul_eq_mul,mul_smul]⟩

lemma single (i : Idx d) (x : E) : InSpace d (fun h v => basis d i h v • x) := by
  refine ⟨fun j => if j=i then x else 0,fun h v => ?_⟩
  simp [smul_ite]

lemma InSpace.mul {f g : ℂ → ℂ → ℂ} (hf : InSpace d f) (hg : InSpace e g) :
    InSpace (d+e) (fun h v => f h v * g h v) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  simp only [hu,hv,sum_mul,mul_sum,smul_eq_mul]
  apply InSpace.sum
  intro j _
  apply InSpace.sum
  intro i _
  obtain ⟨k,hk⟩ := basis_product (d := d) (e := e) i j
  simp only [mul_mul_mul_comm (basis d i _ _) (u i),← hk]
  exact single k (u i * v j)

lemma elem (a b c : ℕ) :
    InSpace (2*a+3*b+4*c) (fun h v => elementary a b c h v) := by
  obtain ⟨k,hk⟩ := present (a := a) (b := b) (c := c) rfl
  simpa only [hk,smul_eq_mul,mul_one] using single k (1:ℂ)
end SymFour
end
end Gap.Torus.Period
