import Proof82.Descent
import Extension.Wave

namespace Gap.Laughlin.Rigidity
noncomputable section
open Gap.Fock Finset Module

variable {β : Type} [Fintype β]

/-- The diagonal derivative is twice the first partial derivative. -/
lemma diagonal (f g : β → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hg : ∀ i, Differentiable ℂ (g i))
    (hs : ∀ z w, ∑ i, f i z * g i w = ∑ i, f i w * g i z)
    (hz : ∀ z, ∑ i, f i z * g i z = 0) (a : ℂ) :
    Double (fun z => ∑ i, f i z * g i a) a := by
  have hp := HasDerivAt.sum (u := univ) (fun i _ => (hf i a).hasDerivAt.mul_const (g i a))
  have hq := HasDerivAt.sum (u := univ) (fun i _ => (hg i a).hasDerivAt.const_mul (f i a))
  have hd := HasDerivAt.sum (u := univ) (fun i _ => (hf i a).hasDerivAt.mul (hg i a).hasDerivAt)
  rw [show (fun z => ∑ i, f i z * g i z) = fun _ => 0 from funext hz,sum_add_distrib] at hd
  rw [show (fun z => ∑ i, f i a * g i z) = fun z => ∑ i, f i z * g i a from funext (hs a)] at hq
  have e := hd.unique (hasDerivAt_const a 0)
  have h := hp.unique hq
  have h0 : ∑ i, deriv (f i) a * g i a = 0 := by linear_combination (e+h)/2
  rw [h0] at hp
  exact ⟨hz a,hp⟩

def synthesis (U : ℂ → β → ℂ) : (β → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun v z := ∑ i, U z i * v i
  map_add' u v := by funext z; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' t v := by
    funext z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm t]

variable (U : ℂ → β → ℂ) (hu : ∀ i, Differentiable ℂ (fun z => U z i))

include hu in
lemma syn_diff (v : β → ℂ) : Differentiable ℂ (synthesis U v) :=
  Differentiable.sum fun i _ => (hu i).mul (differentiable_const (v i))

variable [DecidableEq β]

lemma amp_eq (m : ℕ) (x : Space β (m+1)) (l) :
    (fun z => Wave.amp U (m+1) (z::l) x) =
      synthesis U (fun i => Wave.amp U m l (lower m i x)) :=
  funext fun z => Wave.cons U z l x

include hu in
theorem collision_jets (n : ℕ) (x : Space β (n+2))
    (hc : ∀ z l, Wave.amp U (n+2) (z::z::l) x = 0) :
    Admissible (LinearMap.range (synthesis U)) n (fun l => Wave.amp U (n+2) l x) := by
  classical
  refine ⟨fun h => Wave.perm U h x,fun l _ => ⟨⟨_,(amp_eq U _ x l).symm⟩,?_⟩⟩
  intro a ha
  let k := l.erase a
  let g := fun i z => Wave.amp U (n+1) (z::k) (lower (n+1) i x)
  have hg (i) : Differentiable ℂ (g i) := by
    unfold g
    rw [amp_eq]
    exact syn_diff U hu _
  have he (z w) : ∑ i, U z i * g i w = Wave.amp U (n+2) (z::w::k) x :=
    (Wave.cons U z _ x).symm
  have hh : (fun z => Wave.amp U (n+2) (z::l) x) = fun z => ∑ i, U z i * g i a :=
    funext fun z => (Wave.perm U ((List.perm_cons_erase ha).cons z) x).trans (he z a).symm
  rw [hh]
  apply diagonal (fun i z => U z i) g hu hg
  · intro z w
    rw [he,he,Wave.perm U (List.Perm.swap w z k)]
  · intro z
    rw [he,hc]

lemma scale_amp (W : ℂ → β → ℂ) (d : ℂ → ℂ) (h : ∀ z i, W z i = d z * U z i)
    (m : ℕ) (x : Space β m) (l : List ℂ) :
    Wave.amp W m l x = (l.map d).prod * Wave.amp U m l x := by
  induction l generalizing m with
  | nil => cases m <;> simp [Wave.amp]
  | cons z l ih =>
    cases m with
    | zero => simp [Wave.amp]
    | succ m =>
      rw [Wave.cons,Wave.cons,List.map_cons,List.prod_cons,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [ih,h]
      ring

include hu in
theorem amp_factor (n : ℕ) (hm : Fintype.card β ≤ 2*(n+2))
    (ht : ∀ l : List ℂ, l.length = n+1 → ∀ D, trial l D ∈ LinearMap.range (synthesis U))
    (x : Space β (n+2)) (hc : ∀ z l, Wave.amp U (n+2) (z::z::l) x = 0) :
    ∃ D : centerSpace, ∀ l : List ℂ, l.length = n+2 →
      Wave.amp U (n+2) l x = D.val l.sum * J l := by
  apply factor _ (collision_jets U hu n x hc)
  refine ⟨?_,ht,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact syn_diff U hu v
  · exact (synthesis U).finrank_range_le.trans (by rw [finrank_pi]; exact hm)

end
end Gap.Laughlin.Rigidity
