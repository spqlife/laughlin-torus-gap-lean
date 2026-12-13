import Proof82.Pair
namespace Gap.Laughlin.Rigidity
noncomputable section
open Complex Filter Topology Module

abbrev Functions := Submodule ℂ (ℂ → ℂ)
def Double (f : ℂ → ℂ) (a : ℂ) : Prop := f a = 0 ∧ HasDerivAt f 0 a

def cut (V : Functions) (l : List ℂ) : Functions where
  carrier := {f | f ∈ V ∧ ∀ a ∈ l, Double f a}
  zero_mem' := ⟨V.zero_mem,fun a _ => ⟨rfl,hasDerivAt_const a 0⟩⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    refine ⟨V.add_mem hf hg,fun a ha => ⟨?_,?_⟩⟩
    · simp only [Pi.add_apply,(h a ha).1,(k a ha).1,add_zero]
    · simpa using (h a ha).2.add (k a ha).2
  smul_mem' := by
    rintro t f ⟨hf,h⟩
    refine ⟨V.smul_mem t hf,fun a ha => ⟨?_,?_⟩⟩
    · simp only [Pi.smul_apply,(h a ha).1,smul_zero]
    · simpa only [smul_zero] using (h a ha).2.const_smul t

instance cutFinite (V : Functions) [FiniteDimensional ℂ V] (l : List ℂ) :
    FiniteDimensional ℂ (cut V l) :=
  Submodule.finiteDimensional_of_le (show cut V l ≤ V from fun _ h => h.1)

def trial (l : List ℂ) : centerSpace →ₗ[ℂ] (ℂ → ℂ) where
  toFun D z := D.val (z+l.sum) * row l z
  map_add' D E := by funext z; exact add_mul _ _ _
  map_smul' t D := by funext z; exact mul_assoc _ _ _

lemma trial_inj (l : List ℂ) : Function.Injective (trial l) := by
  intro D E he
  have hd (B : centerSpace) : Differentiable ℂ (fun z => B.val (z+l.sum)) :=
    (show LevelTwo B.val from B.property).diff.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => z+l.sum))
  have hh := cancel_row l (hd D) (hd E) (fun z => congrFun he z)
  apply Subtype.ext
  funext z
  simpa using congrFun hh (z-l.sum)

lemma R_double : Double R 0 := by
  have e : (R ∘ Neg.neg) = R := funext R_even
  have h := (R_law.diff (-0)).hasDerivAt.comp 0 (hasDerivAt_neg (0:ℂ))
  rw [e,neg_zero] at h
  have hz := h.deriv
  have h0 : deriv R 0 = 0 := by linear_combination hz/2
  exact ⟨R_zero,by simpa only [h0] using (R_law.diff 0).hasDerivAt⟩

lemma trial_double (l : List ℂ) (D : centerSpace) (a : ℂ) (ha : a ∈ l) :
    Double (trial l D) a := by
  classical
  let k := l.erase a
  have hr : row l = row (a::k) := funext fun z =>
    ((List.perm_cons_erase ha).map (fun x => R (z-x))).prod_eq
  have hh : HasDerivAt (fun z => R (z-a)) 0 a := by
    have h : HasDerivAt R 0 (a-a) := by rw [sub_self]; exact R_double.2
    simpa only [Function.comp_def,zero_mul,id_eq] using h.comp (h := fun z => z-a) a ((hasDerivAt_id' a).sub_const a)
  have hd : Differentiable ℂ (fun z => D.val (z+l.sum)) :=
    (show LevelTwo D.val from D.property).diff.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => z+l.sum))
  change Double (fun z => D.val (z+l.sum) * row l z) a
  rw [hr]
  refine ⟨by simp [row_cons,R_zero],?_⟩
  simpa only [sub_self,R_zero,zero_mul,mul_zero,add_zero,zero_add] using
    (hd a).hasDerivAt.mul (hh.mul ((row_diff k) a).hasDerivAt)

structure Model (V : Functions) (n : ℕ) : Prop where
  entire : ∀ f ∈ V, Differentiable ℂ f
  test : ∀ l : List ℂ, l.length = n+1 → ∀ D : centerSpace, trial l D ∈ V
  bound : finrank ℂ V ≤ 2*(n+2)

variable {V : Functions} {n : ℕ} (H : Model V n)
include H

lemma trial_mem {l k : List ℂ} (hl : k.length = n+1) (hs : ∀ a ∈ l, a ∈ k)
    (D : centerSpace) : trial k D ∈ cut V l :=
  ⟨H.test _ hl D,fun a ha => trial_double k D a (hs _ ha)⟩

def jet (l : List ℂ) (a : ℂ) (h : ∀ f ∈ V, Differentiable ℂ f) :
    cut V l →ₗ[ℂ] ℂ × ℂ where
  toFun f := (f.val a,deriv f.val a)
  map_add' f g := Prod.ext rfl (deriv_add (h _ f.property.1 a) (h _ g.property.1 a))
  map_smul' t f := Prod.ext rfl (deriv_const_mul t (h _ f.property.1 a))

lemma full_jet (l : List ℂ) (hl : l.length ≤ n+1) :
    Generic (fun a => Function.Surjective (jet (V := V) l a H.entire)) := by
  let k := l ++ List.replicate (n+1-l.length) 0
  have hk : k.length = n+1 := by simp [k]; omega
  have hm : ∀ a ∈ l, a ∈ k := fun a ha => List.mem_append_left _ ha
  let f : cut V l := ⟨_,trial_mem H hk hm ⟨C,C_law⟩⟩
  let g : cut V l := ⟨_,trial_mem H hk hm ⟨R,R_law⟩⟩
  have hn : ∃ z, g.val z ≠ 0 := by
    by_contra! he
    have hh : trial k ⟨R,R_law⟩ = trial k 0 := (funext he).trans (map_zero _).symm
    exact R_ne (congrFun (congrArg Subtype.val (trial_inj k hh)) c)
  have hi (t : ℂ) : f.val ≠ fun z => t * g.val z := by
    intro e
    have hh : trial k ⟨C,C_law⟩ = trial k (t • ⟨R,R_law⟩) := by rw [map_smul]; exact e
    have he : C 0 = t * R 0 := congrFun (congrArg Subtype.val (trial_inj k hh)) 0
    rw [R_zero,mul_zero] at he
    exact C_ne he
  intro x
  filter_upwards [wr_generic (H.entire _ f.property.1) (H.entire _ g.property.1) hn hi x] with a ha
  apply onto2 _ g f
  change g.val a * deriv f.val a - deriv g.val a * f.val a ≠ 0
  rwa [mul_comm,mul_comm (deriv g.val a)]

variable [FiniteDimensional ℂ V]
lemma drop_two (l : List ℂ) (hl : l.length ≤ n+1) :
    Generic (fun a => finrank ℂ (cut V (a::l)) + 2 ≤ finrank ℂ (cut V l)) := by
  intro x
  filter_upwards [full_jet H l hl x] with a ha
  let L := jet (V := V) l a H.entire
  have hle : cut V (a::l) ≤ cut V l :=
    fun _ h => ⟨h.1,fun b hb => h.2 b (List.mem_cons_of_mem a hb)⟩
  let i := Submodule.inclusion hle
  have hi (f : cut V (a::l)) : i f ∈ LinearMap.ker L := by
    have hh := f.property.2 a List.mem_cons_self
    exact Prod.ext hh.1 hh.2.deriv
  have hin : Function.Injective (i.codRestrict (LinearMap.ker L) hi) :=
    fun _ _ e => Submodule.inclusion_injective hle (congrArg Subtype.val e)
  have ht := LinearMap.finrank_le_finrank_of_injective hin
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ha,finrank_top,finrank_prod,finrank_self] at he
  omega

lemma represent (l : List ℂ) (hl : l.length = n+1) (hb : finrank ℂ (cut V l) ≤ 2)
    {f : ℂ → ℂ} (hf : f ∈ cut V l) : ∃ D, trial l D = f := by
  have he : LinearMap.range (trial l) = cut V l := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨D,rfl⟩
      exact trial_mem H hl (fun _ h => h) D
    · rw [LinearMap.finrank_range_of_inj (trial_inj l),center_finrank]
      exact hb
  exact show f ∈ LinearMap.range (trial l) from he.symm ▸ hf
end
end Gap.Laughlin.Rigidity
