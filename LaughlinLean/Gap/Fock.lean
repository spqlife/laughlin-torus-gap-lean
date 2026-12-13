import Gap.Ordering
import Gap.Occupation

/-! Finite boson Fock spaces with occupation cutoffs. Creation always maps
from cutoff n to cutoff n+1. No commutator is asserted at a truncated top
within a single space. States of any smaller exact degree are included. -/
namespace Gap.Fock
noncomputable section
open Finset
open scoped InnerProductSpace

variable (β : Type*) [Fintype β]

def Config (n : ℕ) := {v : β → ℕ // ∑ i, v i ≤ n}

instance (n : ℕ) : Fintype (Config β n) := by
  classical
  let emb : Config β n → β → Fin (n+1) := fun v i =>
    ⟨v.val i, Nat.lt_succ_of_le ((single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans v.property)⟩
  exact Fintype.ofInjective emb (fun u v h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i)))

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Config β n)

variable {β} [DecidableEq β] {n : ℕ}

def inc (i : β) (v : Config β n) : Config β (n+1) :=
  ⟨fun k => v.val k + if k=i then 1 else 0, by
    rw [sum_add_distrib]
    simpa using Nat.add_le_add_right v.property 1⟩

def dec (i : β) (u : Config β (n+1)) (h : 0 < u.val i) : Config β n :=
  ⟨fun k => u.val k - if k=i then 1 else 0, by
    have e : ∀ k, (u.val k - if k=i then 1 else 0) + (if k=i then 1 else 0) = u.val k := by
      intro k
      by_cases hk : k=i
      · subst k; simp; omega
      · simp [hk]
    have t := sum_congr (s₁ := univ) rfl (fun k _ => e k)
    rw [sum_add_distrib] at t
    simp only [sum_ite_eq', mem_univ, if_true] at t
    apply Nat.le_of_succ_le_succ
    exact t.trans_le u.property⟩

@[simp] lemma inc_self (i : β) (v : Config β n) : (inc i v).val i = v.val i + 1 := by
  simp [inc]

lemma inc_other {i j : β} (h : j ≠ i) (v : Config β n) :
    (inc i v).val j = v.val j := by simp [inc,h]

@[simp] lemma dec_inc (i : β) (v : Config β n) (h : 0 < (inc i v).val i) :
    dec i (inc i v) h = v := by
  apply Subtype.ext
  funext k
  simp [dec,inc]

lemma inc_dec (i : β) (u : Config β (n+1)) (h : 0 < u.val i) :
    inc i (dec i u h) = u := by
  apply Subtype.ext
  funext k
  by_cases hk : k=i
  · subst k; simp [dec,inc]; omega
  · simp [dec,inc,hk]

lemma inc_inj (i : β) : Function.Injective (inc (n := n) i) := by
  intro u v e
  apply Subtype.ext
  funext k
  exact Nat.add_right_cancel (congrArg (fun w : Config β (n+1) => w.val k) e)

lemma inc_comm (i j : β) (v : Config β n) : inc i (inc j v) = inc j (inc i v) := by
  apply Subtype.ext
  funext k
  simp only [inc]
  omega

lemma dec_swap {i j : β} (u : Config β (n+1)) (h : 0 < u.val j)
    (h' : 0 < (inc i u).val j) :
    dec j (inc i u) h' = inc i (dec j u h) := by
  apply inc_inj j
  rw [inc_dec,inc_comm,inc_dec]

def root (m : ℕ) : ℂ := (Real.sqrt m : ℂ)

@[simp] lemma root_sq (m : ℕ) : (root m)^2 = m := by
  rw [root, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

@[simp] lemma root_conj (m : ℕ) : (starRingEnd ℂ) (root m) = root m := Complex.conj_ofReal _

def lower (n : ℕ) (i : β) : Space β (n+1) →ₗ[ℂ] Space β n where
  toFun x := (EuclideanSpace.equiv _ ℂ).symm fun v => root (v.val i+1) * x (inc i v)
  map_add' x y := by
    apply PiLp.ext
    intro v
    change root (v.val i+1) * (x (inc i v)+y (inc i v)) = _ + _
    exact mul_add _ _ _
  map_smul' c x := by
    apply PiLp.ext
    intro v
    change root (v.val i+1) * (c * x (inc i v)) = c * (root (v.val i+1) * x (inc i v))
    ring

lemma fromFun_eval {α : Type*} [Fintype α] (f : α → ℂ) (u : α) :
    (EuclideanSpace.equiv α ℂ).symm f u = f u := rfl

def raise (n : ℕ) (i : β) : Space β n →ₗ[ℂ] Space β (n+1) where
  toFun x := (EuclideanSpace.equiv _ ℂ).symm fun u =>
    if h : 0 < u.val i then root (u.val i) * x (dec i u h) else 0
  map_add' x y := by
    apply PiLp.ext
    intro u
    simp only [PiLp.add_apply, fromFun_eval]
    split <;> simp [mul_add]
  map_smul' c x := by
    apply PiLp.ext
    intro u
    simp only [PiLp.smul_apply, fromFun_eval, RingHom.id_apply]
    split <;> simp [mul_left_comm]

lemma lower_eval (i : β) (x : Space β (n+1)) (v : Config β n) :
    lower n i x v = root (v.val i+1) * x (inc i v) := rfl

lemma raise_eval (i : β) (x : Space β n) (u : Config β (n+1)) :
    raise n i x u = if h : 0 < u.val i then root (u.val i) * x (dec i u h) else 0 := rfl

lemma raise_inc (i : β) (x : Space β n) (u : Config β n) :
    raise n i x (inc i u) = root (u.val i+1) * x u := by
  rw [raise_eval,dif_pos (by simp),dec_inc,inc_self]

theorem adjoint (i : β) (x : Space β n) (y : Space β (n+1)) :
    ⟪raise n i x,y⟫_ℂ = ⟪x,lower n i y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let S := univ.filter (fun u : Config β (n+1) => 0 < u.val i)
  rw [← sum_subset (show S ⊆ univ from subset_univ _) (by
    intro u _ hu
    simp [S] at hu
    rw [raise_eval,dif_neg (by omega),inner_zero_left])]
  symm
  apply sum_bij (fun v _ => inc i v)
  · intro v _; simp [S]
  · exact fun _ _ _ _ he => inc_inj i he
  · intro u hu
    have h := (mem_filter.mp hu).2
    exact ⟨dec i u h, mem_univ _, inc_dec i u h⟩
  · intro v _
    rw [raise_inc,lower_eval]
    change ⟪x v, root (v.val i+1) • y (inc i v)⟫_ℂ =
      ⟪root (v.val i+1) • x v,y (inc i v)⟫_ℂ
    rw [inner_smul_right, inner_smul_left, root_conj]

theorem lower_comm (i j : β) (x : Space β (n+2)) :
    lower n j (lower (n+1) i x) = lower n i (lower (n+1) j x) := by
  by_cases h : i=j
  · subst j; rfl
  apply PiLp.ext
  intro v
  rw [lower_eval, lower_eval, lower_eval, lower_eval, inc_other h, inc_other (Ne.symm h),
    inc_comm i j, mul_left_comm]

lemma diag_number (i : β) (x : Space β (n+1)) (u : Config β (n+1)) :
    raise n i (lower n i x) u = (u.val i : ℂ) * x u := by
  rw [raise_eval]
  split
  next h =>
    have he : (dec i u h).val i+1 = u.val i := by simp [dec]; omega
    rw [lower_eval,inc_dec,he,← mul_assoc,← sq,root_sq]
  next h => simp [Nat.eq_zero_of_not_pos h]

theorem basis_ccr (i j : β) (x : Space β (n+1)) :
    lower (n+1) i (raise (n+1) j x) =
      raise n j (lower n i x) + if i=j then x else 0 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    apply PiLp.ext
    intro u
    rw [lower_eval, raise_inc, ← mul_assoc, ← sq, root_sq, PiLp.add_apply, diag_number]
    push_cast
    ring
  rw [if_neg h,add_zero]
  apply PiLp.ext
  intro u
  rw [lower_eval,raise_eval,raise_eval]
  have e := inc_other (Ne.symm h) u
  by_cases hj : 0 < u.val j
  · have hj' : 0 < (inc i u).val j := by rwa [e]
    have e' : (dec j u hj).val i = u.val i := by simp [dec,h]
    rw [dif_pos hj',dif_pos hj,dec_swap,lower_eval,e,e',mul_left_comm]
  rw [dif_neg (by rwa [e]),dif_neg hj,mul_zero]

#print axioms adjoint
#print axioms basis_ccr
#print axioms lower_comm
end
end Gap.Fock
