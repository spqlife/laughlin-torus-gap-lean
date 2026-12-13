import Extension.Wave

namespace Gap.Fock.Wave
noncomputable section
open Finset
variable {β Z : Type*} [Fintype β] [DecidableEq β] {n : ℕ} {u : Z → β → ℂ}

def Independent (u : Z → β → ℂ) : Prop :=
  ∀ v : β → ℂ, (∀ z, ∑ i, u z i * v i = 0) → v = 0
omit [DecidableEq β] in
lemma compare (hu : Independent u) (v w : β → ℂ)
    (h : ∀ z, ∑ i, u z i * v i = ∑ i, u z i * w i) (i : β) : v i = w i := by
  have he : v-w = 0 := hu _ fun z => by simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,h z,sub_self]
  exact congrFun (sub_eq_zero.mp he) i

theorem injective_amp (hu : Independent u) {x y : Space β n}
    (hx : x ∈ sector β n n) (hy : y ∈ sector β n n)
    (h : ∀ l, amp u n l x = amp u n l y) : x = y := by
  induction n with
  | zero =>
    apply PiLp.ext
    intro v
    rw [vac_eq v]
    exact h []
  | succ m ih =>
    have he (i : β) : lower m i x = lower m i y := by
      apply ih (lower_sector i hx) (lower_sector i hy)
      intro l
      exact compare hu (fun j => amp u m l (lower m j x)) (fun j => amp u m l (lower m j y))
        (fun z => by rw [← cons,← cons,h]) i
    have ht := number x hx
    simp only [he,number y hy] at ht
    exact (smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) : ((m+1:ℕ):ℂ) ≠ 0) ht).symm

def Tensor (u : Z → β → ℂ) : ℕ → (List Z → ℂ) → Prop
  | 0, F => ∀ z l, F (z::l) = 0
  | m+1, F => F [] = 0 ∧ ∃ G : β → List Z → ℂ, (∀ i, Tensor u m (G i)) ∧
      ∀ z l, F (z::l) = ∑ i, u z i * G i l

def Symmetric (F : List Z → ℂ) := ∀ ⦃l k⦄, List.Perm l k → F l = F k

theorem amp_tensor (u : Z → β → ℂ) (x : Space β n) :
    Tensor u n (fun l => amp u n l x) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    exact ⟨rfl,fun i l => amp u m l (lower m i x),fun _ => ih _,fun z l => cons u z l x⟩

lemma lower_vac (i j : β) (x : Space β 0) :
    lower 0 i (raise 0 j x) = if i = j then x else 0 := by
  apply PiLp.ext
  intro v
  rw [vac_eq v,lower_eval]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,raise_inc,← mul_assoc,← sq,root_sq]
    simp [vacuum]
  · rw [if_neg hij,raise_eval,dif_neg (by simp [inc_other (Ne.symm hij),vacuum])]
    simp

lemma lift_family (hu : Independent u) (y : β → Space β n) (hy : ∀ i, y i ∈ sector β n n)
    (hs : ∀ z w l, ∑ i, u z i * amp u n (w::l) (y i) =
      ∑ j, u w j * amp u n (z::l) (y j)) :
    ∃ x ∈ sector β (n+1) (n+1), ∀ i, lower n i x = y i := by
  let t := ∑ j, raise n j (y j)
  have ht : t ∈ sector β (n+1) (n+1) := Submodule.sum_mem _ fun j _ => raise_sector j (hy j)
  refine ⟨(((n+1:ℕ):ℂ)⁻¹) • t,Submodule.smul_mem _ _ ht,fun i => ?_⟩
  rw [map_smul,inv_smul_eq_iff₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  dsimp only [t]
  rw [map_sum]
  cases n with
  | zero => simp [lower_vac]
  | succ m =>
    have comm (j : β) : lower m i (y j) = lower m j (y i) := by
      apply injective_amp hu (lower_sector _ (hy _)) (lower_sector _ (hy _))
      intro l
      apply compare hu (fun k => amp u m l (lower m k (y j))) (fun k => amp u m l (lower m j (y k))) _ i
      intro z
      rw [← cons]
      apply compare hu (fun k => amp u (m+1) (z::l) (y k))
        (fun k => ∑ a, u z a * amp u m l (lower m k (y a))) _ j
      intro w
      rw [hs w z l]
      simp only [cons,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _
    simp only [basis_ccr,comm,sum_add_distrib,number _ (hy i)]
    simp [add_smul]

theorem onto_amp (hu : Independent u) {F : List Z → ℂ} (ht : Tensor u n F) (hs : Symmetric F) :
    ∃ x ∈ sector β n n, ∀ l, amp u n l x = F l := by
  induction n generalizing F with
  | zero =>
    refine ⟨(EuclideanSpace.equiv _ ℂ).symm (fun _ => F []),?_,?_⟩
    · intro v hv
      exact (hv (Nat.eq_zero_of_le_zero v.property)).elim
    · rintro (_|⟨z,l⟩)
      · rfl
      · exact (ht z l).symm
  | succ m ih =>
    obtain ⟨h0,G,hG,e⟩ := ht
    have hg (i) : Symmetric (G i) := by
      intro l k hl
      exact compare hu (fun j => G j l) (fun j => G j k)
        (fun z => by rw [← e,← e,hs (hl.cons z)]) i
    choose y hy ey using fun i => ih (hG i) (hg i)
    obtain ⟨x,hx,ex⟩ := lift_family hu y hy (by
      intro z w l
      simp only [ey]
      rw [← e,← e]
      exact hs (List.Perm.swap _ _ _))
    refine ⟨x,hx,?_⟩
    rintro (_|⟨z,l⟩)
    · exact h0.symm
    · simp only [cons,ex,ey,e]

end
end Gap.Fock.Wave
