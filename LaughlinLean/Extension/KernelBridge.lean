import Extension.RelativeCenter
import Extension.States

/-! Conditional reduction for the actual v8 Hamiltonian. No linearity of a
choice of quotient, and no division at a collision, are assumed. -/
namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock Gap.Laughlin
section
variable {M : ℕ} (h : 32 ≤ M) (he : Even M) (n : ℕ)

def HasRegularQuotients : Prop :=
  ∀ x : LinearMap.ker (restricted h he n), ∃ G : List ℂ → ℂ,
    QuotientLaw (n+1) G ∧ ∀ l : List ℂ, l.length = n+2 →
      Wave.amp (orbit h) (n+2) l x.val.val = weight h l * G l * J l

def centerImage : centerSpace →ₗ[ℂ] (List ℂ → ℂ) where
  toFun D := state h (n+2) D.val
  map_add' D F := by
    funext l
    simp only [state,Submodule.coe_add,Pi.add_apply]
    split <;> ring
  map_smul' a D := by
    funext l
    simp only [state,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

def kerAmp : LinearMap.ker (restricted h he n) →ₗ[ℂ] (List ℂ → ℂ) where
  toFun x l := Wave.amp (orbit h) (n+2) l x.val.val
  map_add' x y := by funext l; exact map_add _ _ _
  map_smul' a x := by funext l; exact map_smul _ _ _

lemma kerAmp_inj : Function.Injective (kerAmp h he n) := by
  intro x y e
  exact Subtype.ext (Subtype.ext (Wave.injective_amp (independent h)
    x.val.property y.val.property (fun l => congrFun e l)))

private lemma wrong_length (m : ℕ) (l : List ℂ) (x : Space (Fin M) m) (hl : l.length ≠ m) :
    Wave.amp (orbit h) m l x = 0 := by
  induction l generalizing m with
  | nil => cases m with
    | zero => exact False.elim (hl rfl)
    | succ m => rfl
  | cons a l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [Wave.amp,LinearMap.comp_apply]
      exact ih m _ (by simpa using hl)

theorem kerAmp_mem (hq : HasRegularQuotients h he n)
    (x : LinearMap.ker (restricted h he n)) :
    kerAmp h he n x ∈ LinearMap.range (centerImage h n) := by
  obtain ⟨G,hg,hx⟩ := hq x
  obtain ⟨D,hd,_⟩ := unique_center hg
  refine ⟨D,?_⟩
  funext l
  change state h (n+2) D.val l = Wave.amp (orbit h) (n+2) l x.val.val
  by_cases hl : l.length = n+2
  · rw [state,if_pos hl,hx l hl,hd l hl]
  · rw [state,if_neg hl,wrong_length h _ _ _ hl]

theorem kernel_upper_of_quotients (hq : HasRegularQuotients h he n) :
    Module.finrank ℂ (LinearMap.ker (restricted h he n)) ≤ 2 := by
  let T := (kerAmp h he n).codRestrict (LinearMap.range (centerImage h n))
    (kerAmp_mem h he n hq)
  have ht : Function.Injective T := fun _ _ e => kerAmp_inj h he n (congrArg Subtype.val e)
  exact (LinearMap.finrank_le_finrank_of_injective ht).trans
    ((LinearMap.finrank_range_le (centerImage h n)).trans center_finrank.le)

end

theorem half_kernel_eq_two_of_quotients (N : ℕ) (hn : 16 ≤ N)
    (hq : HasRegularQuotients (M := 2*N) (by omega) (even_two_mul N) (N-2)) :
    Module.finrank ℂ (LinearMap.ker (halfFilling N hn)) = 2 :=
  le_antisymm (kernel_upper_of_quotients _ _ _ hq)
    (two_states (n := N-2) (M := 2*N) (by omega) (even_two_mul N) (by omega))

end
end Gap.Torus.Period.Theta
