import Extension.Magnetic
namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock Real Finset
variable {M n : ℕ} (h : 32 ≤ M) (he : Even M)

def Many (n : ℕ) (F : List ℂ → ℂ) : Prop :=
  (∀ l, l.length ≠ n → F l = 0) ∧ Wave.Symmetric F ∧
  ∀ l, ∃ g, IsLLL (boundary h) g ∧ ∀ z, F (z::l) = sectionAt g z

def toWave (n : ℕ) : sector (Fin M) n n →ₗ[ℂ] (List ℂ → ℂ) where
  toFun x l := (root n.factorial)⁻¹ * Wave.amp (sectionAt (f h)) n l x.val
  map_add' x y := by funext l; simp [mul_add]
  map_smul' a x := by funext l; simp [mul_left_comm]

lemma wave_eval (x : sector (Fin M) n n) (l) :
    toWave h n x l = (root n.factorial)⁻¹ * Wave.amp (sectionAt (f h)) n l x.val := rfl

include he in
lemma finite_lll (v : Fin M → ℂ) :
    ∃ g, IsLLL (boundary h) g ∧ ∀ z,
      ∑ i, sectionAt (f h) z i * v i = sectionAt g z := by
  let g := fun z => ∑ i, f h z i * v i
  have e (z : ℂ) : ∑ i, sectionAt (f h) z i * v i = sectionAt g z := by
    simp only [g,sectionAt,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  refine ⟨g,⟨?_,?_⟩,e⟩
  · exact Differentiable.sum fun i _ => (differentiable_pi.mp (entire h) i).mul
      (differentiable_const _)
  · intro k w
    rw [← e,← e,magnetic h he]
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

include he in
theorem toWave_many (x : sector (Fin M) n n) : Many h n (toWave h n x) := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    have hz {m : ℕ} (k : List ℂ) (y : Space (Fin M) m) (hk : k.length ≠ m) :
        Wave.amp (sectionAt (f h)) m k y = 0 := by
      induction k generalizing m with
      | nil => cases m <;> simp_all [Wave.amp]
      | cons a k ih =>
        cases m with
        | zero => rfl
        | succ m =>
          rw [Wave.amp,LinearMap.comp_apply]
          exact ih _ (by simpa using hk)
    rw [wave_eval,hz l _ hl,mul_zero]
  · intro l k hp
    rw [wave_eval,wave_eval,Wave.perm _ hp]
  · intro l
    cases n with
    | zero =>
      obtain ⟨g,hg,e⟩ := finite_lll h he 0
      exact ⟨g,hg,fun z => by rw [← e]; simp [wave_eval,Wave.amp]⟩
    | succ m =>
      obtain ⟨g,hg,e⟩ := finite_lll h he (fun i => (root (m+1).factorial)⁻¹ *
        Wave.amp (sectionAt (f h)) m l (lower m i x.val))
      refine ⟨g,hg,fun z => ?_⟩
      rw [← e,wave_eval,Wave.cons,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma sep_full : Wave.Independent (sectionAt (f h)) := fun _ hv => unique_coeff h hv

include he in
theorem unitary_iff (F : List ℂ → ℂ) :
    Many h n F ↔ ∃! x : sector (Fin M) n n, toWave h n x = F := by
  constructor
  · rintro ⟨h0,hp,hf⟩
    have hsl : Wave.Slices (sectionAt (f h)) F := by
      intro l
      obtain ⟨g,hg,eg⟩ := hf l
      obtain ⟨v,hv⟩ := (full_expansion h he hg).exists
      exact ⟨v,fun z => (eg z).trans (hv z).symm⟩
    have ht : Wave.Tensor (sectionAt (f h)) n F := by
      apply Wave.slices_tensor (fun j : Fin M => r h * j.val) _ h0 hp hsl
      simpa only [orbit,mul_div_cancel₀ _ (p_ne h)] using sampled h
    obtain ⟨x,hx,ex⟩ := Wave.onto_amp (sep_full h) ht hp
    have hr : root n.factorial ≠ 0 := by unfold root; exact Complex.ofReal_ne_zero.mpr (by positivity)
    let y : sector (Fin M) n n := ⟨root n.factorial • x,Submodule.smul_mem _ _ hx⟩
    have ey : toWave h n y = F := by
      funext l
      rw [wave_eval]
      simp only [y,map_smul,smul_eq_mul,inv_mul_cancel_left₀ hr,ex]
    refine ⟨y,ey,fun w hw => ?_⟩
    apply Subtype.ext
    apply Wave.injective_amp (sep_full h) w.property y.property
    intro l
    exact mul_left_cancel₀ (inv_ne_zero hr) (congrFun (hw.trans ey.symm) l)
  · rintro ⟨x,rfl,_⟩
    exact toWave_many h he x

lemma restrict_cell (x : sector (Fin M) n n) (l : List (square M h).Cell) :
    toWave h n x (l.map (square M h).posC) = Wave.psi (model h he).U.base x.val l := by
  have eq {m : ℕ} (k : List (square M h).Cell) (y : Space (Fin M) m) :
      Wave.amp (sectionAt (f h)) m (k.map (square M h).posC) y =
        Wave.amp (model h he).U.base m k y := by
    induction k generalizing m with
    | nil => cases m <;> rfl
    | cons a k ih =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [List.map_cons,Wave.amp,Wave.amp,LinearMap.comp_apply,LinearMap.comp_apply]
        exact ih _
  rw [wave_eval,eq]
  rfl

end
end Gap.Torus.Period.Theta
