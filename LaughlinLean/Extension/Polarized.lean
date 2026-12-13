import Extension.Equivalence
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Polarization with the first argument conjugate-linear. The wave operator
is characterized solely by the two forms, without a Fock-space definition. -/
namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock
open scoped InnerProductSpace ComplexConjugate
variable {M n : ℕ} (h : 32 ≤ M) (he : Even M)

def polarForm (q : (List ℂ → ℂ) → ℝ) (F G : List ℂ → ℂ) : ℂ :=
  ((q (F + G) : ℂ) - q (F - G) - Complex.I * q (F + Complex.I • G)
    + Complex.I * q (F - Complex.I • G)) / 4

section
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {V : Submodule ℂ Z}
  (U : V →ₗ[ℂ] (List ℂ → ℂ)) (q : (List ℂ → ℂ) → ℝ)

private lemma pull_norm (hn : ∀ x, q (U x) = ‖x‖^2) (x y : V) :
    polarForm q (U x) (U y) = ⟪x,y⟫_ℂ := by
  have hxy := inner_map_polarization' (LinearMap.id : V →ₗ[ℂ] V) x y
  simp only [LinearMap.id_apply,inner_self_eq_norm_sq_to_K] at hxy
  rw [hxy]
  simp only [polarForm,← map_smul,← map_add,← map_sub,hn,Complex.ofReal_pow]
  rfl

private lemma pull_contact (A : V →ₗ[ℂ] V) (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (ha : ∀ x, (⟪x,A x⟫_ℂ).re = 2 * q (U x)) (x y : V) :
    ⟪x,A y⟫_ℂ = 2 * polarForm q (U x) (U y) := by
  have hd (v : V) : ⟪A v,v⟫_ℂ = 2 * (q (U v) : ℂ) := by
    have hr := Complex.conj_eq_iff_re.mp ((inner_conj_symm (𝕜 := ℂ) (A v) v).trans (hs v v))
    rw [hs,← hr,ha]
    push_cast
    rfl
  rw [← hs,inner_map_polarization']
  simp only [polarForm,← map_smul,← map_add,← map_sub,hd]
  ring

private lemma unique_image (a b : V) (eq : ∀ y : V, ⟪y,a⟫_ℂ = 2 * ⟪y,b⟫_ℂ) :
    b = (2:ℂ)⁻¹ • a := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_smul_right,eq]
  ring

private lemma image_inner (y a : V) (c : ℂ) (eq : ⟪y,a⟫_ℂ = 2 * c) :
    ⟪y,(2:ℂ)⁻¹ • a⟫_ℂ = c := by
  rw [inner_smul_right,eq]
  ring
end

set_option maxHeartbeats 400000
include he in
lemma norm_polar (x y : sector (Fin M) n n) :
    polarForm (normForm h n) (toWave h n x) (toWave h n y) = ⟪x,y⟫_ℂ :=
  pull_norm _ _ (unitary_norm h he) x y

theorem contact_matrix (x y : sector (Fin M) (n+2) (n+2)) :
    ⟪x,restricted h he n y⟫_ℂ =
      2 * polarForm (unorderedForm h n) (toWave h (n+2) x) (toWave h (n+2) y) :=
  pull_contact _ _ (restricted h he n)
    (fun v w => hamiltonian_symmetric (ρ := (square M h).rho) (model h he).U.base v.val w.val)
    (strict_contact h he) x y

def Represents (n : ℕ) (F G : List ℂ → ℂ) : Prop :=
  Many h (n+2) G ∧ ∀ P, Many h (n+2) P →
    polarForm (normForm h (n+2)) P G = polarForm (unorderedForm h n) P F

theorem operator_iff (x : sector (Fin M) (n+2) (n+2)) (G : List ℂ → ℂ) :
    Represents h n (toWave h (n+2) x) G ↔
      G = toWave h (n+2) ((2:ℂ)⁻¹ • restricted h he n x) := by
  have eq (y : sector (Fin M) (n+2) (n+2)) :
      ⟪y,(2:ℂ)⁻¹ • restricted h he n x⟫_ℂ =
        polarForm (unorderedForm h n) (toWave h (n+2) y) (toWave h (n+2) x) := by
    exact image_inner _ _ _ (contact_matrix h he y x)
  constructor
  · rintro ⟨hg,hp⟩
    obtain ⟨z,rfl,_⟩ := (unitary_iff h he G).mp hg
    apply congrArg (toWave h (n+2))
    apply unique_image
    intro y
    rw [contact_matrix h he,← norm_polar h he,hp _ (toWave_many h he y)]
  · rintro rfl
    refine ⟨toWave_many h he _,fun P hP => ?_⟩
    obtain ⟨y,rfl,_⟩ := (unitary_iff h he P).mp hP
    rw [norm_polar h he,eq]

include he in
theorem operator_unique {F : List ℂ → ℂ} (hf : Many h (n+2) F) :
    ∃! G, Represents h n F G := by
  obtain ⟨x,rfl,_⟩ := (unitary_iff h he F).mp hf
  exact ⟨_,(operator_iff h he x _).mpr rfl,fun G => (operator_iff h he x G).mp⟩

theorem wave_zero_iff (x : sector (Fin M) (n+2) (n+2)) :
    restricted h he n x = 0 ↔ ∀ z l, toWave h (n+2) x (z::z::l) = 0 := by
  have e (l : List ℂ) : Wave.amp (orbit h) (n+2) l x.val =
      Wave.amp (sectionAt (f h)) (n+2) (l.map (fun z => p h*z)) x.val := by
    suffices ∀ (m : ℕ) (l : List ℂ) (v : Space (Fin M) m), Wave.amp (orbit h) m l v =
      Wave.amp (sectionAt (f h)) m (l.map (fun z => p h*z)) v from this _ _ _
    intro m l
    induction l generalizing m with
    | nil => cases m <;> intro v <;> rfl
    | cons a l ih =>
      cases m with
      | zero => intro v; rfl
      | succ m => intro v; exact ih m (annihilate m (orbit h a) v)
  have hr : root (n+2).factorial ≠ 0 := by unfold root; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [kernel_iff_collision h he]
  simp only [e,List.map_cons,wave_eval,mul_eq_zero,inv_eq_zero,hr,false_or]
  constructor
  · intro ht z l
    have q := ht (z/p h) (l.map (fun a => a/p h))
    simpa [List.map_map,Function.comp_def,mul_div_cancel₀ _ (p_ne h)] using q
  · exact fun ht z l => ht _ _
end
end Gap.Torus.Period.Theta
