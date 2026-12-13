import Gap.Sector

/-! First quantization with the factorial kept outside the raw amplitude.
Lists have value zero off the indicated particle number. -/
namespace Gap.Fock.Wave
noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {β Z : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

def vacuum (β : Type*) [Fintype β] : Config β 0 := ⟨fun _ => 0,by simp⟩
omit [DecidableEq β] in
lemma vac_eq (v : Config β 0) : v = vacuum β := by
  apply Subtype.ext
  funext i
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans v.property)

lemma number (x : Space β (n+1)) (hx : x ∈ sector β (n+1) (n+1)) :
    ∑ i, raise n i (lower n i x) = ((n+1:ℕ):ℂ) • x := by
  apply PiLp.ext
  intro v
  have ha (f : β → Space β (n+1)) : (∑ i, f i) v = ∑ i, f i v :=
    map_sum (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ => ℂ) v) f univ
  simp only [ha,diag_number,← sum_mul,← Nat.cast_sum,PiLp.smul_apply,smul_eq_mul]
  by_cases hv : ∑ i, v.val i = n+1
  · rw [hv]
  · rw [hx v hv,mul_zero,mul_zero]

variable (u : Z → β → ℂ)
def amp : (m : ℕ) → List Z → Space β m →ₗ[ℂ] ℂ
  | 0, [] => PiLp.projₗ _ _ (vacuum β)
  | 0, _::_ => 0
  | _+1, [] => 0
  | m+1, z::l => (amp m l).comp (annihilate m (u z))

lemma cons (z : Z) (l : List Z) (x : Space β (n+1)) :
    amp u (n+1) (z::l) x = ∑ i, u z i * amp u n l (lower n i x) := by
  rw [amp,LinearMap.comp_apply,annihilate_eval,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem perm {l k : List Z} (h : l.Perm k) (x : Space β n) :
    amp u n l x = amp u n k x := by
  induction h generalizing n with
  | nil => rfl
  | cons z _ ih =>
    cases n with
    | zero => simp [amp]
    | succ m => rw [amp,amp,LinearMap.comp_apply,LinearMap.comp_apply,ih]
  | swap z w l =>
    match n with
    | 0 => simp [amp]
    | 1 => simp [amp]
    | m+2 => simp only [amp,LinearMap.comp_apply,mixed_comm (u w) (u z)]
  | trans _ _ ih ik => exact (ih x).trans (ik x)

variable [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  (ρ : Measure Z) [IsFiniteMeasure ρ] (U : C(Z,β → ℂ))

def ON : Prop := ∀ i j, (∫ z, conj (U z i) * U z j ∂ρ) = if i = j then 1 else 0

theorem resolution (ho : ON ρ U) (x : Space β (n+1)) (hx : x ∈ sector β (n+1) (n+1)) :
    (∫ z, create n (U z) (annihilate n (U z) x) ∂ρ) = ((n+1:ℕ):ℂ) • x := by
  have hc (i : β) := (continuous_apply i).comp U.continuous
  have hi (i j : β) : Integrable (fun z =>
      (conj (U z i) * U z j) • raise n i (lower n j x)) ρ :=
    cint _ (((Complex.continuous_conj.comp (hc i)).mul (hc j)).smul continuous_const)
  rw [← number x hx]
  simp only [create_eval]
  simp only [annihilate_eval,map_sum,map_smul,smul_sum,smul_smul]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => hi i j]
  unfold ON at ho
  simp [integral_smul_const,ho]

theorem one_body (ho : ON ρ U) (x : Space β (n+1)) (hx : x ∈ sector β (n+1) (n+1)) :
    (∫ z, ‖annihilate n (U z) x‖^2 ∂ρ) = ((n+1:ℕ):ℝ) * ‖x‖^2 := by
  have hi := cint ρ (cont_create U.continuous (cont_ann U.continuous (continuous_const (y := x))))
  have ht := (test x).integral_comp_comm hi
  rw [resolution ρ U ho x hx] at ht
  simp only [test_apply,mixed_adjoint',inner_self_eq_norm_sq,inner_smul_right] at ht
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul] at ht
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq] at ht
  exact ht

def mass : ℕ → (List Z → ℂ) → ℝ
  | 0, F => ‖F []‖^2
  | m+1, F => ∫ z, mass m (fun l => F (z::l)) ∂ρ

omit [MetricSpace Z] [CompactSpace Z] [OpensMeasurableSpace Z] [IsFiniteMeasure ρ] in
lemma mass_smul (c : ℂ) (F : List Z → ℂ) :
    mass ρ n (fun l => c * F l) = ‖c‖^2 * mass ρ n F := by
  induction n generalizing F with
  | zero => simp [mass,norm_mul,mul_pow]
  | succ m ih =>
    rw [mass,mass,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => ih (fun l => F (z::l)))

theorem amp_mass (ho : ON ρ U) (x : Space β n) (hx : x ∈ sector β n n) :
    mass ρ n (fun l => amp U n l x) = n.factorial * ‖x‖^2 := by
  induction n with
  | zero =>
    have hv : ‖x‖^2 = ‖x (vacuum β)‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact sum_eq_single_of_mem (vacuum β) (mem_univ _) fun v _ hv => (hv (vac_eq v)).elim
    simp [mass,amp,hv]
  | succ m ih =>
    rw [mass]
    simp only [amp,LinearMap.comp_apply]
    have hr (z : Z) := ih _ (ann_sector (U z) hx)
    simp only [hr, integral_const_mul,one_body ρ U ho x hx,Nat.factorial_succ,Nat.cast_mul]
    ring

def psi (x : Space β n) (l : List Z) := (root n.factorial)⁻¹ * amp U n l x
lemma root_inv (k : ℕ) : ‖(root k.factorial)⁻¹‖^2 = (k.factorial:ℝ)⁻¹ := by
  rw [norm_inv,inv_pow,← norm_pow,root_sq,Complex.norm_natCast]

theorem isometry (ho : ON ρ U) (x : Space β n) (hx : x ∈ sector β n n) :
    mass ρ n (psi U x) = ‖x‖^2 := by
  unfold psi
  rw [mass_smul,root_inv,amp_mass ρ U ho x hx,inv_mul_cancel_left₀ (by positivity)]

theorem contact_form (ho : ON ρ U) (x : Space β (n+2)) (hx : x ∈ sector β (n+2) (n+2)) :
    test x (hamiltonian ρ U n x) =
    ((n:ℝ)+2)*(n+1) * ∫ z, mass ρ n (fun l => psi U x (z::z::l)) ∂ρ := by
  rw [energy,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change _ = _ * mass ρ n (fun l => (root (n+2).factorial)⁻¹ *
    amp U n l (pair n (U z) x))
  rw [mass_smul,root_inv,amp_mass ρ U ho (pair n (U z) x) (ann_sector _ (ann_sector _ hx)),
    Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

end
end Gap.Fock.Wave
