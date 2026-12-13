import Proof83.Square
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Real MeasureTheory Gap.Fock Theta

variable {M n : ℕ} {d : ℝ} {F : List ℂ → ℂ}
variable (h : 32 ≤ M) (he : Even M)

lemma sect_cont : Continuous (sectionAt (Theta.f h)) := by
  unfold sectionAt dress
  exact Continuous.smul (by fun_prop) (entire h).continuous

lemma amp_cell (l : List (square M h).Cell) (x : Space (Fin M) n) :
    Wave.amp (sectionAt (Theta.f h)) n (l.map (square M h).posC) x =
      Wave.amp (model h he).U.base n l x := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.map_cons,Wave.amp,Wave.amp,LinearMap.comp_apply,LinearMap.comp_apply]
      exact ih _

include he in
lemma amp_norm (c : ℂ) (x : Space (Fin M) n) (hx : x ∈ sector (Fin M) n n) :
    normForm h n (fun l => c * Wave.amp (sectionAt (Theta.f h)) n l x) =
      ‖c‖^2 * ((n.factorial:ℝ) * ‖x‖^2) := by
  simp only [normForm,amp_cell h he,Wave.mass_smul,Wave.amp_mass _ _ (on_cell h he) x hx]

include he in
lemma one_cont (x : sector (Fin M) (n+1) (n+1)) :
    Continuous (fun z => normForm h n (fun l => toWave h _ x (z::l))) := by
  let u := sectionAt (Theta.f h)
  let c := (root (n+1).factorial)⁻¹
  have eq (z : ℂ) : normForm h n (fun l => toWave h _ x (z::l)) =
      ‖c‖^2 * ((n.factorial:ℝ) * ‖annihilate n (u z) x.val‖^2) :=
    amp_norm h he c _ (ann_sector (u z) x.property)
  simp_rw [eq]
  exact continuous_const.mul (continuous_const.mul
    ((cont_ann (sect_cont h) (continuous_const (y := x.val))).norm.pow _))

include he in
lemma two_cont (x : sector (Fin M) (n+2) (n+2)) :
    Continuous (fun z => normForm h n (fun l => toWave h _ x (z::z::l))) := by
  let u := sectionAt (Theta.f h)
  let c := (root (n+2).factorial)⁻¹
  have eq (z : ℂ) : normForm h n (fun l => toWave h _ x (z::z::l)) =
      ‖c‖^2 * ((n.factorial:ℝ) * ‖pair n (u z) x.val‖^2) :=
    amp_norm h he c _ (ann_sector (u z) (ann_sector (u z) x.property))
  simp_rw [eq]
  exact continuous_const.mul (continuous_const.mul
    ((cont_pair (sect_cont h) (continuous_const (y := x.val))).norm.pow _))

lemma unit_norm {c : ℂ} (hc : ‖c‖ = 1) (F : List ℂ → ℂ) :
    normForm h n (fun l => c * F l) = normForm h n F := by
  unfold normForm
  rw [Wave.mass_smul,hc,one_pow,one_mul]

lemma one_period (hf : many d (n+1) F) (j z) :
    normForm h n (fun l => F ((z+shift d j)::l)) = normForm h n (fun l => F (z::l)) := by
  simp_rw [hf.translate]
  exact unit_norm h (phase_norm _ _) _

lemma two_period (hf : many d (n+2) F) (j z) :
    normForm h n (fun l => F ((z+shift d j)::(z+shift d j)::l)) =
    normForm h n (fun l => F (z::z::l)) := by
  simp_rw [hf.twice]
  exact unit_norm h (by rw [norm_pow,phase_norm,one_pow]) _

variable {k : ℕ} (hp : (square M h).p = k*d)
include he hp

lemma on_cover (hf : many d n F) : ∃! x, toWave h n x = F :=
  (unitary_iff h he F).mp ((magnetic_many_iff h _ _).mp ((many_iff h hp).mp hf).1)

theorem tile_norm (hf : many d n F) :
    normForm h n F = ((k:ℝ)^2)^n * normD d n F := by
  unfold normD
  induction n generalizing F with
  | zero => simp [normForm,Wave.mass,massD]
  | succ n ih =>
    obtain ⟨x,rfl,_⟩ := on_cover h he hp hf
    have eq := periods hp (one_cont h he x) (one_period h hf)
    change (∫ t, normForm h n (fun l => toWave h _ x ((square M h).posC t :: l))
      ∂(square M h).rho) = _
    rw [eq]
    simp_rw [fun z => ih (hf.tail z)]
    rw [avg_smul,massD,pow_succ]
    ring

theorem tile_contact (hf : many d (n+2) F) :
    unorderedForm h n F = ((k:ℝ)^2)^(n+1) * contactD d n F := by
  obtain ⟨x,rfl,_⟩ := on_cover h he hp hf
  have eq := periods hp (two_cont h he x) (two_period h hf)
  rw [unorderedForm,eq]
  simp_rw [fun z => tile_norm h he hp ((hf.tail z).tail z)]
  rw [avg_smul,contactD,pow_succ]
  unfold normD
  ring
end
end Gap.Torus.Period.FiniteSquare
