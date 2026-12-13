import Extension.Factors
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-! The center-of-mass space from v8, with no assumption of a Fourier expansion. -/
namespace Gap.Laughlin
noncomputable section
open Real Complex
local notation "E" => Complex.exp

def mode (k : ℤ) (z : ℂ) := E (2 * π * I * (-k : ℤ) * z)
def coeff (D : ℂ → ℂ) (k : ℤ) := ∫ x in (0:ℝ)..1, mode k x * D x

variable {D : ℂ → ℂ}

lemma mode_h (k : ℤ) (z : ℂ) : mode k (z+1) = mode k z := by
  unfold mode
  rw [mul_add,mul_one,Complex.exp_add,mul_comm (2 * (π:ℂ) * I) ((-k:ℤ):ℂ),
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma shift_integral (hd : LevelTwo D) (k : ℤ) (t : ℝ) :
    coeff D k = ∫ x in (0:ℝ)..1, mode k (x+t*I) * D (x+t*I) := by
  let f := fun z : ℂ => mode k z * D z
  have hf : Differentiable ℂ f := by
    exact Differentiable.mul (by unfold mode; fun_prop) hd.diff
  have hp (y : ℝ) : f (1+y*I) = f (y*I) := by
    dsimp [f]
    rw [add_comm,mode_h,hd.hor]
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0
    (1 + t*I) hf.differentiableOn
  simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,Complex.ofReal_one,
    mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add,hp,add_sub_cancel_right] at e
  exact sub_eq_zero.mp e

theorem coeff_step (hd : LevelTwo D) (k : ℤ) :
    coeff D (k+2) = E (-(2*π : ℂ)*(k+1)) * coeff D k := by
  have h (x : ℝ) : mode k (x+(1:ℝ)*I) * D (x+(1:ℝ)*I) =
      E (2 * π * (k+1:ℂ)) * (mode (k+2) x * D x) := by
    rw [Complex.ofReal_one,one_mul,hd.vert,mode,mode,← mul_assoc,← mul_assoc,
      ← Complex.exp_add,← Complex.exp_add]
    unfold A
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have ht := shift_integral hd k 1
  simp_rw [h] at ht
  rw [intervalIntegral.integral_const_mul] at ht
  rw [neg_mul,Complex.exp_neg,ht,inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  rfl

lemma all_coeff_zero (hd : LevelTwo D) (h0 : coeff D 0 = 0) (h1 : coeff D 1 = 0) :
    ∀ k, coeff D k = 0 := by
  have step (k : ℤ) : coeff D (k+2) = 0 ↔ coeff D k = 0 := by
    rw [coeff_step hd,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  have chain (a : ℤ) (ha : coeff D a = 0) (m : ℤ) : coeff D (a+2*m) = 0 := by
    induction m using Int.induction_on with
    | hz => simpa using ha
    | hp i ih => rw [show a+2*((i:ℤ)+1) = a+2*i+2 by ring,step]; exact ih
    | hn i ih =>
      apply (step _).mp
      rw [show a+2*(-(i:ℤ)-1)+2 = a+2*(-(i:ℤ)) by ring]
      exact ih
  intro k
  rcases show k = 0+2*(k/2) ∨ k = 1+2*(k/2) by omega with e|e
  · rw [e]; exact chain 0 h0 _
  · rw [e]; exact chain 1 h1 _

theorem center_zero (hd : LevelTwo D) (h0 : coeff D 0 = 0) (h1 : coeff D 1 = 0) :
    D = 0 := by
  funext z
  let g := fun x : ℝ => D (x + z.im*I)
  have hp : Function.Periodic g 1 := by
    intro x
    simp only [g,Complex.ofReal_add,Complex.ofReal_one,add_right_comm (x:ℂ) 1,hd.hor]
  have hg : Continuous g := hd.diff.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x:ℂ)+z.im*I)
  let F : C(AddCircle (1:ℝ), ℂ) := ⟨hp.lift,hg.quotient_lift _⟩
  have eval (x : ℝ) : F x = g x := hp.lift_coe x
  have zero : fourierCoeff F = 0 := by
    funext k
    rw [fourierCoeff_eq_intervalIntegral _ _ 0,div_one,one_smul,zero_add]
    simp only [fourier_coe_apply,Complex.ofReal_one,div_one,smul_eq_mul,eval,Pi.zero_apply]
    have a := shift_integral hd k z.im
    have e (x : ℝ) : mode k (x+z.im*I) * D (x+z.im*I) =
        mode k (z.im*I) * (mode k x * g x) := by
      unfold mode g
      rw [mul_add,Complex.exp_add,mul_comm (E _) (E _),mul_assoc]
    simp_rw [e] at a
    rw [intervalIntegral.integral_const_mul,all_coeff_zero hd h0 h1] at a
    exact (mul_eq_zero.mp a.symm).resolve_left (Complex.exp_ne_zero _)
  have hs : Summable (fourierCoeff F) := by rw [zero]; exact summable_zero
  have ha := (has_pointwise_sum_fourier_series_of_summable hs (z.re : AddCircle (1:ℝ))).tsum_eq
  simp only [zero,Pi.zero_apply,zero_smul,tsum_zero,eval,g,Complex.re_add_im] at ha
  exact ha.symm

def centerSpace : Submodule ℂ (ℂ → ℂ) where
  carrier := {D | LevelTwo D}
  zero_mem' := ⟨differentiable_const _,fun _ => rfl,fun _ => (mul_zero _).symm⟩
  add_mem' := by
    intro f g (hf : LevelTwo f) (hg : LevelTwo g)
    exact ⟨hf.diff.add hg.diff,fun z => by simp only [Pi.add_apply,hf.hor,hg.hor],
      fun z => by simp only [Pi.add_apply,hf.vert,hg.vert,mul_add]⟩
  smul_mem' := by
    intro a f (hf : LevelTwo f)
    exact ⟨(differentiable_const a).mul hf.diff,fun z => by simp only [Pi.smul_apply,hf.hor],
      fun z => by simp only [Pi.smul_apply,smul_eq_mul,hf.vert,mul_left_comm a]⟩

lemma mode_int (k : ℤ) (f : centerSpace) :
    IntervalIntegrable (fun x : ℝ => mode k x * f.val x) MeasureTheory.volume 0 1 := by
  have hf : LevelTwo f.val := f.property
  exact Continuous.intervalIntegrable (Continuous.mul (by unfold mode; fun_prop)
    (hf.diff.continuous.comp Complex.continuous_ofReal)) _ _

def moment (k : ℤ) : centerSpace →ₗ[ℂ] ℂ where
  toFun f := coeff f.val k
  map_add' f g := by
    simp only [coeff,Submodule.coe_add,Pi.add_apply,mul_add]
    exact intervalIntegral.integral_add (mode_int k f) (mode_int k g)
  map_smul' a f := by
    simp only [coeff,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm (mode k _) a]
    exact intervalIntegral.integral_const_mul _ _

def initialPair := (moment 0).prod (moment 1)

theorem initialPair_injective : Function.Injective initialPair := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  exact Subtype.ext (center_zero f.property (congrArg Prod.fst hf) (congrArg Prod.snd hf))

instance center_finite : Module.Finite ℂ centerSpace :=
  Module.Finite.of_injective initialPair initialPair_injective

theorem center_finrank : Module.finrank ℂ centerSpace = 2 := by
  apply le_antisymm
  · simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective initialPair_injective
  let x : centerSpace := ⟨C,C_law⟩
  let y : centerSpace := ⟨R,R_law⟩
  have hy : y ≠ 0 := by
    intro e
    exact R_ne (congrFun (congrArg Subtype.val e) c)
  have hx (a : ℂ) : a • y ≠ x := by
    intro e
    have he : a * R 0 = C 0 := congrFun (congrArg Subtype.val e) 0
    rw [R_zero,mul_zero] at he
    exact C_ne he.symm
  have hi : LinearIndependent ℂ ![x,y] := linearIndependent_fin2.mpr ⟨hy,hx⟩
  simpa using hi.fintype_card_le_finrank

end
end Gap.Laughlin
