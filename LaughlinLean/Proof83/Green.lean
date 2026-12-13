import Proof83.Boundary
import Mathlib.Analysis.Complex.CauchyIntegral
namespace Gap.Torus.Period.Kinetic
noncomputable section
open Complex MeasureTheory Set
open scoped ComplexConjugate
local notation "ii" => Complex.I

variable (P : Period) (z : ℂ)
def box (f : ℂ → ℂ) : ℂ :=
  ∫ x : ℝ in z.re..z.re+P.p, ∫ y : ℝ in z.im..z.im+P.p, f (x + y*ii)

lemma box_mul (a : ℂ) (f : ℂ → ℂ) :
    box P z (fun t => a * f t) = a * box P z f := by
  simp only [box,intervalIntegral.integral_const_mul]

lemma inner_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Continuous f) :
    Continuous (fun x : ℝ => ∫ y : ℝ in z.im..z.im+P.p, f (x + y*ii)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1:ℂ) + p.2*ii)

variable {f g : ℂ → ℂ}

lemma box_add (hf : Continuous f) (hg : Continuous g) :
    box P z (fun t => f t + g t) = box P z f + box P z g := by
  have e (x : ℝ) : (∫ y : ℝ in z.im..z.im+P.p, f (x+y*ii)+g (x+y*ii)) =
      (∫ y : ℝ in z.im..z.im+P.p, f (x+y*ii)) + ∫ y : ℝ in z.im..z.im+P.p, g (x+y*ii) := by
    have hc : Continuous (fun y : ℝ => (x:ℂ)+y*ii) := by fun_prop
    exact intervalIntegral.integral_add ((hf.comp hc).intervalIntegrable _ _)
      ((hg.comp hc).intervalIntegrable _ _)
  unfold box
  simp_rw [e]
  exact intervalIntegral.integral_add ((inner_cont P z hf).intervalIntegrable _ _)
    ((inner_cont P z hg).intervalIntegrable _ _)

def mass (f : ℂ → ℂ) : ℝ :=
  ∫ x : ℝ in z.re..z.re+P.p, ∫ y : ℝ in z.im..z.im+P.p, ‖f (x+y*ii)‖^2

lemma mass_eq (f : ℂ → ℂ) : box P z (pairing f f) = ↑(mass P z f) := by
  simp only [box,mass,pairing,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    intervalIntegral.integral_ofReal]

lemma mass_nonneg (f : ℂ → ℂ) : 0 ≤ mass P z f := by
  apply intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right P.pos.le)
  intro x
  exact intervalIntegral.integral_nonneg_of_forall (le_add_of_nonneg_right P.pos.le)
    (fun _ => sq_nonneg _)

lemma mass_pos (hf : Continuous f) (hne : f z ≠ 0) : 0 < mass P z f := by
  have hp (a : ℝ) : a < a+P.p := lt_add_of_pos_right _ P.pos
  apply intervalIntegral.integral_pos (hp _) (inner_cont P z (hf.norm.pow 2)).continuousOn
  · intro x _
    exact intervalIntegral.integral_nonneg_of_forall (hp _).le (fun _ => sq_nonneg _)
  refine ⟨z.re,left_mem_Icc.mpr (hp _).le,?_⟩
  apply intervalIntegral.integral_pos (hp _) (by fun_prop) (fun _ _ => sq_nonneg _)
  exact ⟨z.im,left_mem_Icc.mpr (hp _).le,by rw [Complex.re_add_im]; exact pow_pos (norm_pos_iff.mpr hne) _⟩

lemma vecX : P.vec (1,0) = (P.p:ℂ) := by
  simp [vec,coord,step,Complex.equivRealProdCLM_symm_apply]
lemma vecY : P.vec (0,1) = (P.p:ℂ)*ii := by
  simp [vec,coord,step,Complex.equivRealProdCLM_symm_apply]

/-- Green's formula on each translated square. Both opposite pairs of
boundary integrals cancel for an ordinary periodic product. -/
theorem boundary_cancel (hf : ContDiff ℝ 1 f)
    (ht : ∀ k t, f (t+P.vec k) = f t) : box P z (dbar2 f) = 0 := by
  have hx (y : ℝ) : f (↑(z.re+P.p)+y*ii) = f (z.re+y*ii) := by
    rw [ofReal_add,add_right_comm,← vecX,ht]
  have hy (x : ℝ) : f (x+↑(z.im+P.p)*ii) = f (x+z.im*ii) := by
    rw [ofReal_add,add_mul,← add_assoc,← vecY,ht]
  have hd := hf.continuous_fderiv le_rfl
  have hc : Continuous (fun t => ii • fderiv ℝ f t 1 - fderiv ℝ f t ii) :=
    ((hd.clm_apply continuous_const).const_smul ii).sub (hd.clm_apply continuous_const)
  have eq := Complex.integral_boundary_rect_of_differentiableOn_real f z
    ⟨z.re+P.p,z.im+P.p⟩ (hf.differentiable le_rfl).differentiableOn
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc))
  have hh (t : ℂ) : ii • fderiv ℝ f t 1 - fderiv ℝ f t ii = ii * dbar2 f t := by
    rw [smul_eq_mul,dbar2,mul_add,← mul_assoc,I_mul_I,neg_one_mul,sub_eq_add_neg]
  simp only [hx,hy,sub_self,zero_add,hh,intervalIntegral.integral_const_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left Complex.I_ne_zero

variable {P} {B : P.Boundary}

lemma lap_cont (hf : ContDiff ℝ 2 f) : Continuous (lap f) := by
  have hc (u : ℂ) : Continuous (cov u (cov u f)) :=
    (((cov_smooth hf u).continuous_fderiv le_rfl).clm_apply continuous_const).add
      ((pot_diff u).continuous.mul (cov_smooth hf u).continuous)
  exact ((hc 1).add (hc ii)).neg

lemma pairing_cont (hf : Continuous f) (hg : Continuous g) : Continuous (pairing f g) :=
  hf.mul (conjCLE.continuous.comp hg)

theorem green_identity (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (tf : Twisted B f) (tg : Twisted B g) :
    box P z (pairing f (lap g)) =
    box P z (pairing (lowerOp f) (lowerOp g)) + 2 * box P z (pairing f g) := by
  have h := boundary_cancel P z
    (pairing_smooth (hf.of_le (by norm_num)) (lower_smooth hg))
    (periodic_pair tf (tg.lower (hg.differentiable (by norm_num))))
  have h1 := pairing_cont (lower_smooth hf).continuous (lower_smooth hg).continuous
  have h2 := (continuous_const (y := (2:ℂ))).mul (pairing_cont hf.continuous hg.continuous)
  have h3 := (continuous_const (y := (-1:ℂ))).mul (pairing_cont hf.continuous (lap_cont hg))
  have e : dbar2 (pairing f (lowerOp g)) = fun t =>
      (pairing (lowerOp f) (lowerOp g) t + 2 * pairing f g t) + (-1) * pairing f (lap g) t := by
    funext t
    rw [pairing_lap hf hg,neg_one_mul,sub_eq_add_neg]
  rw [e,box_add P z (h1.add h2) h3,box_add P z h1 h2,box_mul,box_mul,neg_one_mul] at h
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm
end
end Gap.Torus.Period.Kinetic
