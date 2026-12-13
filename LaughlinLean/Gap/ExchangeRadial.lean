import Gap.ParityModes
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology
open scoped ComplexConjugate

open scoped InnerProductSpace
open Set
def radiusSq (r : ℝ) := 4/3*r^2
lemma rescale (f : ℝ → ℝ) :
    (∫ s in Ioi 0, f s) = ∫ r in Ioi 0, (8/3*r) * f (radiusSq r) := by
  have hi : InjOn radiusSq (Ioi 0) := by
    intro a ha b hb he
    change 0 < a at ha
    change 0 < b at hb
    unfold radiusSq at he
    nlinarith
  have him : radiusSq '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change 0 < x at hx
      change 0 < radiusSq x
      unfold radiusSq
      positivity
    intro hy
    change 0 < y at hy
    refine ⟨√(3*y/4),show 0 < √(3*y/4) by positivity,?_⟩
    rw [radiusSq,Real.sq_sqrt (by positivity)]
    ring
  have hd (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt radiusSq (8/3*r) (Ioi 0) r := by
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_pow 2 r).const_mul (4/3:ℝ) using 1
    norm_num
    ring
  rw [← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi, him]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  rw [abs_of_pos (by positivity : 0 < 8/3*r),smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def contrast (f : ℂ → E) (s θ : ℝ) :=
  let u := orbit (√(s/2)) θ
  (⟪f (-u),f u⟫_ℂ).re

lemma part_contrast (f : ℂ → E) (s θ : ℝ) :
    ‖part f s 0 θ‖^2 - ‖part f s 1 θ‖^2 = 3 * exp (-s) * contrast f s θ := by
  simp only [part,pow_zero,pow_one,one_smul,neg_smul,← sub_eq_add_neg,norm_smul,
    norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 3 * exp (-s)),norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),
    RCLike.re_to_complex,contrast]
  rw [← inner_conj_symm (f (-_)) (f (orbit _ _)),Complex.conj_re]
  ring

theorem angular_contrast {f : ℂ → E} (hf : Continuous f) (s : ℝ) :
    angularExchange f s = (2*π)⁻¹ * (3 * exp (-s) * ∫ θ in angles, contrast f s θ) := by
  have hi (p) : IntegrableOn (fun θ => ‖part f s p θ‖^2) angles := by
    have hc : Continuous (part f s p) :=
      continuous_const.smul ((hf.comp (orbit_cont _)).add
        (continuous_const.smul (hf.comp (orbit_cont _).neg)))
    exact (((hc.norm.pow 2).continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [angularExchange,← mul_sub,← integral_sub (hi 0) (hi 1)]
  simp only [part_contrast,integral_const_mul]
#print axioms angular_contrast
end
end Gap.Torus.Period
