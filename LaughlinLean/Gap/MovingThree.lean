import Gap.Transport
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace

lemma move_scale (z d : ℂ) :
    ‖dress z * Complex.exp (-d*conj z) * dress z^2‖^2 =
      exp (‖d‖^2/3) * ‖dress (z+d/3)^3‖^2 := by
  simp only [norm_pow,norm_mul,dress,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.conj_re,
    Complex.conj_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  congr 1
  push_cast
  ring

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))

def moving (z d : ℂ) :=
  annihilate (n+2) (germ L.f z d) (pair (n+3) (sectionAt L.f z) x)

lemma moving_cont : Continuous (L.moving x).uncurry := by
  have ha := L.section_cont.comp (continuous_fst (X := ℂ) (Y := ℂ))
  exact cont_ann (germ_cont L.entire.continuous) (cont_pair ha continuous_const)

lemma moving_eq (z d : ℂ) :
    ‖L.moving x z d‖^2 = exp (‖d‖^2/3) * ‖L.rel3 x (z+d/3) (-relArg d)‖^2 := by
  have ht : (↑(√6:ℝ):ℂ)⁻¹ * (-relArg d) = -(d/3) := by
    rw [mul_neg,relArg,inv_mul_cancel_left₀ (by exact_mod_cast (by positivity : (√6:ℝ) ≠ 0))]
  rw [L.rel_raw x _ _ _ ht,raw,show z+d/3-2 * -(d/3) = z+d by ring,add_neg_cancel_right,
    moving,germ,sectionAt,pair_scalar,ann_scalar,map_smul,smul_smul,norm_smul,norm_smul,
    mul_pow,mul_pow,move_scale,mul_assoc]

lemma rel_norm (z d : ℂ) :
    ⟪L.rel3 x z d,L.rel3 x z d⟫_ℂ =
      L.bracket x ((↑(√6:ℝ):ℂ)⁻¹*d) ((↑(√6:ℝ):ℂ)⁻¹*d) 0 z := by
  rw [L.rel_raw x z d _ rfl,inner_smul_left,inner_smul_right,
    bracket,add_zero,map_pow,show conj (dress z) = dress z from Complex.conj_ofReal _,← mul_assoc]
  congr 1
  rw [dress_eq,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma moving_int (d : ℂ) :
    (∫ z, ‖L.moving x (P.posC z) d‖^2 ∂P.rho) = exp (‖d‖^2/3) *
      ∫ z, ‖L.rel3 x (P.posC z) (-relArg d)‖^2 ∂P.rho := by
  let t := (↑(√6:ℝ):ℂ)⁻¹*(-relArg d)
  have hc : Continuous (L.bracket x t t 0) := by
    have h := (L.bracket_cont x t t).comp
      (show Continuous (fun z : ℂ => ((0:ℂ),z)) from continuous_const.prodMk continuous_id)
    exact h
  have h := P.shift_complex hc (L.bracket_period x t t 0) (d/3)
  have h₁ : Integrable (fun z => L.bracket x t t 0 (P.posC z+d/3)) P.rho :=
    cint _ (hc.comp (P.posC_cont.add continuous_const))
  have h₂ : Integrable (fun z => L.bracket x t t 0 (P.posC z)) P.rho :=
    cint _ (hc.comp P.posC_cont)
  have hr := (integral_re h₁).trans ((congrArg (fun v : ℂ => v.re) h).trans (integral_re h₂).symm)
  simp only [moving_eq,integral_const_mul]
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ) (L.rel3 x _ _),rel_norm]
  exact congrArg (exp (‖d‖^2/3) * ·) hr
#print axioms moving_int
end Landau
end
end Gap.Torus.Period
