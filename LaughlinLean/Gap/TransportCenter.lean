import Gap.SinglePlane
import Gap.ChargeThree
import Gap.CenterShift
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace
def relArg (d : ℂ) := (↑(√6:ℝ):ℂ)*(d/3)
def exchangeScale (d : ℂ) : ℝ := 4 * exp (-(4/3)*‖d‖^2)

lemma phase_transport (z d : ℂ) :
    4 * flat z (z+d) * (conj (dress z ^ 2 * dress (z+d)) * (dress (z+d)^2 * dress z)) =
      (exchangeScale d:ℂ) * Complex.exp (-3 * (z+d/3+d/3) * conj (z+d/3)) := by
  simp only [exchangeScale,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.sq_norm,← Complex.mul_conj,
    map_mul,map_pow,show ∀ x, conj (dress x) = dress x from fun x => Complex.conj_ofReal _]
  simp only [dress_eq,flat,← Complex.exp_nat_mul,map_add,map_div₀,map_ofNat]
  simp only [mul_assoc]
  simp only [← Complex.exp_add]
  congr 2
  push_cast
  ring

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))

lemma flat_factor (z d : ℂ) :
    4 * flat z (z+d) * L.pairing x z (z+d) =
      (exchangeScale d:ℂ) * L.bracket x (-(d/3)) (d/3) (d/3) (z+d/3) := by
  rw [pairing,overlap,sectionAt,sectionAt,pair_scalar,pair_scalar,ann_scalar,ann_scalar,
    map_smul,map_smul,smul_smul,smul_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc (conj _),← mul_assoc,mul_comm (dress (z+d)) (dress z^2),
    mul_comm (dress z) (dress (z+d)^2),phase_transport,bracket,raw,raw]
  rw [show z+d/3-2 * -(d/3) = z+d by ring,show z+d/3+ -(d/3) = z by ring,
    show z+d/3+d/3-2*(d/3) = z by ring,show z+d/3+d/3+d/3 = z+d by ring,mul_assoc]

lemma bracket_zero (z d : ℂ) :
    L.bracket x (-(d/3)) (d/3) 0 z =
      ⟪L.rel3 x z (-relArg d),L.rel3 x z (relArg d)⟫_ℂ := by
  have ht : (↑(√6:ℝ):ℂ)⁻¹ * relArg d = d/3 := by
    rw [relArg,inv_mul_cancel_left₀ (by exact_mod_cast (by positivity : (√6:ℝ) ≠ 0))]
  rw [L.rel_raw x _ _ (-(d/3)) (by rw [mul_neg,ht]), L.rel_raw x _ _ _ ht,
    inner_smul_left,inner_smul_right,bracket,add_zero,map_pow,
    show conj (dress z) = dress z from Complex.conj_ofReal _,← mul_assoc]
  congr 1
  rw [dress_eq,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

def exchangeAt (z : P.Cell) (d : ℂ) :=
  (⟪L.rel3 x (P.posC z) (-relArg d),L.rel3 x (P.posC z) (relArg d)⟫_ℂ).re

theorem transport_center (d : Plane) :
    (∫ z, L.flatSingle x (P.point z) (P.point z+d) ∂P.rho) =
      exchangeScale (coord d) * ∫ z, L.exchangeAt x z (coord d) ∂P.rho := by
  let t := coord d / 3
  let F := L.bracket x (-t) t
  have he := P.center_const (L.bracket_cont x (-t) t) (L.bracket_diff x (-t) t)
    (L.bracket_cont x t (-t)) (L.bracket_diff x t (-t)) (L.bracket_period x t (-t))
    (L.bracket_flip x (-t) t) t
  have hc (a : ℂ) : Continuous (F a) := by
    have hcont : Continuous (fun z : ℂ => (a,z)) := continuous_const.prodMk continuous_id
    have hcomp : Continuous ((L.bracket x (-t) t).uncurry ∘ (fun z : ℂ => (a,z))) :=
      (L.bracket_cont x (-t) t).comp hcont
    exact hcomp
  have h := (P.shift_complex (hc t) (L.bracket_period x (-t) t t) t).trans he
  have h₁ : Integrable (fun z => F t (P.posC z+t)) P.rho :=
    cint _ ((hc t).comp (P.posC_cont.add continuous_const))
  have h₂ : Integrable (fun z => F 0 (P.posC z)) P.rho := cint _ ((hc 0).comp P.posC_cont)
  have hr := (integral_re h₁).trans ((congrArg (fun v : ℂ => v.re) h).trans (integral_re h₂).symm)
  simp only [F,t,RCLike.re_to_complex,bracket_zero] at hr
  simp only [flatSingle,map_add,flat_factor,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,integral_const_mul,exchangeAt,posC]
  exact congrArg (fun v => exchangeScale (coord d) * v) hr
#print axioms transport_center
end Landau
end
end Gap.Torus.Period
