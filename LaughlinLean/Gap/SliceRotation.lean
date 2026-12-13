import Gap.TripleSlice
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

def rc (a : ℂ) := (2*a+1) / (↑(√3:ℝ):ℂ)
def rr (a : ℂ) := (↑(√6:ℝ):ℂ) * ((a-1)/3)
lemma rc_norm (a) : ‖rc a‖^2 = ‖2*a+1‖^2 / 3 := by
  rw [rc,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
lemma rot_norm (a) : ‖rr a‖^2 + ‖rc a‖^2 = 1 + 2*‖a‖^2 := by
  rw [rc_norm,rr,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,div_pow,sq_abs, Real.sq_sqrt (by norm_num)]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,
    Complex.im_ofNat]
  ring

lemma slice_factor (z u d : ℂ) :
    (dress z * Complex.exp (-u*conj z))^2 * (dress z * Complex.exp (-d*conj z)) =
    dress z * Complex.exp (-(2*u+d)*conj z) * dress z^2 := by
  rw [mul_pow,← Complex.exp_nat_mul,mul_mul_mul_comm,← Complex.exp_add]
  rw [show (↑(2:ℕ):ℂ)*(-u*conj z)+ -d*conj z = -(2*u+d)*conj z by push_cast; ring]
  ring

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))
lemma shift_rel (u b : ℂ) :
    (∫ z, ‖L.rel3 x (P.posC z + b) u‖^2 ∂P.rho) =
      ∫ z, ‖L.rel3 x (P.posC z) u‖^2 ∂P.rho := by
  let t := (↑(√6:ℝ):ℂ)⁻¹*u
  have hc : Continuous (L.bracket x t t 0) := by
    have h := (L.bracket_cont x t t).comp
      (show Continuous (fun z : ℂ => ((0:ℂ),z)) from continuous_const.prodMk continuous_id)
    exact h
  have h := P.shift_complex hc (L.bracket_period x t t 0) b
  have h₁ : Integrable (fun z => L.bracket x t t 0 (P.posC z+b)) P.rho :=
    cint _ (hc.comp (P.posC_cont.add continuous_const))
  have h₂ : Integrable (fun z => L.bracket x t t 0 (P.posC z)) P.rho :=
    cint _ (hc.comp P.posC_cont)
  have hr := (integral_re h₁).trans ((congrArg (fun v : ℂ => v.re) h).trans (integral_re h₂).symm)
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ) (L.rel3 x _ _),rel_norm]
  exact hr

lemma slice_norm (a z d) :
    ‖L.slice x a z d‖^2 = exp (‖rc a‖^2 * ‖d‖^2) *
      ‖L.rel3 x (P.posC z + (2*(a*d)+d)/3) (rr a*d)‖^2 := by
  let t := (a*d-d)/3
  have ht : (↑(√6:ℝ):ℂ)⁻¹ * (rr a*d) = t := by
    rw [rr,mul_assoc,inv_mul_cancel_left₀ (by exact_mod_cast (by positivity : (√6:ℝ) ≠ 0))]
    unfold t
    ring
  rw [L.rel_raw x _ _ _ ht,raw,show P.posC z + (2*(a*d)+d)/3-2*t = P.posC z+d by unfold t; ring,
    show P.posC z+(2*(a*d)+d)/3+t = P.posC z+a*d by unfold t; ring,
    slice,germ,germ,pair_scalar,ann_scalar,map_smul,smul_smul,mul_comm (dress _ * _) (_^2),slice_factor,norm_smul,norm_smul,
    mul_pow,mul_pow,move_scale,mul_assoc]
  rw [show ‖2*(a*d)+d‖^2/3 = ‖rc a‖^2*‖d‖^2 by
    rw [show 2*(a*d)+d = (2*a+1)*d by ring,norm_mul,mul_pow,rc_norm]; ring]

lemma slice_int (a d) :
    (∫ z, ‖L.slice x a z d‖^2 ∂P.rho) = exp (‖rc a‖^2*‖d‖^2) *
      ∫ z, ‖L.rel3 x (P.posC z) (rr a*d)‖^2 ∂P.rho := by
  simp only [slice_norm,integral_const_mul,L.shift_rel x]

lemma scaled_three (c : ℂ) (r : ℝ) :
    HasSum (generating (modeEnergy (L.threeBody x)) (‖c‖^2*r^2))
      (averageNorm P fun z θ => L.rel3 x (P.posC z) (c * orbit r θ)) := by
  let v := fun j : ℕ => c^j • L.threeBody x j
  let F := fun z θ => L.rel3 x (P.posC z) (c * orbit r θ)
  have hc : Continuous F.uncurry := by
    have hmap : Continuous (fun p : P.Cell × ℝ => (P.posC p.1,c*orbit r p.2)) :=
      (P.posC_cont.comp continuous_fst).prodMk (continuous_const.mul ((orbit_cont r).comp continuous_snd))
    have h := (L.rel3_cont x).comp hmap
    exact h
  have hs : HasSum (generating (modeEnergy v) (r^2)) (averageNorm P F) := by
    apply total_parseval _ _ hc
    intro z θ
    refine (taylor_sum (L.rel3_diff x _) (c*orbit r θ)).congr_fun fun j => ?_
    have hn : (√(j.factorial:ℝ):ℂ) ≠ 0 := root_ne j
    simp only [v,threeBody,ContinuousMap.smul_apply,ContinuousMap.coe_mk,normal,
      smul_smul,mul_pow,orbit_pow]
    congr 1
    field_simp
    ring
  refine hs.congr_fun fun j => ?_
  simp only [generating,modeEnergy,v,ContinuousMap.smul_apply,norm_smul,mul_pow,norm_pow,
    integral_const_mul,← pow_mul,mul_comm j]
  ring
#print axioms slice_int
end Landau
end
end Gap.Torus.Period
