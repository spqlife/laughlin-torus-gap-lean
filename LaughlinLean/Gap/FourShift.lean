import Gap.GeneratorDiagonal
import Gap.CenterShift
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open SymFour

def charge (a b c d : ℂ) := -‖a‖^2 - ‖b‖^2 - ‖c‖^2 - ‖d‖^2
lemma charge_eq (u v : ℂ) :
    charge (-(u+v)/4) (-(u+v)/4) ((-(-(u+v))+2*(u-v))/4) ((-(-(u+v))-2*(u-v))/4) =
      charge u v 0 0 + ‖(u+v)/2‖^2 := by
  simp only [charge,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
    Complex.zero_re,Complex.zero_im]
  ring
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def actual4 (z a b c d : ℂ) :=
  quad x (sectionAt L.f (z+a)) (sectionAt L.f (z+b))
    (sectionAt L.f (z+c)) (sectionAt L.f (z+d))
lemma actual_norm (z a b c d) :
    ‖L.actual4 x z a b c d‖^2 = exp (charge a b c d) *
      ‖quad x (germ L.f z a) (germ L.f z b) (germ L.f z c) (germ L.f z d)‖^2 := by
  rw [actual4,recenter,recenter,recenter,recenter,quad_smul,norm_smul,mul_pow]
  congr 1
  simp only [norm_mul,phase_norm,dress,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    mul_one,← Real.exp_add,sq (exp _),charge]
  congr 1
  ring
lemma actual_period (z a b c d k) :
    ‖L.actual4 x (z+P.vec k) a b c d‖^2 = ‖L.actual4 x z a b c d‖^2 := by
  simp only [actual4,add_right_comm z (P.vec k),L.magnetic,quad_smul,norm_smul,norm_mul,
    Boundary.chi_norm,one_mul]
lemma relative_period (h v k z) :
    ‖L.relative4 x (z+P.vec k) h v‖^2 = ‖L.relative4 x z h v‖^2 := by
  have e := L.actual_period x z (h/4) (h/4) ((-h+v)/4) ((-h-v)/4) k
  rw [actual_norm,actual_norm] at e
  exact mul_left_cancel₀ (exp_pos _).ne' e

lemma relative_cont : Continuous (fun p : ℂ × ℂ × ℂ => L.relative4 x p.1 p.2.1 p.2.2) := by
  have hg := germ_cont L.entire.continuous
  have h {a : ℂ × ℂ × ℂ → ℂ} (ha : Continuous a) :
      Continuous (fun p => germ L.f p.1 (a p)) := by
    have he := hg.comp ((continuous_fst (X := ℂ) (Y := ℂ × ℂ)).prodMk ha)
    exact he
  unfold relative4 quad
  apply cont_ann
  · apply h; fun_prop
  apply cont_ann
  · apply h; fun_prop
  apply cont_ann
  · apply h; fun_prop
  apply cont_ann
  · apply h; fun_prop
  exact continuous_const

lemma relative_shift (h v t : ℂ) :
    (∫ z, ‖L.relative4 x (P.posC z+t) h v‖^2 ∂P.rho) =
      ∫ z, ‖L.relative4 x (P.posC z) h v‖^2 ∂P.rho := by
  have hc : Continuous (fun z => ‖L.relative4 x z h v‖^2) := by
    have hh := (L.relative_cont x).comp (show Continuous (fun z : ℂ => (z,h,v)) by fun_prop)
    exact hh.norm.pow 2
  have he := P.shift_complex (f := fun z => (‖L.relative4 x z h v‖^2 : ℝ))
    (Complex.continuous_ofReal.comp hc) (fun k z => congrArg Complex.ofReal (L.relative_period x h v k z)) t
  simpa only [integral_complex_ofReal,Complex.ofReal_inj] using he

def moving4 (z u v : ℂ) :=
  quad x (germ L.f z u) (germ L.f z v) (sectionAt L.f z) (sectionAt L.f z)

lemma moving4_norm (z u v) :
    ‖L.moving4 x z u v‖^2 = exp (‖(u+v)/2‖^2) *
      ‖L.relative4 x (z+(u+v)/4) (-(u+v)) (2*(u-v))‖^2 := by
  have h : L.actual4 x (z+(u+v)/4) (-(u+v)/4) (-(u+v)/4)
      ((-(-(u+v))+2*(u-v))/4) ((-(-(u+v))-2*(u-v))/4) = L.actual4 x z u v 0 0 := by
    rw [actual4,actual4,show z+(u+v)/4+ -(u+v)/4 = z+0 by ring,
      show z+(u+v)/4+((-(-(u+v))+2*(u-v))/4) = z+u by ring,
      show z+(u+v)/4+((-(-(u+v))-2*(u-v))/4) = z+v by ring]
    rw [swap₂,swap₁,swap₃,swap₂]
  have he := congrArg (fun y => ‖y‖^2) h
  dsimp only at he
  rw [actual_norm,actual_norm,charge_eq,Real.exp_add,mul_assoc,germ_zero] at he
  exact mul_left_cancel₀ (exp_pos _).ne' he.symm

#print axioms moving4_norm
end Landau
end
end Gap.Torus.Period
