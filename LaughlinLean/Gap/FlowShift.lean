import Gap.TriangularModes
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

lemma charge_flow (u y w : ℂ) :
    charge ((2*u-y-w)/4) ((2*u-y-w)/4) ((-(2*u-y-w)+2*(y-w))/4) ((-(2*u-y-w)-2*(y-w))/4) =
      charge w y u u + ‖(2*u+y+w)/2‖^2 := by
  simp only [charge,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
    Complex.zero_re,Complex.zero_im]
  ring
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

lemma flow_norm (z u y w) :
    ‖L.flow4 x z u y w‖^2 = exp (‖(2*u+y+w)/2‖^2) *
      ‖L.relative4 x (z+(2*u+y+w)/4) (2*u-y-w) (2*(y-w))‖^2 := by
  have h : L.actual4 x (z+(2*u+y+w)/4) ((2*u-y-w)/4) ((2*u-y-w)/4)
      ((-(2*u-y-w)+2*(y-w))/4) ((-(2*u-y-w)-2*(y-w))/4) = L.actual4 x z w y u u := by
    rw [actual4,actual4,show z+(2*u+y+w)/4+(2*u-y-w)/4 = z+u by ring,
      show z+(2*u+y+w)/4+((-(2*u-y-w)+2*(y-w))/4) = z+y by ring,
      show z+(2*u+y+w)/4+((-(2*u-y-w)-2*(y-w))/4) = z+w by ring]
    rw [swap₂,swap₁,swap₃,swap₂,swap₁]
  have he := congrArg (fun v => ‖v‖^2) h
  dsimp only at he
  rw [actual_norm,actual_norm,charge_flow,Real.exp_add,mul_assoc] at he
  exact mul_left_cancel₀ (exp_pos _).ne' he.symm

lemma flow_cont (u y w : ℂ) :
    Continuous (Function.uncurry fun z d => L.flow4 x (P.posC z) (u*d) (y*d) (w*d)) := by
  have h := P.posC_cont.comp (continuous_fst (X := P.Cell) (Y := ℂ))
  have hg := germ_cont L.entire.continuous
  have ha (a : ℂ) := hg.comp (h.prodMk ((continuous_const (y := a)).mul continuous_snd))
  exact cont_ann (ha w) (cont_ann (ha y) (cont_ann (ha u) (cont_ann (ha u) continuous_const)))

lemma flow_average (u y w : ℂ) (r : ℝ) :
    (averageNorm P fun z θ => L.flow4 x (P.posC z) (u*orbit r θ) (y*orbit r θ) (w*orbit r θ)) =
      exp (‖(2*u+y+w)/2‖^2 * r^2) * averageNorm P (fun z θ =>
        L.relative4 x (P.posC z) ((2*u-y-w)*orbit r θ) (2*(y-w)*orbit r θ)) := by
  have h (d : ℂ) : (∫ z, ‖L.flow4 x (P.posC z) (u*d) (y*d) (w*d)‖^2 ∂P.rho) =
      exp (‖(2*u+y+w)/2‖^2 * ‖d‖^2) * ∫ z, ‖L.relative4 x (P.posC z) ((2*u-y-w)*d) (2*(y-w)*d)‖^2 ∂P.rho := by
    simp only [flow_norm,integral_const_mul,relative_shift,
      show (2*(u*d)+y*d+w*d)/2 = (2*u+y+w)/2*d by ring, norm_mul ((2*u+y+w)/2),mul_pow,
      show 2*(u*d)-y*d-w*d = (2*u-y-w)*d by ring,show 2*(y*d-w*d)=2*(y-w)*d by ring]
  simp only [averageNorm,h,orbit_norm,sq_abs,integral_const_mul]
  ring

theorem joint_coeff (u y w : ℂ) :
    ∀ T, modeEnergy (L.joint x u y w) T = convolutionExp
      (modeEnergy (fun D => L.coeff4 x D (2*u-y-w) (2*(y-w)))) (‖(2*u+y+w)/2‖^2) T := by
  apply radial_unique
  intro r
  have h := radial_series (L.joint x u y w) _ (L.flow_cont x u y w) (L.joint_series x u y w) r
  rw [L.flow_average x] at h
  refine ⟨_,h,exp_series _ ?_⟩
  exact radial_series _ _ (L.relative4_cont x _ _) (fun z => L.relative4_series x z _ _) r
#print axioms joint_coeff
end Landau
end
end Gap.Torus.Period
