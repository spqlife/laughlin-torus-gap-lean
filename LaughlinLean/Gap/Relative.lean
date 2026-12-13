import Gap.Reproduce
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

lemma deriv_ann {u : ℂ → β → ℂ} {y : ℂ → Space β (n+1)} {u' y'}
    (hu : HasDerivAt u u' 0) (hy : HasDerivAt y y' 0) :
    HasDerivAt (fun z => annihilate n (u z) (y z))
      (annihilate n (u 0) y' + annihilate n u' (y 0)) 0 := by
  simp only [annihilate_eval,← sum_add_distrib]
  exact HasDerivAt.sum fun i _ => (hasDerivAt_pi.mp hu i).smul
    (((lower n i).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt _ hy)

omit [DecidableEq β] in
lemma deriv_line {f : ℂ → β → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    HasDerivAt (fun z => f (a*z)) (a • deriv f 0) 0 := by
  have hh : HasDerivAt (fun z : ℂ => a*z) a 0 := by simpa using (hasDerivAt_id' (0:ℂ)).const_mul a
  simpa only [Function.comp_def,mul_zero] using (hf (a*0)).hasDerivAt.scomp 0 hh

lemma first_cancel {f : ℂ → β → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (y : Space β (n+3)) :
    deriv (fun d => annihilate n (f ((-2*a)*d)) (pair (n+1) (f (a*d)) y)) 0 = 0 := by
  have hv := deriv_line hf a
  have h := (deriv_ann (deriv_line hf (-2*a)) (deriv_ann hv
    (deriv_ann hv (hasDerivAt_const (0:ℂ) y)))).deriv
  simp only [mul_zero,ann_scalar,map_smul,map_zero,zero_add,map_add] at h
  rw [mixed_comm (f 0) (deriv f 0) y,
    mixed_comm (f 0) (deriv f 0) (annihilate (n+2) (f 0) y),
    mixed_comm (f 0) (deriv f 0) y] at h
  rw [show (-2:ℂ)*a = -(a+a) by ring,neg_smul,add_smul] at h
  simpa only [pair,LinearMap.comp_apply,add_neg_cancel,show (-2:ℂ)*a = -(a+a) by ring] using h

namespace Landau
variable (L : P.Landau β) (x : Space β (n+5))

def rel3 (z d : ℂ) :=
  let a : ℂ := (↑(√6:ℝ))⁻¹
  annihilate (n+2) (germ L.f z ((-2*a)*d)) (pair (n+3) (germ L.f z (a*d)) x)
lemma rel3_diff (z) : Differentiable ℂ (L.rel3 x z) :=
  diff_ann ((germ_diff L.entire z).comp (differentiable_const _ |>.mul differentiable_id))
    (diff_pair ((germ_diff L.entire z).comp (differentiable_const _ |>.mul differentiable_id))
      (differentiable_const _))
omit [DecidableEq β] in
lemma germ_family {a : ℂ → ℂ} (ha : Continuous a) :
    Continuous (fun p : ℂ × ℂ => germ L.f p.1 (a p.2)) :=
  (germ_cont L.entire.continuous).comp (continuous_fst.prodMk (ha.comp continuous_snd))
lemma rel3_cont : Continuous (L.rel3 x).uncurry := by
  unfold Function.uncurry rel3
  apply cont_ann
  · exact L.germ_family (a := fun d => (-2 * (↑(√6:ℝ):ℂ)⁻¹)*d) (by fun_prop)
  apply cont_pair
  · exact L.germ_family (a := fun d => (↑(√6:ℝ):ℂ)⁻¹*d) (by fun_prop)
  exact continuous_const

def threeBody (j : ℕ) : C(P.Cell, Space β (n+2)) :=
  ⟨fun z => normal (L.rel3 x (P.posC z)) j, continuous_const.smul
    ((taylor_cont (L.rel3_cont x) (L.rel3_diff x) j).comp P.posC_cont)⟩

theorem first : L.threeBody x 1 = 0 := by
  ext z : 1
  change normal (L.rel3 x (P.posC z)) 1 = 0
  rw [normal,taylor,iteratedDeriv_one]
  unfold rel3
  rw [first_cancel (germ_diff L.entire _),smul_zero,smul_zero]

def rel4 (z d : ℂ) :=
  pair (n+1) (germ L.f z (d/2)) (pair (n+3) (germ L.f z (-(d/2))) x)
lemma rel4_diff (z) : Differentiable ℂ (L.rel4 x z) :=
  diff_pair ((germ_diff L.entire z).comp (differentiable_id.div_const _))
    (diff_pair ((germ_diff L.entire z).comp (differentiable_id.div_const _).neg)
      (differentiable_const _))
lemma rel4_cont : Continuous (L.rel4 x).uncurry := by
  unfold Function.uncurry rel4
  apply cont_pair
  · exact L.germ_family (a := fun d => d/2) (by fun_prop)
  apply cont_pair
  · exact L.germ_family (a := fun d => -(d/2)) (by fun_prop)
  exact continuous_const

def diagonal (j : ℕ) : C(P.Cell, Space β (n+1)) :=
  ⟨fun z => normal (L.rel4 x (P.posC z)) j, continuous_const.smul
    ((taylor_cont (L.rel4_cont x) (L.rel4_diff x) j).comp P.posC_cont)⟩

lemma half_coord (d) : coord (SectionData.half d) = coord d / 2 := by
  apply Complex.ext <;> simp [SectionData.half,coord,Complex.div_ofNat_re,Complex.div_ofNat_im]

lemma centered_eq (z d : Plane) :
    L.U.centered x z d = ‖dress (coord d) • L.rel4 x (coord z) (coord d)‖^2 := by
  change ‖pair (n+1) (sectionAt L.f (coord (z + SectionData.half d)))
    (pair (n+3) (sectionAt L.f (coord (z - SectionData.half d))) x)‖^2 = _
  rw [map_add,map_sub,half_coord,sub_eq_add_neg,recenter,recenter,pair_scalar,pair_scalar,map_smul]
  simp only [norm_smul,norm_pow,norm_mul,phase_norm,mul_one,rel4,dress,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _),norm_neg,norm_div,Complex.norm_ofNat]
  rw [← mul_assoc,← mul_pow,← Real.exp_add,sq (exp _),← Real.exp_add]
  congr 4
  ring

theorem diagonalSeries (z : P.Cell) :
    CircleExpansion (L.U.centered x (P.point z)) (fun j => L.diagonal x j z) := by
  intro r hr
  refine ⟨fun θ => dress (orbit r θ) • L.rel4 x (P.posC z) (orbit r θ),
    fun θ => (L.centered_eq x _ _).symm, fun θ => normal_sum (L.rel4_diff x _) hr θ⟩

#print axioms first
#print axioms diagonalSeries
end Landau
end
end Gap.Torus.Period
