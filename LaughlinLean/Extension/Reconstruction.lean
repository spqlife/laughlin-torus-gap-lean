import Gap.Reproduce

/-! The domain below is specified by analyticity and automorphy alone.
The evaluation points in the reconstruction formula range over the full plane. -/
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
attribute [local fun_prop] Complex.continuous_conj

variable {P : Period} {β : Type*} [Fintype β]

def IsLLL (B : P.Boundary) (g : ℂ → ℂ) : Prop :=
  Differentiable ℂ g ∧ ∀ k w, sectionAt g (w+P.vec k) = B.chi k w * sectionAt g w

lemma locate (P : Period) (w : Plane) :
    ∃ z : P.Cell, ∃ k, P.posC z + P.vec k = coord w := by
  refine ⟨P.fold w,(toIocDiv P.pos P.a w.1,toIocDiv P.pos P.a w.2),?_⟩
  rw [posC,vec,← map_add]
  exact congrArg coord (Prod.ext (toIocMod_add_toIocDiv_zsmul P.pos P.a w.1)
    (toIocMod_add_toIocDiv_zsmul P.pos P.a w.2))

namespace Landau
variable (L : P.Landau β) {g : ℂ → ℂ}
lemma orbital_lll (i : β) : IsLLL L.B (fun z => L.f z i) := by
  exact ⟨differentiable_pi.mp L.entire i,fun k w => congrFun (L.magnetic k w) i⟩

def coeffAt (g : ℂ → ℂ) (i : β) :=
  ∫ w, conj (sectionAt L.f (P.posC w) i) * sectionAt g (P.posC w) ∂P.rho

theorem reconstruct (hg : IsLLL L.B g) (z : ℂ) :
    ∑ i, sectionAt L.f z i * L.coeffAt g i = sectionAt g z := by
  have hc : Continuous (sectionAt g) :=
    (show Continuous dress by unfold dress; fun_prop).smul hg.1.continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hc.comp P.posC_cont).continuousOn
  have hb (w : Plane) : ‖sectionAt g (coord w)‖ ≤ C := by
    obtain ⟨v,k,hk⟩ := locate P w
    rw [← hk,hg.2, norm_mul,Boundary.chi_norm,one_mul]
    exact hC v (Set.mem_univ _)
  let a := coord.symm z
  have ha : coord a = z := coord.apply_symm_apply _
  let F := fun w : Plane => flat z (coord w) * sectionAt g (coord w)
  have hF : Continuous F :=
    (show Continuous (fun w => flat z (coord w)) by unfold flat; fun_prop).mul
      (hc.comp coord.continuous)
  have hi : Integrable F := by
    rw [← (measurePreserving_add_left volume a).integrable_comp hF.aestronglyMeasurable]
    refine ((radialG_int (show (0:ℝ) < 1/2 by norm_num)).mul_const C).mono'
      (hF.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun d => ?_)
    simp only [Function.comp_apply,F,norm_mul,flat_norm,map_add,ha,add_sub_cancel_left,radialG]
    rw [show -(1/2:ℝ) * ‖coord d‖^2 = -‖coord d‖^2/2 by ring,← ha,← map_add]
    exact mul_le_mul_of_nonneg_left (hb (a+d)) (exp_pos _).le
  have hm : (∫ w, F w) = π • sectionAt g z := by
    have he : (fun d => F (a+d)) = fun d => radialG 1 d • germ g z (coord d) := by
      funext d
      dsimp only [F]
      rw [map_add,ha,← smul_eq_mul,local_cancel,Complex.coe_smul,radialG,neg_one_mul]
    have ht := ((measurePreserving_add_left volume a).integrable_comp
      hF.aestronglyMeasurable).mpr hi
    change Integrable (fun d => F (a+d)) at ht
    rw [he] at ht
    rw [← integral_add_left_eq_self F a,he,weighted_mean (germ_diff hg.1 z) (by norm_num) ht,
      div_one,germ_zero]
  have hs (w : P.Cell) : ∑' k, F (P.point w + P.step k) =
      ∑ i, sectionAt L.f z i * (conj (sectionAt L.f (P.posC w) i) * sectionAt g (P.posC w)) := by
    have ht := (L.expansion z (P.posC w)).mul_right (sectionAt g (P.posC w))
    simp only [kernel,sum_mul,mul_assoc] at ht
    rw [← ht.tsum_eq]
    apply tsum_congr
    intro k
    dsimp only [F]
    rw [map_add]
    change flat z (P.posC w + P.vec k) * sectionAt g (P.posC w + P.vec k) = _
    rw [hg.2,Boundary.term,mul_assoc]
  have ht := P.unfold_integral hF hi
  simp only [hs,hm,smul_smul,inv_mul_cancel₀ Real.pi_ne_zero,one_smul] at ht
  rw [integral_finset_sum] at ht
  · simpa only [coeffAt,integral_const_mul] using ht
  · intro i _
    exact cint _ (continuous_const.mul
      ((Complex.continuous_conj.comp ((continuous_apply i).comp
        (L.section_cont.comp P.posC_cont))).mul (hc.comp P.posC_cont)))

variable [DecidableEq β] {n : ℕ}
theorem zero_iff_pair (x : Space β (n+2)) :
    hamiltonian P.rho L.U.base n x = 0 ↔
    ∀ z : ℂ, pair n (sectionAt L.f z) x = 0 := by
  constructor
  · intro h z
    have he := energy P.rho L.U.base x
    rw [h,test_apply,inner_zero_right,Complex.zero_re] at he
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (cint P.rho ((cont_pair L.U.base.continuous (continuous_const (y := x))).norm.pow 2))).mp he.symm
    obtain ⟨v,k,hk⟩ := locate P (coord.symm z)
    rw [coord.apply_symm_apply] at hk
    rw [← hk,L.magnetic,pair_scalar,← L.reproduce x v]
    suffices (∫ w, (2 * L.B.D v w) • pair n (sectionAt L.f (P.posC w)) x ∂P.rho) = 0 by
      rw [this,smul_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with w hw
    change ‖pair n (sectionAt L.f (P.posC w)) x‖^2 = 0 at hw
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hw),smul_zero]
    rfl
  · intro h
    change (∫ w, vertex n (sectionAt L.f (P.posC w)) x ∂P.rho) = 0
    simp only [vertex,LinearMap.comp_apply,h,map_zero,integral_zero]

end Landau
end
end Gap.Torus.Period
