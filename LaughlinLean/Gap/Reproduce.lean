import Gap.GaussianMean
import Gap.Squared
import Gap.Tiling
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
lemma pair_scalar (n) (c : ℂ) (u : β → ℂ) (x : Space β (n+2)) :
    pair n (c • u) x = c^2 • pair n u x := by
  simp only [pair, LinearMap.comp_apply,ann_scalar,map_smul,smul_smul,sq]

lemma diff_ann {u : ℂ → β → ℂ} {x : ℂ → Space β (n+1)}
    (hu : Differentiable ℂ u) (hx : Differentiable ℂ x) :
    Differentiable ℂ (fun z => annihilate n (u z) (x z)) := by
  simp only [annihilate_eval]
  exact Differentiable.sum fun i _ => ((differentiable_apply i).comp hu).smul
    ((lower n i).toContinuousLinearMap.differentiable.comp hx)
lemma diff_pair {u : ℂ → β → ℂ} {x : ℂ → Space β (n+2)}
    (hu : Differentiable ℂ u) (hx : Differentiable ℂ x) :
    Differentiable ℂ (fun z => pair n (u z) (x z)) :=
  diff_ann hu (diff_ann hu hx)

namespace Landau
variable (L : P.Landau β) (x : Space β (n+2))
lemma pair_bound : ∃ C : ℝ, ∀ w : Plane, ‖pair n (sectionAt L.f (coord w)) x‖ ≤ C := by
  have hc : Continuous (fun z => pair n (sectionAt L.f (P.posC z)) x) :=
    cont_pair (L.section_cont.comp P.posC_cont) continuous_const
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun w => ?_⟩
  let k : Lattice := (toIocDiv P.pos P.a w.1,toIocDiv P.pos P.a w.2)
  have he : P.posC (P.fold w) + P.vec k = coord w := by
    rw [posC,vec,← map_add]
    exact congrArg coord (Prod.ext (toIocMod_add_toIocDiv_zsmul P.pos P.a w.1)
      (toIocMod_add_toIocDiv_zsmul P.pos P.a w.2))
  rw [← he,L.magnetic,pair_phase _ _ (L.B.chi_norm _ _)]
  exact h _ (Set.mem_univ _)

attribute [local fun_prop] Complex.continuous_conj
def integrand (z w : Plane) :=
  flat (coord z) (coord w)^2 • pair n (sectionAt L.f (coord w)) x

lemma int_cont (z) : Continuous (L.integrand x z) := by
  exact (show Continuous fun w => flat (coord z) (coord w)^2 by unfold flat; fun_prop).smul
    (cont_pair (L.section_cont.comp coord.continuous) continuous_const)

lemma int_finite (z) : Integrable (L.integrand x z) := by
  obtain ⟨C,h⟩ := L.pair_bound x
  rw [← (measurePreserving_add_left volume z).integrable_comp (L.int_cont x z).aestronglyMeasurable]
  refine ((radialG_int (show (0:ℝ) < 1 by norm_num)).mul_const C).mono'
    ((L.int_cont x z).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun d => ?_)
  simp only [Function.comp_apply,integrand,norm_smul,norm_pow,flat_norm,map_add,add_sub_cancel_left,
    sq (exp _),← Real.exp_add,add_halves,radialG,neg_one_mul]
  rw [← map_add]
  exact mul_le_mul_of_nonneg_left (h (z+d)) (exp_pos _).le

lemma int_total (z) :
    (∫ w, L.integrand x z w) = (π/2) • pair n (sectionAt L.f (coord z)) x := by
  let G := fun d => pair n (germ L.f (coord z) d) x
  have he : (fun d => L.integrand x z (z+d)) = fun d => radialG 2 d • G (coord d) := by
    funext d
    rw [integrand,map_add,← pair_scalar,local_cancel,pair_scalar,← Complex.ofReal_pow,
      Complex.coe_smul,sq (exp _),← Real.exp_add,radialG,show -‖coord d‖^2 + -‖coord d‖^2 =
        -2*‖coord d‖^2 by ring]
  have hi := ((measurePreserving_add_left volume z).integrable_comp
    (L.int_cont x z).aestronglyMeasurable).mpr (L.int_finite x z)
  change Integrable (fun d => L.integrand x z (z+d)) at hi
  rw [he] at hi
  have hg : Differentiable ℂ G := diff_pair (germ_diff L.entire _) (differentiable_const x)
  rw [← integral_add_left_eq_self (L.integrand x z) z,he,weighted_mean hg (by norm_num) hi]
  simp only [G,germ_zero]

theorem reproduce (z : P.Cell) :
    (∫ w, (2 * L.B.D z w) • pair n (sectionAt L.f (P.posC w)) x ∂P.rho) =
      pair n (sectionAt L.f (P.posC z)) x := by
  have he (w) : L.B.D z w • pair n (sectionAt L.f (P.posC w)) x =
      ∑' k, L.integrand x (P.point z) (P.point w + P.step k) := by
    rw [← ((L.B.D_sum z w).smul_const (pair n (sectionAt L.f (P.posC w)) x)).tsum_eq]
    apply tsum_congr
    intro k
    change _ = flat (P.posC z) (coord (P.point w + P.step k))^2 •
      pair n (sectionAt L.f (coord (P.point w + P.step k))) x
    rw [map_add]
    change _ = flat (P.posC z) (P.posC w + P.vec k)^2 •
      pair n (sectionAt L.f (P.posC w + P.vec k)) x
    rw [L.magnetic,pair_scalar,smul_smul,Boundary.term,mul_pow]
  simp only [mul_smul,he,integral_smul]
  rw [P.unfold_integral (L.int_cont x _) (L.int_finite x _),L.int_total,
    ← Complex.coe_smul,← Complex.coe_smul, smul_smul,smul_smul]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (2:ℂ) * ↑(π⁻¹) * ↑(π/2) = 1 by push_cast; field_simp,one_smul]
  rfl

def K {m : ℕ} (y : Space β (m+5)) : KernelData L.S y where
  D := L.B.D
  cont := L.B.D_cont
  herm := L.B.D_herm
  images z w := ⟨_, L.expansion (P.posC z) (P.posC w), L.B.D_sum z w,
    fun k => by rw [Boundary.term_norm,dist_sq]⟩
  repro z := L.reproduce (n := m+3) y z

#print axioms reproduce
#print axioms K
end Landau
end
end Gap.Torus.Period
