import Gap.Relative
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

def overlap (x : Space β (n+5)) (u v : β → ℂ) :=
  ⟪annihilate (n+2) v (pair (n+3) u x), annihilate (n+2) u (pair (n+3) v x)⟫_ℂ

lemma overlap_phase (x : Space β (n+5)) (u v : β → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    overlap x u (c • v) = c * overlap x u v := by
  rw [overlap,ann_scalar,pair_scalar,map_smul,inner_smul_left,inner_smul_right,overlap]
  have h : c * conj c = 1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
  calc
    _ = (c * conj c) * (c * overlap x u v) := by unfold overlap; ring
    _ = _ := by rw [h,one_mul,overlap]

namespace Landau
variable (L : P.Landau β) (x : Space β (n+5))
def pairing (z w : ℂ) := overlap x (sectionAt L.f z) (sectionAt L.f w)
lemma pairing_cont (z) : Continuous (L.pairing x z) :=
  (cont_ann L.section_cont continuous_const).inner (𝕜 := ℂ)
    (cont_ann continuous_const (cont_pair L.section_cont continuous_const))

lemma pairing_bound (z) : ∃ C, ∀ w : Plane, ‖L.pairing x z (coord w)‖ ≤ C := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((L.pairing_cont x z).comp P.posC_cont).continuousOn
  refine ⟨C,fun w => ?_⟩
  let k : Lattice := (toIocDiv P.pos P.a w.1,toIocDiv P.pos P.a w.2)
  have he : P.posC (P.fold w) + P.vec k = coord w := by
    rw [posC,vec,← map_add]
    exact congrArg coord (Prod.ext (toIocMod_add_toIocDiv_zsmul P.pos P.a w.1)
      (toIocMod_add_toIocDiv_zsmul P.pos P.a w.2))
  rw [← he,pairing,L.magnetic,overlap_phase _ _ _ (L.B.chi_norm _ _),
    norm_mul,Boundary.chi_norm,one_mul]
  exact h (P.fold w) (Set.mem_univ _)

def flatSingle (z w : Plane) :=
  (4 * flat (coord z) (coord w) * L.pairing x (coord z) (coord w)).re

attribute [local fun_prop] Complex.continuous_conj
lemma flatSingle_cont (z) : Continuous (L.flatSingle x z) := by
  exact Complex.continuous_re.comp
    ((show Continuous (fun w => 4 * flat (coord z) (coord w)) by unfold flat; fun_prop).mul
      ((L.pairing_cont x (coord z)).comp coord.continuous))

lemma flatSingle_int (z) : Integrable (L.flatSingle x z) := by
  obtain ⟨C,h⟩ := L.pairing_bound x (coord z)
  rw [← (measurePreserving_add_left volume z).integrable_comp
    (L.flatSingle_cont x z).aestronglyMeasurable]
  refine ((radialG_int (show (0:ℝ) < 1/2 by norm_num)).mul_const (4*C)).mono'
    ((L.flatSingle_cont x z).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun d => ?_)
  rw [Function.comp_apply,flatSingle,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,flat_norm,map_add,add_sub_cancel_left,← map_add]
  refine (mul_le_mul_of_nonneg_left (h (z+d)) (by positivity : 0 ≤ 4 * exp (-‖coord d‖^2/2))).trans ?_
  rw [radialG,show -(1/2:ℝ) * ‖coord d‖^2 = -‖coord d‖^2/2 by ring]
  exact le_of_eq (by ring)

theorem single_row (z : P.Cell) :
    (∫ w, singleTerm (L.U.base z) (L.U.base w) x ∂P.rho) =
      π⁻¹ * ∫ d, L.flatSingle x (P.point z) (P.point z + d) := by
  rw [integral_add_left_eq_self,← smul_eq_mul,
    ← P.unfold_integral (L.flatSingle_cont x _) (L.flatSingle_int x _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h := ((L.expansion (P.posC z) (P.posC w)).mul_left 4).mul_right
    (L.pairing x (P.posC z) (P.posC w))
  have he := h.map Complex.reCLM Complex.continuous_re
  refine he.tsum_eq.symm.trans (tsum_congr fun k => ?_)
  change (4 * L.B.term (P.posC z) (P.posC w) k * L.pairing x (P.posC z) (P.posC w)).re = _
  rw [flatSingle,map_add]
  change _ = (4 * flat (P.posC z) (P.posC w + P.vec k) *
    L.pairing x (P.posC z) (P.posC w + P.vec k)).re
  rw [pairing,pairing,L.magnetic,overlap_phase _ _ _ (L.B.chi_norm _ _),Boundary.term]
  simp only [mul_assoc]

def singlePlane := ∫ z, π⁻¹ * ∫ d, L.flatSingle x (P.point z) (P.point z + d) ∂volume ∂P.rho

theorem single_unfold :
    twice P.rho (fun z w => singleTerm (L.U.base z) (L.U.base w) x) = L.singlePlane x :=
  integral_congr_ae (Eventually.of_forall (L.single_row x))
#print axioms single_unfold
end Landau
end
end Gap.Torus.Period
