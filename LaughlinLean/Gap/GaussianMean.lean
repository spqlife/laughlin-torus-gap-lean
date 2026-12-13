import Gap.CircleModes
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped ENNReal
def radialG (b : ℝ) (d : Plane) := exp (-b * ‖coord d‖^2)
lemma radialG_eq (b : ℝ) : radialG b = fun d => exp (-b*d.1^2)*exp (-b*d.2^2) := by
  ext d
  rw [radialG, coord_sq, mul_add, Real.exp_add]
lemma radialG_int {b} (hb : 0 < b) : Integrable (radialG b) := by
  rw [radialG_eq,Measure.volume_eq_prod]
  exact (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma polar_total {f : Plane → E} (hf : Continuous f) (hi : Integrable f) :
    (∫ w, f w) = ∫ r in Set.Ioi 0, r • ∫ θ in angles, f (polarCoord.symm (r,θ)) := by
  let g := fun p : Plane => p.1 • f (polarCoord.symm p)
  have hg : Continuous g := continuous_fst.smul (hf.comp continuous_polarCoord_symm)
  have h : IntegrableOn g polarCoord.target := by
    refine ⟨hg.aestronglyMeasurable,?_⟩
    have hu := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hu ⊢
    rw [← lintegral_comp_polarCoord_symm] at hu
    refine lt_of_eq_of_lt (setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_) hu
    filter_upwards with p hp
    simp only [g,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < p.1 from hp.1),
      ENNReal.ofReal_mul (show 0 ≤ p.1 from le_of_lt hp.1),smul_eq_mul]
  rw [IntegrableOn, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  rw [← integral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod _ h]
  simp only [g,integral_smul,angles]

lemma weighted_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    {f : ℂ → E} (hf : Differentiable ℂ f) {b : ℝ} (hb : 0 < b)
    (hi : Integrable fun d => radialG b d • f (coord d)) :
    (∫ d, radialG b d • f (coord d)) = (π/b) • f 0 := by
  have hg : Continuous (radialG b) := by unfold radialG; fun_prop
  have hx : (∫ d, radialG b d) = π/b := by
    rw [radialG_eq, Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ => exp (-b*x^2)) (fun x : ℝ => exp (-b*x^2)),integral_gaussian,
      ← sq, Real.sq_sqrt (by positivity)]
  rw [← hx, ← integral_smul_const, polar_total (f := fun d => radialG b d • f (coord d)) (hg.smul (hf.continuous.comp coord.continuous)) hi,
    polar_total (f := fun d => radialG b d • f 0) (hg.smul continuous_const) ((radialG_int hb).smul_const (f 0))]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  change r • (∫ θ in angles, exp (-b * ‖orbit r θ‖^2) • f (orbit r θ)) =
    r • ∫ θ in angles, exp (-b * ‖orbit r θ‖^2) • f 0
  simp only [orbit_norm,integral_smul,angle_mean hf]
  rw [show (∫ _ : ℝ in angles, f 0) = (2*π) • f 0 from angle_mean
    (f := fun _ => f 0) (differentiable_const _) r]
end
end Gap.Torus.Period
