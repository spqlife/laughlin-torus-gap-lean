import Gap.Fold
import Gap.Frame

namespace Gap.Torus.Period
noncomputable section
open MeasureTheory Set Real Filter Topology Finset Gap.Fock
open scoped ENNReal

variable (P : Period)
def point (z : P.Cell) : Plane := (z.1.val, z.2.val)
lemma point_cont : Continuous P.point :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

lemma boundary :
    volume.restrict (P.I ×ˢ P.I) =
      volume.restrict (Icc P.a (P.a+P.p) ×ˢ Icc P.a (P.a+P.p)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    I, Measure.restrict_congr_set Ioc_ae_eq_Icc]

lemma coord_int {f : Plane → ℝ} (hf : Continuous f) :
    (∫ z, f (P.point z) ∂P.rho) = π⁻¹ * ∫ z in P.I ×ˢ P.I, f z := by
  rw [rho, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, area,
    integral_map (f := fun z => f (P.point z)) P.fold_meas.aemeasurable (hf.comp P.point_cont).aestronglyMeasurable]
  congr 1
  apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
  intro z hz
  exact congrArg f (Prod.ext (P.wrap_val hz.1) (P.wrap_val hz.2))

lemma line_shift {f : ℝ → ℝ} (hf : Function.Periodic f P.p) (t : ℝ) :
    (∫ x in P.I, f (t+x)) = ∫ x in P.I, f x := by
  have h : P.a ≤ P.a + P.p := le_add_of_nonneg_right P.pos.le
  rw [I, ← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_add_left, ← add_assoc]
  exact hf.intervalIntegral_add_eq _ _

lemma box_int {f : Plane → ℝ} (hf : Continuous f) :
    (∫ z in P.I ×ˢ P.I, f z) = ∫ x in P.I, ∫ y in P.I, f (x,y) := by
  have h : IntegrableOn f (P.I ×ˢ P.I) := by
    rw [IntegrableOn, P.boundary]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ h]

lemma shift {f : Plane → ℝ} (hf : Continuous f)
    (h₁ : ∀ x y, f (x+P.p,y) = f (x,y))
    (h₂ : ∀ x y, f (x,y+P.p) = f (x,y)) (t : Plane) :
    (∫ d, f (t + P.point d) ∂P.rho) = ∫ z, f (P.point z) ∂P.rho := by
  have h : Continuous (fun z => f (t+z)) := hf.comp (continuous_const.add continuous_id)
  rw [P.coord_int h, P.coord_int hf, P.box_int h, P.box_int hf]
  have hy (x : ℝ) : (∫ y in P.I, f (t+(x,y))) = ∫ y in P.I, f (t.1+x,y) :=
    P.line_shift (f := fun y => f (t.1+x,y)) (h₂ _) _
  simp only [hy]
  congr 1
  exact P.line_shift (f := fun x => ∫ y in P.I, f (x,y))
    (fun x => by simp only [h₁]) _

variable {β : Type*} [Fintype β] [DecidableEq β]

lemma ann_scalar (n : ℕ) (c : ℂ) (u : β → ℂ) (y : Space β (n+1)) :
    annihilate n (c • u) y = c • annihilate n u y := by
  simp only [annihilate_eval, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma pair_phase (n : ℕ) (c : ℂ) (hc : ‖c‖ = 1) (u : β → ℂ) (y : Space β (n+2)) :
    ‖pair n (c • u) y‖ = ‖pair n u y‖ := by
  simp only [pair, LinearMap.comp_apply, ann_scalar, map_smul, norm_smul, hc, one_mul]

structure SectionData (β : Type*) [Fintype β] where
  u : C(Plane, β → ℂ)
  horizontal : ∀ x y, ∃ c : ℂ, ‖c‖ = 1 ∧ u (x+P.p,y) = c • u (x,y)
  vertical : ∀ x y, ∃ c : ℂ, ‖c‖ = 1 ∧ u (x,y+P.p) = c • u (x,y)

namespace SectionData
variable {P} (U : P.SectionData β)
def base : C(P.Cell, β → ℂ) := ⟨fun z => U.u (P.point z), U.u.continuous.comp P.point_cont⟩
def moved (z : P.Cell) : C(P.Cell, β → ℂ) :=
  ⟨fun d => U.u (P.point z + P.point d), U.u.continuous.comp (continuous_const.add P.point_cont)⟩

theorem pair_shift (n : ℕ) (z : P.Cell) (y : Space β (n+2)) :
    (∫ d, ‖pair n (U.moved z d) y‖^2 ∂P.rho) = ∫ w, ‖pair n (U.base w) y‖^2 ∂P.rho := by
  apply P.shift (f := fun t => ‖pair n (U.u t) y‖^2)
    ((cont_pair U.u.continuous continuous_const).norm.pow 2) _ _ (P.point z)
  · intro a b
    obtain ⟨c,hc,e⟩ := U.horizontal a b
    dsimp only
    rw [e, pair_phase _ _ hc]
  · intro a b
    obtain ⟨c,hc,e⟩ := U.vertical a b
    dsimp only
    rw [e, pair_phase _ _ hc]

#print axioms pair_shift
end SectionData
end
end Gap.Torus.Period
