import Gap.Copies

namespace Gap.Torus.Period
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

variable (P : Period)
abbrev Plane := ℝ × ℝ
def fold (z : Plane) : P.Cell := (P.wrap z.1, P.wrap z.2)
lemma fold_meas : Measurable P.fold :=
  (P.wrap_meas.comp measurable_fst).prodMk (P.wrap_meas.comp measurable_snd)

def area : Measure P.Cell := (volume.restrict (P.I ×ˢ P.I)).map P.fold
def rho := ENNReal.ofReal π⁻¹ • P.area
def region : Set Plane := Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball 0 6
lemma region_meas : MeasurableSet region :=
  Complex.measurableEquivRealProd.symm.measurable Metric.isOpen_ball.measurableSet
def mu := ENNReal.ofReal π⁻¹ • (volume.restrict region).map P.fold
def product (w : ℝ → ℝ≥0∞) (z : Plane) := w z.1 * w z.2
def weighted (w : ℝ → ℝ≥0∞) := (volume.withDensity (product w)).map P.fold
def gammaM := ENNReal.ofReal (5/4 * π⁻¹) • P.weighted gauss

lemma product_bound {w : ℝ → ℝ≥0∞} {b : ℝ} (hw : Measurable w) (hc : P.Copies w b)
    (F : P.Cell → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : Plane, product w z * F (P.fold z)) ≤
      (ENNReal.ofReal b)^2 * ∫⁻ z in P.I ×ˢ P.I, F (P.fold z) := by
  let c := ENNReal.ofReal b
  let f := fun x y => F (P.wrap x, P.wrap y)
  have hf : Measurable (Function.uncurry f) := hF.comp P.fold_meas
  have hm (x : ℝ) : Measurable (f x) :=
    hF.comp (measurable_const.prodMk P.wrap_meas)
  have hwf : Measurable (fun z : Plane => product w z * F (P.fold z)) :=
    ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hwf.aemeasurable,
    lintegral_prod (fun z => F (P.fold z)) hf.aemeasurable, pow_two, mul_assoc]
  change (∫⁻ x, ∫⁻ y, w x * w y * f x y) ≤ c * (c * ∫⁻ x in P.I, ∫⁻ y in P.I, f x y)
  simp only [mul_assoc]
  let g := fun x => ∫⁻ y, w y * f x y
  have hg : Measurable g := Measurable.lintegral_prod_right
    (f := fun x y => w y * f x y) ((hw.comp measurable_snd).mul hf)
  have he (x : ℝ) : (∫⁻ y, w x * (w y * f x y)) = w x * g x :=
    lintegral_const_mul _ (hw.mul (hm x))
  simp only [he]
  refine (P.line_bound hw hc g hg (by intros; simp only [g, f, wrap_add])).trans ?_
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  exact P.line_bound hw hc (f x) (hm x) (by intros; simp only [f, wrap_add])

lemma weighted_bound {w : ℝ → ℝ≥0∞} {b : ℝ} (hw : Measurable w) (hc : P.Copies w b) :
    P.weighted w ≤ (ENNReal.ofReal b)^2 • P.area := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [weighted, Measure.smul_apply, area, Measure.map_apply P.fold_meas hs,
    Measure.map_apply P.fold_meas hs, withDensity_apply _ (P.fold_meas hs),
    ← lintegral_indicator (P.fold_meas hs), ← lintegral_indicator_one (P.fold_meas hs)]
  have h := P.product_bound hw hc (s.indicator 1) (measurable_one.indicator hs)
  have e (z : Plane) : s.indicator (1 : P.Cell → ℝ≥0∞) (P.fold z) =
      (P.fold ⁻¹' s).indicator (1 : Plane → ℝ≥0∞) z := by
    by_cases hz : P.fold z ∈ s <;> simp [hz]
  have d (z : Plane) : product w z * (P.fold ⁻¹' s).indicator (1 : Plane → ℝ≥0∞) z =
      (P.fold ⁻¹' s).indicator (product w) z := by
    by_cases hz : P.fold z ∈ s <;> simp [hz]
  simpa only [e, d, smul_eq_mul] using h

lemma region_le (z : Plane) (hz : z ∈ region) : product window z = 1 := by
  let u := Complex.measurableEquivRealProd.symm z
  have hu : ‖u‖ < 6 := by simpa [region, Metric.mem_ball, u] using hz
  have hx : |z.1| ≤ 6 := (Complex.abs_re_le_norm u).trans hu.le
  have hy : |z.2| ≤ 6 := (Complex.abs_im_le_norm u).trans hu.le
  simp [product, window, hx, hy]

lemma disk_le : (volume.restrict region).map P.fold ≤ P.weighted window := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [weighted, Measure.map_apply P.fold_meas hs, Measure.map_apply P.fold_meas hs,
    withDensity_apply _ (P.fold_meas hs), Measure.restrict_apply (P.fold_meas hs),
    inter_comm, ← Measure.restrict_apply region_meas, ← lintegral_indicator_one region_meas]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ region
  · simp [hz, region_le z hz]
  · simp [hz]

theorem coverD : P.mu ≤ ENNReal.ofReal 4 • P.rho := by
  unfold mu rho
  rw [smul_comm]
  have h := P.disk_le.trans (P.weighted_bound window_meas P.window_copies)
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), show (2:ℝ)^2=4 by norm_num] at h
  exact Measure.le_iff'.mpr fun s => mul_le_mul' le_rfl (h s)

theorem coverG : P.gammaM ≤ ENNReal.ofReal 1.2699 • P.rho := by
  unfold gammaM rho
  have h := P.weighted_bound gauss_meas P.gauss_copies
  refine le_trans (b := ENNReal.ofReal (5/4 * π⁻¹) • ((ENNReal.ofReal 1.006)^2 • P.area))
    (Measure.le_iff'.mpr fun s => mul_le_mul' le_rfl (h s)) ?_
  rw [smul_smul, smul_smul, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1.006),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine Measure.le_iff'.mpr fun s => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [inv_pos.mpr pi_pos])) le_rfl

lemma area_mass : P.area univ = ENNReal.ofReal (P.p^2) := by
  rw [area, Measure.map_apply P.fold_meas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, I,
    Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_pow P.pos.le, pow_two]

lemma disk_mass : P.mu univ = ENNReal.ofReal 36 := by
  rw [mu, Measure.smul_apply, Measure.map_apply P.fold_meas MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, region,
    (MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod).measure_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, Complex.volume_ball, smul_eq_mul]
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 6),
      show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π from (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

lemma gaussian_mass : P.gammaM univ = ENNReal.ofReal 5 := by
  have h : (∫⁻ x, gauss x) = ENNReal.ofReal (√(π / (1/4))) := by
    rw [← integral_gaussian, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4))
      (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
    rfl
  rw [gammaM, Measure.smul_apply, weighted, Measure.map_apply P.fold_meas MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, show product gauss = fun z => gauss z.1 * gauss z.2 from rfl, lintegral_prod_mul gauss_meas.aemeasurable gauss_meas.aemeasurable,
    h, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← sq, Real.sq_sqrt (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

instance : IsFiniteMeasure P.rho := by
  constructor
  rw [rho, Measure.smul_apply, P.area_mass, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_lt_top
instance : IsFiniteMeasure P.mu := ⟨by rw [P.disk_mass]; exact ENNReal.ofReal_lt_top⟩
instance : IsFiniteMeasure P.gammaM := ⟨by rw [P.gaussian_mass]; exact ENNReal.ofReal_lt_top⟩

theorem massD : P.mu.real univ = 36 := by rw [Measure.real, disk_mass, ENNReal.toReal_ofReal (by norm_num)]
theorem massG : P.gammaM.real univ = 5 := by rw [Measure.real, gaussian_mass, ENNReal.toReal_ofReal (by norm_num)]

#print axioms coverD
#print axioms coverG
#print axioms massD
#print axioms massG
end
end Gap.Torus.Period
