import Gap.Polar

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Set Finset

lemma angular_cont {f : Plane → ℝ} (hf : Continuous f) : Continuous (angular f) := by
  have h : Continuous (fun r => ∫ θ in Icc (-π) π, f (polarCoord.symm (r,θ))) :=
    continuous_parametric_integral_of_continuous
      (f := fun r θ => f (polarCoord.symm (r,θ))) (hf.comp continuous_polarCoord_symm) isCompact_Icc
  unfold angular angles
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact continuous_const.mul h

lemma range_int {R : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo 0 R) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

def partialMass (X : ℕ → ℝ) (N : ℕ) (r : ℝ) :=
  2*r * ∑ j ∈ range N, pdf j (r^2)*X j
lemma partial_cont (X : ℕ → ℝ) (N : ℕ) : Continuous (partialMass X N) := by
  unfold partialMass pdf
  fun_prop

def AngularSeries (f : Plane → ℝ) (X : ℕ → ℝ) :=
  ∀ r : ℝ, 0 < r → HasSum (fun j => pdf j (r^2)*X j) (angular f r)

lemma disk_parseval {f : Plane → ℝ} (hf : Continuous f) {X : ℕ → ℝ} (hx : ∀ j, 0 ≤ X j)
    (ha : AngularSeries f X) :
    Tendsto (fun N => ∑ j ∈ range N, radial j * X j) atTop (𝓝 (∫ z, f z ∂diskPlane)) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo 0 6)) (F := partialMass X) (f := fun r => 2*r * angular f r)
    (fun r => 2*r * angular f r) (fun n => (partial_cont X n).aestronglyMeasurable)
    (range_int ((continuous_const.mul continuous_id).mul (angular_cont hf)))
  have hb (n) : ∀ᵐ r ∂volume.restrict (Ioo 0 6), ‖partialMass X n r‖ ≤ 2*r * angular f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hpos (j) : 0 ≤ pdf j (r^2) * X j := mul_nonneg (by unfold pdf; positivity) (hx j)
    have hr' : 0 < r := hr.1
    rw [partialMass, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (sum_nonneg (fun j _ => hpos j)))]
    exact mul_le_mul_of_nonneg_left (((ha r hr').summable.sum_le_tsum _ (fun j _ => hpos j)).trans_eq
      (ha r hr').tsum_eq) (by positivity)
  specialize h hb (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ((ha r hr.1).tendsto_sum_nat).const_mul _)
  have he (j : ℕ) : weight 6 j = radial j := by
    rw [weight, show (6:ℝ)^2=36 by norm_num, radial, radial_integral]
  simp only [partialMass, finite_radial 6 (by norm_num), he] at h
  rw [diskPlane, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    show region = ball 6 from rfl, polar_disk hf]
  exact h

lemma cutoff {f : Plane → ℝ} (hf : Continuous f) (R : ℝ) (hR : 0 ≤ R) (X : ℕ → ℝ) (N : ℕ)
    (ha : ∀ r ∈ Ioo 0 R, (∑ j ∈ range N, pdf j (r^2)*X j) ≤ angular f r) :
    (∑ j ∈ range N, weight R j * X j) ≤ π⁻¹ * ∫ z in ball R, f z := by
  rw [polar_disk hf, ← finite_radial R hR]
  apply integral_mono_ae (range_int (partial_cont X N))
    (range_int ((continuous_const.mul continuous_id).mul (angular_cont hf)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact mul_le_mul_of_nonneg_left (ha r hr) (mul_nonneg (by norm_num) hr.1.le)

open scoped ComplexOrder
variable (P : Period)
lemma inner_disk : ball 5 ⊆ P.I ×ˢ P.I := by
  intro z hz
  let u := Complex.measurableEquivRealProd.symm z
  have h : ‖u‖ < 5 := by simpa [ball, u, Metric.mem_ball] using hz
  have hx : |z.1| < 5 := (Complex.abs_re_le_norm u).trans_lt h
  have hy : |z.2| < 5 := (Complex.abs_im_le_norm u).trans_lt h
  have he (x : ℝ) (h : |x| < 5) : x ∈ P.I := by
    rw [I,a, Set.mem_Ioc]
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2,P.large]
  exact ⟨he _ hx, he _ hy⟩

lemma restrict_disk {f : Plane → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    π⁻¹ * (∫ z in ball 5, f z) ≤ ∫ z, f (P.point z) ∂P.rho := by
  rw [P.coord_int hf]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_
    (Eventually.of_forall hn) (Eventually.of_forall (fun _ => @P.inner_disk _))) (by positivity)
  rw [IntegrableOn, P.boundary]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem disk_bound {f : Plane → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (G : ∀ d, GensGram d) (hg : ∀ d, d ≤ 30 → (G d).PosSemidef)
    (ha : ∀ r ∈ Ioo (0:ℝ) 5, (∑ j ∈ range 16, pdf j (r^2)*(2*zeroPart j (G j))) ≤ angular f r) :
    1.954*zZero G ≤ ∫ z, f (P.point z) ∂P.rho := by
  refine le_trans ?_ ((cutoff hf 5 (by norm_num) _ _ ha).trans (P.restrict_disk hf hn))
  rw [zZero, mul_sum]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  have hp : 0 ≤ zeroPart j (G j) := channel_nonneg 0 (hg j (by omega))
  nlinarith [mul_le_mul_of_nonneg_right (weight5 j (by omega)) hp]

#print axioms disk_parseval
#print axioms disk_bound
end
end Gap.Torus.Period
