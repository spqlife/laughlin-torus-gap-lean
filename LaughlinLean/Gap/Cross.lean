import Gap.Double

namespace Gap.Torus.Period
noncomputable section
open MeasureTheory Set Real Gap.Fock
open scoped ENNReal

lemma norm_series {f : Lattice → ℂ} {s : ℂ} (h : HasSum f s) :
    ENNReal.ofReal ‖s‖ ≤ ∑' k, ENNReal.ofReal ‖f k‖ := by
  rw [← h.tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg (f k)) h.summable.norm]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h.summable.norm)

lemma off_diagonal {f : Lattice → ℂ} {s b : ℂ} (h : HasSum f s)
    (hb : HasSum (fun i => f i ^ 2) b) :
    ENNReal.ofReal ‖s^2-b‖ ≤
      ∑' k : Lattice, ∑' i : Lattice, if k = 0 then 0 else ENNReal.ofReal (‖f i‖ * ‖f (i+k)‖) := by
  rw [sq, ENNReal.tsum_comm]
  refine (norm_series ((h.mul_right s).sub hb)).trans (ENNReal.tsum_le_tsum fun i => ?_)
  have he : HasSum (fun k => f (i+k)) s := (Equiv.addLeft i).hasSum_iff.mpr h
  have ht := (he.sub (hasSum_ite_eq (0 : Lattice) (f i))).mul_left (f i)
  rw [mul_sub, ← sq] at ht
  refine (norm_series ht).trans (ENNReal.tsum_le_tsum fun k => ?_)
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, norm_mul]

variable (P : Period)
def bump (t x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-(x+t)^2))
def train (t x : ℝ) := ∑' n : ℤ, bump t (x+n • P.p)
lemma train_meas (t : ℝ) : Measurable (P.train t) := by
  apply Measurable.ennreal_tsum
  intro n
  unfold bump
  fun_prop

lemma train_int (t : ℝ) : (∫⁻ x in P.I, P.train t x) = ENNReal.ofReal (√π) := by
  have hm : Measurable (bump t) := by unfold bump; fun_prop
  unfold train
  rw [← P.unfold_line _ hm]
  have h : bump t = fun x => ENNReal.ofReal (exp (-(1:ℝ) * (x+t)^2)) := by
    funext x
    simp [bump]
  rw [h, lintegral_add_right_eq_self (fun x : ℝ => ENNReal.ofReal (exp (-(1:ℝ) * x^2))) t,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1))
      (Filter.Eventually.of_forall fun x => (exp_pos _).le), integral_gaussian, div_one]

def cloud (t : Plane) (w : P.Cell) :=
  P.train t.1 w.1.val * P.train t.2 w.2.val

lemma cloud_meas (t : Plane) : Measurable (P.cloud t) :=
  ((P.train_meas t.1).comp (measurable_subtype_coe.comp measurable_fst)).mul
    ((P.train_meas t.2).comp (measurable_subtype_coe.comp measurable_snd))

lemma cloud_int (t : Plane) : (∫⁻ w, P.cloud t w ∂P.rho) = 1 := by
  rw [rho, area, lintegral_smul_measure, lintegral_map (P.cloud_meas t) P.fold_meas, smul_eq_mul]
  have he : (∫⁻ z in P.I ×ˢ P.I, P.cloud t (P.fold z)) =
      ∫⁻ z in P.I ×ˢ P.I, P.train t.1 z.1 * P.train t.2 z.2 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    simp only [cloud, fold, P.wrap_val hz.1, P.wrap_val hz.2]
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (P.train_meas _).aemeasurable (P.train_meas _).aemeasurable,
    train_int, train_int, ← ENNReal.ofReal_mul (by positivity), ← sq,
    Real.sq_sqrt pi_pos.le, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ pi_pos.ne', ENNReal.ofReal_one]

def distSq (z w : P.Cell) (i : Lattice) :=
  (w.1.val + i.1 • P.p - z.1.val)^2 + (w.2.val + i.2 • P.p - z.2.val)^2

def center (z : P.Cell) (k : Lattice) : Plane :=
  (P.p * k.1/2 - z.1.val, P.p * k.2/2 - z.2.val)

lemma factor (z w : P.Cell) (k i : Lattice) :
    exp (-P.distSq z w i / 2) * exp (-P.distSq z w (i+k) / 2) =
      exp (-P.lengthSq k / 4) *
      (exp (-(w.1.val + i.1 • P.p + (P.center z k).1)^2) *
       exp (-(w.2.val + i.2 • P.p + (P.center z k).2)^2)) := by
  simp only [← Real.exp_add, distSq, center, lengthSq, Prod.fst_add, Prod.snd_add,
    zsmul_eq_mul, Int.cast_add]
  congr 1
  ring

lemma majorize (z w : P.Cell) {f : Lattice → ℂ} {s b : ℂ} (h : HasSum f s)
    (hb : HasSum (fun i => f i ^ 2) b) (hn : ∀ i, ‖f i‖ = exp (-P.distSq z w i / 2)) :
    ENNReal.ofReal ‖s^2-b‖ ≤
      ∑' k, ENNReal.ofReal (P.cross k) * P.cloud (P.center z k) w := by
  refine (off_diagonal h hb).trans (ENNReal.tsum_le_tsum fun k => ?_)
  by_cases hk : k = 0
  · simp [hk, cross]
  simp only [hk, if_false, hn, P.factor, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.tsum_mul_left, cross, cloud, train, bump, ENNReal.tsum_prod']
  rw [← ENNReal.tsum_mul_right]

theorem row_bound (z : P.Cell) (K D : P.Cell → ℂ)
    (hc : Continuous (fun w => 2*K w^2 - 2*D w))
    (images : ∀ w, ∃ f : Lattice → ℂ, HasSum f (K w) ∧
      HasSum (fun i => f i^2) (D w) ∧ ∀ i, ‖f i‖ = exp (-P.distSq z w i / 2)) :
    (∫ w, ‖2*K w^2 - 2*D w‖ ∂P.rho) ≤ 2 * ∑' k, P.cross k := by
  have hnn := tsum_nonneg P.cross_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hnn),
    ofReal_integral_eq_lintegral_ofReal (cint P.rho hc.norm)
      (Filter.Eventually.of_forall fun w => norm_nonneg _)]
  let F := fun k w => ENNReal.ofReal (P.cross k) * P.cloud (P.center z k) w
  refine le_trans (b := ∫⁻ w, ENNReal.ofReal 2 * ∑' k, F k w ∂P.rho) ?_ ?_
  · apply lintegral_mono
    intro w
    obtain ⟨f,h,hb,hn⟩ := images w
    dsimp only
    rw [← mul_sub, norm_mul, Complex.norm_two, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul' le_rfl (P.majorize z w h hb hn)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum
        (f := F) (fun k => (measurable_const.mul (P.cloud_meas (P.center z k))).aemeasurable),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_tsum_of_nonneg P.cross_nonneg P.cross_summable]
    simp only [F, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, P.cloud_int, mul_one, le_refl]

variable {P} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

theorem double_of_images (A : Frame β n P.rho P.mu P.gammaM) (x : Space β (n+5))
    (D : P.Cell → P.Cell → ℂ) (hc : Continuous D.uncurry)
    (hs : ∀ z w, D w z = (starRingEnd ℂ) (D z w))
    (images : ∀ z w, ∃ f : Lattice → ℂ, HasSum f (kernel (A.u z) (A.u w)) ∧
      HasSum (fun i => f i^2) (D z w) ∧ ∀ i, ‖f i‖ = exp (-P.distSq z w i / 2))
    (repro : ∀ z, (∫ w, (2*D z w) • A.state x w ∂P.rho) = A.state x z) :
    (1-1/10^9) * (A.field x).h ≤
      twice P.rho (fun z w => doubleTerm (A.u z) (A.u w) x) := by
  apply A.double_of_kernel x P (fun z w => 2*D z w) (continuous_const.mul hc)
    (by intro z w; simp only [hs z w, map_mul, map_ofNat]) repro
  intro z
  have hd : Continuous (D z) := hc.comp (continuous_const.prodMk continuous_id)
  exact P.row_bound z (fun w => kernel (A.u z) (A.u w)) (D z)
    ((continuous_const.mul ((cont_kernel continuous_const A.u.continuous).pow 2)).sub
      (continuous_const.mul hd)) (images z)

#print axioms row_bound
#print axioms double_of_images
end
end Gap.Torus.Period
