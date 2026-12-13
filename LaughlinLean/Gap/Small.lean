import Gap.ContactDisk

/-! A direct AM-GM majorant of the non-star entries. No PSD estimate
or numerical matrix norm is required for this error bound. -/
namespace Gap.Commutator
open Finset Real MeasureTheory
open scoped InnerProductSpace

def unit48 (t : ℕ) (x : Index) :=
  (48 / (fact t * 2^t)) * 2^x.p * fact x.p * fact x.j * fact x.i

def price (t : ℕ) (x y : Index) :=
  (entry (raw t) x.id y.id).natAbs * (unit48 t x + unit48 t y)

def budget : ℕ := ((List.range 4).map fun t =>
  ((inds t).map fun x => ((inds t).map fun y => price t x y).sum).sum).sum

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem table_bound : budget ≤ 430 * 96 * scale := by decide +kernel

noncomputable section
def factor (t : ℕ) (x y : Index) : ℝ :=
  (entry (raw t) x.id y.id : ℝ) * √((unit48 t x : ℝ) * unit48 t y) / (48 * scale)

lemma factor_bound (t : ℕ) (x y : Index) :
    |factor t x y| ≤ (price t x y : ℝ) / (96 * scale) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have am (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 2 * √(u*v) ≤ u+v := by
    nlinarith [Real.sq_sqrt (mul_nonneg hu hv), sq_nonneg (u-v), Real.sqrt_nonneg (u*v)]
  rw [factor, price, abs_div, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (by positivity : (0:ℝ)<48*scale),
    Nat.cast_mul, Nat.cast_add, Int.cast_natAbs, Int.cast_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (am (unit48 t x) (unit48 t y) (by positivity) (by positivity))
    (mul_nonneg (abs_nonneg (entry (raw t) x.id y.id : ℝ)) hs.le)
  linarith

def error (e : ℕ → Index → Index → ℝ) :=
  ((List.range 4).map fun t => ((inds t).map fun x =>
    ((inds t).map fun y => factor t x y * e t x y).sum).sum).sum

lemma error_bound (e : ℕ → Index → Index → ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (he : ∀ t < 4, ∀ x ∈ inds t, ∀ y ∈ inds t, |e t x y| ≤ 13*Y/10^9) :
    error e ≤ (1/10^5)*Y := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  let c := 13*Y/10^9 / (96*scale)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : (budget : ℝ) ≤ 430*96*scale := by exact_mod_cast table_bound
  refine le_trans (b := (budget:ℝ)*c) ?_ ((mul_le_mul_of_nonneg_right hb hc).trans ?_)
  · simp only [budget, Nat.cast_list_sum, List.map_map, Function.comp_def, error]
    rw [← List.sum_map_mul_right]
    apply List.sum_le_sum
    intro t ht
    rw [← List.sum_map_mul_right]
    apply List.sum_le_sum
    intro x hx
    rw [← List.sum_map_mul_right]
    apply List.sum_le_sum
    intro y hy
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (factor_bound _ _ _) (he t (List.mem_range.mp ht) x hx y hy)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold c
    ring
  · unfold c scale
    linarith

def low (X : ℕ → ℝ) := ∑ m ∈ range 10, X m
lemma low_le (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m) (hs : Summable fun m => cost m * X m) :
    low X ≤ 13 * ∑' m, cost m * X m := by
  have h := hs.sum_le_tsum (range 10) (fun m _ => mul_nonneg (by unfold cost; positivity) (hx m))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 13))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have b := error_absorb m (by have := mem_range.mp hm; omega)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right b (hx m)

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def defect (c : C(Z, ℂ)) (u v : C(Z,E)) :=
  ∫ z, test (u z) (c z • v z) ∂ρ

lemma defect_bound (c : C(Z,ℂ)) (u v : C(Z,E)) (hc : ∀ z, ‖c z‖ ≤ 1/10^9)
    {a : ℝ} (hu : (∫ z, ‖u z‖^2 ∂ρ) ≤ a) (hv : (∫ z, ‖v z‖^2 ∂ρ) ≤ a) :
    |defect ρ c u v| ≤ a/10^9 := by
  let f := fun z => test (u z) (c z • v z)
  have hf : Continuous f :=
    Complex.continuous_re.comp (u.continuous.inner (𝕜 := ℂ) (c.continuous.smul v.continuous))
  have h (z) : ‖f z‖ ≤ (‖u z‖^2 + ‖v z‖^2) / (2*10^9) := by
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := Fock.schur_point (c z) (u z) (v z)
    have h₂ := Fock.schur_point (-(c z)) (u z) (v z)
    rw [neg_smul, map_neg, neg_neg, norm_neg] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (hc z) (add_nonneg (sq_nonneg ‖u z‖) (sq_nonneg ‖v z‖))
    unfold f
    constructor <;> linarith
  rw [defect, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (μ := ρ) f).trans ?_
  refine (integral_mono (Fock.cint ρ hf.norm)
    (Fock.cint ρ (((u.continuous.norm.pow 2).add (v.continuous.norm.pow 2)).div_const _)) h).trans ?_
  rw [integral_div, integral_add (Fock.cint ρ (u.continuous.norm.pow 2))
    (Fock.cint ρ (v.continuous.norm.pow 2))]
  linarith

def actual (c : ℕ → Index → Index → C(Z,ℂ)) (W : ℕ → Index → C(Z,E)) :=
  error (fun t x y => defect ρ (c t x y) (W t x) (W t y))

theorem small (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m) (hs : Summable fun m => cost m * X m)
    (c : ℕ → Index → Index → C(Z,ℂ)) (W : ℕ → Index → C(Z,E))
    (hc : ∀ t < 4, ∀ x ∈ inds t, ∀ y ∈ inds t, ∀ z, ‖c t x y z‖ ≤ 1/10^9)
    (hw : ∀ t < 4, ∀ x ∈ inds t, (∫ z, ‖W t x z‖^2 ∂ρ) ≤ low X) :
    actual ρ c W ≤ (1/10^5) * ∑' m, cost m * X m := by
  apply error_bound _ (tsum_nonneg fun m => mul_nonneg (by unfold cost; positivity) (hx m))
  intro t ht x hxi y hyi
  exact (defect_bound ρ _ _ _ (hc t ht x hxi y hyi) (hw t ht x hxi) (hw t ht y hyi)).trans
    (div_le_div_of_nonneg_right (low_le X hx hs) (by norm_num))

#print axioms table_bound
#print axioms small
#print axioms error_bound
end
end Gap.Commutator
