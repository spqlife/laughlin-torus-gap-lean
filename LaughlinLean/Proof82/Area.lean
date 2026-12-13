import Gap.Gauge
import Extension.Wave
namespace Gap.Torus.Period
noncomputable section
open MeasureTheory Gap.Fock Real

/-- Physical Cartesian point to the dimensionless plane. -/
def toMagnetic (b : ℝ) (X : Plane) := (√2*b)⁻¹ • X

/-- Push forward ordinary Lebesgue measure on one physical square, then fold. -/
def physicalArea (P : Period) (b : ℝ) : Measure P.Cell :=
  (volume.restrict (toMagnetic b ⁻¹' (P.I ×ˢ P.I))).map (P.fold ∘ toMagnetic b)

def unitArea (b : ℝ) := 2*π*b^2
lemma unitArea_pos {b : ℝ} (hb : 0 < b) : 0 < unitArea b := by unfold unitArea; positivity

lemma square_size (N : ℕ) (h : 32 ≤ 2*N) (b : ℝ) :
    (√2*b*(square (2*N) h).p)^2 = 4*π*N*b^2 := by
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  unfold square
  dsimp
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem physicalArea_eq (P : Period) {b : ℝ} (hb : 0 < b) :
    P.physicalArea b = ENNReal.ofReal (unitArea b) • P.rho := by
  have hm : Measurable (toMagnetic b) := measurable_const.smul measurable_id
  have hi : MeasurableSet P.I := measurableSet_Ioc
  have hs : |(((√2*b)⁻¹) ^ Module.finrank ℝ Plane)⁻¹| = unitArea b * π⁻¹ := by
    rw [show Module.finrank ℝ Plane = 2 by simp [Plane,Module.finrank_prod],
      inv_pow,inv_inv,abs_of_nonneg (sq_nonneg _),mul_pow,Real.sq_sqrt (by norm_num)]
    unfold unitArea
    field_simp
    ring
  rw [physicalArea,← Measure.map_map P.fold_meas hm,← Measure.restrict_map hm (hi.prod hi),
    show toMagnetic b = (fun X : Plane => (√2*b)⁻¹ • X) from rfl,Measure.map_addHaar_smul volume (show (√2*b)⁻¹ ≠ 0 by positivity),
    hs,Measure.restrict_smul,Measure.map_smul,rho,area,smul_smul,
    ENNReal.ofReal_mul (unitArea_pos hb).le]

lemma mass_change {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {a : ℝ} (ha : 0 ≤ a)
    (n : ℕ) (F : List Z → ℂ) :
    Wave.mass (ENNReal.ofReal a • ρ) n F = a^n * Wave.mass ρ n F := by
  induction n generalizing F with
  | zero => simp [Wave.mass]
  | succ n ih =>
    rw [Wave.mass,Wave.mass,integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul]
    simp_rw [ih]
    rw [integral_const_mul,pow_succ]
    ring

def physicalNorm (P : Period) (b : ℝ) (n : ℕ) (F : List ℂ → ℂ) :=
  Wave.mass (P.physicalArea b) n (fun l => F (l.map P.posC))

/-- The periodic delta is represented by integration along the diagonal with
one physical area element for the repeated position. -/
def physicalContact (P : Period) (g b : ℝ) (n : ℕ) (F : List ℂ → ℂ) :=
  g * (((n:ℝ)+2)*(n+1)/2) * ∫ z, P.physicalNorm b n
    (fun l => F (P.posC z :: P.posC z :: l)) ∂P.physicalArea b

lemma norm_change (P : Period) {b : ℝ} (hb : 0 < b) (n : ℕ) (F : List ℂ → ℂ) :
    P.physicalNorm b n F = unitArea b ^ n * Wave.mass P.rho n (fun l => F (l.map P.posC)) := by
  rw [physicalNorm,physicalArea_eq P hb,mass_change _ (unitArea_pos hb).le]

lemma contact_change (P : Period) (g : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ) (F : List ℂ → ℂ) :
    P.physicalContact g b n F = (g * unitArea b ^ (n+1)) *
      ((((n:ℝ)+2)*(n+1)/2) * ∫ z, Wave.mass P.rho n
        (fun l => F (P.posC z :: P.posC z :: l.map P.posC)) ∂P.rho) := by
  rw [physicalContact,physicalArea_eq P hb,integral_smul_measure,ENNReal.toReal_ofReal (unitArea_pos hb).le,
    smul_eq_mul]
  simp_rw [norm_change P hb]
  rw [integral_const_mul,pow_succ]
  ring
end
end Gap.Torus.Period
