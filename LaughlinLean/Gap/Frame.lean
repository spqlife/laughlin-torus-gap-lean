import Gap.Hamiltonian
import Gap.Field

/-! The displacement variable also ranges over a compact cell. The two
displacement measures are folded onto the cell. Translating the evaluation
coefficients need not preserve their phases. -/
namespace Gap.Fock
noncomputable section
open Filter Topology Finset MeasureTheory
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] {β : Type*} [Fintype β] [DecidableEq β]
  {ρ μ γ : Measure Z} [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure γ]

omit [IsFiniteMeasure μ] in
lemma cover_integral {f : Z → ℝ} (hf : Continuous f) (hp : ∀ z, 0 ≤ f z)
    {b : ℝ} (hb : 0 ≤ b) (hc : μ ≤ ENNReal.ofReal b • ρ) :
    (∫ z, f z ∂μ) ≤ b * ∫ z, f z ∂ρ := by
  have h := integral_mono_measure hc (f := f) (Eventually.of_forall hp)
    ((cint ρ hf).smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul] at h

structure Frame (β : Type*) [Fintype β] [DecidableEq β] (n : ℕ)
    (ρ μ γ : Measure Z) where
  u : C(Z, β → ℂ)
  v : Z → C(Z, β → ℂ)
  jet : ℕ → C(Z, β → ℂ)
  massD : μ.real Set.univ = 36
  massG : γ.real Set.univ = 5
  coverD : μ ≤ ENNReal.ofReal 4 • ρ
  coverG : γ ≤ ENNReal.ofReal 1.2699 • ρ
  lo : ∀ z d, 1-1/10^9 ≤ density (v z d)
  up : ∀ z d, density (v z d) ≤ 1+1/10^9
  shift : ∀ z (y : Space β (n+3)),
    (∫ d, ‖pair (n+1) (v z d) y‖^2 ∂ρ) = ∫ w, ‖pair (n+1) (u w) y‖^2 ∂ρ
  parseval : ∀ z (y : Space β (n+3)),
    Tendsto (fun N => ∑ j ∈ range N, radial j * ‖annihilate (n+2) (jet j z) y‖^2)
      atTop (𝓝 (∫ d, ‖annihilate (n+2) (v z d) y‖^2 ∂μ))
  bessel : ∀ z (y : Space β (n+3)) N,
    (∑ j ∈ range N, (4/5:ℝ)^j * ‖annihilate (n+2) (jet j z) y‖^2) ≤
      ∫ d, ‖annihilate (n+2) (v z d) y‖^2 ∂γ

namespace Frame
variable {n : ℕ} (P : Frame β n ρ μ γ)

def state (x : Space β (n+5)) (z : Z) := pair (n+3) (P.u z) x
def remaining (x : Space β (n+5)) (z : Z) :=
  ∫ w, ‖pair (n+1) (P.u w) (P.state x z)‖^2 ∂ρ

omit [CompactSpace Z] [OpensMeasurableSpace Z] [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure γ] in
lemma state_cont (x : Space β (n+5)) : Continuous (P.state x) :=
  cont_pair P.u.continuous (continuous_const (y := x))

omit [IsFiniteMeasure μ] [IsFiniteMeasure γ] in
lemma remaining_cont (x : Space β (n+5)) : Continuous (P.remaining x) := by
  have he : Continuous (Function.uncurry fun z w => ‖pair (n+1) (P.u w) (P.state x z)‖^2) :=
    (cont_pair (P.u.continuous.comp continuous_snd) ((P.state_cont x).comp continuous_fst)).norm.pow 2
  simpa [remaining] using continuous_parametric_integral_of_continuous (μ := ρ) he isCompact_univ

omit [IsFiniteMeasure μ] [IsFiniteMeasure γ] in
lemma folded {ν : Measure Z} {b : ℝ} (hb : 0 ≤ b)
    (hc : ν ≤ ENNReal.ofReal b • ρ) (x : Space β (n+5)) (z : Z) :
    (∫ d, ‖pair (n+1) (P.v z d) (P.state x z)‖^2 ∂ν) ≤ b * P.remaining x z := by
  have hf := (cont_pair (P.v z).continuous (continuous_const (y := P.state x z))).norm.pow 2
  exact (cover_integral hf (fun _ => sq_nonneg _) hb hc).trans_eq
    (congrArg (b * ·) (P.shift z (P.state x z)))

def field (x : Space β (n+5)) :
    FieldData β (Space β (n+3)) (Space β (n+2)) (Space β (n+1)) (Space β n) ρ μ γ where
  x := P.state x
  q := P.remaining x
  M z := modes n (fun j => P.jet j z)
  L z d := ladder n (P.v z d)
  qpos _ := integral_nonneg fun _ => sq_nonneg _
  intX := cint ρ ((P.state_cont x).norm.pow 2)
  intQ := cint ρ (P.remaining_cont x)
  intOne j := cint ρ ((cont_ann (P.jet j).continuous (P.state_cont x)).norm.pow 2)
  intTwo j k := cint ρ ((cont_ann (P.jet j).continuous
    (cont_ann (P.jet k).continuous (P.state_cont x))).norm.pow 2)
  massD := P.massD
  massG := P.massG
  lo := P.lo
  up := P.up
  intDisk z y := cint μ ((cont_ann (P.v z).continuous (continuous_const (y := y))).norm.pow 2)
  intNumber z := cint μ (cont_create (P.v z).continuous
    (cont_ann (P.v z).continuous (continuous_const (y := P.state x z))))
  intPairD z := cint μ ((cont_pair (P.v z).continuous
    (continuous_const (y := P.state x z))).norm.pow 2)
  intGauss z := cint γ ((cont_ann (P.v z).continuous
    (continuous_const (y := P.state x z))).norm.pow 2)
  intPairG z := cint γ ((cont_pair (P.v z).continuous
    (continuous_const (y := P.state x z))).norm.pow 2)
  coverD z := P.folded (by norm_num) P.coverD x z
  coverG z := P.folded (by norm_num) P.coverG x z
  parseval := P.parseval
  bessel z := P.bessel z (P.state x z)

#print axioms field
end Frame
end
end Gap.Fock
