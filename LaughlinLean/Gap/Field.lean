import Gap.Local
import Gap.Mixture

/-! A measure-theoretic interface to the remaining-particle fields.
ρ integrates the centre z. μ is the disk measure on displacements and γ
is the weighted Gaussian measure. x z is intended to be b_z² ψ.
q z is the contact energy of x z on one torus. -/
namespace Gap
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexOrder

variable (β E F G H : Type*) [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  (ρ : Measure Z) (μ γ : Measure Ω)

structure FieldData where
  x : Z → E
  q : Z → ℝ
  M : Z → Modes ℕ β E F G
  L : Z → Ω → Ladder E F G H
  qpos : ∀ z, 0 ≤ q z
  intX : Integrable (fun z => ‖x z‖^2) ρ
  intQ : Integrable q ρ
  intOne : ∀ j, Integrable (fun z => ‖(M z).a j (x z)‖^2) ρ
  intTwo : ∀ j k, Integrable (fun z => ‖(M z).b j ((M z).a k (x z))‖^2) ρ
  massD : μ.real Set.univ = 36
  massG : γ.real Set.univ = 5
  lo : ∀ z d, 1-1/10^9 ≤ (L z d).κ
  up : ∀ z d, (L z d).κ ≤ 1+1/10^9
  intDisk : ∀ z v, Integrable (fun d => ‖(L z d).a v‖^2) μ
  intNumber : ∀ z, Integrable (fun d => (L z d).number (x z)) μ
  intPairD : ∀ z, Integrable (fun d => (L z d).contact (x z)) μ
  intGauss : ∀ z, Integrable (fun d => ‖(L z d).a (x z)‖^2) γ
  intPairG : ∀ z, Integrable (fun d => (L z d).contact (x z)) γ
  coverD : ∀ z, (∫ d, (L z d).contact (x z) ∂μ) ≤ 4*q z
  coverG : ∀ z, (∫ d, (L z d).contact (x z) ∂γ) ≤ 1.2699*q z
  parseval : ∀ z v, Tendsto (fun N => ∑ j ∈ range N, radial j * ‖(M z).a j v‖^2) atTop
    (𝓝 (∫ d, ‖(L z d).a v‖^2 ∂μ))
  bessel : ∀ z N, (∑ j ∈ range N, (4/5:ℝ)^j * ‖(M z).a j (x z)‖^2) ≤
    ∫ d, ‖(L z d).a (x z)‖^2 ∂γ

namespace FieldData
variable {β E F G H ρ μ γ}
variable (D : FieldData β E F G H ρ μ γ)

def h : ℝ := ∫ z, ‖D.x z‖^2 ∂ρ
def Q : ℝ := ∫ z, D.q z ∂ρ
def one (j : ℕ) : ℝ := ∫ z, ‖(D.M z).a j (D.x z)‖^2 ∂ρ
def two (j k : ℕ) : ℝ := ∫ z, ‖(D.M z).b j ((D.M z).a k (D.x z))‖^2 ∂ρ

lemma h_nonneg : 0 ≤ D.h := integral_nonneg fun _ => sq_nonneg _
lemma Q_nonneg : 0 ≤ D.Q := integral_nonneg D.qpos
lemma two_nonneg (j k : ℕ) : 0 ≤ D.two j k := integral_nonneg fun _ => sq_nonneg _

lemma outer_bound {f : Z → ℝ} (a b : ℝ) (hi : Integrable f ρ)
    (he : ∀ z, f z ≤ a * ‖D.x z‖^2 + b * D.q z) :
    (∫ z, f z ∂ρ) ≤ a * D.h + b * D.Q := by
  rw [h,Q,← integral_const_mul,← integral_const_mul,
    ← integral_add (D.intX.const_mul a) (D.intQ.const_mul b)]
  exact integral_mono hi ((D.intX.const_mul a).add (D.intQ.const_mul b)) he

variable [FiniteDimensional ℂ F] [IsFiniteMeasure γ]

theorem gaussian_bound (N : ℕ) :
    (∑ j ∈ range N, (4/5:ℝ)^j * D.one j) ≤ 5.001*D.h + 0.635*D.Q := by
  let f := fun j z => (4/5:ℝ)^j * ‖(D.M z).a j (D.x z)‖^2
  have hi (j : ℕ) (_ : j ∈ range N) : Integrable (f j) ρ := (D.intOne j).const_mul _
  have he : (∑ j ∈ range N, (4/5:ℝ)^j * D.one j) =
      ∫ z, ∑ j ∈ range N, f j z ∂ρ := by
    rw [integral_finset_sum _ hi]
    simp only [f, one, integral_const_mul]
  rw [he]
  refine D.outer_bound _ _ (integrable_finset_sum _ hi) fun z => (D.bessel z N).trans ?_
  exact gaussian_local (D.L z) (D.x z) γ D.massG (D.lo z) (D.up z)
    (D.intGauss z) (D.intPairG z) _ (D.qpos z) (D.coverG z)

theorem cost_bound (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m) (three : ∀ j, D.one j = mixture X j) :
    Summable (fun m => cost m * X m) ∧ (∑' m, cost m * X m) ≤ 5.001*D.h + 0.635*D.Q := by
  apply cost_of_modes X hx
  intro N
  simp_rw [← three]
  exact D.gaussian_bound N

variable [FiniteDimensional ℂ E] [IsFiniteMeasure μ]

omit [IsFiniteMeasure γ] in
theorem moment_bound :
    localMass D.two ≤ 36 * (6*D.Q + (1+1/10^9)^2*36*D.h) := by
  let f := fun n j z => radial j * radial (n-j) *
    ‖(D.M z).b j ((D.M z).a (n-j) (D.x z))‖^2
  have hi (n j : ℕ) (_ : j ∈ range (n+1)) : Integrable (f n j) ρ :=
    (D.intTwo j (n-j)).const_mul _
  have hs (n : ℕ) (_ : n ∈ range 31) :
      Integrable (fun z => ∑ j ∈ range (n+1), f n j z) ρ := integrable_finset_sum _ (hi n)
  have he : localMass D.two =
      ∫ z, ∑ n ∈ range 31, ∑ j ∈ range (n+1), f n j z ∂ρ := by
    rw [integral_finset_sum _ hs]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_finset_sum _ (hi n)]
    simp only [f, two, integral_const_mul]
  rw [he, show 36 * (6*D.Q + (1+1/10^9)^2*36*D.h) =
    (36*(1+1/10^9)^2*36)*D.h + (36*6)*D.Q by ring]
  refine D.outer_bound _ _ (integrable_finset_sum _ hs) fun z => ?_
  have low (d : Ω) : 0 < (D.L z d).κ := by linarith only [D.lo z d]
  have h := disk_local (D.M z) (D.L z) (D.x z) μ D.massD low (D.up z)
    (D.intDisk z) (D.parseval z) (D.intNumber z) (D.intPairD z) _ (D.coverD z)
  exact h.trans_eq (by ring)

-- The two energies, single- and two-mode masses are now actual integrals.
-- Only the channel identities, auxiliary identity, disk/contact comparison
-- and the single-contraction and error estimates remain in this last step.
theorem comparison (h₂ err : ℝ) (X : ℕ → ℝ)
    (A : ∀ t, AuxGram t) (Gm : ∀ d, GensGram d)
    (ha : ∀ t, t < 4 → (A t).PosSemidef) (hg : ∀ d, d ≤ 30 → (Gm d).PosSemidef)
    (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (single : (1-1/10^9)*D.h + (∑' m, exchange m * X m) + D.Q ≤ h₂)
    (disk : 1.954 * zZero Gm ≤ D.Q)
    (aux_id : auxValue A =
      (etaNum:ℝ)/scale*D.h + (∑' m, coeff m * X m) + fourValue Gm + err)
    (err_le : err ≤ (1/10^5) * (∑' m, cost m * X m))
    (three : ∀ j, D.one j = mixture X j)
    (four : ∀ n ≤ 30, (∑ j ∈ range (n+1), D.two j (n-j)) = modeMass Gm n) :
    0.1905*D.h + 0.00746*D.Q ≤ h₂ := by
  obtain ⟨hc,y⟩ := D.cost_bound X hX three
  exact refined_comparison D.h h₂ D.Q err X D.two A Gm ha hg hX hx1 hc
    D.h_nonneg D.Q_nonneg single disk aux_id err_le y D.two_nonneg four D.moment_bound

#print axioms cost_bound
#print axioms moment_bound
#print axioms comparison
end FieldData
end
end Gap
