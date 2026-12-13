import Gap.Ordering
import Gap.Occupation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar Parseval at each vector is sufficient. Recover strong convergence
by polarization and a finite real orthonormal basis. -/
namespace Gap
noncomputable section
open scoped InnerProductSpace
open Filter Topology Finset MeasureTheory
variable {E F G H β Ω : Type*} [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace Ω]

def test (v : E) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

lemma test_apply (u v : E) : test u v = (⟪u,v⟫_ℂ).re := rfl

lemma vector_limit [FiniteDimensional ℂ E] (f : ℕ → E) (x : E)
    (h : ∀ v, Tendsto (fun n => test v (f n)) atTop (𝓝 (test v x))) :
    Tendsto f atTop (𝓝 x) := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  letI := FiniteDimensional.trans ℝ ℂ E
  let b := stdOrthonormalBasis ℝ E
  have he (v : E) : ∑ i, test (b i) v • b i = v := by
    have e := b.sum_repr v
    simp only [OrthonormalBasis.repr_apply_apply] at e
    exact e
  have ht := tendsto_finset_sum (f := fun i n => test (b i) (f n) • b i)
    (a := fun i => test (b i) x • b i) univ fun i _ => (h (b i)).smul_const (b i)
  simpa only [he] using ht

def polar (u x : F) := (‖u+x‖^2 - ‖u‖^2 - ‖x‖^2) / 2

lemma polar_eq (u x : F) : polar u x = (⟪x,u⟫_ℂ).re := by
  rw [polar, norm_add_sq (𝕜 := ℂ), inner_re_symm, RCLike.re_to_complex]
  ring

lemma test_number (L : Ladder E F G H) (u x : E) :
    test u (L.number x) = polar (L.a u) (L.a x) := by
  rw [test_apply, ← RCLike.re_to_complex, inner_re_symm, Ladder.number, L.adjA,
    RCLike.re_to_complex, polar_eq]

lemma test_partial (M : Modes ℕ β E F G) (N : ℕ) (w : ℕ → ℝ) (u x : E) :
    test u (M.partialNumber (range N) w x) =
    ((∑ j ∈ range N, w j * ‖M.a j (u+x)‖^2) -
     (∑ j ∈ range N, w j * ‖M.a j u‖^2) -
     (∑ j ∈ range N, w j * ‖M.a j x‖^2)) / 2 := by
  rw [Modes.partialNumber, map_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [test_apply, ← RCLike.re_to_complex, inner_re_symm, inner_smul_left,
      Complex.conj_ofReal, M.adjA, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← polar_eq, polar, map_add]
  ring

variable [FiniteDimensional ℂ E]

theorem parseval_limit (M : Modes ℕ β E F G) (L : Ω → Ladder E F G H)
    (μ : Measure Ω) (w : ℕ → ℝ)
    (hi : ∀ v, Integrable (fun d => ‖(L d).a v‖^2) μ)
    (hp : ∀ v, Tendsto (fun N => ∑ j ∈ range N, w j * ‖M.a j v‖^2) atTop
      (𝓝 (∫ d, ‖(L d).a v‖^2 ∂μ)))
    (x : E) (hn : Integrable (fun d => (L d).number x) μ) :
    Tendsto (fun N => M.partialNumber (range N) w x) atTop
      (𝓝 (∫ d, (L d).number x ∂μ)) := by
  letI := FiniteDimensional.complete ℂ E
  apply vector_limit
  intro u
  have he : test u (∫ d, (L d).number x ∂μ) =
      ((∫ d, ‖(L d).a (u+x)‖^2 ∂μ) - (∫ d, ‖(L d).a u‖^2 ∂μ) -
        (∫ d, ‖(L d).a x‖^2 ∂μ)) / 2 := by
    rw [← (test u).integral_comp_comm hn, ← integral_sub (hi (u+x)) (hi u),
      ← integral_sub (f := fun d => ‖(L d).a (u+x)‖^2 - ‖(L d).a u‖^2) ((hi (u+x)).sub (hi u)) (hi x), ← integral_div]
    simp only [test_number, polar, map_add]
  simp only [test_partial, he]
  exact (((hp (u+x)).sub (hp u)).sub (hp x)).div_const _

#print axioms parseval_limit
end
end Gap
