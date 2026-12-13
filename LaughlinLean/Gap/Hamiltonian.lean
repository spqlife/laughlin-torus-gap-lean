import Gap.Contact
import Gap.Polarization
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! An integrated finite-orbital contact Hamiltonian for a continuous
coefficient function on a compact domain. No LLL or torus law is imposed. -/
namespace Gap.Fock
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
variable {T : Type*} [TopologicalSpace T]

lemma cont_ann {u : T → β → ℂ} {x : T → Space β (n+1)}
    (hu : Continuous u) (hx : Continuous x) :
    Continuous (fun p => annihilate n (u p) (x p)) := by
  simp only [annihilate_eval]
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp hu).smul ((lower n i).continuous_of_finiteDimensional.comp hx)

lemma cont_create {u : T → β → ℂ} {x : T → Space β n}
    (hu : Continuous u) (hx : Continuous x) :
    Continuous (fun p => create n (u p) (x p)) := by
  simp only [create_eval]
  apply continuous_finset_sum
  intro i _
  exact (Complex.continuous_conj.comp ((continuous_apply i).comp hu)).smul
    ((raise n i).continuous_of_finiteDimensional.comp hx)

lemma cont_pair {u : T → β → ℂ} {x : T → Space β (n+2)}
    (hu : Continuous u) (hx : Continuous x) :
    Continuous (fun p => pair n (u p) (x p)) :=
  cont_ann hu (cont_ann hu hx)

omit [DecidableEq β] in
lemma cont_kernel {u v : T → β → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => kernel (u p) (v p)) := by
  unfold kernel
  exact continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hu).mul
    (Complex.continuous_conj.comp ((continuous_apply i).comp hv))

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]

lemma cint {V : Type*} [NormedAddCommGroup V] {f : Z → V} (hf : Continuous f) :
    Integrable f ρ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def twice (f : Z → Z → ℝ) := ∫ z, ∫ w, f z w ∂ρ ∂ρ

lemma twice_add {f g : Z → Z → ℝ} (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
    twice ρ (fun z w => f z w + g z w) = twice ρ f + twice ρ g := by
  have ci (a : Z → Z → ℝ) (ha : Continuous a.uncurry) :
      Integrable (fun z => ∫ w, a z w ∂ρ) ρ := by
    apply cint
    simpa using continuous_parametric_integral_of_continuous (μ := ρ) ha isCompact_univ
  have row (z : Z) : (∫ w, f z w + g z w ∂ρ) = (∫ w, f z w ∂ρ) + ∫ w, g z w ∂ρ :=
    integral_add (cint ρ (hf.comp (continuous_const.prodMk continuous_id)))
      (cint ρ (hg.comp (continuous_const.prodMk continuous_id)))
  simp only [twice, row, integral_add (ci f hf) (ci g hg)]

lemma test_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u v : V) :
    test u v = test v u := inner_re_symm (𝕜 := ℂ) _ _

lemma test_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u : V) :
    test u u = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _

omit [MetricSpace Z] [CompactSpace Z] [OpensMeasurableSpace Z] [IsFiniteMeasure ρ] in
lemma integral_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : Z → V} (hf : Integrable f ρ) :
    ‖∫ z, f z ∂ρ‖^2 = twice ρ (fun z w => test (f z) (f w)) := by
  rw [← test_self, ← (test _).integral_comp_comm hf, twice]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [test_symm, (test _).integral_comp_comm hf]

variable (u : C(Z, β → ℂ))

lemma vertex_int (x : Space β (n+2)) :
    Integrable (fun z => vertex n (u z) x) ρ :=
  cint ρ (cont_create u.continuous (cont_create u.continuous (cont_pair u.continuous
    (continuous_const (y := x)))))

def hamiltonian (n : ℕ) : Space β (n+2) →ₗ[ℂ] Space β (n+2) where
  toFun x := ∫ z, vertex n (u z) x ∂ρ
  map_add' x y := by simp only [map_add, integral_add (vertex_int ρ u x) (vertex_int ρ u y)]
  map_smul' c x := by simp only [map_smul, integral_smul, RingHom.id_apply]

theorem energy (x : Space β (n+2)) :
    test x (hamiltonian ρ u n x) = ∫ z, ‖pair n (u z) x‖^2 ∂ρ := by
  change test x (∫ z, vertex n (u z) x ∂ρ) = _
  rw [← (test x).integral_comp_comm (vertex_int ρ u x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [test_apply, vertex, LinearMap.comp_apply, pair_adjoint']
  exact test_self (pair n (u z) x)

theorem square_energy (x : Space β (n+4)) :
    ‖hamiltonian ρ u (n+2) x‖^2 =
      twice ρ (fun z w => direct (u z) (u w) x) +
      twice ρ (fun z w => singleTerm (u z) (u w) x) +
      twice ρ (fun z w => doubleTerm (u z) (u w) x) := by
  have h₁ := u.continuous.comp (continuous_fst (Y := Z))
  have h₂ := u.continuous.comp (continuous_snd (X := Z))
  have p₁ := cont_pair h₁ (continuous_const (y := x))
  have p₂ := cont_pair h₂ (continuous_const (y := x))
  have a : Continuous (Function.uncurry (fun z w => direct (u z) (u w) x)) :=
    (cont_pair h₂ p₁).norm.pow 2
  have b : Continuous (Function.uncurry (fun z w => singleTerm (u z) (u w) x)) :=
    Complex.continuous_re.comp ((continuous_const.mul (cont_kernel h₁ h₂)).mul
      ((cont_ann h₂ p₁).inner (𝕜 := ℂ) (cont_ann h₁ p₂)))
  have c : Continuous (Function.uncurry (fun z w => doubleTerm (u z) (u w) x)) :=
    Complex.continuous_re.comp ((continuous_const.mul ((cont_kernel h₁ h₂).pow 2)).mul
      (p₁.inner (𝕜 := ℂ) p₂))
  change ‖∫ z, vertex (n+2) (u z) x ∂ρ‖^2 = _
  rw [integral_sq ρ (vertex_int ρ u x), ← twice_add ρ a b,
    ← twice_add ρ (f := fun z w => direct (u z) (u w) x + singleTerm (u z) (u w) x)
      (a.add b) c]
  simp only [test_apply,contact_square]

#print axioms energy
#print axioms square_energy
end
end Gap.Fock
