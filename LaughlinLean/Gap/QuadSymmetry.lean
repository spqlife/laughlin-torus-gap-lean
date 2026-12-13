import Gap.PowerSym
import Gap.QuadSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
lemma sym_sum (T) (u : ℕ → ℕ → ℕ → ℕ → E) (h v) :
    sym (fun a b c d => sum4 T (fun i j k l => (a^i*b^j*c^k*d^l) • u i j k l)) h v =
      sum4 T (fun i j k l => ((2:ℂ)⁻¹ * four i j k l h v) • u i j k l) := by
  simp only [← sym_eq,sym,sum4,← sum_add_distrib,← add_smul]

lemma in_sum4 {T : ℕ} (u : ℕ → ℕ → ℕ → ℕ → ℂ → ℂ → E)
    (hu : ∀ i j k l, i+j+k+l=T → InSpace T (u i j k l)) :
    InSpace T (fun h v => sum4 T fun i j k l => u i j k l h v) := by
  unfold sum4
  apply InSpace.sum
  intro i hi
  apply InSpace.sum
  intro j hj
  apply InSpace.sum
  intro k hk
  simp only [mem_range] at hi hj hk
  exact hu i j k _ (by omega)

lemma sym_mem (T) (u : ℕ → ℕ → ℕ → ℕ → E) :
    InSpace T (sym (fun a b c d => sum4 T (fun i j k l => (a^i*b^j*c^k*d^l) • u i j k l))) := by
  have he := funext fun h => funext (sym_sum T u h)
  rw [he]
  refine in_sum4 (fun i j k l h v => ((2:ℂ)⁻¹ * four i j k l h v) • u i j k l) ?_
  rintro i j k l rfl
  exact ((four_mem i j k l).scale ((2:ℂ)⁻¹)).vector _

lemma sym_const (f : ℂ → ℂ → ℂ → ℂ → E)
    (h₁ : ∀ a b c d, f a b c d = f b a c d)
    (h₂ : ∀ a b c d, f a b c d = f a c b d)
    (h₃ : ∀ a b c d, f a b c d = f a b d c) (h v) :
    (12:ℂ)⁻¹ • sym f h v = f h h (-h+v) (-h-v) := by
  have he : sym f h v = (12:ℂ) • f h h (-h+v) (-h-v) := by
    simp only [sym,h₁,h₂,h₃]
    module
  rw [he,inv_smul_smul₀ (by norm_num : (12:ℂ) ≠ 0)]

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
lemma homo_perm (x : Space β (n+5)) {f : ℂ → β → ℂ} (hf : Differentiable ℂ f) (T) (h v) :
    (12:ℂ)⁻¹ • sym (fun a b c d => homogeneous x (taylor f) a b c d T) h v =
      homogeneous x (taylor f) h h (-h+v) (-h-v) T := by
  apply sym_const
  · intro a b c d
    have hu := quad_series x hf a b c d
    rw [show (fun t => quad x (f (a*t)) (f (b*t)) (f (c*t)) (f (d*t))) =
      (fun t => quad x (f (b*t)) (f (a*t)) (f (c*t)) (f (d*t))) from
        funext fun t => swap₁ _ _ _ _ _] at hu
    exact congrFun (hu.unique (quad_series x hf b a c d)) T
  · intro a b c d
    have hu := quad_series x hf a b c d
    rw [show (fun t => quad x (f (a*t)) (f (b*t)) (f (c*t)) (f (d*t))) =
      (fun t => quad x (f (a*t)) (f (c*t)) (f (b*t)) (f (d*t))) from
        funext fun t => swap₂ _ _ _ _ _] at hu
    exact congrFun (hu.unique (quad_series x hf a c b d)) T
  intro a b c d
  have hu := quad_series x hf a b c d
  rw [show (fun t => quad x (f (a*t)) (f (b*t)) (f (c*t)) (f (d*t))) =
    (fun t => quad x (f (a*t)) (f (b*t)) (f (d*t)) (f (c*t))) from
      funext fun t => swap₃ _ _ _ _ _] at hu
  exact congrFun (hu.unique (quad_series x hf a b d c)) T
#print axioms homo_perm
end SymFour
end
end Gap.Torus.Period
