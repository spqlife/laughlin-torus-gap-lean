import Gap.CircleModes
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]
lemma derivative_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    HasDerivAt f (taylor (fun d => f (a+d)) 1) a := by
  have h₁ : HasDerivAt (fun d : ℂ => a+d) 1 0 := (hasDerivAt_id' _).const_add a
  have h₂ := ((hf (a+0)).hasDerivAt.comp (0:ℂ) h₁).deriv
  simp only [Function.comp_def,add_zero,mul_one] at h₂
  simp only [taylor,iteratedDeriv_one,h₂,Nat.factorial_one,Nat.cast_one,inv_one,one_smul]
  exact (hf a).hasDerivAt

lemma derivative_family {f : ℂ → Z → ℂ}
    (hc : Continuous f.uncurry) (hd : ∀ z, Differentiable ℂ fun a => f a z) :
    ∃ D : ℂ → Z → ℂ, Continuous D.uncurry ∧ ∀ a z, HasDerivAt (fun b => f b z) (D a z) a := by
  let g := fun (p : ℂ × Z) (d : ℂ) => f (p.1 + d) p.2
  have hg : Continuous g.uncurry := hc.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)
  have he (p : ℂ × Z) : Differentiable ℂ (g p) :=
    (hd p.2).comp (differentiable_const _ |>.add differentiable_id)
  exact ⟨fun a z => taylor (g (a,z)) 1, taylor_cont hg he 1,fun a z => derivative_shift (hd z) a⟩

lemma compact_holo [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {f : ℂ → Z → ℂ} (hc : Continuous f.uncurry) (hd : ∀ z, Differentiable ℂ fun a => f a z) :
    Differentiable ℂ (fun a => ∫ z, f a z ∂μ) := by
  obtain ⟨D,hD,h⟩ := derivative_family hc hd
  intro a
  obtain ⟨C,hC⟩ := ((isCompact_closedBall a 1).prod (isCompact_univ (X := Z))).exists_bound_of_continuousOn
    hD.continuousOn
  have hF (b) : Continuous (f b) := hc.comp (continuous_const.prodMk continuous_id)
  have h' : Continuous (D a) := hD.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := D)
    (bound := fun _ => C) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun b => (hF b).aestronglyMeasurable)
    (cint μ (hF a)) h'.aestronglyMeasurable
    (Eventually.of_forall fun z x hx => hC (x,z) ⟨Metric.ball_subset_closedBall hx,Set.mem_univ _⟩)
    (integrable_const C) (Eventually.of_forall fun z b _ => h b z)).2.differentiableAt

lemma conj_rigid {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ (fun a => conj (f a))) (a : ℂ) : f a = f 0 := by
  apply is_const_of_deriv_eq_zero hf _ a 0
  intro z
  let g := fun a => conj (f a)
  have line (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c : ℂ) :
      HasDerivAt (fun t : ℝ => F (z + c*t)) (deriv F z * c) 0 := by
    have h : HasDerivAt (fun t : ℂ => z + c*t) c (↑(0:ℝ)) := by
      simpa using ((hasDerivAt_id' (↑(0:ℝ) : ℂ)).const_mul c).const_add z
    simpa [Function.comp_def] using ((hF _).hasDerivAt.comp _ h).comp_ofReal
  have e (c : ℂ) : deriv g z * c = conj (deriv f z * c) :=
    (line g hg c).unique ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _
      (line f hf c))
  have h1 := e 1
  simp only [mul_one] at h1
  have hi := e Complex.I
  rw [map_mul,Complex.conj_I,← h1,mul_neg] at hi
  have hz : deriv g z * Complex.I = 0 := by linear_combination hi / 2
  have h0 := (mul_eq_zero.mp hz).resolve_right Complex.I_ne_zero
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (h1.symm.trans h0)
#print axioms compact_holo
#print axioms conj_rigid
end
end Gap.Torus.Period
