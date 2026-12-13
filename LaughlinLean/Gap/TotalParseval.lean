import Gap.MixSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def averageNorm (P : Period) (F : P.Cell → ℝ → E) :=
  (2*π)⁻¹ * ∫ θ in angles, ∫ z, ‖F z θ‖^2 ∂P.rho

lemma total_parseval (v : ℕ → C(P.Cell,E)) (F : P.Cell → ℝ → E) (hc : Continuous F.uncurry)
    (r : ℝ) (he : ∀ z θ, HasSum (fun j => wave j θ •
      ((r:ℂ)^j • ((√(j.factorial:ℝ):ℂ)⁻¹ • v j z))) (F z θ)) :
    HasSum (generating (modeEnergy v) (r^2)) (averageNorm P F) := by
  let g := fun z θ => ‖F z θ‖^2
  let A := fun z => (2*π)⁻¹ * ∫ θ in angles, g z θ
  let b := fun j z => generating (fun k => ‖v k z‖^2) (r^2) j
  have hi : Integrable g.uncurry (P.rho.prod (volume.restrict angles)) := by
    have h : IntegrableOn g.uncurry (Set.univ ×ˢ angles) (P.rho.prod volume) :=
      (((hc.norm.pow 2).continuousOn).integrableOn_compact
        (isCompact_univ.prod isCompact_Icc)).mono_set
          (Set.prod_mono (Set.Subset.refl _) Set.Ioo_subset_Icc_self)
    rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  have ha : Integrable A P.rho := hi.integral_prod_left.const_mul _
  have hb (j) : Integrable (b j) P.rho := cint _ (continuous_const.mul
    (((v j).continuous.norm.pow 2).div_const _))
  have hp (j z) : 0 ≤ b j z := by unfold b generating; positivity
  have hz (z) : HasSum (fun j => b j z) (A z) := by
    apply (wave_parseval _ _ (he z)).congr_fun
    intro j
    simp only [b,generating,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ (j.factorial:ℝ)),
      ← pow_mul,mul_comm j, pow_mul (|r|) 2 j,sq_abs]
    ring
  have ht := tendsto_integral_of_dominated_convergence (μ := P.rho)
    (F := fun n z => ∑ j ∈ range n, b j z) (f := A) A
    (fun n => (integrable_finset_sum _ fun j _ => hb j).aestronglyMeasurable) ha
    (fun n => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun j _ => hp j z)]
      exact (hz z).summable.sum_le_tsum _ (fun j _ => hp j z) |>.trans_eq (hz z).tsum_eq)
    (Eventually.of_forall fun z => (hz z).tendsto_sum_nat)
  have hsum (n : ℕ) : (∫ z, ∑ j ∈ range n, b j z ∂P.rho) =
      ∑ j ∈ range n, generating (modeEnergy v) (r^2) j := by
    rw [integral_finset_sum _ fun j _ => hb j]
    simp only [b,generating,integral_const_mul,integral_div,modeEnergy]
  have hv : (∫ z, A z ∂P.rho) = averageNorm P F := by
    unfold A averageNorm
    rw [integral_const_mul,integral_integral_swap hi]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by
    have h : 0 ≤ modeEnergy v j := integral_nonneg fun _ => sq_nonneg _
    unfold generating
    positivity)]
  simpa only [hsum,hv] using ht
#print axioms total_parseval
end
end Gap.Torus.Period
