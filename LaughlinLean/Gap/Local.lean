import Gap.Polarization
import Gap.Refined

namespace Gap
noncomputable section
open Filter Topology Finset MeasureTheory
variable {E F G H β Ω : Type*} [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace Ω]

lemma radial_nonneg (j : ℕ) : 0 ≤ radial j := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have hx0 := hx.1
  positivity

-- Integrated Cauchy inequality with a pointwise majorant. There is no
-- L² assumption on f beyond integrability of the majorant.
theorem integral_square {μ : Measure Ω} [IsFiniteMeasure μ] (mass : μ.real Set.univ = 36)
    {f : Ω → E} {g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ d, ‖f d‖^2 ≤ g d) :
    ‖∫ d, f d ∂μ‖^2 ≤ 36 * ∫ d, g d ∂μ := by
  let T := ‖∫ d, f d ∂μ‖
  have ht : 0 ≤ T := norm_nonneg _
  have e : (∫ d, 2*T*‖f d‖ ∂μ) ≤ ∫ d, 36*g d + T^2/36 ∂μ := by
    refine integral_mono (hf.norm.const_mul _) ((hg.const_mul _).add (integrable_const _)) ?_
    intro d
    change 2*T*‖f d‖ ≤ 36*g d + T^2/36
    linarith only [h d, sq_nonneg (36*‖f d‖-T)]
  rw [integral_const_mul, integral_add (hg.const_mul 36) (integrable_const _),
    integral_const_mul, integral_const, mass, smul_eq_mul] at e
  have ht' : T ≤ ∫ d, ‖f d‖ ∂μ := norm_integral_le_integral_norm _
  change T^2 ≤ _
  linarith only [e, mul_le_mul_of_nonneg_left ht' ht]

variable [FiniteDimensional ℂ F]

lemma pointwise_occupation (L : Ladder E F G H) (x : E)
    (lo : 1-1/10^9 ≤ L.κ) (up : L.κ ≤ 1+1/10^9) :
    ‖L.a x‖^2 ≤ (1+1/10^9)*‖x‖^2 + 0.500001 * L.contact x := by
  have hk : 0 < L.κ := by linarith
  have hp : 0 ≤ L.contact x := sq_nonneg _
  apply le_of_mul_le_mul_left _ hk
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up hk.le) (sq_nonneg ‖x‖)
  have h₂ := mul_le_mul_of_nonneg_right lo hp
  linarith only [h₁,h₂,hp,L.occupation hk x]

theorem gaussian_local (L : Ω → Ladder E F G H) (x : E)
    (γ : Measure Ω) [IsFiniteMeasure γ] (mass : γ.real Set.univ = 5)
    (lo : ∀ d, 1-1/10^9 ≤ (L d).κ) (up : ∀ d, (L d).κ ≤ 1+1/10^9)
    (hi : Integrable (fun d => ‖(L d).a x‖^2) γ)
    (hp : Integrable (fun d => (L d).contact x) γ)
    (q : ℝ) (hq : 0 ≤ q)
    (cover : (∫ d, (L d).contact x ∂γ) ≤ 1.2699*q) :
    (∫ d, ‖(L d).a x‖^2 ∂γ) ≤ 5.001*‖x‖^2 + 0.635*q := by
  let C : ℝ := (1+1/10^9)*‖x‖^2
  have e : (∫ d, ‖(L d).a x‖^2 ∂γ) ≤ ∫ d, C + 0.500001*(L d).contact x ∂γ :=
    integral_mono hi ((integrable_const _).add (hp.const_mul _))
      fun d => pointwise_occupation (L d) x (lo d) (up d)
  rw [integral_add (integrable_const _) (hp.const_mul _), integral_const_mul (0.500001 : ℝ),
      integral_const, mass, smul_eq_mul] at e
  unfold C at e
  linarith only [e,cover,hq,sq_nonneg ‖x‖]

variable [FiniteDimensional ℂ E]

theorem disk_local (M : Modes ℕ β E F G) (L : Ω → Ladder E F G H) (x : E)
    (μ : Measure Ω) [IsFiniteMeasure μ] (mass : μ.real Set.univ = 36)
    (lo : ∀ d, 0 < (L d).κ) (up : ∀ d, (L d).κ ≤ 1+1/10^9)
    (hi : ∀ v, Integrable (fun d => ‖(L d).a v‖^2) μ)
    (parseval : ∀ v, Tendsto (fun N => ∑ j ∈ range N, radial j * ‖M.a j v‖^2) atTop
      (𝓝 (∫ d, ‖(L d).a v‖^2 ∂μ)))
    (hn : Integrable (fun d => (L d).number x) μ)
    (hp : Integrable (fun d => (L d).contact x) μ)
    (q : ℝ) (cover : (∫ d, (L d).contact x ∂μ) ≤ 4*q) :
    localMass (fun j k => ‖M.b j (M.a k x)‖^2) ≤
      36*(6*q + (1+1/10^9)^2*36*‖x‖^2) := by
  let C : ℝ := (1+1/10^9)^2*‖x‖^2
  have h (d : Ω) : ‖(L d).number x‖^2 ≤ 3/2 * (L d).contact x + C := by
    refine ((L d).number_bound (lo d) x).trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lo d).le (up d) 2) (sq_nonneg _)
  have e := integral_square mass hn ((hp.const_mul (3/2)).add (integrable_const C)) h
  change ‖∫ d, (L d).number x ∂μ‖^2 ≤ 36 * ∫ d, 3/2 * (L d).contact x + C ∂μ at e
  rw [integral_add (hp.const_mul _) (integrable_const C), integral_const_mul,
      integral_const, mass, smul_eq_mul] at e
  unfold C at e
  have ht := parseval_limit M L μ radial hi parseval x hn
  exact (M.triangle_limit x _ radial radial_nonneg ht 30).trans (by linarith only [e,cover])

#print axioms gaussian_local
#print axioms disk_local
end
end Gap
