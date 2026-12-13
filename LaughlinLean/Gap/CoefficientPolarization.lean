import Gap.FourModes
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

lemma off_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ t : ℝ, f t = 0) (a : ℂ) :
    f a = 0 := by
  have h₁ : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have h₂ : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ :=
    fun x _ => (differentiable_const (𝕜 := ℂ) (0:ℂ)).analyticAt x
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact show (t:ℂ) ≠ 0 by exact_mod_cast (show 0 < t from ht).ne'
  exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ isPreconnected_univ (Set.mem_univ 0)
    (ht.frequently (Eventually.of_forall he).frequently) (Set.mem_univ a)

variable {ι : Type*} {s : Finset ι} {e : ι → ℕ}
lemma monomial_zero (hi : Set.InjOn e s) (c : ι → ℂ)
    (h : ∀ z : ℂ, (∑ i ∈ s, z^(e i) * c i) = 0) (j) (hj : j ∈ s) : c j = 0 := by
  classical
  let f := fun θ => ∑ i ∈ s, wave (e i) θ * c i
  have hz (θ) : f θ = 0 := by simpa [f,orbit_pow] using h (orbit 1 θ)
  have hs (θ) : HasSum (fun n => wave n θ * (∑ i ∈ s, if n = e i then c i else 0)) (f θ) := by
    simp only [f,mul_sum]
    refine hasSum_sum (f := fun i n => wave n θ * (if n = e i then c i else 0)) ?_
    intro i _
    apply (hasSum_ite_eq (e i) (wave (e i) θ * c i)).congr_fun
    intro n
    by_cases hn : n = e i <;> simp [hn]
  have hu := mode_bound hs (C := 0) (by simp [hz]) (e j)
  rw [sum_eq_single_of_mem j hj,if_pos rfl] at hu
  · exact norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))
  intro i hi' hij
  exact if_neg (fun h => hij (hi hi' hj h.symm))

lemma bi_zero (hi : Set.InjOn e s) (c : ι → ι → ℂ)
    (h : ∀ z : ℂ, (∑ i ∈ s, ∑ j ∈ s, conj z^(e i) * (z^(e j) * c i j)) = 0)
    (i) (hi' : i ∈ s) (j) (hj : j ∈ s) : c i j = 0 := by
  let g := fun x y : ℂ => ∑ i ∈ s, ∑ j ∈ s, (x-y*Complex.I)^(e i) *
    ((x+y*Complex.I)^(e j) * c i j)
  have hz (x y : ℂ) : g x y = 0 := by
    refine off_real (f := fun t => g x t) (by unfold g; fun_prop) (fun b => ?_) y
    refine off_real (f := fun t => g t b) (by unfold g; fun_prop) (fun a => ?_) x
    simpa only [g,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,← sub_eq_add_neg]
      using h ((a:ℂ)+b*Complex.I)
  refine monomial_zero hi (c i) (fun b => ?_) j hj
  refine monomial_zero hi (fun k => ∑ t ∈ s, b^(e t)*c k t) (fun a => ?_) i hi'
  have hv := hz ((a+b)/2) ((a-b)*Complex.I/2)
  unfold g at hv
  rw [show (a+b)/2 - (a-b)*Complex.I/2*Complex.I = a by
        rw [div_mul_eq_mul_div,mul_assoc,Complex.I_mul_I]; ring,
      show (a+b)/2 + (a-b)*Complex.I/2*Complex.I = b by
        rw [div_mul_eq_mul_div,mul_assoc,Complex.I_mul_I]; ring] at hv
  simpa only [mul_sum] using hv
#print axioms bi_zero
end SymFour
end
end Gap.Torus.Period
