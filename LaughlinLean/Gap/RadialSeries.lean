import Gap.PolynomialTrace
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

lemma radial_series (u : ℕ → C(P.Cell,E)) (f : P.Cell → ℂ → E) (hc : Continuous f.uncurry)
    (hs : ∀ z, Series (fun i => u i z) (f z)) (r : ℝ) :
    HasSum (fun i => (r^2)^i * modeEnergy u i) (averageNorm P fun z θ => f z (orbit r θ)) := by
  let v := fun i => (weightRoot i:ℂ) • u i
  have h : HasSum (generating (modeEnergy v) (r^2))
      (averageNorm P fun z θ => f z (orbit r θ)) := by
    apply total_parseval
    · have hmap := hc.comp ((continuous_fst (X := P.Cell) (Y := ℝ)).prodMk
        ((orbit_cont r).comp continuous_snd))
      exact hmap
    intro z θ
    refine (hs z (orbit r θ)).congr_fun fun i => ?_
    rw [orbit_pow,mul_smul]
    simp only [v,ContinuousMap.smul_apply]
    change wave i θ • ((r:ℂ)^i • ((weightRoot i:ℂ)⁻¹ • ((weightRoot i:ℂ) • u i z))) = _
    rw [inv_smul_smul₀ (root_ne i)]
  refine h.congr_fun fun i => ?_
  simp only [generating,v,modeEnergy,ContinuousMap.smul_apply,norm_smul,mul_pow,
    weightRoot,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt
      (by positivity : (0:ℝ) ≤ i.factorial),integral_const_mul]
  field_simp

def convolutionExp (Y : ℕ → ℝ) (q : ℝ) (T : ℕ) :=
  ∑ i ∈ range (T+1), (1/((T-i).factorial:ℝ)) * (q^(T-i) * Y i)

lemma exp_series {Y : ℕ → ℝ} {s y : ℝ} (q : ℝ)
    (h : HasSum (fun i => s^i * Y i) y) :
    HasSum (fun j => s^j * convolutionExp Y q j) (exp (q*s) * y) := by
  have he := NormedSpace.expSeries_div_hasSum_exp ℝ (q*s)
  rw [← Real.exp_eq_exp_ℝ] at he
  have hu := hasSum_sum_range_mul_of_summable_norm h.summable.norm he.summable.norm
  rw [he.tsum_eq,h.tsum_eq,mul_comm y] at hu
  refine hu.congr_fun fun j => ?_
  rw [convolutionExp,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [show s^j = s^m * s^(j-m) by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hm))],mul_pow]
  ring

lemma radial_unique {X Y : ℕ → ℝ}
    (h : ∀ r : ℝ, ∃ v, HasSum (fun i => (r^2)^i * X i) v ∧ HasSum (fun i => (r^2)^i * Y i) v) :
    ∀ j, X j = Y j := by
  intro j
  apply sub_eq_zero.mp
  refine series_zero (fun k => X k - Y k) ?_ j
  intro s hs
  obtain ⟨v,hx,hy⟩ := h (√s)
  simpa only [Real.sq_sqrt hs.le,mul_sub,sub_self] using hx.sub hy
#print axioms radial_series
end SymFour
end
end Gap.Torus.Period
