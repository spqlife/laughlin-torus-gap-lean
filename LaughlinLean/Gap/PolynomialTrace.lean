import Gap.GeneratorDiagonal
import Gap.BinOrtho
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

open scoped InnerProductSpace
variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def ray (T : ℕ) (v : ℕ → C(P.Cell,E)) (a : ℂ) (z : P.Cell) :=
  ∑ j ∈ range (T+1), a^j • v j z
def mass (T : ℕ) (v : ℕ → C(P.Cell,E)) (a : ℂ) := ∫ z, ‖ray T v a z‖^2 ∂P.rho
def trace (T : ℕ) (v : ℕ → C(P.Cell,E)) :=
  ∑ j ∈ range (T+1), fac T j * modeEnergy v j

lemma ray_cont (T) (v : ℕ → C(P.Cell,E)) : Continuous (ray T v).uncurry :=
  continuous_finset_sum (range (T+1)) fun i _ =>
    ((continuous_fst (X := ℂ) (Y := P.Cell)).pow i).smul ((v i).continuous.comp continuous_snd)

lemma mass_cont (T) (v : ℕ → C(P.Cell,E)) : Continuous (mass T v) := by
  have h : Continuous (Function.uncurry (fun a z => ‖ray T v a z‖^2)) :=
    (ray_cont T v).norm.pow 2
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := P.rho) h isCompact_univ

lemma mass_average (T) (v : ℕ → C(P.Cell,E)) (r : ℝ) :
    (2*π)⁻¹ * (∫ θ in angles, mass T v (orbit r θ)) =
      ∑ p ∈ range (T+1), (r^2)^p * modeEnergy v p := by
  let f := fun z θ => ‖ray T v (orbit r θ) z‖^2
  have hf : Continuous f.uncurry := by
    have h := (ray_cont T v).comp (((orbit_cont r).comp
      (continuous_snd (X := P.Cell) (Y := ℝ))).prodMk continuous_fst)
    exact h.norm.pow 2
  have hi : Integrable f.uncurry (P.rho.prod (volume.restrict angles)) := by
    have h : IntegrableOn f.uncurry (Set.univ ×ˢ angles) (P.rho.prod volume) :=
      (hf.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.Subset.refl _) Set.Ioo_subset_Icc_self)
    rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at h
  have he (z) : (∫ θ in angles, f z θ) =
      2*π * ∑ p ∈ range (T+1), ‖(r:ℂ)^p • v p z‖^2 := by
    rw [← wave_finite (fun p => (r:ℂ)^p • v p z) (T+1)]
    simp only [f,ray,polyWave,orbit_pow,mul_smul]
  change (2*π)⁻¹ * (∫ θ in angles, ∫ z, f z θ ∂P.rho) = _
  rw [← integral_integral_swap hi]
  simp only [he,integral_const_mul,inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]
  rw [integral_finset_sum _ (fun p _ => cint P.rho
    ((continuous_const.smul (v p).continuous).norm.pow 2))]
  refine sum_congr rfl fun p _ => ?_
  simp only [modeEnergy,norm_smul,norm_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    ← pow_mul,mul_comm p 2,pow_mul |r| 2 p,sq_abs,integral_const_mul]

theorem trace_identity (T) (v : ℕ → C(P.Cell,E)) (w : ℕ → ℕ → C(P.Cell,E))
    (c : ℕ → ℝ) (h : ∀ a, mass T v a = ∑ d ∈ range (T+1), c d * mass T (w d) a) :
    trace T v = ∑ d ∈ range (T+1), c d * trace T (w d) := by
  have hu (j) (hj : j ≤ T) :
      modeEnergy v j = ∑ d ∈ range (T+1), c d * modeEnergy (w d) j := by
    refine poly_unique T (modeEnergy v)
      (fun i => ∑ d ∈ range (T+1), c d * modeEnergy (w d) i) ?_ j hj
    intro s hs
    have he := mass_average T v (√s)
    rw [Real.sq_sqrt hs.le] at he
    rw [← he]
    simp only [h,mul_sum]
    rw [integral_finset_sum (range (T+1)) (fun d _ => angle_int (f := fun θ => c d * mass T (w d) (orbit (√s) θ))
      (continuous_const.mul ((mass_cont T (w d)).comp (orbit_cont (√s))))),mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [integral_const_mul,mul_left_comm _ (c d),mass_average,Real.sq_sqrt hs.le,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold trace
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [hu j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms trace_identity
end SymFour
end
end Gap.Torus.Period
