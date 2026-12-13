import Gap.ThreeGram
import Gap.CenterShift
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

lemma pair_shift (d : ℂ) :
    (∫ z, ‖pair (n+3) (germ L.f (P.posC z) d) x‖^2 ∂P.rho) =
      exp (2*‖d‖^2) * ((L.S.toFrame n).field x).h := by
  let f := fun z => ‖pair (n+3) (sectionAt L.f z) x‖^2
  have hc : Continuous f := (cont_pair L.section_cont continuous_const).norm.pow 2
  have hp (k z) : f (z+P.vec k) = f z := by
    simp only [f,L.magnetic,pair_scalar,norm_smul,norm_pow,Boundary.chi_norm,one_pow,one_mul]
  have h := P.shift_complex (f := fun z => (f z:ℂ)) (Complex.continuous_ofReal.comp hc)
    (fun k z => congrArg Complex.ofReal (hp k z)) d
  simp only [integral_complex_ofReal,Complex.ofReal_inj] at h
  change _ = _ * ∫ z, f (P.posC z) ∂P.rho
  rw [← h,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [f,recenter,pair_scalar,norm_smul,norm_pow,norm_mul,phase_norm,dress,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_one,one_pow,mul_pow,← mul_assoc]
  simp only [sq (exp _ ^ 2),sq (exp _),← Real.exp_add]
  rw [show 2*‖d‖^2+ (-‖d‖^2/2+ -‖d‖^2/2+ (-‖d‖^2/2+ -‖d‖^2/2))=0 by ring,Real.exp_zero,one_mul]

def rawPair (i : ℕ) := ((↑(√(2^i:ℝ)):ℂ)/weightRoot i) • cluster L.S x i
lemma pair_avg (r : ℝ) : averageNorm P (fun z θ =>
      pair (n+3) (germ L.f (P.posC z) (orbit r θ)) x) =
      exp (2*r^2) * ((L.S.toFrame n).field x).h := by
  simp only [averageNorm,pair_shift,orbit_norm,sq_abs]
  rw [setIntegral_const,Measure.real,angles,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [pi_pos]),smul_eq_mul,show π - -π = 2*π by ring,
    inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]

lemma raw_series (z) : Series (fun i => L.rawPair x i z)
    (fun d => pair (n+3) (germ L.f (P.posC z) d) x) := by
  intro d
  refine (L.clusters x z d).congr_fun fun i => ?_
  simp only [rawPair,ContinuousMap.smul_apply,smul_smul]

lemma pair_series (r : ℝ) :
    HasSum (fun i => (r^2)^i * modeEnergy (L.rawPair x) i)
      (exp (2*r^2) * ((L.S.toFrame n).field x).h) := by
  let F := fun z d => pair (n+3) (germ L.f (P.posC z) d) x
  have h₁ := P.posC_cont.comp (continuous_fst (X := P.Cell) (Y := ℂ))
  have hg := (germ_cont L.entire.continuous).comp (h₁.prodMk continuous_snd)
  have hc := cont_pair hg (continuous_const (y := x))
  have hh := radial_series (L.rawPair x) F hc (L.raw_series x) r
  exact (L.pair_avg x r) ▸ hh

theorem cluster_mass (i : ℕ) :
    dotR (cluster L.S x i) (cluster L.S x i) = ((L.S.toFrame n).field x).h := by
  have h : ∀ j, modeEnergy (L.rawPair x) j =
      2^j / (j.factorial:ℝ) * ((L.S.toFrame n).field x).h := by
    apply radial_unique
    intro r
    refine ⟨_,L.pair_series x r,?_⟩
    have hh := NormedSpace.expSeries_div_hasSum_exp ℝ (2*r^2)
    rw [← Real.exp_eq_exp_ℝ] at hh
    refine (hh.mul_right _).congr_fun fun j => ?_
    rw [mul_pow]
    ring
  specialize h i
  simp only [modeEnergy,rawPair,ContinuousMap.smul_apply,norm_smul,norm_div,mul_pow,div_pow,
    weightRoot,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^i),Real.sq_sqrt (by positivity : (0:ℝ) ≤ i.factorial),
    integral_const_mul] at h
  rw [dotR_self]
  exact mul_left_cancel₀ (by positivity : 2^i / (i.factorial:ℝ) ≠ 0) h
#print axioms cluster_mass
end Landau
end
end Gap.Torus.Period
