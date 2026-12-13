import Gap.Gauge

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def orbit (r θ : ℝ) := coord (polarCoord.symm (r,θ))
lemma orbit_eq (r θ) : orbit r θ = (r:ℂ) * Complex.exp (θ * Complex.I) := by
  change Complex.measurableEquivRealProd.symm (polarCoord.symm (r,θ)) = _
  rw [Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, Complex.polarCoord_symm_apply,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma orbit_cont (r) : Continuous (orbit r) := by simp only [funext (orbit_eq r)]; fun_prop
lemma orbit_norm (r θ) : ‖orbit r θ‖ = |r| := by
  rw [orbit_eq,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma orbit_pow (r θ : ℝ) (j : ℕ) : orbit r θ ^ j = wave j θ * (r:ℂ)^j := by
  rw [orbit_eq, mul_pow, ← Complex.exp_nat_mul, wave]
  rw [show (j:ℂ) * (θ * Complex.I) = j * Complex.I * θ by ring, mul_comm]

def taylor (f : ℂ → E) (j : ℕ) := (j.factorial:ℂ)⁻¹ • iteratedDeriv j f 0
omit [FiniteDimensional ℂ E] in
@[simp] lemma taylor_zero (f : ℂ → E) : taylor f 0 = f 0 := by simp [taylor]
lemma taylor_sum {f : ℂ → E} (hf : Differentiable ℂ f) (d : ℂ) :
    HasSum (fun j => d^j • taylor f j) (f d) := by
  simpa only [sub_zero,taylor,smul_comm (d^_)] using Complex.hasSum_taylorSeries_of_entire hf 0 d

lemma wave_sum {f : ℂ → E} (hf : Differentiable ℂ f) (r θ : ℝ) :
    HasSum (fun j => wave j θ • ((r:ℂ)^j • taylor f j)) (f (orbit r θ)) := by
  simpa only [orbit_pow, mul_smul] using taylor_sum hf (orbit r θ)

def extract (g : ℝ → E) (j : ℕ) :=
  (2*π)⁻¹ • ∫ θ in angles, conj (wave j θ) • g θ

theorem extract_sum (g : ℝ → E) (v : ℕ → E)
    (hg : ∀ θ, HasSum (fun j => wave j θ • v j) (g θ)) (i : ℕ) :
    extract g i = v i := by
  have hs : Summable (fun j => ‖v j‖) := by
    simpa only [norm_smul, wave_norm, one_mul] using (hg 0).summable.norm
  let F := fun j θ => (conj (wave i θ) * wave j θ) • v j
  have hf (j) : IntegrableOn (F j) angles := by
    have h : Continuous (F j) := ((Complex.continuous_conj.comp (wave_cont i)).mul
      (wave_cont j)).smul continuous_const
    exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hns : Summable (fun j => ∫ θ in angles, ‖F j θ‖) := by
    simp only [F,norm_smul,norm_mul,Complex.norm_conj,wave_norm,one_mul,setIntegral_const,
      smul_eq_mul]
    exact hs.mul_left _
  have he (θ) : conj (wave i θ) • g θ = ∑' j, F j θ := by
    simpa only [F,mul_smul] using ((hg θ).const_smul (conj (wave i θ))).tsum_eq.symm
  unfold extract
  simp only [he]
  rw [← integral_tsum_of_summable_integral_norm hf hns, tsum_eq_single i]
  · have e (θ) : F i θ = v i := by
      unfold F
      rw [mul_comm, Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm,one_pow,
        Complex.ofReal_one,one_smul]
    simp only [e,setIntegral_const,angles,Real.volume_real_Ioo,
      max_eq_left (by positivity : 0 ≤ 2*π),show π - -π = 2*π by ring,
      inv_smul_smul₀ (by positivity : 2*π ≠ 0)]
  · intro j hji
    unfold F
    rw [integral_smul_const, orthogonal _ _ (Ne.symm hji), zero_smul]

theorem extract_taylor {f : ℂ → E} (hf : Differentiable ℂ f) (r : ℝ) (i : ℕ) :
    extract (fun θ => f (orbit r θ)) i = (r:ℂ)^i • taylor f i :=
  extract_sum _ _ (wave_sum hf r) i

lemma angle_mean {f : ℂ → E} (hf : Differentiable ℂ f) (r : ℝ) :
    (∫ θ in angles, f (orbit r θ)) = (2*π) • f 0 := by
  have h := extract_taylor hf r 0
  simp only [extract, wave, Nat.cast_zero, zero_mul, Complex.exp_zero, map_one, one_smul,
    pow_zero,taylor_zero] at h
  rw [← h, smul_inv_smul₀ (by positivity : 2*π ≠ 0)]

lemma taylor_cont {Z : Type*} [MetricSpace Z] [LocallyCompactSpace Z]
    {f : Z → ℂ → E} (hc : Continuous f.uncurry) (hd : ∀ z, Differentiable ℂ (f z)) (j) :
    Continuous fun z => taylor (f z) j := by
  let g := fun z θ => conj (wave j θ) • f z (orbit 1 θ)
  have h : Continuous (Function.uncurry g) :=
    (Complex.continuous_conj.comp ((wave_cont j).comp continuous_snd)).smul
      (hc.comp (continuous_fst.prodMk ((orbit_cont 1).comp continuous_snd)))
  have hh := continuous_parametric_integral_of_continuous (μ := volume)
    (f := g) (s := Set.Icc (-π) π) h isCompact_Icc
  have he (z) : taylor (f z) j = (2*π)⁻¹ • ∫ θ in Set.Icc (-π) π, g z θ := by
    simpa only [extract,angles,Complex.ofReal_one,one_pow,one_smul,g,
      Measure.restrict_congr_set Ioo_ae_eq_Icc] using (extract_taylor (hd z) 1 j).symm
  simp only [he]
  exact continuous_const.smul hh

lemma mode_bound {g : ℝ → ℂ} {v : ℕ → ℂ}
    (hg : ∀ θ, HasSum (fun j => wave j θ * v j) (g θ))
    {C : ℝ} (hc : ∀ θ, ‖g θ‖ ≤ C) (i : ℕ) : ‖v i‖ ≤ C := by
  rw [← extract_sum g v hg i, extract, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict angles) := by unfold angles; infer_instance
  have h : ‖∫ θ in angles, conj (wave i θ) • g θ‖ ≤ C * (volume.restrict angles).real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with θ
    simp only [norm_smul,Complex.norm_conj,wave_norm,one_mul]
    exact hc θ
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real, angles,Real.volume_real_Ioo,
    max_eq_left (by linarith [pi_pos] : 0 ≤ π - -π),show π - -π = 2*π by ring] at h
  rw [inv_mul_le_iff₀ (by positivity),mul_comm (2*π)]
  exact h

#print axioms extract_taylor
#print axioms taylor_cont
#print axioms mode_bound
end
end Gap.Torus.Period
