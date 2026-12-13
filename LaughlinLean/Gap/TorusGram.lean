import Gap.Small

namespace Gap.Torus.Period
noncomputable section
open Matrix Gap.Fock MeasureTheory Real Finset
open scoped InnerProductSpace ComplexOrder

/-- The mass condition alone rules out using the same cover for small flux. -/
theorem mass_obstruction {Z : Type*} [MeasurableSpace Z] (ρ μ : Measure Z)
    [IsFiniteMeasure ρ] [IsFiniteMeasure μ] (hm : μ.real Set.univ = 36)
    (hc : μ ≤ ENNReal.ofReal 4 • ρ) : 9 ≤ ρ.real Set.univ := by
  have h := ENNReal.toReal_mono (b := (ENNReal.ofReal 4 • ρ) Set.univ)
    (by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hc Set.univ)
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  rw [Measure.real] at hm ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : Period} {m : ℕ}

def cellGram (v : Fin m → C(P.Cell,E)) : CMat m :=
  fun i j => ∫ z, ⟪v i z,v j z⟫_ℂ ∂P.rho

lemma cellGram_psd (v : Fin m → C(P.Cell,E)) : (cellGram v).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [cellGram, Complex.star_def, ← integral_conj, inner_conj_symm]
  intro c
  let f := fun z => ∑ i, c i • v i z
  let b := fun i j z => (starRingEnd ℂ) (c i) * (⟪v i z,v j z⟫_ℂ * c j)
  have hi (i j) : Integrable (b i j) P.rho := cint _
    (continuous_const.mul ((((v i).continuous.inner (𝕜 := ℂ) (v j).continuous)).mul continuous_const))
  have h (z) : (↑(‖f z‖^2) : ℂ) = ∑ i, ∑ j, b i j z := by
    have hself : ⟪f z,f z⟫_ℂ = (‖f z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
    rw [Complex.ofReal_pow, ← hself]
    unfold f
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    rw [inner_sum]
    apply sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_smul_right]
    unfold b
    ring
  have eq : star c ⬝ᵥ (cellGram v) *ᵥ c = ↑(∫ z, ‖f z‖^2 ∂P.rho) := by
    rw [← integral_complex_ofReal]
    simp only [h]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def, mul_sum, cellGram]
    apply sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp only [b, integral_const_mul, integral_mul_const]
  rw [eq, Complex.nonneg_iff]
  exact ⟨by simpa using (integral_nonneg (μ := P.rho) (f := fun z => ‖f z‖^2) (fun _ => sq_nonneg _)),
    (Complex.ofReal_im _).symm⟩

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
    {U : P.SectionData β} (S : U.SeriesData)

def deltaJet (i k : ℕ) : C(P.Cell, ℂ) :=
  ⟨fun z => kernel (S.jet i z) (S.jet k z) - if i=k then 1 else 0,
    (cont_kernel (S.jet i).continuous (S.jet k).continuous).sub continuous_const⟩

/-- The coefficients of √2 B_p, so the factor 2 in the integrated pairing
    is already included when taking the Gram of these vectors. -/
def cluster (x : Space β (n+5)) (p : ℕ) : C(P.Cell, Space β (n+3)) :=
  ⟨fun z => ∑ i ∈ range (p+1), (√((p.choose i:ℝ)/2^p) : ℂ) •
      annihilate (n+3) (S.jet i z) (annihilate (n+4) (S.jet (p-i) z) x),
    continuous_finset_sum _ fun i _ => continuous_const.smul
      (cont_ann (S.jet i).continuous (cont_ann (S.jet (p-i)).continuous continuous_const))⟩

def triple (x : Space β (n+5)) (p j : ℕ) : C(P.Cell, Space β (n+2)) :=
  ⟨fun z => annihilate (n+2) (S.jet j z) (cluster S x p z),
    cont_ann (S.jet j).continuous (cluster S x p).continuous⟩

def jetError (x : Space β (n+5)) : ℝ :=
  Commutator.actual P.rho (fun _ a b => deltaJet S a.i b.i) (fun _ a => triple S x a.p a.j)

theorem small_of_modes (x : Space β (n+5)) (X : ℕ → ℝ) (hx : ∀ m, 0 ≤ X m)
    (three : ∀ j, ((S.toFrame n).field x).one j = mixture X j)
    (hc : ∀ i < 7, ∀ k < 7, ∀ z, ‖deltaJet S i k z‖ ≤ 1/10^9)
    (hw : ∀ p < 4, ∀ j < 7, (∫ z, ‖triple S x p j z‖^2 ∂P.rho) ≤ Commutator.low X) :
    jetError S x ≤ (1/10^5) * ∑' m, cost m * X m := by
  apply Commutator.small _ X hx (((S.toFrame n).field x).cost_bound X hx three).1
  · intro t _ a ha b hb
    exact hc _ (index_bounds ha).2.2.1 _ (index_bounds hb).2.2.1
  · intro t _ a ha
    exact hw _ (index_bounds ha).1 _ (index_bounds ha).2.1

#print axioms mass_obstruction
#print axioms cellGram_psd
#print axioms small_of_modes
end
end Gap.Torus.Period
