import Gap.Assemble
import Gap.Closure

/-! This file has no dependency on the optional native check. -/
namespace Gap
theorem aux_nonneg (i : ℕ) (hi : i < 4) : Nonneg (raw i) := by
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases casesI with rfl|rfl|rfl|rfl
  · exact aux0_psd
  · exact aux1_psd
  · exact aux2_psd
  · exact aux3_psd
theorem four_nonneg (i : ℕ) (hi : i < 16) : Nonneg (fourTab i) := by
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact four0_psd
  · exact four1_psd
  · exact four2_psd
  · exact four3_psd
  · exact four4_psd
  · exact four5_psd
  · exact four6_psd
  · exact four7_psd
  · exact four8_psd
  · exact four9_psd
  · exact four10_psd
  · exact four11_psd
  · exact four12_psd
  · exact four13_psd
  · exact four14_psd
  · exact four15_psd

-- A positive linear functional on forms covers sums of squares and
-- integrated real/imaginary components once a representation is supplied.
structure Evaluation where
  apply : (Vec → ℝ) →ₗ[ℝ] ℝ
  positive : ∀ f, (∀ v, 0 ≤ f v) → 0 ≤ apply f

noncomputable def total (n : ℕ) (M : ℕ → Tab) (E : ℕ → Evaluation) : ℝ :=
  ∑ i ∈ Finset.range n, (E i).apply (form (M i))

theorem total_nonneg {n : ℕ} {M : ℕ → Tab} (E : ℕ → Evaluation)
    (ok : ∀ i, i < n → Nonneg (M i)) : 0 ≤ total n M E := by
  apply Finset.sum_nonneg
  intro i h
  exact (E i).positive _ (ok i (Finset.mem_range.mp h))

-- Stated on real scalars, with the two representation identities and the
-- continuous estimates explicitly exposed. No torus realization is assumed
-- to have been constructed by Lean.
theorem comparison (h h₂ Q Z₀ Z B err : ℝ) (X : ℕ → ℝ)
    (A F : ℕ → Evaluation)
    (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (ha : Summable fun m => coeff m * X m)
    (hb : Summable fun m => exchange m * X m)
    (hc : Summable fun m => cost m * X m)
    (hh : 0 ≤ h) (hq : 0 ≤ Q) (hz : 0 ≤ Z)
    (single : (1-1/10^9)*h + (∑' m, exchange m * X m) + Q ≤ h₂)
    (disk : 1.954*Z₀ ≤ Q)
    (aux_id : total 4 raw A =
      (etaNum:ℝ)/scale*h + (∑' m, coeff m * X m) + B + err)
    (four_id : total 16 fourTab F = 1.87 * Z₀ + (11/10^6) * Z - B)
    (err_le : err ≤ (1/10^5) * (∑' m, cost m * X m))
    (Yle : (∑' m, cost m * X m) ≤ 5.001*h + 0.635*Q)
    (Zle : Z ≤ 1801*h + 225*Q) :
    0.145*h + 0.002*Q ≤ h₂ := by
  have aux := total_nonneg A aux_nonneg
  have four := total_nonneg F four_nonneg
  rw [aux_id] at aux
  rw [four_id] at four
  exact close h h₂ Q Z₀ Z B err X hX hx1 ha hb hc hh hq single disk aux err_le
    (by linarith only [four,hz]) Yle Zle

theorem occupation (n : ℕ) : 2*n ≤ 2 + n*(n-1) := by
  rcases n with _|_|n
  · decide
  · decide
  · rw [show n+1+1-1=n+1 by omega]
    nlinarith

theorem error_absorb (m : ℕ) (hm : m ≤ 9) : (1 : ℝ) ≤ 13 * cost m := by
  have h : (8/11:ℝ)^9 ≤ (8/11:ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  unfold cost
  linarith

#print axioms comparison
#print axioms error_absorb
end Gap
