import Gap.Kernel
import Gap.Bridge

namespace Gap
noncomputable section
open scoped ComplexOrder

-- Auxiliary Gram coordinates include the sqrt(u) weights, but not 1/scale.
def auxValue (A : ∀ t, AuxGram t) : ℝ :=
  ∑ t ∈ Finset.range 4, pairing (raw t) (A t) / (scale : ℝ)

def zZero (G : ∀ D, GensGram D) : ℝ :=
  ∑ D ∈ Finset.range 16, zeroPart D (G D)

def zTrace (G : ∀ D, GensGram D) : ℝ :=
  ∑ D ∈ Finset.range 16, tracePart D (G D)

def fourValue (G : ∀ D, GensGram D) : ℝ :=
  ∑ D ∈ Finset.range 16, interaction D (G D)

theorem auxValue_nonneg (A : ∀ t, AuxGram t) (ha : ∀ t, t < 4 → (A t).PosSemidef) :
    0 ≤ auxValue A := by
  apply Finset.sum_nonneg
  intro t ht
  have h := Finset.mem_range.mp ht
  exact div_nonneg (pairing_nonneg (ha t h) (shape_aux t h) (aux_nonneg t h))
    (Nat.cast_nonneg _)

-- The full four-body representation identity is proved on the pullback.
theorem four_identity (G : ∀ D, GensGram D) :
    (∑ D ∈ Finset.range 16, pairing (fourTab D) (G D) / (scale * (extra D : ℝ))) =
    1.87 * zZero G + 11 / 10^6 * zTrace G - fourValue G := by
  unfold zZero zTrace fourValue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun D h =>
    block_identity kernelAssembly D (Finset.mem_range.mp h) (G D)

theorem four_bound (G : ∀ D, GensGram D) (hg : ∀ D, D < 16 → (G D).PosSemidef) :
    fourValue G ≤ 1.87 * zZero G + 11 / 10^6 * zTrace G := by
  apply sub_nonneg.mp
  rw [← four_identity]
  apply Finset.sum_nonneg
  intro D hd
  have h := Finset.mem_range.mp hd
  exact div_nonneg (pairing_nonneg (hg D h) (shape_four kernelAssembly D h)
    (four_nonneg D h)) (mul_nonneg (Nat.cast_nonneg _) (good_scales D h).1.le)

-- No abstract positive functionals, four_id, sign of Z, or separate
-- summability assumptions for the finite coefficient and exchange terms.
-- The hypotheses about the actual field and the analytic bounds remain.
theorem gram_comparison (h h₂ Q err : ℝ) (X : ℕ → ℝ)
    (A : ∀ t, AuxGram t) (G : ∀ D, GensGram D)
    (ha : ∀ t, t < 4 → (A t).PosSemidef) (hg : ∀ D, D < 16 → (G D).PosSemidef)
    (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (hc : Summable fun m => cost m * X m)
    (hh : 0 ≤ h) (hq : 0 ≤ Q)
    (single : (1-1/10^9)*h + (∑' m, exchange m * X m) + Q ≤ h₂)
    (disk : 1.954 * zZero G ≤ Q)
    (aux_id : auxValue A =
      (etaNum:ℝ)/scale*h + (∑' m, coeff m * X m) + fourValue G + err)
    (err_le : err ≤ (1/10^5) * (∑' m, cost m * X m))
    (Yle : (∑' m, cost m * X m) ≤ 5.001*h + 0.635*Q)
    (Zle : zTrace G ≤ 1801*h + 225*Q) :
    0.1795*h + 0.00646*Q ≤ h₂ := by
  have aux := auxValue_nonneg A ha
  rw [aux_id] at aux
  exact sharp_close h h₂ Q (zZero G) (zTrace G) (fourValue G) err X hX hx1 hc hh hq
    single disk aux err_le (four_bound G hg) Yle Zle

#print axioms four_identity
#print axioms four_bound
#print axioms gram_comparison
end
end Gap
