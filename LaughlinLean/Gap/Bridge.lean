import Gap.Gram
import Gap.Sharp
import Mathlib.Tactic.FieldSimp

namespace Gap
noncomputable section
open scoped ComplexOrder

-- Gram coordinates of the generators in §7.1, including possible dependencies.
abbrev GensGram (D : ℕ) := CMat (gens D).length
abbrev AuxGram (t : ℕ) := CMat ((inds t).length + 1)

def traceWeight (D i j : ℕ) : ℤ :=
  ((List.range (D/2+1)).map fun r => fixedWeight D i j r).sum

-- Keep the uncontracted four-body part separate from the target coefficients.
def scatter (D a b : ℕ) : ℤ :=
  ((List.range 4).map fun t =>
    ((inds t).map fun x => ((inds t).map
      (contract D (values D a) (values D b) t x)).sum).sum).sum

def pull {D : ℕ} (w : ℕ → ℕ → ℝ) (G : GensGram D) : ℝ :=
  ∑ i : Fin (gens D).length, ∑ j : Fin (gens D).length, w i j * (G i j).re

def zeroPart (D : ℕ) (G : GensGram D) : ℝ :=
  pull (fun i j => fixedWeight D i j 0) G

def tracePart (D : ℕ) (G : GensGram D) : ℝ :=
  pull (fun i j => traceWeight D i j) G

def interaction (D : ℕ) (G : GensGram D) : ℝ :=
  pull (fun i j => (scatter D i j : ℝ) / (scale * (divisor D : ℝ))) G

lemma good_scales (D : ℕ) (hd : D < 16) :
    0 < (extra D : ℝ) ∧ 0 < (divisor D : ℝ) := by
  have h : ((List.range 16).all fun d => decide (0 < extra d ∧ 0 < divisor d)) = true := by
    decide +kernel
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h D (List.mem_range.mpr hd))

lemma shape_aux (t : ℕ) (ht : t < 4) : Shape (raw t) ((inds t).length + 1) := by
  have h : ((List.range 4).all fun d =>
    (raw d).map List.length == (List.range ((inds d).length + 1)).reverse.map Nat.succ) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h t (List.mem_range.mpr ht))

lemma shape_four (ok : checkAssembly = true) (D : ℕ) (hd : D < 16) :
    Shape (fourTab D) (gens D).length := by
  have h := List.all_eq_true.mp ok D (List.mem_range.mpr hd)
  simp only [compD, Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1

lemma normalized_entry (ok : checkAssembly = true) (D : ℕ) (hd : D < 16)
    (i j : Fin (gens D).length) :
    (entry (fourTab D) i j : ℝ) / (scale * (extra D : ℝ)) =
    1.87 * (fixedWeight D i j 0 : ℝ) + 11/10^6 * (traceWeight D i j : ℝ) -
      (scatter D i j : ℝ) / (scale * (divisor D : ℝ)) := by
  obtain ⟨he,hv⟩ := good_scales D hd
  have h := unpack ok D i j hd i.isLt j.isLt
  change (extra D:ℤ) * (goalEntry D i j * divisor D - scatter D i j) =
    (divisor D:ℤ) * entry (fourTab D) i j at h
  have hr : (extra D:ℝ) * ((goalEntry D i j:ℝ) * divisor D - scatter D i j) =
    (divisor D:ℝ) * entry (fourTab D) i j := by exact_mod_cast h
  change (extra D:ℝ) * (((187 * (scale / 100 : ℕ) * fixedWeight D i j 0 +
    11 * (scale / 10^6 : ℕ) * traceWeight D i j : ℤ) : ℝ) * divisor D -
    scatter D i j) = _ at hr
  norm_num [scale] at hr ⊢
  field_simp
  linarith only [hr]

theorem block_identity (ok : checkAssembly = true) (D : ℕ) (hd : D < 16) (G : GensGram D) :
    pairing (fourTab D) G / (scale * (extra D : ℝ)) =
    1.87 * zeroPart D G + 11/10^6 * tracePart D G - interaction D G := by
  simp only [pairing, zeroPart, tracePart, interaction, pull, Finset.sum_div, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_right_comm, normalized_entry ok D hd i j]
  ring

theorem block_bound (ok : checkAssembly = true) (D : ℕ) (hd : D < 16)
    (G : GensGram D) (hg : G.PosSemidef) :
    interaction D G ≤ 1.87 * zeroPart D G + 11/10^6 * tracePart D G := by
  apply sub_nonneg.mp
  rw [← block_identity ok D hd G]
  exact div_nonneg (pairing_nonneg hg (shape_four ok D hd) (four_nonneg D hd))
    (mul_nonneg (Nat.cast_nonneg _) (good_scales D hd).1.le)

#print axioms block_identity
#print axioms block_bound
end
end Gap
