import Gap.Disk

namespace Gap
noncomputable section
open Finset
open scoped ComplexOrder

def radial (j : ℕ) : ℝ := ∫ x in (0:ℝ)..36, Real.exp (-x) * x^j / j.factorial

def localMass (Y : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ range 31, ∑ j ∈ range (n+1), radial j * radial (n-j) * Y j (n-j)

theorem disk_trace (G : ∀ D, GensGram D) (hg : ∀ D, D ≤ 30 → (G D).PosSemidef)
    (Y : ℕ → ℕ → ℝ) (hy : ∀ j k, 0 ≤ Y j k)
    (modes : ∀ n ≤ 30, (∑ j ∈ range (n+1), Y j (n-j)) = modeMass G n)
    (h Q : ℝ) (hh : 0 ≤ h) (hq : 0 ≤ Q)
    (moment : localMass Y ≤ 36 * (6*Q + (1+1/10^9)^2*36*h)) :
    zTrace G ≤ 801*h + 134*Q := by
  have e : 0.81 * (∑ n ∈ range 31, modeMass G n) ≤ localMass Y := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hn' : n ≤ 30 := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [← modes n hn',mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hy _ _)
    have hj' := mem_range.mp hj
    rw [radial,radial,disk_integral,disk_integral]
    exact disk_product _ _ (by omega)
  linarith only [trace_coverage G hg, e, hh, hq, moment]

-- Conditional on the torus estimates for the disk of squared radius 36.
theorem refined_comparison (h h₂ Q err : ℝ) (X : ℕ → ℝ) (Y : ℕ → ℕ → ℝ)
    (A : ∀ t, AuxGram t) (G : ∀ D, GensGram D)
    (ha : ∀ t, t < 4 → (A t).PosSemidef) (hg : ∀ D, D ≤ 30 → (G D).PosSemidef)
    (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (hc : Summable fun m => cost m * X m)
    (hh : 0 ≤ h) (hq : 0 ≤ Q)
    (single : (1-1/10^9)*h + (∑' m, exchange m * X m) + Q ≤ h₂)
    (disk : 1.954 * zZero G ≤ Q)
    (aux_id : auxValue A =
      (etaNum:ℝ)/scale*h + (∑' m, coeff m * X m) + fourValue G + err)
    (err_le : err ≤ (1/10^5) * (∑' m, cost m * X m))
    (Yle : (∑' m, cost m * X m) ≤ 5.001*h + 0.635*Q)
    (hy : ∀ j k, 0 ≤ Y j k)
    (modes : ∀ n ≤ 30, (∑ j ∈ range (n+1), Y j (n-j)) = modeMass G n)
    (moment : localMass Y ≤ 36 * (6*Q + (1+1/10^9)^2*36*h)) :
    0.1905*h + 0.00746*Q ≤ h₂ := by
  have aux := auxValue_nonneg A ha
  rw [aux_id,data_check.1] at aux
  norm_num [scale] at aux
  have tri := sharp_sum X hX hx1 (summable_coeff X) (summable_exchange X hX hc) hc
  have four := four_bound G (fun d hd => hg d (by omega))
  have trace := disk_trace G hg Y hy modes h Q hh hq moment
  linarith only [tri,aux,four,trace,hh,hq,single,disk,err_le,Yle]

theorem refined_eigenvalue {lam Q : ℝ} (pos : 0 < lam) (hq : 0 ≤ Q)
    (bound : 0.1905*lam + 0.00746*Q ≤ lam^2) : (381:ℝ)/2000 ≤ lam := by
  apply le_of_mul_le_mul_right _ pos
  linarith

#print axioms disk_trace
#print axioms refined_comparison
#print axioms refined_eigenvalue
end
end Gap
