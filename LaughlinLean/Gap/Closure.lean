import Gap.Three
namespace Gap

-- h = expectation of H, h₂ = expectation of H². The quantities below
-- are scalar inputs, not a definition of the torus Hamiltonian.
theorem close (h h₂ Q Z₀ Z B err : ℝ) (X : ℕ → ℝ)
    (hX : ∀ m, 0 ≤ X m) (hx1 : X 1 = 0)
    (ha : Summable fun m => coeff m * X m)
    (hb : Summable fun m => exchange m * X m)
    (hc : Summable fun m => cost m * X m)
    (hh : 0 ≤ h) (hq : 0 ≤ Q)
    (single : (1-1/10^9)*h + (∑' m, exchange m * X m) + Q ≤ h₂)
    (disk : 1.954*Z₀ ≤ Q)
    (aux : 0 ≤ (etaNum:ℝ)/scale*h + (∑' m, coeff m * X m) + B + err)
    (err_le : err ≤ (1/10^5) * (∑' m, cost m * X m))
    (four : B ≤ 1.87 * Z₀ + (12/10^6) * Z)
    (Yle : (∑' m, cost m * X m) ≤ 5.001*h + 0.635*Q)
    (Zle : Z ≤ 1801*h + 225*Q) :
    0.145*h + 0.002*Q ≤ h₂ := by
  have tri := three_sum X hX hx1 ha hb hc
  rw [data_check.1] at aux
  norm_num [scale] at aux
  linarith only [hh,hq,single,disk,aux,err_le,four,Yle,Zle,tri]

theorem eigenvalue_bound {lam Q : ℝ} (pos : 0 < lam) (hq : 0 ≤ Q)
    (closed : 0.145 * lam + 0.002 * Q ≤ lam ^ 2) :
    (29:ℝ)/200 ≤ lam := by
  apply le_of_mul_le_mul_right _ pos
  linarith

#print axioms close
#print axioms eigenvalue_bound
end Gap
