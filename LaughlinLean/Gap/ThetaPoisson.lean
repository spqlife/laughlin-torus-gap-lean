import Gap.ThetaProduct
import Gap.ThetaImages
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace Theta
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

lemma poisson (he : Even M) (z w : ℂ) (l : ℤ) :
    (∑' t : ℤ, correlate h z w l t) = ∑' k : ℤ, (boundary h).term z w (k,l) := by
  have ha : 0 < (a M:ℂ).re := a_pos h
  simp only [correlate,gauss_left,tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic ha (b h z w l)]
  have hc : c M ^ 2 ≠ 0 := by
    apply pow_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    have := a_pos h
    positivity
  rw [← c_sq h,mul_comm (c M ^ 2),mul_assoc,← mul_assoc (c M ^ 2),
    mul_one_div_cancel hc,one_mul,← tsum_mul_left]
  exact tsum_congr fun k => gauss_right h he z w k l

lemma summable_images {P : Period} (B : P.Boundary) (z w : ℂ) : Summable (B.term z w) := by
  have hs : Summable (fun k => exp (-P.lengthSq k/4)) := by
    have he (k) : exp (-P.lengthSq k/4) = P.cross k + (if k = 0 then 1 else 0) := by
      by_cases hk : k = 0
      · simp [cross,hk,lengthSq]
      simp [cross,hk,Ne.symm hk]
    simp only [he]
    exact P.cross_summable.add (hasSum_ite_eq (0:Lattice) (1:ℝ)).summable
  apply Summable.of_norm_bounded _ (hs.mul_left (exp (‖w-z‖^2/2)))
  intro k
  dsimp only
  rw [Boundary.term_norm,← Real.exp_add,Real.exp_le_exp,← vec_sq]
  have ht : ‖P.vec k‖ ≤ ‖w + P.vec k - z‖ + ‖w-z‖ := by
    simpa using norm_sub_le (w + P.vec k - z) (w-z)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (‖w+P.vec k-z‖-‖w-z‖)]

theorem expansion (he : Even M) (z w : ℂ) :
    HasSum ((boundary h).term z w) (kernel (sectionAt (f h) z) (sectionAt (f h) w)) := by
  have ht := summable_images (boundary h) z w
  have hv := ((Equiv.prodComm ℤ ℤ).summable_iff.mpr ht).tsum_prod
  simp only [Function.comp_apply] at hv
  rw [(Equiv.prodComm ℤ ℤ).tsum_eq] at hv
  rw [full_product]
  simp only [poisson h he]
  simp only [Equiv.prodComm_apply,Prod.swap_prod_mk] at hv
  rw [← hv]
  exact ht.hasSum
#print axioms expansion
end Theta
end
end Gap.Torus.Period
