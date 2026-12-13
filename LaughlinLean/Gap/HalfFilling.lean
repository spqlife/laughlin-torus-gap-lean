import Gap.ThetaModel
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
open scoped InnerProductSpace

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n k : ℕ}
  (L : P.Landau β)

theorem coercive (x : Space β (n+5)) :
    (381:ℝ)/2000 * (⟪x,hamiltonian P.rho L.U.base (n+3) x⟫_ℂ).re ≤
      ‖hamiltonian P.rho L.U.base (n+3) x‖^2 := by
  have he := (L.S.toFrame n).quadratic_bound x (L.channels x)
  have hp := ((L.S.toFrame n).field x).Q_nonneg
  change (381:ℝ)/2000 * (⟪x,hamiltonian P.rho (L.S.toFrame n).u (n+3) x⟫_ℂ).re ≤
    ‖hamiltonian P.rho (L.S.toFrame n).u (n+3) x‖^2
  linarith only [he,hp]

theorem eigen_gap (y : sector β (n+5) (k+2)) (hy : y ≠ 0) (lam : ℂ)
    (eig : fixedHamiltonian P.rho L.U.base (n+3) k y = lam • y) :
    lam.im = 0 ∧ (lam = 0 ∨ (381:ℝ)/2000 ≤ lam.re) := by
  have he : hamiltonian P.rho L.U.base (n+3) y.val = lam • y.val := congrArg Subtype.val eig
  have hx : y.val ≠ 0 := fun hv => hy (Submodule.coe_eq_zero.mp hv)
  have hh := hamiltonian_symmetric (ρ := P.rho) L.U.base y.val y.val
  rw [he,inner_smul_left,inner_smul_right] at hh
  have hcon := mul_right_cancel₀ (inner_self_ne_zero.mpr hx) hh
  have hi := Complex.conj_eq_iff_im.mp hcon
  have hr := Complex.conj_eq_iff_re.mp hcon
  have hp := hamiltonian_positive (ρ := P.rho) L.U.base y.val
  rw [he,← hr,inner_smul_right,Complex.re_ofReal_mul,show (⟪y.val,y.val⟫_ℂ).re = ‖y.val‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hp
  have hn := nonneg_of_mul_nonneg_left hp (pow_pos (norm_pos_iff.mpr hx) 2)
  refine ⟨hi,?_⟩
  rcases hn.eq_or_lt with hz|hz
  · left
    rw [← hr,← hz,Complex.ofReal_zero]
  right
  exact L.fixed_landau_gap y hy _ hz (by rw [hr,eig])
end Landau

namespace Theta

/-- The truncated space and its exact number sector both have degree m+2. -/
def contact {M : ℕ} (h : 32 ≤ M) (he : Even M) (m : ℕ) :=
  fixedHamiltonian (square M h).rho (model h he).U.base m m

theorem spectrum_gap {M : ℕ} (h : 32 ≤ M) (he : Even M) (m : ℕ) (hm : 3 ≤ m)
    {z : ℂ} (hz : z ∈ spectrum ℂ (contact h he m)) :
    z.im = 0 ∧ (z = 0 ∨ (381:ℝ)/2000 ≤ z.re) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
  obtain ⟨x,hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  exact (model h he).eigen_gap (n := n) (k := n+3) x hx.2 z hx.apply_eq_smul

def halfFilling (N : ℕ) (hN : 16 ≤ N) :=
  contact (M := 2*N) (by omega) (even_two_mul N) (N-2)

theorem half_filling_gap (N : ℕ) (hN : 16 ≤ N) {z : ℂ}
    (hz : z ∈ spectrum ℂ (halfFilling N hN)) :
    z.im = 0 ∧ (z = 0 ∨ (381:ℝ)/2000 ≤ z.re) :=
  spectrum_gap (M := 2*N) (by omega) (even_two_mul N) (N-2) (by omega) hz
#print axioms Landau.coercive
#print axioms Landau.eigen_gap
#print axioms spectrum_gap
#print axioms half_filling_gap
end Theta
end
end Gap.Torus.Period
