import Gap.LandauChannels
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace Theta
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

def p := ((square M h).p:ℂ)
def r := p h / M
def a (M : ℕ) := (2:ℝ)/M
def c (M : ℕ) := (↑(√(√(a M))):ℂ)

include h in
lemma mpos : 0 < M := by omega
lemma p_ne : p h ≠ 0 := Complex.ofReal_ne_zero.mpr (square M h).pos.ne'
lemma p_sq : p h ^ 2 = π * (M:ℂ) := by
  unfold p square
  exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ π*(M:ℝ)))
lemma r_mul : r h * M = p h := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (mpos h).ne')
lemma r_p : r h * p h = π := by
  rw [r,div_mul_eq_mul_div,← sq,p_sq,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (mpos h).ne')]
lemma r_sq : r h ^ 2 = (π:ℂ) / M := by
  rw [sq,show r h * r h = r h * (p h / M) from rfl,← mul_div_assoc,r_p]

def arg (z : ℂ) (t : ℤ) := z^2/2 + 2*ii*z*(r h*(t:ℂ)) - (r h*(t:ℂ))^2
def center (z : ℂ) (i : Fin M) := (p h / (π:ℂ)) * (z + ii*(r h*(i.val:ℂ)))
def tau (M : ℕ) := ii * (M:ℂ)
include h in
lemma tau_pos : 0 < (tau M).im := by simp [tau,mpos h]
def f (z : ℂ) (i : Fin M) :=
  c M * Complex.exp (arg h z i.val) * jacobiTheta₂ (center h z i) (tau M)

lemma entire : Differentiable ℂ (f h) := by
  apply differentiable_pi.mpr
  intro i
  have hc : Differentiable ℂ (fun z => center h z i) := by unfold center; fun_prop
  have hj : Differentiable ℂ (fun z => jacobiTheta₂ (center h z i) (tau M)) :=
    (show Differentiable ℂ (jacobiTheta₂ · (tau M)) from
      fun z => differentiableAt_jacobiTheta₂_fst z (tau_pos h)).comp hc
  exact Differentiable.mul (by unfold arg; fun_prop) hj

lemma residue (z : ℂ) (i : Fin M) (n : ℤ) :
    Complex.exp (arg h z (i.val + (M:ℤ)*n)) =
      Complex.exp (arg h z i.val) * jacobiTheta₂_term n (center h z i) (tau M) := by
  have hr : r h * ((i.val:ℂ) + M*n) = r h * i.val + p h*(n:ℂ) := by
    rw [mul_add,← mul_assoc,r_mul]
  simp only [arg,jacobiTheta₂_term,center,tau,Int.cast_add,Int.cast_natCast,Int.cast_mul,hr,
    ← Complex.exp_add]
  congr 1
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp
  ring_nf
  simp only [Complex.I_sq,p_sq]
  ring

def waveAt (z : ℂ) (t : ℤ) := dress z * (c M * Complex.exp (arg h z t))
lemma residue_series (z : ℂ) (i : Fin M) :
    HasSum (fun n : ℤ => waveAt h z (i.val + (M:ℤ)*n)) (sectionAt (f h) z i) := by
  have hv := (hasSum_jacobiTheta₂_term (center h z i) (tau_pos h)).mul_left
    (c M * Complex.exp (arg h z i.val))
  simpa only [waveAt,residue,sectionAt,Pi.smul_apply,smul_eq_mul,f,mul_assoc] using hv.mul_left (dress z)
#print axioms entire
#print axioms residue_series
end Theta
end
end Gap.Torus.Period
