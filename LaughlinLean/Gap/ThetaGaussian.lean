import Gap.ThetaOrbitals
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace Theta
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

def b (z w : ℂ) (l : ℤ) := (ii*(z-conj w)+p h*l) / p h
def offset (z w : ℂ) (l : ℤ) :=
  (z^2-z*conj z+(conj w)^2-w*conj w)/2 - 2*ii*z*(p h*l) - (p h*l)^2
lemma c_conj (M) : conj (c M) = c M := Complex.conj_ofReal _
lemma p_conj : conj (p h) = p h := Complex.conj_ofReal _
lemma r_conj : conj (r h) = r h := by rw [r,map_div₀,p_conj,map_natCast]
include h in
lemma a_pos : 0 < a M := div_pos (by norm_num) (Nat.cast_pos.mpr (mpos h))
include h in
lemma c_sq : c M ^ 2 = (a M:ℂ) ^ (1/2:ℂ) := by
  rw [c,← Complex.ofReal_pow,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (a_pos h).le]
  norm_num

lemma gauss_left (z w : ℂ) (l t : ℤ) :
    waveAt h z (t-M*l) * conj (waveAt h w t) =
      (c M ^ 2 * Complex.exp (offset h z w l)) *
        Complex.exp (-π * (a M:ℂ) * (t:ℂ)^2 + 2 * π * b h z w l * t) := by
  have ht : r h * ((t:ℂ) - M*l) = r h*t-p h*l := by
    rw [mul_sub,← mul_assoc,r_mul]
  have hb : (π:ℂ) * b h z w l = r h * (ii*(z-conj w)+p h*l) := by
    rw [b,← mul_div_assoc,← r_p h,mul_right_comm,mul_div_cancel_right₀ _ (p_ne h)]
  have ha : (π:ℂ) * (a M:ℂ) = 2 * r h ^ 2 := by
    rw [a,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast,r_sq]
    ring
  simp only [waveAt,dress_eq,arg,map_mul,c_conj,← Complex.exp_conj,
    map_add,map_sub,map_div₀,map_neg,map_ofNat,map_pow,starRingEnd_self_apply,Complex.conj_I,
    r_conj,map_intCast,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ht]
  rw [show -(π:ℂ) * (a M:ℂ) = -(2*r h^2) by rw [neg_mul,ha],
    mul_assoc (2:ℂ) π (b h z w l),hb]
  have hh (u v s t y g c : ℂ) (e : u+v+s+t=y+g) :
      Complex.exp u * (c * Complex.exp v) * (Complex.exp s * (c * Complex.exp t)) =
      c^2 * Complex.exp y * Complex.exp g := by
    rw [show Complex.exp u * (c * Complex.exp v) * (Complex.exp s * (c * Complex.exp t)) =
        c^2 * (Complex.exp u * Complex.exp v * Complex.exp s * Complex.exp t) by ring,
        ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,e,Complex.exp_add,mul_assoc]
  apply hh
  unfold offset
  ring
#print axioms c_sq
end Theta
end
end Gap.Torus.Period
