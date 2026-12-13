import Gap.ThetaGaussian
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace Theta
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

def boundary : (square M h).Boundary where
  alpha _ := 1
  zero := rfl
  unit _ := norm_one
  inverse _ := (map_one _).symm

lemma vec_eq (k l : ℤ) : (square M h).vec (k,l) = p h * k + ii*(p h*l) := by
  apply Complex.ext <;> simp [p,vec,step,coord,zsmul_eq_mul,mul_comm]

lemma phase_even (he : Even M) (n : ℤ) :
    Complex.exp (p h^2 * ii * n) = 1 := by
  rw [p_sq]
  obtain ⟨m,hm⟩ := he
  rw [hm,Nat.cast_add,show (π:ℂ) * ((m:ℂ)+m) * ii * n = (↑((m:ℤ)*n):ℂ) * (2*π*ii) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma square_phase (he : Even M) (k l : Lattice) :
    phase ((square M h).vec k) ((square M h).vec l) = 1 := by
  rcases k with ⟨a,b⟩
  rcases l with ⟨c,d⟩
  rw [phase,vec_eq,vec_eq]
  simp only [map_add,map_mul,map_intCast,p_conj,Complex.conj_I]
  refine Eq.trans ?_ (phase_even h he (b*c-a*d))
  congr 1
  push_cast
  ring

lemma gauss_arg (z w : ℂ) (k l : ℤ) :
    -(π:ℂ) / (a M:ℂ) * ((k:ℂ) + ii * b h z w l)^2 =
      -(p h * k - z + conj w + ii*(p h*l))^2 / 2 := by
  have ha : (π:ℂ)/(a M:ℂ) = p h^2/2 := by
    rw [a,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast,p_sq,div_div_eq_mul_div]
  have hb : p h * ((k:ℂ)+ii*b h z w l) = p h * k - z + conj w + ii*(p h*l) := by
    rw [mul_add,mul_left_comm (p h) ii,b,mul_div_cancel₀ _ (p_ne h)]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [neg_div,ha,← hb,mul_pow]
  ring

set_option maxHeartbeats 500000 in
lemma gauss_right (he : Even M) (z w : ℂ) (k l : ℤ) :
    Complex.exp (offset h z w l) * Complex.exp
      (-(π:ℂ) / (a M:ℂ) * ((k:ℂ) + ii * b h z w l)^2) =
    (boundary h).term z w (k,l) := by
  rw [gauss_arg,Boundary.term,Boundary.chi,show (boundary h).alpha (k,l) = 1 from rfl,one_mul,
    flat,phase,← Complex.exp_add,← Complex.exp_add]
  conv_rhs => rw [← mul_one (Complex.exp _),← phase_even h he (-(k*l)),← Complex.exp_add]
  congr 1
  rw [vec_eq]
  simp only [offset,map_add,map_mul,p_conj,Complex.conj_I,map_intCast,Int.cast_neg,Int.cast_mul]
  ring_nf
  rw [Complex.I_sq]
  ring
#print axioms gauss_right
end Theta
end
end Gap.Torus.Period
