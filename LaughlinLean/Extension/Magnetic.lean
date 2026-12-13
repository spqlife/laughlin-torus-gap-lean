import Extension.ThetaBasis
import Extension.Factors
import Extension.Slices
namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock Gap.Laughlin Real Finset
open scoped ComplexConjugate
local notation "ii" => Complex.I
local notation "E" => Complex.exp
variable {M : ℕ} (h : 32 ≤ M)

lemma axes {F : ℂ → ℂ} (he : Even M)
    (hx : ∀ w, F (w+p h) = phase w (p h)*F w)
    (hy : ∀ w, F (w+ii*p h) = phase w (ii*p h)*F w) :
    ∀ k w, F (w+(square M h).vec k) = (boundary h).chi k w * F w := by
  let P := square M h
  let good := fun k => ∀ w, F (w+P.vec k) = phase w (P.vec k)*F w
  have zero : good 0 := by intro w; simp
  have add {k l} (hk : good k) (hl : good l) : good (k+l) := by
    intro w
    rw [vec_sum,← add_assoc,hl,hk,← mul_assoc]
    have t := square_phase h he k l
    change phase (P.vec k) (P.vec l) = 1 at t
    rw [← mul_one (phase w (P.vec k+P.vec l)),← t]
    simp only [phase,map_add,← Complex.exp_add]
    congr 2
    ring
  have neg {k} (hk : good k) : good (-k) := by
    intro w
    have t := hk (w + P.vec (-k))
    rw [vec_neg,add_assoc,neg_add_cancel,add_zero] at t
    rw [vec_neg]
    conv_rhs => rw [t,← mul_assoc]
    rw [show phase w (-P.vec k) * phase (w + -P.vec k) (P.vec k) = 1 by
      simp only [phase,map_add,map_neg,← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring,one_mul]
  have mul (k) (hk : good k) (n : ℤ) : good (n • k) := by
    induction n using Int.induction_on with
    | hz => simpa using zero
    | hp n ih => rw [add_smul,one_smul]; exact add ih hk
    | hn n ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact add ih (neg hk)
  have x : good (1,0) := by
    intro w
    simpa [P,vec_eq] using (show F (w+p h) = _ from hx w)
  have y : good (0,1) := by
    intro w
    simpa [P,vec_eq] using (show F (w+ii*p h) = _ from hy w)
  rintro ⟨i,j⟩ w
  have ht := add (mul _ x i) (mul _ y j)
  rw [show i • ((1,0):Lattice) + j • ((0,1):Lattice) = (i,j) by ext <;> simp] at ht
  simpa [Boundary.chi,boundary,P] using ht w

def gauge (w : ℂ) := dress w * E (w^2/2)
def liftFun (F : ℂ → ℂ) (w : ℂ) := E (w^2/2) * F (w / p h)
lemma lift_eq (F : ℂ → ℂ) (w) : sectionAt (liftFun h F) w = gauge w * F (w / p h) := by
  simp only [liftFun,gauge,sectionAt,smul_eq_mul,mul_assoc]

lemma magnetic_lift (he : Even M) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hx : ∀ z, F (z+1) = F z)
    (hy : ∀ z, F (z+ii) = E (M*A z) * F z) : IsLLL (boundary h) (liftFun h F) := by
  refine ⟨by unfold liftFun; fun_prop,axes h he ?_ ?_⟩
  · intro w
    rw [lift_eq,lift_eq,add_div,div_self (p_ne h),hx,← mul_assoc]
    simp only [gauge,dress_eq,phase,map_add,p_conj,← Complex.exp_add]
    congr 2
    ring
  · intro w
    have ha : (M:ℂ)*A (w / p h) = p h^2-2*ii*p h*w := by
      unfold A
      rw [show (M:ℂ)*(-π * ii * (ii + 2 * (w / p h))) =
        -((π:ℂ)*M)*ii*(ii + 2 * (w / p h)) by ring,← p_sq h]
      have := p_ne h
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [lift_eq,lift_eq,add_div,mul_div_cancel_right₀ _ (p_ne h),hy,ha,← mul_assoc,← mul_assoc]
    simp only [gauge,dress_eq,phase,map_add,map_mul,Complex.conj_I,p_conj,← Complex.exp_add]
    congr 2
    ring_nf
    simp only [Complex.I_sq]
    ring

def orbit (t : ℂ) := sectionAt (f h) (p h*t)

lemma independent : Wave.Independent (orbit h) := by
  intro v hv
  exact unique_coeff h fun z => by
    simpa only [orbit,mul_div_cancel₀ _ (p_ne h)] using hv (z/p h)

lemma sampled : Function.Injective
    (Matrix.mulVec (Matrix.of fun j i : Fin M => orbit h (r h * j.val / p h) i)) := by
  intro v w he
  have hx : (fun i => sectionAt (f h) 0 i * (v-w) i) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (node_inj h)
    intro j
    have e := congrFun (show (Matrix.of fun j i : Fin M => orbit h (r h * j.val / p h) i).mulVec
      (v-w) = 0 by rw [Matrix.mulVec_sub,he,sub_self]) j
    simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,orbit,mul_div_cancel₀ _ (p_ne h),
      sample,mul_assoc,Pi.zero_apply] using e
  exact sub_eq_zero.mp (funext fun i => (mul_eq_zero.mp (congrFun hx i)).resolve_left (origin_ne h i))
end
end Gap.Torus.Period.Theta
