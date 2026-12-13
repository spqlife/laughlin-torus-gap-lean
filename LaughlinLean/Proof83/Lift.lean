import Proof83.Square
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Real Gap.Fock Gap.Laughlin Kinetic
open scoped ComplexConjugate
local notation "ii" => Complex.I
local notation "E" => Complex.exp
variable {d : ℝ} {N : ℕ}

lemma shift_formula (d : ℝ) (j : Lattice) :
    shift d j = j.1*(d:ℂ) + ii*(j.2*(d:ℂ)) := by
  simp [shift,coord,Complex.equivRealProdCLM_symm_apply,zsmul_eq_mul,mul_comm]

lemma axes (hs : (d:ℂ)^2 = π * (2*N:ℂ)) {F : ℂ → ℂ}
    (hx : ∀ w, F (w+d) = phase w d * F w)
    (hy : ∀ w, F (w+ii*d) = phase w (ii*d)*F w) : rule d F := by
  let good := fun j => ∀ w, F (w+shift d j) = phase w (shift d j) * F w
  have zero : good 0 := by intro w; simp [shift_formula]
  have add {j k} (hj : good j) (hk : good k) : good (j+k) := by
    intro w
    have hplus : shift d (j+k) = shift d j + shift d k := by
      simp only [shift_formula,Prod.fst_add,Prod.snd_add,Int.cast_add]
      ring
    rw [hplus,← add_assoc,hk,hj,← mul_assoc]
    have t : phase (shift d j) (shift d k) = 1 := by
      rw [phase,shift_formula,shift_formula]
      simp only [map_add,map_mul,map_intCast,Complex.conj_ofReal,Complex.conj_I]
      refine Eq.trans ?_ (Complex.exp_int_mul_two_pi_mul_I
        ((N:ℤ)*(j.2*k.1-j.1*k.2)))
      congr 1
      push_cast
      linear_combination ii * (j.2*k.1-j.1*k.2:ℂ) * hs
    rw [← mul_one (phase w (shift d j + shift d k)),← t]
    simp only [phase,map_add,← Complex.exp_add]
    congr 2
    ring
  have neg {k} (hk : good k) : good (-k) := by
    intro w
    have ht : shift d (-k) = -shift d k := by simp [shift_formula]; ring
    have t := hk (w + shift d (-k))
    rw [ht,add_assoc,neg_add_cancel,add_zero] at t
    rw [ht]
    conv_rhs => rw [t,← mul_assoc]
    rw [show phase w (-shift d k) * phase (w + -shift d k) (shift d k) = 1 by
      simp only [phase,map_add,map_neg,← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring,one_mul]
  have mul (k) (hk : good k) (n : ℤ) : good (n • k) := by
    induction n using Int.induction_on with
    | hz => simpa using zero
    | hp n ih => rw [add_smul,one_smul]; exact add ih hk
    | hn n ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact add ih (neg hk)
  have x : good (1,0) := by intro w; rw [shiftX,hx]
  have y : good (0,1) := by intro w; rw [shiftY,mul_comm,hy]
  rintro ⟨i,j⟩ w
  have ht := add (mul _ x i) (mul _ y j)
  rw [show i • ((1,0):Lattice) + j • ((0,1):Lattice) = (i,j) by ext <;> simp] at ht
  exact ht w

def lifted (d : ℝ) (F : ℂ → ℂ) (w : ℂ) := Theta.gauge w * F (w/d)

lemma lift_state (hd : d ≠ 0) (hs : (d:ℂ)^2 = π * (2*N:ℂ))
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hx : ∀ w, F (w+1) = F w)
    (hy : ∀ w, F (w+ii) = E ((2*N:ℂ)*A w)*F w) :
    state d (lifted d F) := by
  have hn := Complex.ofReal_ne_zero.mpr hd
  have ht : rule d (lifted d F) := by
    apply axes hs
    · intro w
      rw [lifted,lifted,add_div,div_self hn,hx,← mul_assoc]
      simp only [Theta.gauge,dress_eq,phase,map_add,Complex.conj_ofReal,← Complex.exp_add]
      congr 2
      ring
    · intro w
      have ha : (2*N:ℂ)*A (w/d) = (d:ℂ)^2-2*ii*d*w := by
        unfold A
        rw [show (2*N:ℂ)*(-π * ii * (ii + 2 * (w/d))) =
          -((π:ℂ)*(2*N:ℂ))*ii*(ii + 2 * (w/d)) by ring,← hs]
        field_simp
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [lifted,lifted,add_div,mul_div_cancel_right₀ _ hn,hy,ha,← mul_assoc,← mul_assoc]
      simp only [Theta.gauge,dress_eq,phase,map_add,map_mul,Complex.conj_ofReal,
        Complex.conj_I,← Complex.exp_add]
      congr 2
      ring_nf
      simp only [Complex.I_sq]
      ring
  let g := fun w : ℂ => E (w^2/2) * F (w/d)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have he : lifted d F = sectionAt g := by
    funext w
    simp only [lifted,Theta.gauge,sectionAt,g,smul_eq_mul,mul_assoc]
  refine ⟨he.symm ▸ section_smooth hg,ht,?_⟩
  rw [he]
  have hz : lowerOp (sectionAt g) = 0 := by
    funext z
    rw [lower_eq]
    apply (undress_cr (section_diff hg) z).mp
    rw [undress_section]
    exact hg _
  intro z
  have h := factorization (section_smooth hg) z
  rw [hz,show upperOp 0 z = 0 by simp [upperOp,cov,grad]] at h
  exact (sub_eq_zero.mp h.symm).symm

lemma side_pos (hn : 0 < N) : 0 < side N := by unfold side; positivity
lemma side_sq (N : ℕ) : (side N:ℂ)^2 = π*(2*N:ℂ) := by
  rw [← Complex.ofReal_pow,side,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

lemma mode_exists (hn : 0 < N) : ∃ s, state (side N) s ∧ s 0 ≠ 0 := by
  let F := fun z => T z ^ (2*N)
  have ht : T 0 ≠ 0 := by simpa [T] using theta_ne (show (0:ℝ) < 1 by norm_num)
  refine ⟨lifted (side N) F,lift_state (side_pos hn).ne' (side_sq N) (T_diff.pow _)
    (fun z => by simp [F,T_h]) (fun z => ?_),?_⟩
  · unfold F
    rw [T_v,mul_pow,← Complex.exp_nat_mul]
    push_cast
    rfl
  · simp [lifted,Theta.gauge,F,ht]
end
end Gap.Torus.Period.FiniteSquare
