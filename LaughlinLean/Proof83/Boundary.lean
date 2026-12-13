import Proof83.Covariant

namespace Gap.Torus.Period.Kinetic
noncomputable section
open Complex
open scoped ComplexConjugate
local notation "ii" => Complex.I
variable {P : Period} {B : P.Boundary} {f g : ℂ → ℂ}

def Twisted (B : P.Boundary) (s : ℂ → ℂ) : Prop :=
  ∀ k z, s (z + P.vec k) = B.chi k z * s z

lemma chi_diff (B : P.Boundary) (k) : Differentiable ℝ (B.chi k) := by
  have he : B.chi k = fun z => B.alpha k * exp (pot (P.vec k) z) := rfl
  rw [he]
  exact (differentiable_const _).mul ((pot_diff _).differentiable (by norm_num)).cexp

lemma chi_grad (B : P.Boundary) (k) (u z : ℂ) :
    grad u (B.chi k) z = B.chi k z * pot (P.vec k) u := by
  have he : B.chi k = fun z => B.alpha k * exp (pot (P.vec k) z) := rfl
  have hd := (pot_diff (P.vec k)).differentiable (by norm_num) z
  rw [he,grad,fderiv_const_mul hd.cexp,hd.hasFDerivAt.cexp.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc]
  rw [← pot_grad u (P.vec k) z]
  rfl

lemma shift_grad (hf : Differentiable ℝ f) (u w z : ℂ) :
    grad u (fun t => f (t+w)) z = grad u f (z+w) := by
  have h := (hf (z+w)).hasFDerivAt.comp (f := fun t => t+w) z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const w)
  unfold grad
  rw [show (fun t => f (t+w)) = f ∘ (fun t => t+w) from rfl,h.fderiv]
  rfl

theorem Twisted.covariant (ht : Twisted B f) (hf : Differentiable ℝ f) (u : ℂ) :
    Twisted B (cov u f) := by
  intro k z
  have e : (fun t => f (t+P.vec k)) = fun t => B.chi k t * f t := funext (ht k)
  rw [cov,← shift_grad hf,e,grad_mul (chi_diff B k) hf,chi_grad,ht,cov]
  simp only [pot,map_add]
  ring

theorem Twisted.lower (ht : Twisted B f) (hf : Differentiable ℝ f) :
    Twisted B (lowerOp f) := by
  intro k z
  rw [lowerOp,ht.covariant hf 1,ht.covariant hf ii,lowerOp]
  ring

def pairing (f g : ℂ → ℂ) (z : ℂ) := f z * conj (g z)

theorem periodic_pair (hf : Twisted B f) (hg : Twisted B g) (k) (z : ℂ) :
    pairing f g (z+P.vec k) = pairing f g z := by
  have hn : ‖B.chi k z‖ = 1 := by rw [Boundary.chi,norm_mul,B.unit,phase_norm,one_mul]
  have he : B.chi k z * conj (B.chi k z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]
  rw [pairing,pairing,hf,hg,map_mul,mul_mul_mul_comm,he,one_mul]

lemma pairing_smooth (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (pairing f g) :=
  hf.mul (conjCLE.contDiff.comp hg)

lemma grad_conj (hg : Differentiable ℝ g) (u z : ℂ) :
    grad u (fun t => conj (g t)) z = conj (grad u g z) := by
  change fderiv ℝ (conjCLE ∘ g) z u = _
  rw [fderiv_comp z conjCLE.differentiableAt (hg z),conjCLE.fderiv]
  rfl

lemma pairing_grad (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (u z : ℂ) :
    grad u (pairing f g) z = pairing (cov u f) g z + pairing f (cov u g) z := by
  have hc : Differentiable ℝ (fun t => conj (g t)) := conjCLE.differentiable.comp hg
  unfold pairing
  rw [grad_mul hf hc,grad_conj hg]
  simp only [cov,pot,map_add,map_mul,map_div₀,map_sub,map_ofNat,starRingEnd_self_apply]
  ring

lemma pairing_dbar (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dbar2 (pairing f g) z = pairing (lowerOp f) g z + pairing f (upperOp g) z := by
  change grad 1 (pairing f g) z + ii * grad ii (pairing f g) z = _
  rw [pairing_grad hf hg,pairing_grad hf hg]
  simp only [pairing,lowerOp,upperOp,map_sub,map_mul,conj_I]
  ring

lemma pairing_lap (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : ℂ) :
    dbar2 (pairing f (lowerOp g)) z =
      pairing (lowerOp f) (lowerOp g) z + 2 * pairing f g z - pairing f (lap g) z := by
  rw [pairing_dbar (hf.differentiable (by norm_num)) ((lower_smooth hg).differentiable le_rfl)]
  simp only [pairing,factorization hg,map_sub,map_mul,map_ofNat]
  ring
end
end Gap.Torus.Period.Kinetic
