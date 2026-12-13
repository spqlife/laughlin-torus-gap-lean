import Proof82.Ladder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Gap.Torus.Period.Kinetic
noncomputable section
open Complex
open scoped ComplexConjugate
local notation "ii" => Complex.I

def grad (u : ℂ) (f : ℂ → ℂ) (z : ℂ) := fderiv ℝ f z u
def pot (u z : ℂ) := (z * conj u - u * conj z) / 2
def cov (u : ℂ) (f : ℂ → ℂ) (z : ℂ) := grad u f z + pot u z * f z
def lap (f : ℂ → ℂ) (z : ℂ) := -(cov 1 (cov 1 f) z + cov ii (cov ii f) z)
def lowerOp (f : ℂ → ℂ) (z : ℂ) := cov 1 f z + ii * cov ii f z
def upperOp (f : ℂ → ℂ) (z : ℂ) := cov 1 f z - ii * cov ii f z

lemma lower_eq (f : ℂ → ℂ) (z : ℂ) : lowerOp f z = dbar2 f z + z * f z := by
  simp only [lowerOp,cov,grad,dbar2,pot,map_one,conj_I]
  ring_nf
  rw [I_sq]
  ring

lemma pot_diff (u : ℂ) : ContDiff ℝ 2 (pot u) := by
  have hc : ContDiff ℝ 2 (fun z : ℂ => conj z) := conjCLE.contDiff
  unfold pot
  simp only [div_eq_mul_inv]
  exact ((contDiff_id.mul contDiff_const).sub (contDiff_const.mul hc)).mul contDiff_const

lemma pot_grad (u v z : ℂ) : grad u (pot v) z = pot v u := by
  have hc : DifferentiableAt ℝ (fun t : ℂ => conj t) z := conjCLE.differentiableAt
  have hi : DifferentiableAt ℝ (fun t : ℂ => t) z := differentiableAt_id'
  unfold grad pot
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const ((hi.mul_const _).sub (hc.const_mul _)),
    fderiv_sub (hi.mul_const _) (hc.const_mul _),fderiv_mul_const hi,fderiv_const_mul hc,
    fderiv_id',show fderiv ℝ (fun t : ℂ => conj t) z = (conjCLE : ℂ →L[ℝ] ℂ) from conjCLE.fderiv]
  simp [mul_comm]

variable {f g : ℂ → ℂ}

lemma grad_smooth (hf : ContDiff ℝ 2 f) (u : ℂ) : ContDiff ℝ 1 (grad u f) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

lemma cov_smooth (hf : ContDiff ℝ 2 f) (u : ℂ) : ContDiff ℝ 1 (cov u f) :=
  (grad_smooth hf u).add (((pot_diff u).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).mul
    (hf.of_le (by norm_num)))

lemma lower_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (lowerOp f) :=
  (cov_smooth hf 1).add (contDiff_const.mul (cov_smooth hf ii))

lemma grad_grad (hf : ContDiff ℝ 2 f) (u v z : ℂ) :
    grad u (grad v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  unfold grad
  rw [fderiv_clm_apply (hd.differentiable le_rfl z) (differentiableAt_const v)]
  simp

lemma grad_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (u z : ℂ) :
    grad u (fun t => f t + g t) z = grad u f z + grad u g z := by
  simp only [grad,fderiv_add (hf z) (hg z),ContinuousLinearMap.add_apply]

lemma grad_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (u z : ℂ) :
    grad u (fun t => f t * g t) z = f z * grad u g z + g z * grad u f z := by
  simp only [grad,fderiv_mul (hf z) (hg z),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

lemma cov_cov (hf : ContDiff ℝ 2 f) (u v z : ℂ) :
    cov u (cov v f) z =
      fderiv ℝ (fderiv ℝ f) z u v + (pot v z * grad u f z + f z * pot v u) +
      pot u z * (grad v f z + pot v z * f z) := by
  have hp := (pot_diff v).differentiable (by norm_num)
  have hd := hf.differentiable (by norm_num)
  unfold cov
  rw [grad_add ((grad_smooth hf v).differentiable le_rfl) (hp.mul hd),grad_grad hf,
    grad_mul hp hd,pot_grad]

theorem commutator (hf : ContDiff ℝ 2 f) (z : ℂ) :
    cov 1 (cov ii f) z - cov ii (cov 1 f) z = -2 * ii * f z := by
  rw [cov_cov hf,cov_cov hf,(hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) 1 ii]
  simp only [pot,map_one,conj_I]
  ring

lemma cov_lower (hf : ContDiff ℝ 2 f) (u z : ℂ) :
    cov u (lowerOp f) z = cov u (cov 1 f) z + ii * cov u (cov ii f) z := by
  have h1 := (cov_smooth hf 1).differentiable le_rfl
  have h2 := (cov_smooth hf ii).differentiable le_rfl
  have he : grad u (fun t => ii * cov ii f t) z = ii * grad u (cov ii f) z := by
    rw [grad,fderiv_const_mul (h2 z)]
    rfl
  change grad u (fun t => cov 1 f t + ii * cov ii f t) z + pot u z * lowerOp f z = _
  rw [grad_add h1 (h2.const_mul _),he]
  simp only [cov,lowerOp]
  ring

theorem factorization (hf : ContDiff ℝ 2 f) (z : ℂ) :
    upperOp (lowerOp f) z = 2 * f z - lap f z := by
  rw [upperOp,cov_lower hf,cov_lower hf,lap]
  linear_combination ii * commutator hf z - (cov ii (cov ii f) z + 2*f z) * I_sq

lemma section_smooth (hf : Differentiable ℂ f) : ContDiff ℝ 2 (sectionAt f) := by
  have hc : ContDiff ℝ 2 (fun z : ℂ => conj z) := conjCLE.contDiff
  have h : ContDiff ℝ 2 (fun z : ℂ => -(z * conj z)/2) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_id.mul hc).neg.mul contDiff_const
  have hu : ContDiff ℝ 2 f := hf.contDiff.restrict_scalars ℝ
  simp only [show sectionAt f = fun z => exp (-(z * conj z)/2) * f z by
    funext z; simp only [sectionAt,dress_eq,smul_eq_mul]]
  exact h.cexp.mul hu

end
end Gap.Torus.Period.Kinetic
