import Gap.Relative
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

def liftCoeff (z l : ℂ) := Complex.exp (z * conj l + l * conj l / 2)
namespace Landau
variable (L : P.Landau β) (x : Space β (n+5))

omit [DecidableEq β] in
lemma lift_law (k w) :
    L.f (w+P.vec k) = (L.B.alpha k * liftCoeff w (P.vec k)) • L.f w := by
  have h := L.magnetic k w
  rw [sectionAt,sectionAt,Boundary.chi,smul_smul] at h
  have he : L.B.alpha k * phase w (P.vec k) * dress w =
      dress (w+P.vec k) * (L.B.alpha k * liftCoeff w (P.vec k)) := by
    rw [mul_assoc,mul_left_comm (dress _),dress_eq,dress_eq,phase,liftCoeff,← Complex.exp_add,
      ← Complex.exp_add,map_add]
    congr 2
    ring
  rw [he,mul_smul] at h
  exact smul_right_injective _ (by rw [dress_eq]; exact Complex.exp_ne_zero _) h

def raw (t z : ℂ) := annihilate (n+2) (L.f (z-2*t)) (pair (n+3) (L.f (z+t)) x)
lemma raw_diff (t) : Differentiable ℂ (L.raw x t) :=
  diff_ann (L.entire.comp (differentiable_id.sub (differentiable_const _)))
    (diff_pair (L.entire.comp (differentiable_id.add (differentiable_const _))) (differentiable_const _))

lemma raw_law (t k z) :
    L.raw x t (z+P.vec k) =
      (L.B.alpha k ^ 3 * liftCoeff z (P.vec k) ^ 3) • L.raw x t z := by
  rw [raw,raw,add_sub_right_comm,add_right_comm z,L.lift_law,L.lift_law,ann_scalar,pair_scalar,
    map_smul,smul_smul,mul_pow,mul_mul_mul_comm]
  congr 1
  rw [← pow_succ',liftCoeff,liftCoeff,liftCoeff,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma rel_raw (z d t : ℂ) (ht : (↑(√6:ℝ):ℂ)⁻¹ * d = t) :
    L.rel3 x z d = dress z ^ 3 • L.raw x t z := by
  unfold rel3 raw
  dsimp only
  rw [mul_assoc,ht,neg_mul]
  simp only [germ,← sub_eq_add_neg,ann_scalar,pair_scalar,map_smul,smul_smul]
  congr 1
  rw [mul_pow,mul_mul_mul_comm,← pow_succ,← Complex.exp_nat_mul,← Complex.exp_add]
  rw [show (↑(2:ℕ):ℂ)*(-t*conj z) + -(-(2*t))*conj z = 0 by push_cast; ring,
    Complex.exp_zero,mul_one]

def bracket (t s a z : ℂ) :=
  Complex.exp (-3*(z+a)*conj z) * ⟪L.raw x t z,L.raw x s (z+a)⟫_ℂ

attribute [local fun_prop] Complex.continuous_conj
lemma bracket_cont (t s) : Continuous (L.bracket x t s).uncurry := by
  have ht := (L.raw_diff x t).continuous
  have hs := (L.raw_diff x s).continuous
  unfold Function.uncurry bracket
  fun_prop

lemma bracket_diff (t s z) : Differentiable ℂ fun a => L.bracket x t s a z := by
  apply Differentiable.mul
  · fun_prop
  exact (innerSL ℂ (L.raw x t z)).differentiable.comp
    ((L.raw_diff x s).comp (differentiable_const _ |>.add differentiable_id))

lemma bracket_flip (t s a z) :
    conj (L.bracket x t s a z) = L.bracket x s t (-a) (z+a) := by
  rw [bracket,bracket,add_neg_cancel_right,map_mul,inner_conj_symm,← Complex.exp_conj]
  simp only [map_mul,map_neg,map_ofNat,starRingEnd_self_apply]
  congr 2
  ring

lemma bracket_period (t s a k z) :
    L.bracket x t s a (z+P.vec k) = L.bracket x t s a z := by
  rw [bracket,bracket,add_right_comm z,L.raw_law,L.raw_law,inner_smul_left,inner_smul_right,
    ← mul_assoc,← mul_assoc]
  have hα : conj (L.B.alpha k) * L.B.alpha k = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,L.B.unit]
    norm_num
  congr 1
  simp only [map_mul,map_pow,liftCoeff,← Complex.exp_conj,map_add,map_mul,map_div₀,map_ofNat,
    starRingEnd_self_apply,← Complex.exp_nat_mul]
  rw [mul_assoc,mul_mul_mul_comm,← mul_pow,hα,one_pow,one_mul,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_ofNat]
  ring
end Landau
end
end Gap.Torus.Period
