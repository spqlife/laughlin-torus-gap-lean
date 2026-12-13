import Gap.Landau
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β]
lemma kernel_scale (a b : ℂ) (x y : β → ℂ) :
    kernel (a • x) (b • y) = (a * conj b) * kernel x y := by
  simp only [kernel,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring
lemma kernel_flip (x y : β → ℂ) : conj (kernel x y) = kernel y x := by
  simp [kernel,map_sum,mul_comm]
lemma flat_local (z u v : ℂ) :
    flat (z+u) (z+v) = (dress u * phase u z * conj (dress v * phase v z)) *
      Complex.exp (u*conj v) := by
  simp only [flat,dress_eq,phase,map_mul,← Complex.exp_conj,map_div₀,map_ofNat,map_add,map_sub,
    map_neg,starRingEnd_self_apply,← Complex.exp_add]
  congr 1
  ring

lemma vec_large (P : Period) {k} (hk : k ≠ 0) : 10 ≤ ‖P.vec k‖ := by
  have ha (i : ℤ) (hi : i ≠ 0) : 100 ≤ (P.p * i)^2 := by
    have h : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
    rw [← sq_abs,abs_mul,abs_of_pos P.pos]
    have hx := mul_le_mul P.large h (by norm_num) P.pos.le
    nlinarith
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [vec_sq,lengthSq]
  by_cases h : k.1 = 0
  · have hy : k.2 ≠ 0 := fun e => hk (Prod.ext h e)
    nlinarith [ha _ hy,sq_nonneg (P.p*k.1)]
  nlinarith [ha _ h,sq_nonneg (P.p*k.2)]

lemma Boundary.unit_tail (B : P.Boundary) (z u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k) :
    ‖B.term (z+u) (z+v) k - (if k = 0 then flat (z+u) (z+v) else 0)‖ ≤
      exp (-7) * P.cross k := by
  by_cases hk : k = 0
  · simp [hk,Boundary.term,Boundary.chi,B.zero,cross]
  rw [if_neg hk,sub_zero,term_norm,cross,if_neg hk,← Real.exp_add,Real.exp_le_exp,← vec_sq]
  have h : ‖P.vec k‖ - 2 ≤ ‖z+v+P.vec k-(z+u)‖ := by
    have h' := norm_sub_le (z+v+P.vec k-(z+u)) (v-u)
    rw [show z+v+P.vec k-(z+u)-(v-u) = P.vec k by ring] at h'
    linarith [norm_sub_le v u]
  have hl := P.vec_large hk
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, sq_nonneg (‖P.vec k‖-10)]

theorem Landau.unit_error (L : P.Landau β) (z u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖kernel (germ L.f z u) (germ L.f z v) - Complex.exp (u*conj v)‖ ≤ 1/800000000000 := by
  have h := (L.expansion (z+u) (z+v)).sub (hasSum_ite_eq (0:Lattice) (flat (z+u) (z+v)))
  have hs := h.summable.norm
  have e := (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (L.B.unit_tail z u v hu hv) (P.cross_summable.mul_left _))
  rw [h.tsum_eq,tsum_mul_left,recenter,recenter,kernel_scale,flat_local,← mul_sub,norm_mul] at e
  have hm : ‖dress u * phase u z * conj (dress v * phase v z)‖ = exp (-1) := by
    simp only [norm_mul,Complex.norm_conj,phase_norm,mul_one,dress,hu,hv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),← Real.exp_add]
    norm_num
  rw [hm,show (-7:ℝ) = -1 + -6 by norm_num,Real.exp_add,mul_assoc] at e
  have ht := le_of_mul_le_mul_left e (exp_pos _)
  have hp : 0 ≤ ∑' k, P.cross k := tsum_nonneg P.cross_nonneg
  exact ht.trans ((mul_le_mul_of_nonneg_right exp6 hp).trans (by linarith [P.cross_budget]))
#print axioms Landau.unit_error
end
end Gap.Torus.Period
