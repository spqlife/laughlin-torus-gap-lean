import Gap.KernelTail
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β]

def testKernel (y : β → ℂ) : (β → ℂ) →ₗ[ℂ] ℂ where
  toFun x := kernel x y
  map_add' x w := by simp [kernel,add_mul,sum_add_distrib]
  map_smul' c x := by simp [kernel,mul_sum,mul_assoc]

lemma kernel_modes {f : ℂ → β → ℂ} (hf : Differentiable ℂ f) (y : β → ℂ) (θ : ℝ) :
    HasSum (fun i => wave i θ * kernel (taylor f i) y) (kernel (f (orbit 1 θ)) y) := by
  have h := (wave_sum hf 1 θ).map (testKernel y) (testKernel y).continuous_of_finiteDimensional
  simp only [Function.comp_def,Complex.ofReal_one,one_pow,one_smul,map_smul,smul_eq_mul] at h
  exact h

namespace Landau
variable (L : P.Landau β)
lemma left_mode (z v : ℂ) (hv : ‖v‖ = 1) (i : ℕ) :
    ‖kernel (germ L.f z v) (taylor (germ L.f z) i) - v^i / (i.factorial:ℂ)‖ ≤ 1/800000000000 := by
  rw [← Complex.norm_conj,map_sub,kernel_flip,map_div₀,map_pow,map_natCast]
  refine mode_bound (g := fun θ => kernel (germ L.f z (orbit 1 θ)) (germ L.f z v) -
      Complex.exp (orbit 1 θ * conj v))
    (v := fun j => kernel (taylor (germ L.f z) j) (germ L.f z v) - conj v^j / (j.factorial:ℂ))
    (fun θ => ?_) (fun θ => L.unit_error z _ v (by simp [orbit_norm]) hv) i
  have h := (kernel_modes (germ_diff L.entire z) (germ L.f z v) θ).sub
    (NormedSpace.expSeries_div_hasSum_exp ℂ (orbit 1 θ * conj v))
  simpa only [mul_pow,orbit_pow,Complex.ofReal_one,one_pow,mul_one,← Complex.exp_eq_exp_ℂ,
    mul_sub,← mul_div_assoc] using h

theorem taylor_error (z : ℂ) (i j : ℕ) :
    ‖kernel (taylor (germ L.f z) j) (taylor (germ L.f z) i) -
      (if j=i then 1 / (i.factorial:ℂ) else 0)‖ ≤ 1/800000000000 := by
  refine mode_bound (g := fun θ => kernel (germ L.f z (orbit 1 θ)) (taylor (germ L.f z) i) -
      (orbit 1 θ)^i / (i.factorial:ℂ))
    (v := fun k => kernel (taylor (germ L.f z) k) (taylor (germ L.f z) i) -
      if k=i then 1 / (i.factorial:ℂ) else 0)
    (fun θ => ?_) (fun θ => L.left_mode z _ (by simp [orbit_norm]) i) j
  have h := (kernel_modes (germ_diff L.entire z) (taylor (germ L.f z) i) θ).sub
    (hasSum_ite_eq i ((orbit 1 θ)^i / (i.factorial:ℂ)))
  simp only [mul_sub,mul_ite,mul_zero,← mul_div_assoc,mul_one]
  convert h using 1
  ext k
  by_cases hk : k = i <;> simp [hk,orbit_pow]

lemma fact_bound {i : ℕ} (hi : i < 7) : (i.factorial:ℝ) ≤ 720 := by
  have he : (i.factorial:ℝ) ≤ (Nat.factorial 6:ℝ) := by exact_mod_cast Nat.factorial_le (show i ≤ 6 by omega)
  norm_num [Nat.factorial] at he
  exact_mod_cast he

theorem comm (i : ℕ) (hi : i < 7) (j : ℕ) (hj : j < 7) (z : P.Cell) :
    ‖deltaJet L.S i j z‖ ≤ 1/10^9 := by
  let a := fun k : ℕ => √(k.factorial:ℝ)
  let g := germ L.f (P.posC z)
  have he : (↑(a i) * ↑(a j) : ℂ) * (if i=j then 1 / (j.factorial:ℂ) else 0) =
      (if i=j then 1 else 0) := by
    by_cases h : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity),
        Complex.ofReal_natCast]
      rw [← mul_div_assoc,mul_one,div_self (by exact_mod_cast Nat.factorial_ne_zero j)]
    simp [h]
  have ha : a i * a j ≤ 720 := by
    rw [show a i * a j = √((i.factorial:ℝ)*j.factorial) from
      (Real.sqrt_mul (by positivity) _).symm]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by
      rw [sq]
      exact mul_le_mul (fact_bound hi) (fact_bound hj) (by positivity) (by norm_num)⟩
  change ‖kernel ((a i:ℂ) • taylor g i) ((a j:ℂ) • taylor g j) - (if i=j then 1 else 0)‖ ≤ _
  rw [kernel_scale,Complex.conj_ofReal,← he,← mul_sub,norm_mul,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold a; positivity)]
  exact (mul_le_mul ha (L.taylor_error (P.posC z) j i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
#print axioms comm
end Landau
end
end Gap.Torus.Period
