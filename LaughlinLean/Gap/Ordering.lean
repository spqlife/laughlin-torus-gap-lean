import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Two adjacent annihilations are maps between three *different* sectors.
The complex inner product is antilinear on the left. The coefficients c
belong to the creation modes, so the contraction has a bar on its first slot. -/
namespace Gap
noncomputable section
open Finset
open scoped InnerProductSpace

variable (ι β E F G : Type*) [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

structure Modes where
  a : ι → E →ₗ[ℂ] F
  b : ι → F →ₗ[ℂ] G
  r : ι → F →ₗ[ℂ] E
  s : ι → G →ₗ[ℂ] F
  c : ι → β → ℂ
  adjA : ∀ i u v, ⟪r i u, v⟫_ℂ = ⟪u, a i v⟫_ℂ
  adjB : ∀ i u v, ⟪u, s i v⟫_ℂ = ⟪b i u, v⟫_ℂ
  commute : ∀ i j x, b j (a i x) = b i (a j x)
  ccr : ∀ i j v, a i (r j v) = s j (b i v) +
    (∑ l, (starRingEnd ℂ) (c i l) * c j l) • v

namespace Modes
variable {ι β E F G}
variable (M : Modes ι β E F G)

def partialNumber (I : Finset ι) (w : ι → ℝ) (x : E) : E :=
  ∑ i ∈ I, (w i : ℂ) • M.r i (M.a i x)

def contraction (I : Finset ι) (w : ι → ℝ) (x : E) (l : β) : F :=
  ∑ i ∈ I, ((w i : ℂ) * M.c i l) • M.a i x

lemma cross (i j : ι) (x : E) :
    ⟪M.r i (M.a i x), M.r j (M.a j x)⟫_ℂ =
    ⟪M.b i (M.a j x), M.b i (M.a j x)⟫_ℂ +
    (∑ l, (starRingEnd ℂ) (M.c i l) * M.c j l) * ⟪M.a i x,M.a j x⟫_ℂ := by
  rw [M.adjA, M.ccr, inner_add_right, M.adjB, M.commute i j, inner_smul_right]

lemma order_inner (I : Finset ι) (w : ι → ℝ) (x : E) :
    ⟪M.partialNumber I w x, M.partialNumber I w x⟫_ℂ =
    (∑ i ∈ I, ∑ j ∈ I, (w i : ℂ) * w j *
      ⟪M.b i (M.a j x), M.b i (M.a j x)⟫_ℂ) +
    ∑ l, ⟪M.contraction I w x l, M.contraction I w x l⟫_ℂ := by
  simp only [partialNumber, contraction, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    map_mul, Complex.conj_ofReal, M.cross]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_add, sum_mul, mul_sum, mul_assoc]
  congr 1
  · ring
  refine sum_congr rfl fun l _ => ?_
  ring

theorem normal_order (I : Finset ι) (w : ι → ℝ) (x : E) :
    ‖M.partialNumber I w x‖^2 =
    (∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖M.b i (M.a j x)‖^2) +
    ∑ l, ‖M.contraction I w x l‖^2 := by
  have h := congrArg Complex.re (M.order_inner I w x)
  simp only [Complex.add_re, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at h
  simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq] at h
  simpa only [mul_assoc] using h

theorem normal_le (I : Finset ι) (w : ι → ℝ) (x : E) :
    (∑ i ∈ I, ∑ j ∈ I, w i * w j * ‖M.b i (M.a j x)‖^2) ≤
      ‖M.partialNumber I w x‖^2 := by
  rw [M.normal_order]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

open Filter Topology

-- A triangular subset of the modes injects into any sufficiently large square.
lemma triangle_le (L N : ℕ) (hN : L < N) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    (∑ n ∈ range (L+1), ∑ i ∈ range (n+1), f i (n-i)) ≤
    ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
  let S := (range (L+1)).sigma fun n => range (n+1)
  rw [sum_sigma' (range (L+1)) (fun n => range (n+1)) (fun n i => f i (n-i))]
  have he : (∑ p ∈ S, f p.2 (p.1-p.2)) =
      ∑ p ∈ ((range N) ×ˢ (range N)).filter (fun p => p.1+p.2 ≤ L), f p.1 p.2 := by
    apply sum_bij (fun p _ => (p.2,p.1-p.2))
    · simp only [S, mem_sigma, mem_range, mem_filter, mem_product]; intros; omega
    · rintro ⟨n,i⟩ hn ⟨m,j⟩ hm he
      simp only [S, mem_sigma, mem_range, Prod.mk.injEq] at hn hm he
      obtain ⟨rfl,h⟩ := he
      have : n=m := by omega
      subst m; rfl
    · rintro ⟨i,j⟩ h
      simp only [mem_filter,mem_product,mem_range] at h
      refine ⟨⟨i+j,i⟩, ?_, ?_⟩
      · simp only [S,mem_sigma,mem_range]; omega
      · simp
    · intros; rfl
  refine he.le.trans ?_
  rw [← sum_product' (s := range N) (t := range N) (f := f)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hf _ _

theorem triangle_limit (U : Modes ℕ β E F G) (x W : E) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hs : Tendsto (fun N => U.partialNumber (range N) w x) atTop (𝓝 W))
    (L : ℕ) :
    (∑ n ∈ range (L+1), ∑ i ∈ range (n+1),
      w i * w (n-i) * ‖U.b i (U.a (n-i) x)‖^2) ≤ ‖W‖^2 := by
  refine ge_of_tendsto (hs.norm.pow 2) ?_
  filter_upwards [eventually_gt_atTop L] with N hN
  refine le_trans (triangle_le L N hN (fun i j => w i * w j * ‖U.b i (U.a j x)‖^2) ?_) (U.normal_le (range N) w x)
  exact fun i j => mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)

#print axioms normal_order
#print axioms triangle_limit
end Modes
end
end Gap
