import Gap.Comparison
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The table convention, including the factor two on the off-diagonal,
is compatible with the full real pairing against any complex PSD matrix. -/
namespace Gap
noncomputable section
open scoped BigOperators ComplexOrder

def Shape (A : Tab) (n : ℕ) : Prop :=
  A.map List.length = (List.range n).reverse.map Nat.succ

lemma dot_fin {n : ℕ} {r : List ℤ} (h : r.length = n) (x : Vec) :
    dot r x = ∑ i : Fin n, (r.getD i.val 0 : ℝ) * x i.val := by
  subst n
  induction r generalizing x with
  | nil => simp [dot]
  | cons a r ih =>
    rw [List.length_cons, Fin.sum_univ_succ, dot, ih]
    simp [shift]

lemma form_fin {A : Tab} {n : ℕ} (h : Shape A n) (x : Vec) :
    form A x = ∑ i : Fin n, ∑ j : Fin n, (entry A i j : ℝ) * (x i * x j) := by
  induction n generalizing A x with
  | zero =>
    simp [Shape] at h
    simp [h, form]
  | succ n ih =>
    cases A with
    | nil => simp [Shape, List.range_succ] at h
    | cons r M =>
      simp only [Shape, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.cons.injEq] at h
      cases r with
      | nil => simp at h
      | cons a r =>
        have hr : r.length = n := Nat.succ.inj h.1
        rw [form, dot_fin hr, ih h.2, Fin.sum_univ_succ]
        simp only [Fin.sum_univ_succ (n := n), Fin.val_zero, Fin.val_succ,
          entry, Nat.min_zero, Nat.zero_min, Nat.zero_max, Nat.max_zero,
          Nat.succ_min_succ, Nat.succ_max_succ, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ, Finset.sum_add_distrib,
          shift]
        rw [mul_assoc 2, Finset.mul_sum]
        simp only [mul_comm _ (x 0), mul_left_comm _ (x 0)]
        ring

abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def pairing {n : ℕ} (A : Tab) (G : CMat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (entry A i j : ℝ) * (G i j).re

def extend {n : ℕ} (x : Fin n → ℝ) : Vec :=
  fun i => if h : i < n then x ⟨i,h⟩ else 0

@[simp] lemma extend_val {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    extend x i.val = x i := by simp [extend]

def components {n : ℕ} (B : CMat n) (k : Fin n) (c : ℂ → ℝ) : Vec :=
  extend (fun i => c (B k i))

def gramEval {n : ℕ} (B : CMat n) : Evaluation where
  apply :=
    { toFun := fun f => ∑ k, (f (components B k Complex.re) + f (components B k Complex.im))
      map_add' := by intros; simp [Finset.sum_add_distrib]; ring
      map_smul' := by intros; simp [Finset.mul_sum, mul_add] }
  positive := by
    intro f hf
    change 0 ≤ ∑ k, (f (components B k Complex.re) + f (components B k Complex.im))
    exact Finset.sum_nonneg fun k _ => add_nonneg (hf _) (hf _)

theorem gram_formula {A : Tab} {n : ℕ} (h : Shape A n) (B : CMat n) :
    (gramEval B).apply (form A) = pairing A (B.conjTranspose * B) := by
  change (∑ k, (form A (components B k Complex.re) + form A (components B k Complex.im))) = _
  simp only [form_fin h, components, extend_val, pairing, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [mul_add]

theorem gram_representation {n : ℕ} {G : CMat n} (hg : G.PosSemidef) :
    ∃ E : Evaluation, ∀ A : Tab, Shape A n → E.apply (form A) = pairing A G := by
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hg
  exact ⟨gramEval B, fun _ h => gram_formula h B⟩

theorem pairing_nonneg {n : ℕ} {G : CMat n} (hg : G.PosSemidef)
    {A : Tab} (hs : Shape A n) (ha : Nonneg A) : 0 ≤ pairing A G := by
  obtain ⟨E,hE⟩ := gram_representation hg
  rw [← hE A hs]
  exact E.positive _ ha

#print axioms gram_representation
#print axioms pairing_nonneg
end
end Gap
