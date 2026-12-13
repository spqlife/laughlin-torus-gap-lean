import Gap.Expansion
import Gap.MixSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

lemma poly_unique (T : ℕ) (u v : ℕ → ℝ)
    (h : ∀ s : ℝ, 0 < s → (∑ i ∈ range (T+1), s^i * u i) = ∑ i ∈ range (T+1), s^i * v i)
    (j : ℕ) (hj : j ≤ T) : u j = v j := by
  have he := series_zero (fun i => if i ∈ range (T+1) then u i - v i else 0) (by
    intro s hs
    have hu := hasSum_sum_of_ne_finset_zero (s := range (T+1))
      (f := fun i => s^i * (if i ∈ range (T+1) then u i - v i else 0))
      (fun i hi => by simp [hi])
    have hw : (∑ i ∈ range (T+1), s^i * (if i ∈ range (T+1) then u i - v i else 0)) = 0 := by
      have he := sub_eq_zero.mpr (h s hs)
      rw [← sum_sub_distrib] at he
      refine Eq.trans (sum_congr rfl (fun i hi => ?_)) he
      rw [if_pos hi,mul_sub]
    rwa [hw] at hu) j
  simpa [Nat.lt_succ_of_le hj,sub_eq_zero] using he

def lin (T i : ℕ) (s : ℝ) := (s-1)^i*(s+1)^(T-i)
lemma expand_lin {T i : ℕ} (hi : i ≤ T) (s : ℝ) :
    lin T i s = ∑ j ∈ range (T+1), s^j * (bin T i j:ℝ) := by
  simpa [lin,mul_comm] using bin_expansion T i hi s (1:ℝ)

lemma bin_kernel (T) (x y : ℝ) :
    (∑ i ∈ range (T+1), (T.choose i:ℝ)*lin T i x*lin T i y) =
    ∑ j ∈ range (T+1), x^j * (2^T * T.choose j * y^j) := by
  have he : (x-1)*(y-1)+(x+1)*(y+1) = 2*(x*y+1) := by ring
  have h := congrArg (fun z => z^T) he
  dsimp only at h
  rw [add_pow,mul_pow,add_pow,mul_sum] at h
  simp only [mul_pow,one_pow] at h
  unfold lin
  refine Eq.trans ?_ (h.trans ?_) <;> refine sum_congr rfl fun i _ => ?_ <;> ring

lemma bin_partial {T j} (hj : j ≤ T) (y : ℝ) :
    (∑ i ∈ range (T+1), (T.choose i:ℝ)*(bin T i j:ℝ)*lin T i y) =
      2^T * T.choose j * y^j := by
  refine poly_unique T (fun m => ∑ i ∈ range (T+1), (T.choose i:ℝ)*(bin T i m:ℝ)*lin T i y)
    (fun m => 2^T * T.choose m * y^m) ?_ j hj
  intro s _
  rw [← bin_kernel]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [expand_lin (Nat.le_of_lt_succ (mem_range.mp hi)) s,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma bin_col {T j k} (hj : j ≤ T) (hk : k ≤ T) :
    (∑ i ∈ range (T+1), (T.choose i:ℝ)*(bin T i j:ℝ)*bin T i k) =
      if j=k then (2:ℝ)^T * T.choose j else 0 := by
  refine poly_unique T (fun m => ∑ i ∈ range (T+1), (T.choose i:ℝ)*(bin T i j:ℝ)*bin T i m)
    (fun m => if j=m then 2^T * T.choose j else 0) ?_ k hk
  intro y _
  have h := bin_partial hj y
  simp only [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem (f := fun m => y^m * (if j=m then (2:ℝ)^T * T.choose j else 0)) j (mem_range.mpr (Nat.lt_succ_of_le hj)),if_pos rfl,
    mul_comm (y^j),← h]
  · refine sum_congr rfl fun i hi => ?_
    rw [expand_lin (Nat.le_of_lt_succ (mem_range.mp hi)),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  intro m _ hm
  simp [Ne.symm hm]

def fac (T i : ℕ) : ℝ := i.factorial * ((T-i).factorial:ℝ)
lemma fac_choose {i T} (hi : i ≤ T) :
    (T.choose i:ℝ) * fac T i = T.factorial := by
  rw [fac,← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi

theorem bin_row {T m n : ℕ} (hm : m ≤ T) (hn : n ≤ T) :
    (∑ j ∈ range (T+1), fac T j * bin T m j * bin T n j) =
      if m=n then (2:ℝ)^T * fac T m else 0 := by
  let A : Matrix (Fin (T+1)) (Fin (T+1)) ℝ := fun i j => bin T i j
  let B : Matrix (Fin (T+1)) (Fin (T+1)) ℝ := fun i j =>
    fac T i * bin T j i * T.choose j / (2^T * (T.factorial:ℝ))
  have hd : (2:ℝ)^T * T.factorial ≠ 0 := by positivity
  have h : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have he := bin_col (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    rw [← Fin.sum_univ_eq_sum_range] at he
    calc
      _ = fac T i * (∑ k : Fin (T+1), (T.choose k:ℝ)*bin T k i*bin T k j) /
          (2^T * (T.factorial:ℝ)) := by
        rw [mul_sum,sum_div]
        exact sum_congr rfl fun k _ => by dsimp [A,B]; ring
      _ = _ := by
        rw [he]
        by_cases hij : i=j
        · subst j
          rw [if_pos rfl,if_pos rfl,← mul_assoc,mul_comm (fac T i),mul_assoc,
            mul_comm (fac T i),fac_choose (Nat.le_of_lt_succ i.isLt),div_self hd]
        simp [hij,show i.val ≠ j.val from fun e => hij (Fin.ext e)]
  let i : Fin (T+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  let j : Fin (T+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have hu := congrArg (fun M : Matrix (Fin (T+1)) (Fin (T+1)) ℝ => M i j)
    (Matrix.mul_eq_one_comm.mp h)
  dsimp only at hu
  rw [Matrix.mul_apply,Matrix.one_apply] at hu
  have e : (∑ l ∈ range (T+1), fac T l * bin T m l * bin T n l) * (T.choose n:ℝ) /
      (2^T * T.factorial) = if m=n then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range,sum_mul,sum_div]
    simp only [show i=j ↔ m=n from Fin.ext_iff] at hu
    rw [← hu]
    exact sum_congr rfl fun k _ => by dsimp [A,B,i,j]; ring
  apply mul_right_cancel₀ (show (T.choose n:ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos hn).ne')
  rw [(div_eq_iff hd).mp e]
  split
  · subst m
    rw [one_mul,mul_assoc,mul_comm (fac T n),fac_choose hn]
  simp
#print axioms bin_row
end SymFour
end
end Gap.Torus.Period
