import Gap.TableSums
import Gap.ThreeGram
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour


def cross3 (X : ℕ → ℝ) (t : ℕ) (a : Index) (m : ℕ) :=
  2 * (entry (raw t) a.id 0:ℝ) / scale * (tr a * F t / base t) *
    (norm3 (t+a.i) m * (poly (t+a.i) m t * (poly (t+a.i) m a.p:ℝ) * X m))
def same3 (X : ℕ → ℝ) (t : ℕ) (a b : Index) (m : ℕ) :=
  if b.i = a.i then (entry (raw t) a.id b.id:ℝ) / scale * (tr a * (F b.p * F b.j) / base t) *
    (norm3 (t+a.i) m * (poly (t+a.i) m a.p * (poly (t+a.i) m b.p:ℝ) * X m)) else 0
def block3 (X : ℕ → ℝ) (t : ℕ) (a : Index) :=
  (∑ m ∈ range (t+a.i+1), cross3 X t a m) +
    ls (inds t) (fun b => ∑ m ∈ range (t+a.i+1), same3 X t a b m)

def den (t T m : ℕ) := fact t * 2^t * 3^T * fact m * fact (T-m)
lemma den_exact {t a m} (ht : t < 4) (ha : a ∈ inds t) (hm : m ≤ t+a.i) :
    ((common / den t (t+a.i) m:ℕ):ℝ) / denom =
      1 / (scale * base t * (3^(t+a.i)*fac (t+a.i) m)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp data_check.2.2.1
    t (List.mem_range.mpr ht)) a ha) m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have he : common % den t (t+a.i) m = 0 := h.2
  have hd := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)
  have hR : ((common / den t (t+a.i) m:ℕ):ℝ) * (den t (t+a.i) m:ℝ) = common :=
    by exact_mod_cast hd
  have he' : (den t (t+a.i) m:ℝ) = base t * (3^(t+a.i)*fac (t+a.i) m) := by
    simp only [den,fact,base,F,fac,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [denom,Nat.cast_mul,mul_assoc (scale:ℝ),← he',div_eq_div_iff]
  · rw [mul_left_comm,hR,one_mul]
  · norm_num [scale,common,fact,Nat.factorial]
  · unfold den fact scale; positivity

set_option maxHeartbeats 800000 in
lemma term_real (X : ℕ → ℝ) {t a m} (ht : t < 4) (ha : a ∈ inds t) (hm : m ≤ t+a.i) :
    (term t m a:ℝ) / denom * X m =
      cross3 X t a m + ls (inds t) (fun b => same3 X t a b m) := by
  simp only [term,not_lt.mpr hm,if_false,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    Int.cast_natCast,Int.cast_pow,ls_int]
  have hd := den_exact ht ha hm
  unfold den at hd
  rw [mul_div_assoc,hd]
  simp only [add_mul,ls_mul]
  congr 1
  · unfold cross3 norm3 tr F fact
    ring
  refine ls_congr fun b _ => ?_
  by_cases h : b.i = a.i
  · simp only [beq_iff_eq,h,if_true,Int.cast_mul,Int.cast_natCast,same3]
    unfold norm3 tr F fact
    ring
  simp [h,same3]

lemma terms_row (X : ℕ → ℝ) {t a} (ht : t < 4) (ha : a ∈ inds t) :
    (∑ m ∈ range 10, (term t m a:ℝ) / denom * X m) = block3 X t a := by
  have := index_bounds ha
  rw [← sum_subset (range_mono (by omega : t+a.i+1 ≤ 10))]
  · rw [block3,← sum_ls,← sum_add_distrib]
    exact sum_congr rfl fun m hm => term_real X ht ha (Nat.le_of_lt_succ (mem_range.mp hm))
  intro m _ hm
  have h : t+a.i < m := by simp only [mem_range] at hm; omega
  simp [term,h]

theorem three_blocks (X : ℕ → ℝ) :
    (∑' m, Gap.coeff m * X m) = ∑ t ∈ range 4, ls (inds t) (block3 X t) := by
  rw [tsum_eq_sum (s := range 10)]
  · have he (m) (hm : m ∈ range 10) :
        Gap.coeff m * X m = ls (List.range 4) (fun t => ls (inds t)
          (fun a => (term t m a:ℝ) / denom * X m)) := by
      have h : ¬9 < m := by simp only [mem_range] at hm; omega
      simp only [Gap.coeff,eNum,h,if_false,ls_int,ls_div,ls_mul]
    rw [sum_congr rfl he]
    simp only [sum_ls]
    rw [ls_range]
    exact sum_congr rfl fun t ht => ls_congr fun a ha => terms_row X (mem_range.mp ht) ha
  intro m hm
  have h : 9 < m := by simp only [mem_range] at hm; omega
  simp [Gap.coeff,eNum,h]
#print axioms three_blocks
end SymFour
end
end Gap.Torus.Period
