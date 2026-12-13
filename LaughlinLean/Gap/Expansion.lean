import Gap.Assemble
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List

/-! Polynomial interpretation of the actual integer functions used in Assemble.
All equalities below work over an arbitrary commutative ring. -/
namespace Gap
open Finset
variable {R : Type*} [CommRing R]

lemma listRangeSum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

lemma choose_spec (n k : ℕ) : choose n k = n.choose k := by
  by_cases hk : k ≤ n
  · simp [choose, fact, hk, Nat.choose_eq_factorial_div_factorial hk]
  · simp [choose, hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

lemma convolution {a b n : ℕ} (hab : a+b ≤ n) (f g : ℕ → ℕ → R)
    (hz : ∀ r ≤ n, ∀ i ≤ min a r, b < r-i → f r i = 0)
    (he : ∀ i ≤ a, ∀ j ≤ b, f (i+j) i = g i j) :
    (∑ r ∈ range (n+1), ∑ i ∈ range (min a r+1), f r i) =
    ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), g i j := by
  have e (r : ℕ) : range (min a r+1) = (range (a+1)).filter (· ≤ r) := by
    ext; simp; omega
  simp_rw [e, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  let S := (range (n+1)).filter (fun r => i ≤ r ∧ r-i ≤ b)
  rw [← sum_subset (show S ⊆ range (n+1) from filter_subset _ _) (by
    intro r hr hn
    simp only [S, mem_filter, hr, true_and] at hn
    simp only [mem_range] at hr
    split
    · apply hz <;> omega
    · rfl)]
  symm
  apply sum_bij (fun j _ => i+j)
  · simp only [S, mem_range, mem_filter]; intros; omega
  · intros; omega
  · intro r hr
    simp only [S, mem_filter, mem_range] at hr
    exact ⟨r-i, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [if_pos (by omega)]
    exact (he i (by omega) j (by simp at hj; omega)).symm

theorem bin_expansion (T m : ℕ) (hm : m ≤ T) (x y : R) :
    (x-y)^m * (x+y)^(T-m) =
    ∑ p ∈ range (T+1), (bin T m p : R) * x^p * y^(T-p) := by
  rw [sub_eq_add_neg, add_pow, add_pow, sum_mul]
  simp only [bin, listRangeSum, Int.cast_sum, sum_mul, mul_sum, choose_spec,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul]
  symm
  simp_rw [min_comm _ m]
  apply convolution (n := T) (a := m) (b := T-m) (by omega)
  · intro r _ i _ h
    simp [Nat.choose_eq_zero_of_lt h]
  · intro i hi j hj
    rw [show i+j-i=j by omega, show T-(i+j) = (m-i)+(T-m-j) by omega,
        pow_add, pow_add, neg_eq_neg_one_mul y, mul_pow]
    ring

theorem poly_expansion (T m : ℕ) (hm : m ≤ T) (x y : R) :
    (x-y)^m * (2*x+y)^(T-m) =
    ∑ p ∈ range (T+1), (poly T m p : R) * x^p * y^(T-p) := by
  rw [sub_eq_add_neg, add_pow, add_pow, sum_mul]
  simp only [poly, listRangeSum, Int.cast_sum, sum_mul, mul_sum, choose_spec,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  symm
  simp_rw [min_comm _ m]
  apply convolution (n := T) (a := m) (b := T-m) (by omega)
  · intro r _ i _ h
    simp [Nat.choose_eq_zero_of_lt h]
  · intro i hi j hj
    rw [show i+j-i=j by omega, show T-(i+j) = (m-i)+(T-m-j) by omega,
        pow_add, pow_add, neg_eq_neg_one_mul y, mul_pow]
    rw [mul_pow (2 : R) x]
    norm_num
    ring

#print axioms poly_expansion

lemma gens_degree {D i : ℕ} (hi : i < (gens D).length) {a b c : ℕ}
    (hg : (gens D).getD i (0,0,0) = (a,b,c)) : 2*a+3*b+4*c = D := by
  have mem : (a,b,c) ∈ gens D := by
    rw [← hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  simp only [gens, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq] at mem
  obtain ⟨x,_,y,⟨_,h₁,h₂⟩,rfl,rfl,rfl⟩ := mem
  omega

def elementary (a b c : ℕ) (h v : R) : R :=
  (-2*h^2-v^2)^a * (-2*h*v^2)^b * (h^4-h^2*v^2)^c

lemma elementary_coordinates (h v : R) :
    let x := h
    let y := h
    let z := -h+v
    let w := -h-v
    x+y+z+w = 0 ∧
    x*y+x*z+x*w+y*z+y*w+z*w = -2*h^2-v^2 ∧
    x*y*z+x*y*w+x*z*w+y*z*w = -2*h*v^2 ∧
    x*y*z*w = h^4-h^2*v^2 := by
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem gen_expansion {D i : ℕ} (hi : i < (gens D).length) {a b c : ℕ}
    (hg : (gens D).getD i (0,0,0) = (a,b,c)) (h v : R) :
    elementary a b c h v =
    ∑ r ∈ range (D/2+1), (gen D i r : R) * h^(D-2*r) * v^(2*r) := by
  have hd := gens_degree hi hg
  rw [show D/2+1=b+(D/2-b+1) by omega, sum_range_add]
  have z : (∑ r ∈ range b, (gen D i r : R) * h^(D-2*r) * v^(2*r)) = 0 := by
    apply sum_eq_zero
    intro r hr
    simp only [gen, hg, if_pos (mem_range.mp hr), Int.cast_zero, zero_mul]
  rw [z, zero_add]
  unfold elementary
  rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (-2*h^2), add_comm (h^4),
    add_pow, add_pow]
  simp only [gen, hg, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left,
    listRangeSum, Int.cast_sum, sum_mul, mul_sum, choose_spec, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [sum_comm]
  symm
  apply convolution (a := a) (b := c) (n := D/2-b) (by omega)
  · intro r _ l _ hl
    simp [Nat.choose_eq_zero_of_lt hl]
  · intro l hl j hj
    rw [show l+j-l=j by omega,
      show D-2*(b+(l+j))=2*(a-l)+b+(2*j+4*(c-j)) by omega,
      show 2*(b+(l+j))=2*b+(2*l+2*j) by omega,
      show a+b+j=l+((a-l)+b)+j by omega]
    rw [neg_eq_neg_one_mul (v^2), neg_eq_neg_one_mul (2 : R), neg_eq_neg_one_mul (h^2*v^2)]
    simp only [mul_pow, pow_add, pow_mul, Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero, zero_add, one_add_one_eq_two]
    ring

#print axioms gen_expansion

def mono (D i T r p j : ℕ) (u y z : R) : R :=
  (gen D i r : R) * 2^(p+2*r) * (bin (T-2*r) (D-2*r) p : R) *
    (bin (T-p) (2*r) j : R) * u^p * y^j * z^(T-p-j)

lemma phi_row {T p j : ℕ} (hp : p ≤ T) (hj : j ≤ T-p) (D i : ℕ) (u y z : R) :
    (phi D i p j (T-p-j) : R) * u^p * y^j * z^(T-p-j) =
    ∑ r ∈ range (D/2+1), if p+2*r ≤ T then mono D i T r p j u y z else 0 := by
  rw [← sum_filter]
  have h : (range (D/2+1)).filter (fun r => p+2*r ≤ T) =
      range (min (D/2) ((j+(T-p-j))/2) + 1) := by
    ext; simp; omega
  rw [h]
  simp only [phi, listRangeSum, Int.cast_sum, sum_mul, mono, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, show p+j+(T-p-j)=T by omega, show j+(T-p-j)=T-p by omega]

lemma mono_sum {D T r : ℕ} (hd : D ≤ T) (hr : 2*r ≤ D) (i : ℕ) (u y z : R) :
    (gen D i r : R) * (2*u-(y+z))^(D-2*r) * (2*(y-z))^(2*r) * (2*u+(y+z))^(T-D) =
    ∑ p ∈ range (T-2*r+1), ∑ j ∈ range (T-p+1), mono D i T r p j u y z := by
  have h := bin_expansion (T-2*r) (D-2*r) (by omega) (2*u) (y+z)
  rw [show T-2*r-(D-2*r)=T-D by omega] at h
  calc
    _ = (gen D i r : R) * 2^(2*r) * (y-z)^(2*r) *
        ((2*u-(y+z))^(D-2*r) * (2*u+(y+z))^(T-D)) := by rw [mul_pow]; ring
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      simp only [mem_range] at hp
      have h' := bin_expansion (T-p) (2*r) (by omega) y z
      rw [show T-2*r-p=T-p-2*r by omega]
      calc
        _ = (gen D i r : R) * 2^(p+2*r) * (bin (T-2*r) (D-2*r) p : R) *
            u^p * ((y-z)^(2*r) * (y+z)^(T-p-2*r)) := by rw [mul_pow, pow_add]; ring
        _ = _ := by
          rw [h',mul_sum]
          refine sum_congr rfl fun j _ => ?_
          unfold mono
          ring

theorem phi_expansion {D i T : ℕ} (hi : i < (gens D).length) (hd : D ≤ T)
    {a b c : ℕ} (hg : (gens D).getD i (0,0,0) = (a,b,c)) (u y z : R) :
    elementary a b c (2*u-y-z) (2*(y-z)) * (2*u+y+z)^(T-D) =
    ∑ p ∈ range (T+1), ∑ j ∈ range (T-p+1),
      (phi D i p j (T-p-j) : R) * u^p * y^j * z^(T-p-j) := by
  rw [sub_sub, add_assoc, gen_expansion hi hg, sum_mul]
  symm
  calc
    _ = ∑ p ∈ range (T+1), ∑ r ∈ range (D/2+1),
        if p+2*r ≤ T then ∑ j ∈ range (T-p+1), mono D i T r p j u y z else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have he (j : ℕ) (hj : j ∈ range (T-p+1)) :=
        phi_row (Nat.le_of_lt_succ (mem_range.mp hp)) (Nat.le_of_lt_succ (mem_range.mp hj)) D i u y z
      rw [sum_congr rfl he, sum_comm]
      simp only [sum_ite_irrel, sum_const_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      have h : 2*r ≤ D := by simp at hr; omega
      rw [← sum_filter, mono_sum hd h]
      congr 1
      ext; simp; omega

#print axioms bin_expansion
#print axioms phi_expansion
end Gap
