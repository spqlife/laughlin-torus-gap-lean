import Gap.Certified
import Gap.Normalization
import Gap.Coins

/-! Finite part of §6.2. The relative index in the paper is 2*r.
The mode identity and local second-moment estimate are still analytic inputs. -/
namespace Gap
noncomputable section
open Finset Matrix
open scoped ComplexOrder

def channel (D r : ℕ) (G : GensGram D) : ℝ :=
  pull (fun i j => fixedWeight D i j r) G

lemma channel_nonneg {D : ℕ} (r : ℕ) {G : GensGram D} (hg : G.PosSemidef) :
    0 ≤ channel D r G := by
  let v : Fin (gens D).length → ℂ := fun i => ((gen D i r : ℝ) : ℂ)
  let k : ℝ := 2^(2*D+2*r) * fact (2*r) * fact (D-2*r)
  have hv : 0 ≤ (star v ⬝ᵥ G *ᵥ v).re := hg.re_dotProduct_nonneg v
  have hk : 0 ≤ k := by unfold k; positivity
  have eq : channel D r G = k * (star v ⬝ᵥ G *ᵥ v).re := by
    simp only [channel, pull, fixedWeight, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, mulVec, dotProduct, mul_sum, Complex.re_sum, Pi.star_apply, v,
      Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold k
    ring
  rw [eq]
  exact mul_nonneg hk hv

lemma trace_decomp (D : ℕ) (G : GensGram D) :
    tracePart D G = ∑ r ∈ range (D/2+1), channel D r G := by
  simp only [tracePart, traceWeight, pull, listRangeSum, Int.cast_sum, sum_mul, channel]
  rw [sum_comm (f := fun r (i : Fin (gens D).length) =>
    ∑ j : Fin (gens D).length, (fixedWeight D i j r : ℝ) * (G i j).re)]
  exact sum_congr rfl fun _ _ => sum_comm

def modeWeight (D r n : ℕ) : ℝ :=
  if D ≤ n then ((n-2*r).choose (D-2*r) : ℝ) * (1/2:ℝ)^(n-2*r) else 0

lemma weight_nonneg (D r n : ℕ) : 0 ≤ modeWeight D r n := by
  unfold modeWeight
  split <;> positivity

lemma coverage {D r L : ℕ} (hr : 2*r ≤ D) (hL : 2*D-2*r ≤ L) :
    1 ≤ ∑ n ∈ range (L+1), modeWeight D r n := by
  have e : (∑ n ∈ range (D+(D-2*r+1)), modeWeight D r n) = 1 := by
    rw [sum_range_add, sum_eq_zero (s := range D) (by
      intro n hn
      exact if_neg (Nat.not_le.mpr (mem_range.mp hn))), zero_add]
    rw [← coin_identity (D-2*r)]
    refine sum_congr rfl fun j _ => ?_
    simp only [modeWeight, if_pos (Nat.le_add_right _ _), show D+j-2*r=D-2*r+j by omega]
  exact e.ge.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    fun n _ _ => weight_nonneg D r n)

-- Sum of the diagonal mode contributions for j+k=n.
def modeMass (G : ∀ D, GensGram D) (n : ℕ) : ℝ :=
  2 * ∑ D ∈ range (n+1), ∑ r ∈ range (D/2+1), modeWeight D r n * channel D r (G D)

lemma truncate_modes (G : ∀ D, GensGram D) (hg : ∀ D, D ≤ 30 → (G D).PosSemidef)
    (n : ℕ) (hn : n ≤ 30) :
    2 * (∑ D ∈ range 16, ∑ r ∈ range (D/2+1), modeWeight D r n * channel D r (G D)) ≤
      modeMass G n := by
  unfold modeMass
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases h : 16 ≤ n+1
  · refine sum_le_sum_of_subset_of_nonneg (range_mono h) fun D hD _ => ?_
    have hD' := mem_range.mp hD
    exact sum_nonneg fun r _ => mul_nonneg (weight_nonneg D r n) (channel_nonneg r (hg D (by omega)))
  · apply le_of_eq
    symm
    apply sum_subset (range_mono (by omega))
    intro D _ hd
    simp only [mem_range] at hd
    simp [modeWeight, show ¬ D ≤ n by omega]

theorem trace_coverage (G : ∀ D, GensGram D) (hg : ∀ D, D ≤ 30 → (G D).PosSemidef) :
    2 * zTrace G ≤ ∑ n ∈ range 31, modeMass G n := by
  refine le_trans ?_ (sum_le_sum fun n hn =>
    truncate_modes G hg n (Nat.le_of_lt_succ (mem_range.mp hn)))
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro D hd
  have hd' := mem_range.mp hd
  rw [trace_decomp, sum_comm]
  refine sum_le_sum fun r hr => ?_
  have hr' := mem_range.mp hr
  rw [← sum_mul]
  exact le_mul_of_one_le_left (channel_nonneg r (hg D (by omega)))
    (coverage (L := 30) (by omega) (by omega))

theorem moment_trace (G : ∀ D, GensGram D) (hg : ∀ D, D ≤ 30 → (G D).PosSemidef)
    (h Q : ℝ) (hh : 0 ≤ h)
    (moment : (4/5:ℝ)^2 * (∑ n ∈ range 31, modeMass G n) ≤
      48 * (6*Q + (1+1/10^9)^2*48*h)) :
    zTrace G ≤ 1801*h + 225*Q := by
  linarith only [hh, moment, trace_coverage G hg]

#print axioms channel_nonneg
#print axioms trace_coverage
#print axioms moment_trace
end
end Gap
