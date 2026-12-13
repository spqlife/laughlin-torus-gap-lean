import Gap.Landau
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

lemma series_origin (a : ℕ → ℝ)
    (h : ∀ s : ℝ, 0 < s → HasSum (fun j => s^j * a j) 0) : a 0 = 0 := by
  have ha : Summable a := by simpa using (h 1 one_pos).summable
  have hc : ContinuousOn (fun s : ℝ => ∑' j, s^j * a j) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun j => (by fun_prop : ContinuousOn (fun s : ℝ => s^j * a j) _))
      ha.norm (fun j s hs => ?_)
    rw [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1 hs.2)
  have ht := (hc 0 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)).mono_of_mem_nhdsWithin
    (show Set.Icc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) from Icc_mem_nhdsGT zero_lt_one)
  have hu : (∑' j, (0:ℝ)^j * a j) = 0 :=
    tendsto_nhds_unique (ht.congr' ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioi (0:ℝ) from eventually_mem_nhdsWithin).mono
      fun s hs => (h s hs).tsum_eq)) tendsto_const_nhds
  rwa [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj]),pow_zero,one_mul] at hu

lemma series_zero (a : ℕ → ℝ) (h : ∀ s : ℝ, 0 < s → HasSum (fun j => s^j * a j) 0) (j) :
    a j = 0 := by
  induction j generalizing a with
  | zero => exact series_origin a h
  | succ j ih =>
    refine ih (fun k => a (k+1)) (fun s hs => ?_)
    have ht := ((hasSum_nat_add_iff' 1).mpr (h s hs)).mul_left s⁻¹
    simpa only [sum_range_one,series_origin a h,mul_zero,sub_zero,pow_succ',mul_assoc,
      inv_mul_cancel_left₀ hs.ne'] using ht

def generating (X : ℕ → ℝ) (s : ℝ) (j : ℕ) := s^j * (X j / j.factorial)

lemma generating_unique {X Y : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 < s → ∃ v, HasSum (generating X s) v ∧ HasSum (generating Y s) v) :
    ∀ j, X j = Y j := by
  intro j
  have e := series_zero (fun m => X m / m.factorial - Y m / m.factorial) (by
    intro s hs
    obtain ⟨v,hx,hy⟩ := h s hs
    simpa only [generating,mul_sub,sub_self] using hx.sub hy) j
  exact (div_left_inj' (by positivity : (j.factorial:ℝ) ≠ 0)).mp (sub_eq_zero.mp e)

lemma mix_series {X : ℕ → ℝ} {s v : ℝ}
    (h : HasSum (generating X (2*s/3)) v) :
    HasSum (generating (mixture X) s) (v * exp (s/3)) := by
  have he := NormedSpace.expSeries_div_hasSum_exp ℝ (s/3)
  rw [← Real.exp_eq_exp_ℝ] at he
  have hu := hasSum_sum_range_mul_of_summable_norm h.summable.norm he.summable.norm
  rw [h.tsum_eq,he.tsum_eq] at hu
  refine hu.congr_fun fun j => ?_
  simp only [generating,mixture,Finset.sum_div,mul_sum,mix]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.le_of_lt_succ (mem_range.mp hm)
  have e : (j.choose m:ℝ) * m.factorial * (j-m).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
  have hn : (0:ℝ) < j.choose m := by exact_mod_cast Nat.choose_pos hmj
  rw [← e,div_pow,div_pow,mul_pow,show s^j = s^m*s^(j-m) by rw [← pow_add,Nat.add_sub_of_le hmj],
    show (3:ℝ)^j = 3^m*3^(j-m) by rw [← pow_add,Nat.add_sub_of_le hmj]]
  field_simp
  ring
#print axioms generating_unique
#print axioms mix_series
end
end Gap.Torus.Period
