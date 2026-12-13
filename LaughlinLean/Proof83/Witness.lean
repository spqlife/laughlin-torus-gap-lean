import Proof83.Uniform
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Gap.Fock Gap.Laughlin Kinetic MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 500000

variable {N : ℕ}

def singleLevels (d : ℝ) : Set ℂ :=
  {e | ∃ s : ℂ → ℂ, s ≠ 0 ∧ ContDiff ℝ 2 s ∧ rule d s ∧ ∀ z, lap s z = e*s z}

theorem least_level (hn : 2 ≤ N) :
    (2:ℂ) ∈ singleLevels (side N) ∧
    ∀ e ∈ singleLevels (side N), e.im = 0 ∧ 2 ≤ e.re := by
  obtain ⟨s,hs,hz⟩ := mode_exists (N := N) (by omega)
  refine ⟨⟨s,fun he => hz (congrFun he 0),hs⟩,?_⟩
  rintro e ⟨f,hne,hf,ht,he⟩
  apply lower_bound (B := Theta.boundary (flux_bound hn))
  refine ⟨f,⟨hf,?_,he⟩,hne⟩
  intro j z
  simp only [Boundary.chi,Theta.boundary,one_mul,← rule_cover (cover_side hn)]
  exact ht _ _

lemma state_smul (hn : 2 ≤ N) {s : ℂ → ℂ} (hs : state (side N) s) (a : ℂ) :
    state (side N) (fun z => s z * a) := by
  let B := Theta.boundary (flux_bound hn)
  have h : Solves B 2 s := by
    refine ⟨hs.1,?_,hs.2.2⟩
    intro j z
    simp only [B,Boundary.chi,Theta.boundary,one_mul,← rule_cover (cover_side hn)]
    exact hs.2.1 _ _
  obtain ⟨g,⟨hg,ht⟩,rfl⟩ := (magnetic_zero_iff B s).mp (solves_two_iff.mp h)
  have eq : (fun z => sectionAt g z * a) = sectionAt (fun z => g z * a) := by
    funext z
    simp only [sectionAt,smul_eq_mul,mul_assoc]
  have hl : IsLLL B (fun z => g z * a) := by
    refine ⟨hg.mul (differentiable_const _),fun j z => ?_⟩
    rw [← eq]
    simp only [ht,mul_assoc]
  have h' := solves_two_iff.mpr ((magnetic_zero_iff _ _).mpr ⟨_,hl,eq⟩)
  refine ⟨h'.1,fun j z => ?_,h'.2.2⟩
  simp only [hs.2.1 j z,mul_assoc]

lemma state_zero (hn : 2 ≤ N) : state (side N) (fun _ => 0) := by
  obtain ⟨s,hs,_⟩ := mode_exists (N := N) (by omega)
  simpa only [mul_zero] using state_smul hn hs 0

theorem colliding (hn : 2 ≤ N) :
    ∃ F, many (side N) (N-2+2) F ∧ F (0::0::List.replicate (N-2) 0) ≠ 0 := by
  obtain ⟨s,hs,hz⟩ := mode_exists (N := N) (by omega)
  let F := fun l : List ℂ => if l.length = N-2+2 then (l.map s).prod else 0
  refine ⟨F,⟨fun l hl => if_neg hl,?_,?_⟩,?_⟩
  · intro l k h
    simp only [F,h.length_eq,(h.map s).prod_eq]
  · intro l
    by_cases hl : l.length+1 = N-2+2
    · simp only [F,List.length_cons,hl,if_true,List.map_cons,List.prod_cons]
      exact state_smul hn hs _
    · simp only [F,List.length_cons,if_neg hl]
      exact state_zero hn
  · simp [F,List.prod_replicate,hz]

def waveD (N : ℕ) (l : List ℂ) :=
  if l.length = N then
    (l.map Theta.gauge).prod * C (l.map (· / (side N:ℂ))).sum * J (l.map (· / (side N:ℂ)))
  else 0

theorem laughlin_many (hn : 2 ≤ N) : many (side N) N (waveD N) := by
  refine ⟨fun l hl => if_neg hl,?_,?_⟩
  · intro l k hk
    simp only [waveD,hk.length_eq,(hk.map Theta.gauge).prod_eq,
      (hk.map (· / (side N:ℂ))).sum_eq,J_perm (hk.map (· / (side N:ℂ)))]
  intro l
  by_cases hl : l.length+1 = N
  · let k := l.map (· / (side N:ℂ))
    have hv (w) : slice C k (w+Complex.I) = Complex.exp ((2*N:ℂ)*A w) * slice C k w := by
      rw [slice_v C_law,← Nat.cast_add_one,show k.length+1 = N by simpa [k]]
    have hs := lift_state (side_pos (N := N) (by omega)).ne' (side_sq N)
      (slice_diff C_law k) (slice_h C_law k) hv
    have eq : (fun z => waveD N (z::l)) = fun z =>
        lifted (side N) (slice C k) z * ((l.map Theta.gauge).prod * J k) := by
      funext z
      simp only [waveD,List.length_cons,hl,if_true,List.map_cons,List.prod_cons,
        List.sum_cons,J,lifted,slice,k]
      ring
    rw [eq]
    exact state_smul hn hs _
  · simp only [waveD,List.length_cons,if_neg hl]
    exact state_zero hn

lemma waveD_ne (hn : 2 ≤ N) : waveD N ≠ 0 := by
  obtain ⟨l,hl,hj,hz⟩ := prescribed_sum (n := N) (by omega) 0
  let k := l.map (fun z => z * (side N:ℂ))
  have hne := Complex.ofReal_ne_zero.mpr (side_pos (N := N) (by omega)).ne'
  have he : k.map (· / (side N:ℂ)) = l := by
    simp [k,List.map_map,Function.comp_def,mul_div_cancel_right₀ _ hne]
  have hw (r : List ℂ) : (r.map Theta.gauge).prod ≠ 0 := by
    induction r with
    | nil => exact one_ne_zero
    | cons z r ih =>
      rw [List.map_cons,List.prod_cons,Theta.gauge,dress_eq]
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) ih
  intro h
  have ha := congrFun h k
  rw [waveD,if_pos (show k.length = N by simpa [k]),he,hz] at ha
  exact mul_ne_zero (mul_ne_zero (hw k) C_ne) hj ha

lemma waveD_zero (z : ℂ) (l : List ℂ) : waveD N (z::z::l) = 0 := by
  simp only [waveD,List.map_cons,J,row_cons,sub_self,R_zero,zero_mul,mul_zero,ite_self]
end
end Gap.Torus.Period.FiniteSquare
