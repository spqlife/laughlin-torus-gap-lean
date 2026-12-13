import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Complex.TaylorSeries

namespace Gap.Laughlin
noncomputable section
open Complex Real
local notation "E" => Complex.exp

def c := (1 + I)/2
def T (z : ℂ) := jacobiTheta₂ z I
def R (z : ℂ) := T (c+z) * T (c-z)
def C (z : ℂ) := jacobiTheta₂ (2*z) (2*I)
def A (z : ℂ) := -π * I * (I + 2*z)
structure LevelTwo (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  hor : ∀ z, f (z+1) = f z
  vert : ∀ z, f (z+I) = E (2*A z) * f z

lemma T_diff : Differentiable ℂ T :=
  fun z => differentiableAt_jacobiTheta₂_fst z (by simp : 0 < I.im)
lemma T_h (z) : T (z+1) = T z := jacobiTheta₂_add_left _ _
lemma T_v (z) : T (z+I) = E (A z) * T z := jacobiTheta₂_add_left' _ _
lemma T_back (z) : T (z-I) = E (-A (z-I)) * T z := by
  have h := T_v (z-I)
  rw [sub_add_cancel] at h
  rw [Complex.exp_neg,h,inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

lemma R_law : LevelTwo R where
  diff := (T_diff.comp (by fun_prop : Differentiable ℂ (fun z => c+z))).mul
    (T_diff.comp (by fun_prop : Differentiable ℂ (fun z => c-z)))
  hor z := by
    have h := T_h (c-z-1)
    rw [sub_add_cancel] at h
    rw [R,R,← add_assoc,T_h,← sub_sub,h.symm]
  vert z := by
    rw [R,R,← add_assoc,T_v,← sub_sub,T_back,mul_mul_mul_comm,← Complex.exp_add]
    congr 2
    unfold A
    ring

lemma C_law : LevelTwo C where
  diff := (show Differentiable ℂ (jacobiTheta₂ · (2*I)) from
    fun z => differentiableAt_jacobiTheta₂_fst z (by norm_num)).comp
      (by fun_prop : Differentiable ℂ (fun z : ℂ => 2*z))
  hor z := by
    rw [C,C,show 2*(z+1) = 2*z+1+1 by ring,jacobiTheta₂_add_left,jacobiTheta₂_add_left]
  vert z := by
    rw [C,C,mul_add,jacobiTheta₂_add_left']
    congr 2
    unfold A
    ring

lemma R_even (z : ℂ) : R (-z) = R z := by simp [R,sub_eq_add_neg,mul_comm]
lemma R_zero : R 0 = 0 := by
  have h := T_v (-c)
  rw [show -c+I = c-1 by unfold c; ring,show A (-c) = π*I by unfold A c; ring,
    Complex.exp_pi_mul_I,show T (-c) = T c from jacobiTheta₂_neg_left _ _] at h
  have e := T_h (c-1)
  rw [sub_add_cancel,h,neg_one_mul] at e
  have hh : T c = 0 := by linear_combination e/2
  simp [R,hh]

lemma theta_ne {a : ℝ} (ha : 0 < a) : jacobiTheta₂ 0 (a*I) ≠ 0 := by
  have hp (n : ℤ) : 0 < (jacobiTheta₂_term n 0 (a*I)).re := by
    rw [jacobiTheta₂_term,show (2*π*I*n*0+π*I*n^2*(a*I):ℂ) =
      ↑(-π*(n:ℝ)^2*a) by
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring,← Complex.ofReal_exp,Complex.ofReal_re]
    exact Real.exp_pos _
  have hs := Complex.hasSum_re (hasSum_jacobiTheta₂_term 0
    (by simpa using ha : 0 < ((a:ℂ)*I).im))
  have ht := hs.summable.tsum_pos (fun _ => (hp _).le) 0 (hp _)
  rw [hs.tsum_eq] at ht
  intro hz
  rw [hz,Complex.zero_re] at ht
  exact lt_irrefl _ ht

lemma C_ne : C 0 ≠ 0 := by simpa [C] using theta_ne (show (0:ℝ) < 2 by norm_num)
lemma R_ne : R c ≠ 0 := by
  have h : T 0 ≠ 0 := by simpa [T] using theta_ne (show (0:ℝ) < 1 by norm_num)
  rw [R,sub_self,show c+c = 0+I+1 by unfold c; ring,T_h,T_v]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h) h

def row (l : List ℂ) (z : ℂ) := (l.map fun x => R (z-x)).prod
def J : List ℂ → ℂ
  | [] => 1
  | z::l => row l z * J l

lemma row_cons (w l z) : row (w::l) z = R (z-w)*row l z := rfl
lemma row_diff (l) : Differentiable ℂ (row l) := by
  induction l with
  | nil => exact differentiable_const _
  | cons a l ih =>
    exact (R_law.diff.comp (by fun_prop : Differentiable ℂ (fun z => z-a))).mul ih

lemma row_ne (l) : ∃ z, row l z ≠ 0 := by
  induction l with
  | nil => exact ⟨0,one_ne_zero⟩
  | cons a l ih =>
    obtain ⟨z,hz⟩ := ih
    by_contra! h
    have hf : Differentiable ℂ (fun w => R (w-a)) :=
      R_law.diff.comp (by fun_prop : Differentiable ℂ (fun w => w-a))
    have ha : AnalyticOnNhd ℂ (fun w => R (w-a)) Set.univ := fun w _ => hf.analyticAt w
    rcases ha.eq_zero_or_eq_zero_of_mul_eq_zero (g := row l)
        (fun w _ => (row_diff l).analyticAt w) (fun w _ => h w) isPreconnected_univ with e|e
    · have he := e (c+a) (Set.mem_univ _)
      exact R_ne (by simpa using he)
    · exact hz (e z (Set.mem_univ _))

lemma J_nonzero (n : ℕ) : ∃ l, List.length l = n ∧ J l ≠ 0 := by
  induction n with
  | zero => exact ⟨[],rfl,one_ne_zero⟩
  | succ n ih =>
    obtain ⟨l,hl,h⟩ := ih
    obtain ⟨z,hz⟩ := row_ne l
    exact ⟨z::l,by simp [hl],mul_ne_zero hz h⟩

lemma J_perm {l k} (h : List.Perm l k) : J l = J k := by
  induction h with
  | nil => rfl
  | cons z hl ih =>
    rw [J,J,ih]
    exact congrArg (· * _) (hl.map (fun x => R (z-x))).prod_eq
  | swap x y l =>
    simp only [J,row_cons]
    rw [← R_even (y-x),neg_sub]
    ring
  | trans _ _ h g => exact h.trans g

lemma row_shift (l : List ℂ) (z a : ℂ) :
    row (l.map (· + a)) (z+a) = row l z := by simp [row,Function.comp_def]
lemma J_shift (l : List ℂ) (a : ℂ) : J (l.map (· + a)) = J l := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.map_cons,J,row_shift,ih,J]

theorem prescribed_sum {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ∃ l : List ℂ, l.length = n ∧ J l ≠ 0 ∧ l.sum = s := by
  obtain ⟨l,hl,h⟩ := J_nonzero n
  refine ⟨l.map (· + ((s-l.sum)/n)),by simpa,by rwa [J_shift],?_⟩
  rw [List.sum_map_add,List.map_const',List.sum_replicate,hl,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  simp

end
end Gap.Laughlin
