import Extension.Magnetic
namespace Gap.Laughlin
noncomputable section
open Real
local notation "ii" => Complex.I
local notation "E" => Complex.exp
def slice (D : ℂ → ℂ) (l : List ℂ) (z : ℂ) := D (z+l.sum)*row l z

lemma slice_diff {D} (hd : LevelTwo D) (l) : Differentiable ℂ (slice D l) :=
  (hd.diff.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => z+l.sum))).mul (row_diff l)
lemma slice_h {D} (hd : LevelTwo D) (l z) : slice D l (z+1) = slice D l z := by
  have hr (k : List ℂ) : row k (z+1) = row k z := by
    induction k with
    | nil => rfl
    | cons w k ih =>
      rw [row_cons,row_cons,ih,show z+1-w = z-w+1 by ring,R_law.hor]
  rw [slice,slice,add_right_comm,hd.hor,hr]

lemma row_v (l z) : row l (z+ii) =
    E (2*l.length*A z+4*π*ii*l.sum) * row l z := by
  induction l with
  | nil => simp [row]
  | cons w l ih =>
    rw [row_cons,row_cons,ih,show z+ii-w = z-w+ii by ring,R_law.vert,
      mul_mul_mul_comm,← Complex.exp_add,List.length_cons,List.sum_cons]
    congr 2
    unfold A
    push_cast
    ring

lemma slice_v {D} (hd : LevelTwo D) (l z) :
    slice D l (z+ii) = E (2*(l.length+1:ℂ)*A z) * slice D l z := by
  rw [slice,slice,add_right_comm,hd.vert,row_v,mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  unfold A
  ring
end
end Gap.Laughlin

namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Laughlin Gap.Fock Real Finset
variable {M n : ℕ} (h : 32 ≤ M) (he : Even M)

def weight (l : List ℂ) := (l.map fun z => gauge (p h*z)).prod
lemma weight_ne (l) : weight h l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons z l ih =>
    change gauge (p h*z) * weight h l ≠ 0
    rw [gauge,dress_eq]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) ih

def state (N : ℕ) (D : ℂ → ℂ) (l : List ℂ) :=
  if l.length = N then weight h l * D l.sum * J l else 0

lemma state_perm (N D) : Wave.Symmetric (state h N D) := by
  intro l k hl
  have hw : weight h l = weight h k := (hl.map _).prod_eq
  rw [state,state,hw,hl.sum_eq,J_perm hl,hl.length_eq]

lemma collision (N D z l) : state h N D (z::z::l) = 0 := by
  simp only [state,J,row_cons,sub_self,R_zero,zero_mul,mul_zero,ite_self]

include he in
lemma state_slices {N : ℕ} (hm : M = 2*N) {D} (hd : LevelTwo D) :
    Wave.Slices (orbit h) (state h N D) := by
  intro l
  by_cases hl : l.length+1 = N
  · have hv (z) : slice D l (z+Complex.I) = Complex.exp (M*A z) * slice D l z := by
      rw [slice_v hd,hm,← hl]
      push_cast
      rfl
    obtain ⟨v,hv'⟩ := (full_expansion h he
      (magnetic_lift h he (slice_diff hd l) (slice_h hd l) hv)).exists
    refine ⟨fun i => v i * (weight h l * J l),fun z => ?_⟩
    simp only [orbit,← mul_assoc,← sum_mul,hv',lift_eq,mul_div_cancel_left₀ _ (p_ne h),
      slice,state,List.length_cons,hl,if_true,List.sum_cons,J]
    rw [show weight h (z::l) = gauge (p h*z) * weight h l from rfl]
    ring
  · exact ⟨0,fun z => by simp [state,hl]⟩

abbrev restricted (n : ℕ) := fixedHamiltonian (square M h).rho (model h he).U.base n n

include he in
theorem kernel_iff_collision (x : sector (Fin M) (n+2) (n+2)) :
    restricted h he n x = 0 ↔
      ∀ z l, Wave.amp (orbit h) (n+2) (z::z::l) x.val = 0 := by
  rw [← Submodule.coe_eq_zero]
  change hamiltonian (square M h).rho (model h he).U.base n x.val = 0 ↔ _
  rw [(model h he).zero_iff_pair]
  constructor
  · intro hx z l
    change Wave.amp (orbit h) n l (pair n (sectionAt (f h) (p h*z)) x.val) = 0
    rw [show pair n (sectionAt (f h) (p h*z)) x.val = 0 from hx _,map_zero]
  · intro hx z
    change pair n (sectionAt (f h) z) x.val = 0
    apply Wave.injective_amp (independent h)
      (ann_sector _ (ann_sector _ x.property)) (Submodule.zero_mem _)
    intro l
    have hi := hx (z / p h) l
    change Wave.amp (orbit h) n l (pair n (sectionAt (f h) (p h*(z/p h))) x.val) = 0 at hi
    rw [mul_div_cancel₀ _ (p_ne h)] at hi
    rw [map_zero]
    exact hi

include he in
theorem realize (hm : M = 2*(n+2)) {D} (hd : LevelTwo D) :
    ∃ x : LinearMap.ker (restricted h he n),
      ∀ l, Wave.amp (orbit h) (n+2) l x.val.val = state h (n+2) D l := by
  have ht := Wave.slices_tensor (n := n+2) _ (sampled h)
    (fun l hl => by simp [state,hl]) (state_perm h _ _) (state_slices h he hm hd)
  obtain ⟨x,hx,ex⟩ := Wave.onto_amp (independent h) ht (state_perm h _ _)
  have hk : (⟨x,hx⟩ : sector (Fin M) (n+2) (n+2)) ∈ LinearMap.ker (restricted h he n) := by
    rw [LinearMap.mem_ker,kernel_iff_collision]
    exact fun z l => (ex _).trans (collision h _ _ _ _)
  exact ⟨⟨_,hk⟩,ex⟩

include he in
theorem two_states (hm : M = 2*(n+2)) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (restricted h he n)) := by
  obtain ⟨x,hx⟩ := realize h he hm C_law
  obtain ⟨y,hy⟩ := realize h he hm R_law
  have hn : y ≠ 0 := by
    obtain ⟨l,hl,hj,hs⟩ := prescribed_sum (n := n+2) (by omega) Gap.Laughlin.c
    intro e
    have ht := hy l
    rw [e] at ht
    change Wave.amp (orbit h) (n+2) l 0 = _ at ht
    rw [map_zero,state,if_pos hl,hs] at ht
    exact mul_ne_zero (mul_ne_zero (weight_ne h l) R_ne) hj ht.symm
  have hs (a : ℂ) : a • y ≠ x := by
    obtain ⟨l,hl,hj,heq⟩ := prescribed_sum (n := n+2) (by omega) 0
    intro e
    have ht := hx l
    rw [← e] at ht
    change Wave.amp (orbit h) (n+2) l (a • y.val.val) = _ at ht
    rw [map_smul,hy,state,state,if_pos hl,if_pos hl,heq,R_zero,mul_zero,zero_mul,smul_zero] at ht
    exact mul_ne_zero (mul_ne_zero (weight_ne h l) C_ne) hj ht.symm
  have hi : LinearIndependent ℂ ![x,y] := linearIndependent_fin2.mpr ⟨hn,hs⟩
  simpa using hi.fintype_card_le_finrank
end
end Gap.Torus.Period.Theta
