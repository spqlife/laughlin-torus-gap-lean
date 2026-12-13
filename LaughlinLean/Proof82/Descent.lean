import Proof82.Jets
namespace Gap.Laughlin.Rigidity
noncomputable section
open Complex Filter Topology Module
variable {V : Functions} {n : ℕ}

structure Admissible (V : Functions) (n : ℕ) (F : List ℂ → ℂ) : Prop where
  sym : ∀ {l k}, List.Perm l k → F l = F k
  mem : ∀ l : List ℂ, l.length = n+1 → (fun z => F (z::l)) ∈ cut V l

def Vanish (F : List ℂ → ℂ) (n : ℕ) (l : List ℂ) :=
  ∀ p : List ℂ, p.length + l.length = n+2 → F (p++l) = 0

variable (H : Model V n) [FiniteDimensional ℂ V]
include H

/-- Unfreeze one coordinate. Induction freezes one extra generic coordinate
until only the two-variable interpolation problem remains. -/
theorem unfreeze {F : List ℂ → ℂ} (hf : Admissible V n F)
    (k : ℕ) (l : List ℂ) (hl : l.length+k = n)
    (hb : finrank ℂ (cut V l) ≤ 2*(k+2)) (a : ℂ) (ha : row l a ≠ 0)
    (hz : Vanish F n (a::l)) : Vanish F n l := by
  induction k generalizing l with
  | zero =>
    have hg : Generic (fun b => ∃ D : centerSpace, ∀ t,
        F (t::b::l) = D.val (t+b+l.sum) * (R (t-b)*row l t)) := by
      intro x
      filter_upwards [drop_two H l (by omega) x] with b h
      have len : (b::l).length = n+1 := by simp; omega
      obtain ⟨D,hD⟩ := represent H _ len (by omega) (hf.mem _ len)
      refine ⟨D,fun t => ?_⟩
      simpa only [trial,LinearMap.coe_mk,AddHom.coe_mk,List.sum_cons,row_cons,add_assoc] using
        (congrFun hD t).symm
    have he := pair_rigid (fun x y => F (x::y::l)) l.sum a l
      (fun _ _ => hf.sym (List.Perm.swap ..))
      (fun y => H.entire _ (hf.mem (y::l) (by simp; omega)).1)
      (fun x => hz [x] (by simp; omega)) ha hg
    intro p hp
    match p with
    | [] => simp at hp; omega
    | [_] => simp at hp; omega
    | [x,y] => exact he x y
    | _::_::_::_ => simp at hp; omega
  | succ k ih =>
    intro p hp
    cases p with
    | nil => simp at hp; omega
    | cons x p =>
      simp only [List.length_cons] at hp
      have hd := H.entire _ (hf.mem (p++l) (by rw [List.length_append]; omega)).1
      have he : (fun b => F (b::(p++l))) = fun _ => 0 := by
        apply extend hd (differentiable_const _) (x := 0)
        filter_upwards [drop_two H l (by omega) 0,
          generic_pull genR (fun b => a-b) (by fun_prop)
            (by intro x y e; dsimp at e; linear_combination -e)] with b hb' hR
        have hz' : Vanish F n (a::b::l) := by
          intro q hq
          rw [hf.sym ((List.Perm.swap b a l).append_left q)]
          have e := hz (q++[b]) (by simp only [List.length_cons] at hq; simp; omega)
          simpa using e
        have hi := ih (b::l) (by simp; omega) (by omega) (mul_ne_zero hR ha) hz'
        exact (hf.sym List.perm_middle.symm).trans (hi p (by simp; omega))
      exact congrFun he x

def Detects (V : Functions) (n : ℕ) (l : List ℂ) :=
  ∀ F : List ℂ → ℂ, Admissible V n F → Vanish F n l → Vanish F n []

lemma choose_tail (m : ℕ) (hm : m ≤ n+1) :
    ∃ l : List ℂ, l.length = m ∧ J l ≠ 0 ∧ finrank ℂ (cut V l) + 2*m ≤ 2*(n+2)
      ∧ Detects V n l := by
  induction m with
  | zero =>
    have hle : cut V [] ≤ V := fun _ h => h.1
    exact ⟨[],rfl,one_ne_zero,by simpa using (Submodule.finrank_mono hle).trans H.bound,
      fun _ _ h => h⟩
  | succ m ih =>
    obtain ⟨l,hl,hj,hb,hdet⟩ := ih (by omega)
    obtain ⟨a,hr,hd⟩ := ((generic_ne (row_diff l) (row_ne l) 0).and
      (drop_two H l (by omega) 0)).exists
    refine ⟨a::l,by simp [hl],mul_ne_zero hr hj,by omega,?_⟩
    intro F hF hz
    exact hdet _ hF (unfreeze H hF (n-m) l (by omega) (by omega) a hr hz)

/-- One fixed slice determines the entire many-body state. -/
theorem factor {F : List ℂ → ℂ} (hf : Admissible V n F) :
    ∃ D : centerSpace, ∀ l : List ℂ, l.length = n+2 → F l = D.val l.sum * J l := by
  obtain ⟨l,hl,hj,hb,hd⟩ := choose_tail H (n+1) le_rfl
  obtain ⟨B,hB⟩ := represent H l hl (by omega) (hf.mem _ hl)
  let D := (J l)⁻¹ • B
  let G := fun k : List ℂ => F k - D.val k.sum * J k
  have hg : Admissible V n G := by
    constructor
    · intro p q hp
      unfold G
      rw [hf.sym hp,hp.sum_eq,J_perm hp]
    · intro k hk
      have hm := (cut V k).sub_mem (hf.mem _ hk)
        ((cut V k).smul_mem (J k) (trial_mem H hk (fun _ h => h) D))
      convert hm using 1
      funext z
      change F (z::k) - D.val (z+k.sum) * (row k z * J k) =
        F (z::k) - J k * (D.val (z+k.sum) * row k z)
      ring
  have h0 : Vanish G n l := by
    intro p hp
    match p with
    | [] => simp at hp; omega
    | [z] =>
      have hh : B.val (z+l.sum) * row l z = F (z::l) := congrFun hB z
      change F (z::l) - (J l)⁻¹ * B.val (z+l.sum) * (row l z * J l) = 0
      rw [← hh]
      field_simp
      ring
    | _::_::_ => simp at hp; omega
  refine ⟨D,fun k hk => sub_eq_zero.mp ?_⟩
  simpa only [List.append_nil] using hd G hg h0 k (by simpa)
end
end Gap.Laughlin.Rigidity
