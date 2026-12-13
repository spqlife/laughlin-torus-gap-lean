import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact fraction-free congruence checks on upper triangular tables.
A table denotes a symmetric form with each off-diagonal entry counted twice.
All numeric checks reduce inside the kernel. -/
namespace Gap
abbrev Vec := ℕ → ℝ
abbrev Tab := List (List ℤ)
def shift (x : Vec) : Vec := fun i => x (i+1)

def dot : List ℤ → Vec → ℝ
  | [], _ => 0
  | a::v, x => a * x 0 + dot v (shift x)

def form : Tab → Vec → ℝ
  | [], _ => 0
  | []::m, x => form m (shift x)
  | (a::v)::m, x =>
      a * x 0 ^ 2 + 2*x 0*dot v (shift x) + form m (shift x)

def row (a b d : ℤ) : List ℤ → List ℤ → List ℤ → Bool
  | [], [], [] => true
  | u::us, v::vs, w::ws =>
    (a*v == b*u + d*w) && row a b d us vs ws
  | _, _, _ => false

theorem row_sound {a b d : ℤ} {u v w : List ℤ} (h : row a b d u v w = true) (x : Vec) :
    (a : ℝ) * dot v x = b * dot u x + d * dot w x := by
  induction u generalizing v w x with
  | nil =>
    cases v <;> cases w <;> simp_all [row, dot]
  | cons u us ih =>
    cases v with
    | nil => simp [row] at h
    | cons v vs =>
      cases w with
      | nil => simp [row] at h
      | cons w ws =>
        simp only [row, Bool.and_eq_true, beq_iff_eq] at h
        have e : (a : ℝ) * v = b * u + d * w := by exact_mod_cast h.1
        simp only [dot]
        nlinarith only [congrArg (fun z : ℝ => z * x 0) e, ih h.2 (shift x)]

def step (a d : ℤ) : List ℤ → Tab → Tab → Bool
  | [], [], [] => true
  | b::bs, (v::vs)::m, (w::ws)::n =>
    (a*v == b*b + d*w) && row a b d bs vs ws && step a d bs m n
  | _, _, _ => false

theorem step_sound {a d : ℤ} {u : List ℤ} {m n : Tab}
    (h : step a d u m n = true) (x : Vec) :
    (a : ℝ) * form m x = dot u x ^ 2 + d * form n x := by
  induction u generalizing m n x with
  | nil => cases m <;> cases n <;> simp_all [step, form, dot]
  | cons b bs ih =>
    rcases m with _ | ⟨_ | ⟨v,vs⟩,m⟩ <;> try simp [step] at h
    rcases n with _ | ⟨_ | ⟨w,ws⟩,n⟩ <;> try simp [step] at h
    have e : (a : ℝ) * v = b * b + d * w := by exact_mod_cast h.1.1
    simp only [form, dot]
    nlinarith only [congrArg (fun z : ℝ => z * x 0 ^ 2) e, congrArg (fun z : ℝ => z * x 0) (row_sound h.1.2 (shift x)), ih h.2 (shift x)]

def Nonneg (m : Tab) : Prop := ∀ x, 0 ≤ form m x

theorem lift {a d : ℤ} {u : List ℤ} {m n : Tab}
    (ha : 0 < a) (hd : 0 < d) (hs : step a d u m n = true) (hn : Nonneg n) :
    Nonneg ((a::u)::m) := by
  intro x
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply nonneg_of_mul_nonneg_right _ ha'
  have h := step_sound hs (shift x)
  simp only [form]
  have g := mul_nonneg hd'.le (hn (shift x))
  nlinarith only [h, g, sq_nonneg ((a:ℝ)*x 0+dot u (shift x))]

theorem empty : Nonneg [] := by intro x; simp [form]

end Gap

namespace Gap
def valid : Tab → Tab → ℤ → Bool
 | (a::u)::m, n, d => decide (0 < a) && decide (0 < d) && step a d u m n
 | _, _, _ => false

theorem valid_sound {m n : Tab} {d : ℤ}
    (h : valid m n d = true) (hn : Nonneg n) : Nonneg m := by
  rcases m with _ | ⟨_ | ⟨a,u⟩,m⟩ <;> simp [valid] at h
  exact lift h.1.1 h.1.2 h.2 hn

#print axioms valid_sound
end Gap
