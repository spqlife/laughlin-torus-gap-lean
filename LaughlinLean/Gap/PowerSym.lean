import Gap.SymmetricSpan
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

def power (n : ℕ) (h v : ℂ) := h^n + h^n + (-h+v)^n + (-h-v)^n
lemma power_step (n : ℕ) (h v : ℂ) :
    power (n+4) h v =
      power (n+1) h v * elementary 0 1 0 h v - power (n+2) h v * elementary 1 0 0 h v -
      power n h v * elementary 0 0 1 h v := by
  simp only [power,elementary,pow_add]
  ring

theorem power_mem (n : ℕ) : InSpace n (power n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      convert (elem 0 0 0).scale 4 using 1
      funext h v
      simp [elementary,power]
      ring
    | 1 =>
      refine ⟨0,fun h v => ?_⟩
      simp [power]
      ring
    | 2 =>
      convert (elem 1 0 0).scale (-2) using 1
      funext h v
      simp [elementary,power]
      ring
    | 3 =>
      convert (elem 0 1 0).scale 3 using 1
      funext h v
      simp [elementary,power]
      ring
    | n+4 =>
      rw [show power (n+4) = _ from funext fun h => funext (power_step n h)]
      exact (((ih (n+1) (by omega)).mul (elem 0 1 0)).sub
        ((ih (n+2) (by omega)).mul (elem 1 0 0))).sub ((ih n (by omega)).mul (elem 0 0 1))

def two (i j : ℕ) (h v : ℂ) :=
  power i h v * power j h v - power (i+j) h v

def three (i j k : ℕ) (h v : ℂ) :=
  two i j h v * power k h v - two (i+k) j h v - two i (j+k) h v

def four (i j k l : ℕ) (h v : ℂ) :=
  three i j k h v * power l h v - three (i+l) j k h v -
    three i (j+l) k h v - three i j (k+l) h v

lemma two_mem (i j : ℕ) : InSpace (i+j) (two i j) :=
  ((power_mem i).mul (power_mem j)).sub (power_mem _)

lemma three_mem (i j k : ℕ) : InSpace (i+j+k) (three i j k) := by
  have h₁ := two_mem (i+k) j
  have h₂ := two_mem i (j+k)
  rw [show i+k+j=i+j+k by omega] at h₁
  rw [← add_assoc] at h₂
  exact (((two_mem i j).mul (power_mem k)).sub h₁).sub h₂

lemma four_mem (i j k l : ℕ) : InSpace (i+j+k+l) (four i j k l) := by
  have h₁ := three_mem (i+l) j k
  have h₂ := three_mem i (j+l) k
  have h₃ := three_mem i j (k+l)
  rw [show i+l+j+k=i+j+k+l by omega] at h₁
  rw [show i+(j+l)+k=i+j+k+l by omega] at h₂
  rw [show i+j+(k+l)=i+j+k+l by omega] at h₃
  exact ((((three_mem i j k).mul (power_mem l)).sub h₁).sub h₂).sub h₃

def sym {E : Type*} [AddCommGroup E] (f : ℂ → ℂ → ℂ → ℂ → E) (h v : ℂ) :=
  let z := -h+v
  let w := -h-v
  f h h z w +
  f h h w z +
  f h z h w +
  f h z w h +
  f h w h z +
  f h w z h +
  f z h h w +
  f z h w h +
  f z w h h +
  f w h h z +
  f w h z h +
  f w z h h

set_option maxHeartbeats 2500000 in
lemma sym_eq (i j k l : ℕ) (h v : ℂ) :
    sym (fun a b c d => a^i * b^j * c^k * d^l) h v = (2:ℂ)⁻¹ * four i j k l h v := by
  simp only [sym,four,three,two,power,pow_add]
  ring
#print axioms four_mem
#print axioms sym_eq
end SymFour
end
end Gap.Torus.Period
