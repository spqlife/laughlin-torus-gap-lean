import Gap.Torus
import Mathlib.Analysis.Complex.TaylorSeries

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

attribute [local fun_prop] Complex.continuous_conj
abbrev coord := Complex.equivRealProdCLM.symm
variable (P : Period)
def step (k : Lattice) : Plane := (k.1 • P.p, k.2 • P.p)
def vec (k : Lattice) : ℂ := coord (P.step k)
def posC (z : P.Cell) := coord (P.point z)

lemma posC_cont : Continuous P.posC := coord.continuous.comp P.point_cont

@[simp] lemma vec_zero : P.vec 0 = 0 := by simp [vec,step]
@[simp] lemma vec_neg (k : Lattice) : P.vec (-k) = -P.vec k := by
  unfold vec
  rw [← map_neg]
  congr 1
  ext <;> simp [step]

lemma coord_sq (v : Plane) : ‖coord v‖^2 = v.1^2 + v.2^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change v.1*v.1+v.2*v.2 = _
  ring

lemma vec_sq (k) : ‖P.vec k‖^2 = P.lengthSq k := by
  simp only [vec, coord_sq, step, zsmul_eq_mul, lengthSq]
  ring

lemma dist_sq (z w : P.Cell) (k) :
    ‖P.posC w + P.vec k - P.posC z‖^2 = P.distSq z w k := by
  rw [posC,posC,vec,← map_add,← map_sub,coord_sq]
  rfl

def dress (z : ℂ) : ℂ := (exp (-‖z‖^2/2) : ℂ)
def phase (u v : ℂ) := Complex.exp ((u * conj v - v * conj u)/2)
def flat (z w : ℂ) := Complex.exp (z*conj w - z*conj z/2 - w*conj w/2)

lemma dress_eq (z) : dress z = Complex.exp (- (z * conj z) / 2) := by
  simp [dress, Complex.ofReal_exp, Complex.sq_norm, Complex.mul_conj]
@[simp] lemma dress_zero : dress 0 = 1 := by simp [dress]
@[simp] lemma phase_zero (z) : phase z 0 = 1 := by simp [phase]
@[simp] lemma phase_self (z) : phase z z = 1 := by simp [phase]
@[simp] lemma phase_norm (u v) : ‖phase u v‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [mul_comm]
@[simp] lemma phase_swap (u v) : phase u v * phase v u = 1 := by
  rw [phase, phase, ← Complex.exp_add, show (u*conj v-v*conj u)/2+(v*conj u-u*conj v)/2 = 0 by ring,
    Complex.exp_zero]

lemma flat_phase (z w : ℂ) : flat z w = dress (w-z) * phase z w := by
  rw [flat, dress_eq, phase, ← Complex.exp_add, map_sub]
  congr 1
  ring

lemma flat_norm (z w : ℂ) : ‖flat z w‖ = exp (-‖w-z‖^2/2) := by
  rw [flat_phase,norm_mul,phase_norm,mul_one,dress,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]

lemma flat_back (z d : ℂ) : flat z (z+d) = dress d * phase z d := by
  rw [flat_phase, add_sub_cancel_left, phase, phase, map_add]
  congr 2
  ring

lemma flip (z w l : ℂ) :
    conj (flat w (z-l) * phase z (-l)) = flat z (w+l) * phase w l := by
  simp only [flat,phase,map_mul,← Complex.exp_conj,map_div₀,map_ofNat,map_add,map_sub,
    map_neg,starRingEnd_self_apply,← Complex.exp_add]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def sectionAt (f : ℂ → E) (z : ℂ) := dress z • f z
def germ (f : ℂ → E) (z d : ℂ) :=
  (dress z * Complex.exp (-d * conj z)) • f (z+d)

lemma germ_diff {f : ℂ → E} (hf : Differentiable ℂ f) (z) : Differentiable ℂ (germ f z) := by
  unfold germ
  fun_prop
lemma germ_cont {f : ℂ → E} (hf : Continuous f) : Continuous (Function.uncurry (germ f)) := by
  unfold Function.uncurry germ dress
  fun_prop
@[simp] lemma germ_zero (f : ℂ → E) (z) : germ f z 0 = sectionAt f z := by
  simp [germ,sectionAt]

theorem recenter (f : ℂ → E) (z d) :
    sectionAt f (z+d) = (dress d * phase d z) • germ f z d := by
  rw [sectionAt, germ, smul_smul]
  congr 1
  simp only [dress_eq, phase, ← Complex.exp_add, map_add]
  congr 1
  ring

theorem local_cancel (f : ℂ → E) (z d) :
    flat z (z+d) • sectionAt f (z+d) = (exp (-‖d‖^2) : ℂ) • germ f z d := by
  rw [recenter,flat_back,smul_smul]
  have he : dress d * dress d = ↑(exp (-‖d‖^2)) := by
    rw [dress, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  rw [mul_mul_mul_comm, phase_swap, mul_one, he]

structure Boundary (P : Period) where
  alpha : Lattice → ℂ
  zero : alpha 0 = 1
  unit : ∀ k, ‖alpha k‖ = 1
  inverse : ∀ k, alpha (-k) = conj (alpha k)

namespace Boundary
variable {P} (B : P.Boundary)
def chi (k : Lattice) (w : ℂ) := B.alpha k * phase w (P.vec k)
def term (z w : ℂ) (k : Lattice) := flat z (w+P.vec k) * B.chi k w
lemma term_cont (k) : Continuous (fun p : ℂ × ℂ => B.term p.1 p.2 k) := by
  unfold term chi flat phase
  fun_prop
lemma term_norm (z w k) : ‖B.term z w k‖ = exp (-‖w+P.vec k-z‖^2/2) := by
  simp [term, chi, norm_mul, flat_norm, B.unit]
lemma term_symm (z w k) : conj (B.term w z (-k)) = B.term z w k := by
  simp only [term,chi,B.inverse, vec_neg,← sub_eq_add_neg]
  rw [mul_left_comm (flat z _), ← flip]
  simp only [map_mul,starRingEnd_self_apply]
  ring
end Boundary
#print axioms recenter
#print axioms local_cancel
#print axioms Boundary.term_symm
end
end Gap.Torus.Period
