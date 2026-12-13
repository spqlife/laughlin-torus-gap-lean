import Extension.Reconstruction
import Gap.HalfFilling
import Mathlib.LinearAlgebra.Vandermonde

namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

def node (j : Fin M) := Complex.exp ((j.val:ℂ) / M * (2 * π * ii))

include h in
lemma node_inj : Function.Injective (@node M) := by
  intro i j he
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mpos h).ne'
  have hp : (2 * π * ii : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  rw [← add_mul] at hn
  have hc := mul_right_cancel₀ hp hn
  have heq : (i.val:ℂ) = (j.val:ℂ) + n*M := by
    simpa only [add_mul,div_mul_cancel₀ _ hm] using congrArg (fun x : ℂ => x * M) hc
  have hi : (i.val:ℤ) = (j.val:ℤ) + n*M := by exact_mod_cast heq
  rcases lt_trichotomy n 0 with hn'|hn'|hn'
  · have ht := mul_le_mul_of_nonneg_right (show n ≤ -1 by omega) (Int.natCast_nonneg M)
    rw [neg_one_mul] at ht
    omega
  · rw [hn',zero_mul,add_zero] at hi
    exact Fin.ext (by omega)
  · have ht := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) (Int.natCast_nonneg M)
    rw [one_mul] at ht
    omega

lemma origin_ne (i : Fin M) : sectionAt (f h) 0 i ≠ 0 := by
  have hp (t : ℤ) : 0 < (waveAt h 0 t).re := by
    let u := (square M h).p / M * (t:ℝ)
    have hu : r h * (t:ℂ) = (u:ℂ) := by simp [u,r,p]
    have ha := a_pos h
    simp only [waveAt,dress_zero,one_mul,arg,zero_pow (by decide : 2 ≠ 0),zero_div,
      mul_zero,zero_mul,zero_add,zero_sub,hu,← Complex.ofReal_pow,← Complex.ofReal_neg,
      ← Complex.ofReal_exp,c,← Complex.ofReal_mul,Complex.ofReal_re]
    positivity
  have hs := Complex.hasSum_re (residue_series h 0 i)
  have ht := hs.summable.tsum_pos (fun _ => (hp _).le) 0 (hp _)
  rw [hs.tsum_eq] at ht
  intro hz
  rw [hz,Complex.zero_re] at ht
  exact lt_irrefl _ ht

lemma sample (j i : Fin M) :
    sectionAt (f h) (r h * j.val) i =
      node j ^ i.val * sectionAt (f h) 0 i := by
  refine HasSum.unique (residue_series h _ i) ?_
  refine ((residue_series h 0 i).mul_left (node j ^ i.val)).congr_fun fun n => ?_
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mpos h).ne'
  have he : 2*ii*(r h*j.val)*(r h*((i.val:ℂ)+M*n)) =
      (i.val:ℂ)*((j.val:ℂ)/M*(2*π*ii)) + ↑((j.val:ℤ)*n)*(2*π*ii) := by
    rw [show 2*ii*(r h*j.val)*(r h*((i.val:ℂ)+M*n)) =
      2*ii*(r h)^2*j.val*((i.val:ℂ)+M*n) by ring,r_sq]
    push_cast
    field_simp
    ring
  simp only [waveAt,dress_eq,node,← Complex.exp_nat_mul,arg,map_mul,r_conj,map_natCast,
    Int.cast_add,Int.cast_natCast,Int.cast_mul]
  rw [he]
  rw [mul_left_comm _ (c M),mul_left_comm _ (c M),← Complex.exp_add,← Complex.exp_add,
    mul_left_comm _ (c M),← Complex.exp_add]
  congr 1
  rw [show -(r h*j.val*(r h*j.val))/2 + ((r h*j.val)^2/2 +
    (↑i.val*(↑j.val/↑M*(2*π*ii))+↑((j.val:ℤ)*n)*(2*π*ii)) -
    (r h*(↑i.val+↑M*↑n))^2) =
    ↑i.val*(↑j.val/↑M*(2*π*ii)) + (-(0*conj (0:ℂ))/2 +
    ((0:ℂ)^2/2 + 2*ii*0*(r h*(↑i.val+↑M*↑n)) - (r h*(↑i.val+↑M*↑n))^2)) +
    ↑((j.val:ℤ)*n)*(2*π*ii) by ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem unique_coeff {v : Fin M → ℂ}
    (hv : ∀ z, ∑ i, sectionAt (f h) z i * v i = 0) : v = 0 := by
  have he : (fun i => sectionAt (f h) 0 i * v i) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (node_inj h)
    intro j
    simpa only [sample,mul_assoc] using hv (r h * j.val)
  exact funext fun i => (mul_eq_zero.mp (congrFun he i)).resolve_left (origin_ne h i)

variable (he : Even M)
include he in
theorem full_expansion {g : ℂ → ℂ} (hg : IsLLL (boundary h) g) :
    ∃! v : Fin M → ℂ, ∀ z, ∑ i, sectionAt (f h) z i * v i = sectionAt g z := by
  classical
  -- The coefficients are scalar products on the original cell.
  have hr := (model h he).reconstruct hg
  refine ⟨(model h he).coeffAt g,hr,fun v hv => sub_eq_zero.mp (unique_coeff h ?_)⟩
  intro z
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,hv]
  exact sub_eq_zero.mpr (hr z).symm

include he in
theorem orthonormal_cell (i j : Fin M) :
    (∫ w, conj (sectionAt (f h) ((square M h).posC w) i) *
      sectionAt (f h) ((square M h).posC w) j ∂(square M h).rho) =
      if i = j then 1 else 0 := by
  let g := fun z => f h z j
  have ht := full_expansion h he (g := g) ((model h he).orbital_lll j)
  have e : (model h he).coeffAt g = (fun k => if k = j then 1 else 0) := by
    apply ht.unique ((model h he).reconstruct ((model h he).orbital_lll j))
    intro z
    simp [g,sectionAt]
  exact congrFun e i

theorem half_zero_iff (N : ℕ) (hN : 16 ≤ N)
    (x : sector (Fin (2*N)) (N-2+2) (N-2+2)) :
    halfFilling N hN x = 0 ↔ ∀ z : ℂ,
      pair (N-2) (sectionAt (f (M := 2*N) (by omega)) z) x.val = 0 := by
  rw [← Submodule.coe_eq_zero]
  exact (model (M := 2*N) (by omega) (even_two_mul N)).zero_iff_pair x.val

end
end Gap.Torus.Period.Theta
