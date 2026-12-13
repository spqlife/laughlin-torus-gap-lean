import Gap.QuadSymmetry
import Gap.DiagonalGram
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def term4 (i j k l : ℕ) : C(P.Cell,Space β (n+1)) :=
  let v := fun i z => taylor (germ L.f (P.posC z)) i
  have hc (i) : Continuous (v i) :=
    (taylor_cont (germ_cont L.entire.continuous) (germ_diff L.entire) i).comp P.posC_cont
  ⟨fun z => quad x (v i z) (v j z) (v k z) (v l z),
    cont_ann (hc i) (cont_ann (hc j) (cont_ann (hc k) (cont_ann (hc l) continuous_const)))⟩

def poly4 (T : ℕ) (a b c d : ℂ) : C(P.Cell,Space β (n+1)) :=
  sum4 T fun i j k l => (a^i*b^j*c^k*d^l) • L.term4 x i j k l

lemma poly4_eval (T a b c d z) : L.poly4 x T a b c d z =
    homogeneous x (taylor (germ L.f (P.posC z))) a b c d T := by
  simp only [poly4,sum4,ContinuousMap.sum_apply,term4,homogeneous,
    ContinuousMap.smul_apply,ContinuousMap.coe_mk]

lemma in_space (T) :
    InSpace T (fun h v => L.poly4 x T h h (-h+v) (-h-v)) := by
  have hs := (sym_mem T (L.term4 x)).scale (12:ℂ)⁻¹
  have he : (fun h v => (12:ℂ)⁻¹ • sym (L.poly4 x T) h v) =
      fun h v => L.poly4 x T h h (-h+v) (-h-v) := by
    funext h v
    apply ContinuousMap.ext
    intro z
    simp only [sym,ContinuousMap.smul_apply,ContinuousMap.add_apply,poly4_eval]
    exact homo_perm x (germ_diff L.entire _) T h v
  rw [← he]
  exact hs

def gens4 (T : ℕ) (i : Idx T) : C(P.Cell,Space β (n+1)) :=
  ((↑(√2:ℝ):ℂ)⁻¹ * (4:ℂ)⁻¹^T) • (L.in_space x T).choose i

def relative4 (z h v : ℂ) :=
  let u := germ L.f z
  quad x (u (h/4)) (u (h/4)) (u ((-h+v)/4)) (u ((-h-v)/4))

def coeff4 (T : ℕ) (h v : ℂ) : C(P.Cell,Space β (n+1)) :=
  ∑ i, ((↑(√2:ℝ):ℂ) * basis T i h v) • L.gens4 x T i

lemma coeff4_eq (T h v) :
    L.coeff4 x T h v = ((4:ℂ)⁻¹^T) • L.poly4 x T h h (-h+v) (-h-v) := by
  have he := (L.in_space x T).choose_spec h v
  dsimp only at he
  rw [coeff4,he,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [gens4,smul_smul,smul_smul]
  congr 1
  have hn : (↑(√2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2:ℝ) ≠ 0)
  field_simp
  ring

theorem relative4_series (z h v) :
    Series (fun T => L.coeff4 x T h v z)
      (fun t => L.relative4 x (P.posC z) (h*t) (v*t)) := by
  intro t
  have hu := quad_series x (germ_diff L.entire (P.posC z)) h h (-h+v) (-h-v) (t * (4:ℂ)⁻¹)
  dsimp only at hu
  rw [show h*(t*4⁻¹) = h*t/4 by ring, show (-h+v)*(t*4⁻¹) = (-(h*t)+v*t)/4 by ring,
    show (-h-v)*(t*4⁻¹) = (-(h*t)-v*t)/4 by ring] at hu
  simp only [coeff4_eq,ContinuousMap.smul_apply,poly4_eval,smul_smul]
  simpa only [mul_pow,relative4] using hu
#print axioms relative4_series
end Landau
end
end Gap.Torus.Period
