import Gap.PhiGram
import Gap.Normalization
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

def F (t : ℕ) := (t.factorial:ℝ)
lemma Fpos (t) : 0 < F t := by unfold F; positivity
lemma rtpos (t) : 0 < weightRoot t := by unfold weightRoot; positivity
lemma rt_sq (t) : weightRoot t ^ 2 = F t := Real.sq_sqrt (Fpos _).le
def base (t : ℕ) := F t * 2^t
lemma base_pos (t) : 0 < base t := mul_pos (Fpos _) (by positivity)
def wt (t : ℕ) (a : Index) := F a.p * F a.j * weightRoot a.i / √(base t)
def sc (p j : ℕ) := √(2^p:ℝ) / weightRoot p * (weightRoot j)⁻¹
def tr (a : Index) := F a.p * F a.j * F a.i

lemma sc_pos (p j) : 0 < sc p j := by unfold sc weightRoot; positivity

lemma wt_cross (t) (a : Index) : wt t a / sc t a.i = tr a * F t / base t := by
  have h := rtpos t
  have ha := rtpos a.i
  have h' : √(base t) = weightRoot t * √(2^t:ℝ) := sqrt_mul (Fpos _).le _
  rw [wt,h',tr,sc,base,← rt_sq t,← rt_sq a.i]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]

lemma wt_same (t) (a b : Index) (he : b.i = a.i) :
    wt t a * wt t b = tr a * (F b.p * F b.j) / base t := by
  rw [wt,wt,tr,he,div_mul_div_comm,← sq,Real.sq_sqrt (base_pos _).le,← rt_sq a.i]
  ring
lemma wt_exchange (t) (a b : Index) :
    wt t a * wt t b * (weightRoot b.i * weightRoot a.i) = factorials a b / base t := by
  rw [wt,wt,div_mul_div_comm,← sq,Real.sq_sqrt (base_pos _).le]
  simp only [factorials,Nat.cast_mul,show ∀ i, (fact i:ℝ) = weightRoot i^2 from fun i => (rt_sq i).symm,← rt_sq]
  ring

lemma wt_unit {t} (ht : t < 4) (a : Index) :
    (wt t a * sc a.p a.j)^2 = (Commutator.unit48 t a:ℝ)/48 := by
  have h : ((48 / (fact t * 2^t) : ℕ):ℝ) = 48 / base t := by
    interval_cases t <;> norm_num [base,F,fact,Nat.factorial]
  have hp := Fpos a.p
  have hj := Fpos a.j
  have ht' := base_pos t
  simp only [wt,sc,mul_pow,div_pow,inv_pow,rt_sq,Real.sq_sqrt (base_pos t).le,
    Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^a.p),Commutator.unit48,Nat.cast_mul,h,
    Nat.cast_pow,Nat.cast_ofNat,show ∀ i, (fact i:ℝ) = F i from fun _ => rfl]
  field_simp
  ring

lemma wt_error {t} (ht : t < 4) (a b : Index) :
    (entry (raw t) a.id b.id:ℝ) / scale * (wt t a * wt t b) * (sc a.p a.j * sc b.p b.j) =
      Commutator.factor t a b := by
  have hs (c : Index) : 0 ≤ wt t c * sc c.p c.j :=
    mul_nonneg (by unfold wt F weightRoot; positivity) (sc_pos _ _).le
  have he : √((Commutator.unit48 t a:ℝ)*Commutator.unit48 t b) =
      48 * (wt t a * sc a.p a.j) * (wt t b * sc b.p b.j) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hs a)) (hs b))).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow 48,wt_unit ht,wt_unit ht]
    ring
  rw [Commutator.factor,he]
  ring
#print axioms wt_error
end SymFour
end
end Gap.Torus.Period
