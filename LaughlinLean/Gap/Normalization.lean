import Gap.Expansion
import Gap.QuickSound
import Gap.Bridge
namespace Gap

lemma index_bounds {t : ℕ} {x : Index} (hx : x ∈ inds t) :
    x.p < 4 ∧ x.j < 7 ∧ x.i < 7 ∧ x.p+x.j=t+x.i := by
  simp only [inds, List.mem_map] at hx
  obtain ⟨⟨⟨p,j⟩,d⟩,h,rfl⟩ := hx
  have hp := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp h)
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hp
  obtain ⟨p',hp',j',⟨hj',h₁,h₂⟩,rfl,rfl⟩ := hp
  dsimp
  omega

lemma values_spec {p j k D : ℕ} (hp : p < 4) (hj : j < 7) (hk : k < 7)
    (h : D ≤ p+j+k) (a : ℕ) :
    (values D a)[49*p+7*j+k]?.getD 0 = phi D a p j k := by
  rw [← lookupPhi_eq]
  change (if 49*p+7*j+k < 196 then
    let p' := (49*p+7*j+k)/49
    let j' := (49*p+7*j+k)/7%7
    let k' := (49*p+7*j+k)%7
    if p'+j'+k' < D then 0 else phi D a p' j' k' else 0) = _
  simp only [if_pos (show 49*p+7*j+k < 196 by omega),
    show (49*p+7*j+k)/49 = p by omega, show (49*p+7*j+k)/7%7 = j by omega,
    show (49*p+7*j+k)%7 = k by omega, if_neg (Nat.not_lt.mpr h)]

def mult (D T t : ℕ) := 2^(4-t) * (6 / fact t) * 4^(15-T) * (fact (15-D) / fact (T-D))
def normalizer (t c : ℕ) := 2^t * fact t * 4^c * fact c

lemma cancel_mult {D T t : ℕ} (ht : t < 4) (h : D ≤ T) (hT : T ≤ 15) :
    mult D T t * normalizer t (T-D) = 2 * divisor D := by
  have e : 2^(4-t) * (6 / fact t) * (2^t * fact t) = 96 := by
    have ht' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases ht' with rfl|rfl|rfl|rfl <;> decide
  have f : fact (15-D) / fact (T-D) * fact (T-D) = fact (15-D) :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have g : 4^(15-T) * 4^(T-D) = (4:ℕ)^(15-D) := by rw [← pow_add, show 15-T+(T-D)=15-D by omega]
  calc
    _ = (2^(4-t) * (6 / fact t) * (2^t * fact t)) * (4^(15-T) * 4^(T-D)) *
      (fact (15-D) / fact (T-D) * fact (T-D)) := by unfold mult normalizer; ring
    _ = _ := by rw [e,f,g]; unfold divisor; ring

def factorials (x y : Index) :=
  fact x.p * fact x.j * fact y.p * fact y.j * fact x.i * fact y.i

-- Both crossed slots and the full integer multiplier, without any truncating
-- division on the right. The identity also covers zero polynomial coefficients.
theorem contract_spec (D a b t : ℕ) (x y : Index) (ht : t < 4)
    (hx : x ∈ inds t) (hy : y ∈ inds t) (hd : D ≤ t+x.i+y.i) :
    contract D (values D a) (values D b) t x y * (normalizer t (t+x.i+y.i-D) : ℤ) =
    (2:ℤ) * divisor D * entry (raw t) x.id y.id * factorials x y *
      phi D a x.p x.j y.i * phi D b y.p y.j x.i := by
  obtain ⟨hp,hj,hi,ex⟩ := index_bounds hx
  obtain ⟨hq,hl,hk,ey⟩ := index_bounds hy
  have hm := cancel_mult ht hd (by omega)
  have hm' : (mult D (t+x.i+y.i) t : ℤ) * normalizer t (t+x.i+y.i-D) = 2 * (divisor D : ℤ) :=
    by exact_mod_cast hm
  simp only [contract, if_neg (Nat.not_lt.mpr hd), values_spec (D := D) hp hj hk (by omega) a,
    values_spec (D := D) hq hl hi (by omega) b, beq_iff_eq]
  split
  · rename_i h; rw [h]; ring
  split
  · rename_i h; rw [h]; ring
  change entry (raw t) x.id y.id * ((factorials x y * mult D (t+x.i+y.i) t : ℕ) : ℤ) *
    phi D a x.p x.j y.i * phi D b y.p y.j x.i * _ = _
  rw [Nat.cast_mul, ← hm']
  ring

#print axioms contract_spec
end Gap
