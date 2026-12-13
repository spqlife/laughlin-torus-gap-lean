import Gap.Coeff
import Gap.Four

namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

-- generator e₂^a e₃^b e₄^c on (h,h,-h+v,-h-v)
def gens (D : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (D/2+1)).flatMap fun a =>
    ((List.range (D/3+1)).filter fun b =>
      2*a + 3*b ≤ D && (D - 2*a - 3*b) % 4 == 0).map fun b =>
        (a,b,(D - 2*a - 3*b)/4)

-- coefficient of h^(D-2r) v^(2r)
def gen (D i r : ℕ) : ℤ :=
  let (a,b,c) := (gens D).getD i (0,0,0)
  if r < b then 0 else
  ((List.range (min a (r-b)+1)).map fun l =>
    (-1:ℤ)^(a+b+(r-b-l)) * (2^(a-l+b) * choose a l * choose c (r-b-l) : ℕ)).sum

-- [x^p y^(T-p)](x-y)^m (x+y)^(T-m).
def bin (T m p : ℕ) : ℤ :=
  ((List.range (min p m + 1)).map fun k =>
    (-1:ℤ)^(m-k) * (choose m k * choose (T-m) (p-k) : ℕ)).sum

-- Extract [u^p y^j z^k] after substituting h=2u-y-z, v=2(y-z).
def phi (D a p j k : ℕ) : ℤ :=
  ((List.range (min (D/2) ((j+k)/2) + 1)).map fun r =>
    gen D a r * (2:ℤ)^(p+2*r) * bin (p+j+k-2*r) (D-2*r) p * bin (j+k) (2*r) j).sum

def fixedWeight (D a b r : ℕ) : ℤ :=
  gen D a r * gen D b r * (2:ℤ)^(2*D+2*r) * fact (2*r) * fact (D-2*r)

def goalEntry (D a b : ℕ) : ℤ :=
  187 * (scale / 100 : ℕ) * fixedWeight D a b 0 +
  11 * (scale / 10^6 : ℕ) *
    ((List.range (D/2 + 1)).map fun r => fixedWeight D a b r).sum

def divisor (D : ℕ) := 48 * 4^(15-D) * fact (15-D)

def values (D a : ℕ) : Array ℤ :=
  ((List.range 196).map fun r =>
    let p := r/49
    let j := (r/7)%7
    let k := r%7
    if p+j+k < D then 0 else phi D a p j k).toArray

def contract (D : ℕ) (A B : Array ℤ) (t : ℕ) (x y : Index) : ℤ :=
  let T := t + x.i + y.i
  if T < D then 0 else
  let m := A[49*x.p+7*x.j+y.i]?.getD 0
  if m == 0 then 0 else
  let n := B[49*y.p+7*y.j+x.i]?.getD 0
  if n == 0 then 0 else
  let f := fact x.p * fact x.j * fact y.p * fact y.j * fact x.i * fact y.i
  let w := 2^(4-t) * (6 / fact t) * 4^(15-T) * (fact (15-D) / fact (T-D))
  entry (raw t) x.id y.id * (f*w : ℕ) * m * n

def rebuilt (D a b : ℕ) : ℤ :=
  let A := values D a
  let B := values D b
  goalEntry D a b * divisor D -
  ((List.range 4).map fun t =>
    ((inds t).map fun x => ((inds t).map (contract D A B t x)).sum).sum).sum

def fourTab (D : ℕ) : Tab :=
  [four0,four1,four2,four3,four4,four5,four6,four7,
   four8,four9,four10,four11,four12,four13,four14,four15].getD D []

def extra (D : ℕ) : ℕ := [2048,1,768,24,16].getD D 1

def matchEntry (D i j : ℕ) : Prop :=
    (extra D:ℤ) * rebuilt D i j = (divisor D:ℤ) * entry (fourTab D) i j

end Gap

namespace Gap
def compD (D : ℕ) : Bool :=
  let n := (gens D).length
  ((fourTab D).map List.length == (List.range n).reverse.map Nat.succ) &&
    (List.range n).all fun i => (List.range n).all fun j =>
      (extra D:ℤ) * rebuilt D i j == (divisor D:ℤ) * entry (fourTab D) i j

def checkAssembly : Bool := (List.range 16).all compD

theorem unpack (h : checkAssembly = true) (D i j : ℕ)
    (hD : D < 16) (hi : i < (gens D).length) (hj : j < (gens D).length) :
    matchEntry D i j := by
  unfold checkAssembly at h
  have hh := List.all_eq_true.mp h D (List.mem_range.mpr hD)
  simp only [compD, Bool.and_eq_true] at hh
  have hu := List.all_eq_true.mp hh.2 i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp (List.all_eq_true.mp hu j (List.mem_range.mpr hj))

end Gap
