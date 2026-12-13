import Gap.Assemble
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def forceIndex (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  Nat.casesOn (Nat.add k 1) 0 f

def lookupPhi (D a i : ℕ) : ℤ :=
  forceIndex i fun r =>
    if r < 196 then
      let p := r/49
      let j := (r/7)%7
      let k := r%7
      if p+j+k < D then 0 else phi D a p j k
    else 0

def quickTerm (D : ℕ) (A B : ℕ → ℤ) (t : ℕ) (x y : Index) : ℤ :=
  let T := t + x.i + y.i
  if T < D then 0 else
  let m := A (49*x.p+7*x.j+y.i)
  if m == 0 then 0 else
  let n := B (49*y.p+7*y.j+x.i)
  if n == 0 then 0 else
  let f := fact x.p * fact x.j * fact y.p * fact y.j * fact x.i * fact y.i
  let w := 2^(4-t) * (6 / fact t) * 4^(15-T) * (fact (15-D) / fact (T-D))
  entry (raw t) x.id y.id * (f*w : ℕ) * m * n

def quick (D a b : ℕ) : ℤ :=
  let A := lookupPhi D a
  let B := lookupPhi D b
  goalEntry D a b * divisor D -
  ((List.range 4).map fun t =>
    ((inds t).map fun x => ((inds t).map (quickTerm D A B t x)).sum).sum).sum

def quickBlock (D : ℕ) : Bool :=
  let n := (gens D).length
  ((fourTab D).map List.length == (List.range n).reverse.map Nat.succ) &&
    (List.range n).all fun i => (List.range n).all fun j =>
      (extra D:ℤ) * quick D i j == (divisor D:ℤ) * entry (fourTab D) i j

end Gap
