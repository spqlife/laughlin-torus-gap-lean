import Gap.Aux0
import Gap.Aux1
import Gap.Aux2
import Gap.Aux3

namespace Gap
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def fact (n : ℕ) : ℕ := n.factorial
def choose (n k : ℕ) : ℕ :=
  if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def entry (A : Tab) (i j : ℕ) : ℤ :=
  ((A.getD (min i j) []).getD (max i j - min i j) 0)

def raw (t : ℕ) : Tab := [aux0,aux1,aux2,aux3].getD t []

structure Index where
  id : ℕ
  p : ℕ
  j : ℕ
  i : ℕ

def inds (t : ℕ) : List Index :=
  let pairs := (List.range 4).flatMap fun p =>
    ((List.range 7).filter fun j => t ≤ p+j && p+j ≤ t+6).map fun j => (p,j)
  pairs.zipIdx.map fun x => ⟨x.2+1, x.1.1, x.1.2, x.1.1+x.1.2-t⟩

-- Coefficient of u^p y^(T-p) in (u-y)^m (2u+y)^(T-m)
def poly (T m p : ℕ) : ℤ :=
  ((List.range (min p m + 1)).map fun k =>
    (-1:ℤ)^(m-k) * (choose m k * choose (T-m) (p-k) * 2^(p-k) : ℕ)).sum

def scale : ℕ := 10^14
def common : ℕ := 48 * 3^9 * fact 9
def denom : ℕ := scale * common

def term (t m : ℕ) (x : Index) : ℤ :=
  let T := t+x.i
  if m > T then 0 else
  let cross := 2 * entry (raw t) x.id 0 * fact t * poly T m t
  let other := ((inds t).map fun y =>
    if y.i == x.i then
      entry (raw t) x.id y.id * fact y.p * fact y.j * poly T m y.p
    else 0).sum
  let d := fact t * 2^t * 3^T * fact m * fact (T-m)
  (cross + other) * fact x.p * fact x.j * poly T m x.p * fact x.i * (2:ℤ)^m * (common / d : ℕ)

def eNum (m : ℕ) : ℤ :=
  if 9 < m then 0 else
  ((List.range 4).map fun t => ((inds t).map (term t m)).sum).sum

def etaNum : ℤ := ((List.range 4).map fun t => entry (raw t) 0 0).sum

def trace48 : ℤ := 48*etaNum + ((List.range 4).map fun t =>
   ((inds t).map fun x =>
     entry (raw t) x.id x.id * ((48 / (fact t * 2^t)) * 2^x.p * fact x.p * fact x.j * fact x.i : ℕ)).sum).sum

def divisorsOK : Bool := (List.range 4).all fun t =>
  (inds t).all fun x =>
    let T := t+x.i
    (List.range (T+1)).all fun m =>
      let d := fact t * 2^t * 3^T * fact m * fact (T-m)
      decide (0 < d) && common % d == 0

theorem data_check : etaNum = 53255151323273 ∧ trace48 < 7*48*(scale:ℤ) ∧
    divisorsOK = true ∧ ((List.range 4).map fun t => (inds t).length) = [22,24,24,22] := by
  decide +kernel

theorem e0 : eNum 0 = 105353739460456496381675520 := by decide +kernel
theorem e1 : eNum 1 = 76055406242159995395333120 := by decide +kernel
theorem e2 : eNum 2 = 27038358688307989150033920 := by decide +kernel
theorem e3 : eNum 3 = -11892580159777712702576640 := by decide +kernel
theorem e4 : eNum 4 = 7129423762140079034449920 := by decide +kernel
theorem e5 : eNum 5 = -2704251258960065121484800 := by decide +kernel
theorem e6 : eNum 6 = 1977912697597524069580800 := by decide +kernel
theorem e7 : eNum 7 = -533844675515367633715200 := by decide +kernel
theorem e8 : eNum 8 = 510347481398042532249600 := by decide +kernel
theorem e9 : eNum 9 = -58232491699842161049600 := by decide +kernel
#print axioms e9
end Gap
