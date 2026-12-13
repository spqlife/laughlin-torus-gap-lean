import Gap.TripleRow
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

namespace Landau

def shortfall (X : ℕ → ℝ) (T p : ℕ) :=
  ∑ m ∈ range (T+1), deficit X T m * ‖taylor (rotPoly T m) p‖^2

def angularLoss (X : ℕ → ℝ) (T : ℕ) (r : ℝ) :=
  (2*π)⁻¹ * ∫ θ in angles, ∑ m ∈ range (T+1), deficit X T m * ‖rotPoly T m (orbit r θ)‖^2

lemma loss_sum (X : ℕ → ℝ) (T) (r : ℝ) :
    HasSum (fun p => (r^2)^p * shortfall X T p) (angularLoss X T r) := by
  have hi (m) : IntegrableOn (fun θ => deficit X T m * ‖rotPoly T m (orbit r θ)‖^2) angles :=
    angle_int (continuous_const.mul (((rotPoly_diff T m).continuous.comp (orbit_cont r)).norm.pow 2))
  rw [angularLoss,integral_finset_sum _ (fun m _ => hi m),mul_sum]
  simp only [shortfall,mul_sum]
  apply hasSum_sum
  intro m _
  have h := (wave_parseval _ _ (wave_sum (rotPoly_diff T m) r)).mul_left (deficit X T m)
  rw [integral_const_mul,mul_left_comm]
  apply h.congr_fun
  intro p
  simp only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,← pow_mul,
    mul_comm p 2,pow_mul |r| 2 p,sq_abs]
  ring

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))
lemma loss_eq (T) (r : ℝ) :
    angularLoss (modeEnergy (L.threeBody x)) T r =
      (1+2*r^2)^T * Commutator.low (modeEnergy (L.threeBody x)) - L.rowPoly x T (r^2) := by
  let X := modeEnergy (L.threeBody x)
  have hc : Continuous (fun θ => rotMass X (orbit r θ) T) :=
    continuous_finset_sum _ fun m _ => (continuous_const.mul
      (((rotPoly_diff T m).continuous.comp (orbit_cont r)).norm.pow 2)).mul continuous_const
  have e (θ : ℝ) : (∑ m ∈ range (T+1), deficit X T m * ‖rotPoly T m (orbit r θ)‖^2) =
      (1+2*r^2)^T * Commutator.low X - rotMass X (orbit r θ) T := by
    have h := balance (orbit r θ) T X
    rw [orbit_norm,sq_abs] at h
    linarith
  rw [← L.row_average x T r]
  change angularLoss X T r = _
  simp only [angularLoss,e,integral_sub (angle_int continuous_const) (angle_int hc),L.slice_law x]
  rw [mul_sub,setIntegral_const,Measure.real,angles,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [pi_pos]),smul_eq_mul,show π - -π = 2*π by ring,
    inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]

def room (T p : ℕ) :=
  if p ∈ range (T+1) then (T.choose p:ℝ) * 2^p *
    (Commutator.low (modeEnergy (L.threeBody x)) - L.rowEnergy x T p)
  else 0

lemma room_sum (T) (s : ℝ) :
    HasSum (fun p => s^p * L.room x T p)
      ((1+2*s)^T * Commutator.low (modeEnergy (L.threeBody x)) - L.rowPoly x T s) := by
  rw [add_comm (1:ℝ),add_pow,sum_mul,rowPoly,← sum_sub_distrib]
  have h := hasSum_sum_of_ne_finset_zero (s := range (T+1)) (f := fun p => s^p * L.room x T p)
    (fun p hp => by simp [room,hp])
  convert h using 1
  refine sum_congr rfl fun p hp => ?_
  simp only [room,if_pos hp,one_pow]
  ring

theorem triple_budget (T p : ℕ) (hT : T ≤ 9) (hp : p ≤ T) :
    L.rowEnergy x T p ≤ Commutator.low (modeEnergy (L.threeBody x)) := by
  let X := modeEnergy (L.threeBody x)
  have h := series_zero (fun i => L.room x T i - shortfall X T i) (by
    intro s hs
    have hu := loss_sum (modeEnergy (L.threeBody x)) T (√s)
    rw [L.loss_eq x,Real.sq_sqrt hs.le] at hu
    simpa only [mul_sub,sub_self] using (L.room_sum x T s).sub hu) p
  have hx (m) : 0 ≤ X m := integral_nonneg fun _ => sq_nonneg _
  have ht : 0 ≤ L.room x T p := by
    rw [sub_eq_zero.mp h]
    exact sum_nonneg fun m hm => mul_nonneg (deficit_pos hx hT hm) (sq_nonneg _)
  rw [room,if_pos (mem_range.mpr (Nat.lt_succ_of_le hp))] at ht
  have hpos : (0:ℝ) < T.choose p := by exact_mod_cast Nat.choose_pos hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (by positivity))

theorem tripleBound (p : ℕ) (hp : p < 4) (j : ℕ) (hj : j < 7) :
    (∫ z, ‖triple L.S x p j z‖^2 ∂P.rho) ≤ Commutator.low (modeEnergy (L.threeBody x)) := by
  simpa only [rowEnergy,Nat.add_sub_cancel_left] using
    L.triple_budget x (p+j) p (by omega) (by omega)
#print axioms tripleBound
end Landau
end
end Gap.Torus.Period
