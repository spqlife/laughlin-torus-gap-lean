import Gap.Relative
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
def part (f : ℂ → E) (s : ℝ) (p : ℕ) (θ : ℝ) :=
  let u := orbit (√(s/2)) θ
  ((↑(√(3*exp (-s))) : ℂ)/2) • (f u + ((-1:ℂ)^p) • f (-u))
lemma parity_scale (j : ℕ) {s : ℝ} (hs : 0 < s) :
    √(3 * exp (-s) * (s/2)^j / j.factorial) * √(j.factorial:ℝ) =
    √(3 * exp (-s)) * (√(s/2))^j := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_mul_cancel₀ _ (by positivity),mul_pow,Real.sq_sqrt (by positivity),← pow_mul,
    mul_comm j,pow_mul,Real.sq_sqrt (by positivity)]

lemma part_sum {f : ℂ → E} (hf : Differentiable ℂ f) {s : ℝ} (hs : 0 < s)
    {p : ℕ} (hp : p ≤ 1) (θ) :
    HasSum (fun j => wave j θ • parityVec (normal f) s p j) (part f s p θ) := by
  let u := orbit (√(s/2)) θ
  have h := ((taylor_sum hf u).add ((taylor_sum hf (-u)).const_smul ((-1:ℂ)^p))).const_smul
    ((↑(√(3*exp (-s))) : ℂ)/2)
  apply h.congr_fun
  intro j
  have hd : (-1:ℂ)^p * (-1:ℂ)^j = if j%2 = p then 1 else -1 := by
    rcases Nat.even_or_odd j with hj|hj
    · rw [hj.neg_pow,Nat.even_iff.mp hj]
      interval_cases p <;> norm_num
    rw [hj.neg_pow,Nat.odd_iff.mp hj]
    interval_cases p <;> norm_num
  rw [show (-u)^j = (-1:ℂ)^j * u^j by rw [← mul_pow,neg_one_mul]]
  simp only [smul_smul,← mul_assoc ((-1:ℂ)^p),hd,← add_smul,parityVec]
  split
  · simp only [one_mul,normal,smul_smul,u,orbit_pow]
    congr 1
    have he := congrArg (fun x : ℝ => (x:ℂ)) (parity_scale j hs)
    simp only [Complex.ofReal_mul,Complex.ofReal_pow] at he
    rw [he]
    ring
  simp

def angularExchange (f : ℂ → E) (s : ℝ) :=
  (2*π)⁻¹ * (∫ θ in angles, ‖part f s 0 θ‖^2) -
  (2*π)⁻¹ * (∫ θ in angles, ‖part f s 1 θ‖^2)

theorem parity_entire {f : ℂ → E} (hf : Differentiable ℂ f) {s : ℝ} (hs : 0 < s) :
    ParityExpansion (normal f) s (angularExchange f s) :=
  ⟨_,_,part_sum hf hs (by decide : 0 ≤ 1),part_sum hf hs (by decide : 1 ≤ 1),rfl⟩
#print axioms parity_entire
end
end Gap.Torus.Period
