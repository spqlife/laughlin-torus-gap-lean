import Gap.CircleModes
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

lemma amplitude (j : ℕ) {r : ℝ} (hr : 0 < r) :
    √(pdf j (r^2)) * √(j.factorial:ℝ) = exp (-r^2/2) * r^j := by
  have h : (0:ℝ) < j.factorial := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by unfold pdf; positivity), Real.sq_sqrt h.le, pdf,
    div_mul_cancel₀ _ h.ne', mul_pow, sq (exp _), ← Real.exp_add, add_halves, ← pow_mul,
    ← pow_mul, mul_comm j]

def normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (j : ℕ) :=
  (√(j.factorial:ℝ) : ℂ) • taylor f j

lemma normal_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : ℂ → E} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) (θ) :
    HasSum (fun j => wave j θ • ((√(pdf j (r^2)) : ℂ) • normal f j))
      (dress (orbit r θ) • f (orbit r θ)) := by
  have h := (wave_sum hf r θ).const_smul (dress (orbit r θ))
  simp only [normal,smul_smul, ← Complex.ofReal_mul, amplitude _ hr,dress,orbit_norm,abs_of_pos hr] at h ⊢
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,mul_left_comm (↑(exp _):ℂ)] using h

structure Landau (P : Period) (β : Type*) [Fintype β] where
  B : P.Boundary
  f : ℂ → β → ℂ
  entire : Differentiable ℂ f
  magnetic : ∀ k w, sectionAt f (w+P.vec k) = B.chi k w • sectionAt f w
  expansion : ∀ z w, HasSum (B.term z w) (kernel (sectionAt f z) (sectionAt f w))

variable {P : Period} {β : Type*} [Fintype β]
@[simp] lemma Boundary.chi_norm (B : P.Boundary) (k w) : ‖B.chi k w‖ = 1 := by
  simp [Boundary.chi,norm_mul,B.unit]

namespace Landau
variable (L : P.Landau β)
lemma section_cont : Continuous (sectionAt L.f) :=
  (show Continuous dress by unfold dress; fun_prop).smul L.entire.continuous

def U : P.SectionData β where
  u := ⟨_, L.section_cont.comp coord.continuous⟩
  horizontal x y := by
    refine ⟨_,L.B.chi_norm (1,0) (coord (x,y)),?_⟩
    have h := L.magnetic (1,0) (coord (x,y))
    rw [vec,← map_add,show (x,y)+P.step (1,0) = (x+P.p,y) by ext <;> simp [step]] at h
    exact h
  vertical x y := by
    refine ⟨_,L.B.chi_norm (0,1) (coord (x,y)),?_⟩
    have h := L.magnetic (0,1) (coord (x,y))
    rw [vec,← map_add,show (x,y)+P.step (0,1) = (x,y+P.p) by ext <;> simp [step]] at h
    exact h

def S : L.U.SeriesData where
  jet j := ⟨fun z => normal (germ L.f (P.posC z)) j,
    continuous_const.smul ((taylor_cont (germ_cont L.entire.continuous)
      (germ_diff L.entire) j).comp P.posC_cont)⟩
  images t := by
    let z := coord t
    refine ⟨fun k => phase z (z+P.vec k) * L.B.chi k z,
      by simp [Boundary.chi,L.B.zero],fun k => by simp [norm_mul],?_⟩
    refine (L.expansion z z).tsum_eq.symm.trans (tsum_congr fun k => ?_)
    rw [Boundary.term,flat_phase,add_sub_cancel_left,dress,P.vec_sq,imageTerm,mul_assoc]
  localSeries z r hr θ := by
    refine ⟨_,phase_norm (P.posC z) (orbit r θ),?_⟩
    change HasSum _ (_ • sectionAt L.f (coord (P.point z + polarCoord.symm (r,θ))))
    rw [map_add,recenter, smul_smul]
    change HasSum _ ((phase (P.posC z) (orbit r θ) * (dress (orbit r θ) *
      phase (orbit r θ) (P.posC z))) • germ L.f (P.posC z) (orbit r θ))
    rw [mul_left_comm,phase_swap,mul_one]
    exact normal_sum (germ_diff L.entire _) hr θ

#print axioms S
end Landau
end
end Gap.Torus.Period
