import Gap.TotalParseval
import Gap.MovingThree
import Gap.LowModes
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

lemma normal_wave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : ℂ → E} (hf : Differentiable ℂ f) (r θ : ℝ) :
    HasSum (fun j => wave j θ • ((r:ℂ)^j • ((√(j.factorial:ℝ):ℂ)⁻¹ • normal f j)))
      (f (orbit r θ)) := by
  refine (wave_sum hf r θ).congr_fun fun j => ?_
  have hn : (√(j.factorial:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : √(j.factorial:ℝ) ≠ 0)
  rw [normal,inv_smul_smul₀ hn]

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
def annLine (y : Space β (n+1)) : (β → ℂ) →ₗ[ℂ] Space β n where
  toFun u := annihilate n u y
  map_add' u v := by simp only [annihilate_eval,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c u := ann_scalar n c u y

namespace Landau
variable (L : P.Landau β) (x : Space β (n+5))

def oneMode (j : ℕ) : C(P.Cell, Space β (n+2)) :=
  ⟨fun z => annihilate (n+2) (L.S.jet j z) (pair (n+3) (sectionAt L.f (P.posC z)) x),
    cont_ann (L.S.jet j).continuous (cont_pair (L.section_cont.comp P.posC_cont) continuous_const)⟩

lemma one_series (r : ℝ) :
    HasSum (generating (modeEnergy (L.oneMode x)) (r^2))
      (averageNorm P fun z θ => L.moving x (P.posC z) (orbit r θ)) := by
  apply total_parseval
  · have hmap : Continuous (fun p : P.Cell × ℝ => (P.posC p.1,orbit r p.2)) :=
      (P.posC_cont.comp continuous_fst).prodMk ((orbit_cont r).comp continuous_snd)
    have h := (L.moving_cont x).comp hmap
    exact h
  intro z θ
  let A := annLine (n := n+2) (pair (n+3) (sectionAt L.f (P.posC z)) x)
  have h := (normal_wave (germ_diff L.entire (P.posC z)) r θ).map A
    A.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul] at h
  exact h

lemma three_series (r : ℝ) :
    HasSum (generating (modeEnergy (L.threeBody x)) (r^2))
      (averageNorm P fun z θ => L.rel3 x (P.posC z) (orbit r θ)) := by
  apply total_parseval
  · have hmap : Continuous (fun p : P.Cell × ℝ => (P.posC p.1,orbit r p.2)) :=
      (P.posC_cont.comp continuous_fst).prodMk ((orbit_cont r).comp continuous_snd)
    have h := (L.rel3_cont x).comp hmap
    exact h
  exact fun z θ => normal_wave (L.rel3_diff x _) r θ

lemma three_average {r : ℝ} (hr : 0 < r) :
    (averageNorm P fun z θ => L.moving x (P.posC z) (orbit r θ)) =
      (averageNorm P fun z θ => L.rel3 x (P.posC z) (orbit (-√(radiusSq r/2)) θ)) *
        exp (r^2/3) := by
  have h (θ) : orbit (-√(radiusSq r/2)) θ = -relArg (orbit r θ) := by
    rw [rel_orbit hr,orbit_eq,orbit_eq,Complex.ofReal_neg,neg_mul]
  simp only [averageNorm,moving_int,orbit_norm,sq_abs,integral_const_mul,h]
  ring

theorem three_mix (j : ℕ) :
    ((L.S.toFrame n).field x).one j = mixture (modeEnergy (L.threeBody x)) j := by
  suffices h : ∀ k, modeEnergy (L.oneMode x) k = mixture (modeEnergy (L.threeBody x)) k from h j
  apply generating_unique
  intro s hs
  have hr := Real.sqrt_pos.mpr hs
  have h₁ := L.one_series x (√s)
  rw [Real.sq_sqrt hs.le,L.three_average x hr, Real.sq_sqrt hs.le] at h₁
  have h₂ := L.three_series x (-√(radiusSq (√s)/2))
  have he : (-√(radiusSq (√s)/2))^2 = 2*s/3 := by
    unfold radiusSq
    rw [neg_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt hs.le]
    ring
  rw [he] at h₂
  exact ⟨_,h₁,mix_series h₂⟩
#print axioms three_mix
end Landau
end
end Gap.Torus.Period
