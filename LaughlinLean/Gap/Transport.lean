import Gap.ExchangeFubini
import Gap.ExchangeRadial
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace

lemma rel_orbit {r : ℝ} (hr : 0 < r) (θ) :
    relArg (orbit r θ) = orbit (√(radiusSq r/2)) θ := by
  have he : √(radiusSq r/2) = √6 * r / 3 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    unfold radiusSq
    rw [Real.sq_sqrt (by positivity),div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    ring
  rw [he,relArg,orbit_eq,orbit_eq]
  push_cast
  ring

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))

def corr (s : ℝ) (z : P.Cell) (θ : ℝ) := contrast (L.rel3 x (P.posC z)) s θ

lemma corr_cont (s) : Continuous (L.corr x s).uncurry := by
  have h₁ := P.posC_cont.comp (continuous_fst (X := P.Cell) (Y := ℝ))
  have h₂ := (orbit_cont (√(s/2))).comp (continuous_snd (X := P.Cell) (Y := ℝ))
  have a := (L.rel3_cont x).comp (h₁.prodMk h₂.neg)
  have b := (L.rel3_cont x).comp (h₁.prodMk h₂)
  have h := Complex.continuous_re.comp (a.inner (𝕜 := ℂ) b)
  exact h

lemma corr_swap (s) :
    (∫ z, ∫ θ in angles, L.corr x s z θ ∂volume ∂P.rho) =
      ∫ θ in angles, ∫ z, L.corr x s z θ ∂P.rho := by
  apply integral_integral_swap
  have hi : IntegrableOn (L.corr x s).uncurry (Set.univ ×ˢ angles) (P.rho.prod volume) :=
    ((L.corr_cont x s).continuousOn.integrableOn_compact
      (isCompact_univ.prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.Subset.refl _) Set.Ioo_subset_Icc_self)
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi

lemma ring_average {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    L.average x (polarCoord.symm (r,θ)) =
      4 * exp (-radiusSq r) * ∫ z, L.corr x (radiusSq r) z θ ∂P.rho := by
  have h := L.transport_center x (polarCoord.symm (r,θ))
  change L.average x (polarCoord.symm (r,θ)) =
    exchangeScale (orbit r θ) * ∫ z, L.exchangeAt x z (orbit r θ) ∂P.rho at h
  rw [h,exchangeScale,orbit_norm,abs_of_pos hr,neg_mul]
  simp only [exchangeAt,rel_orbit hr,corr,contrast,radiusSq]

lemma exchange_average (s : ℝ) :
    (∫ z, angularExchange (L.rel3 x (P.posC z)) s ∂P.rho) =
      (2*π)⁻¹ * (3 * exp (-s) * ∫ θ in angles, ∫ z, L.corr x s z θ ∂P.rho) := by
  rw [← L.corr_swap x,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact angular_contrast (L.rel3_diff x _).continuous s

theorem transport :
    L.singlePlane x =
      ∫ s in Set.Ioi 0, ∫ z, angularExchange (L.rel3 x (P.posC z)) s ∂P.rho := by
  rw [rescale,L.single_polar,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  simp only [L.ring_average x hr,integral_const_mul,L.exchange_average x]
  field_simp
  ring
#print axioms transport
end Landau
end
end Gap.Torus.Period
