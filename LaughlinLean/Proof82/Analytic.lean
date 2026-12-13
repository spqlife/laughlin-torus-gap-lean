import Extension.Center
namespace Gap.Laughlin.Rigidity
noncomputable section
open Complex Filter Topology Module

def Generic (P : ℂ → Prop) := ∀ x : ℂ, ∀ᶠ z in 𝓝[≠] x, P z

lemma generic_pull {P : ℂ → Prop} (hp : Generic P) (f : ℂ → ℂ)
    (hc : Continuous f) (hi : Function.Injective f) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), P (f z) := by
  have ht : Tendsto f (𝓝[≠] 0) (𝓝[≠] (f 0)) :=
    hc.continuousWithinAt.tendsto_nhdsWithin (fun z hz h => hz (hi h))
  exact ht.eventually (hp _)

lemma extend {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {x : ℂ} (h : ∀ᶠ z in 𝓝[≠] x, f z = g z) : f = g := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hb : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  exact funext fun z => ha.eqOn_of_preconnected_of_frequently_eq hb isPreconnected_univ
    (Set.mem_univ x) h.frequently (Set.mem_univ z)

lemma generic_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∃ z, f z ≠ 0) :
    Generic (fun z => f z ≠ 0) := by
  intro x
  rcases (hf.analyticAt x).eventually_eq_zero_or_eventually_ne_zero with h0|hn
  · obtain ⟨z,hz⟩ := h
    exact False.elim (hz (congrFun (extend hf (differentiable_const 0)
      (x := x) (h0.filter_mono nhdsWithin_le_nhds)) z))
  · exact hn

lemma cancel_row (l : List ℂ) {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ z, f z * row l z = g z * row l z) : f = g := by
  apply extend hf hg (x := 0)
  filter_upwards [generic_ne (row_diff l) (row_ne l) 0] with z hz
  exact mul_right_cancel₀ hz (h z)

def wr (f g : ℂ → ℂ) (z : ℂ) := deriv f z * g z - f z * deriv g z

lemma wr_generic {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hn : ∃ z, g z ≠ 0) (hind : ∀ a : ℂ, f ≠ fun z => a * g z) :
    Generic (fun z => wr f g z ≠ 0) := by
  have hd {u : ℂ → ℂ} (hu : Differentiable ℂ u) :
      Differentiable ℂ (deriv u) := fun z => (hu.analyticAt z).deriv.differentiableAt
  apply generic_ne (((hd hf).mul hg).sub (hf.mul (hd hg)))
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hnz⟩ := Metric.eventually_nhds_iff_ball.mp (hg.continuous.continuousAt.eventually_ne hx)
  have he (z) (hz : z ∈ Metric.ball x r) : HasDerivAt (f / g) 0 z := by
    have hd' := (hf z).hasDerivAt.div (hg z).hasDerivAt (hnz z hz)
    rw [show deriv f z * g z - f z * deriv g z = 0 from h z,zero_div] at hd'
    exact hd'
  have hc (z) (hz : z ∈ Metric.ball x r) : (f / g) z = (f / g) x := by
    apply (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun u hu => (he u hu).differentiableAt.differentiableWithinAt) _ hz (Metric.mem_ball_self hr)
    intro u hu
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hu,(he u hu).hasFDerivAt.fderiv]
    ext
    simp
  apply hind ((f/g) x)
  apply extend hf ((differentiable_const _).mul hg) (x := x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with z hz
  exact (div_eq_iff (hnz z hz)).mp (hc z hz)

lemma onto2 {V : Type} [AddCommGroup V] [Module ℂ V] (L : V →ₗ[ℂ] ℂ × ℂ)
    (u v : V) (h : (L u).1 * (L v).2 - (L u).2 * (L v).1 ≠ 0) :
    Function.Surjective L := by
  rintro ⟨a,b⟩
  let d := (L u).1 * (L v).2 - (L u).2 * (L v).1
  refine ⟨((a*(L v).2-b*(L v).1)/d) • u + ((b*(L u).1-a*(L u).2)/d) • v,?_⟩
  rw [map_add,map_smul,map_smul]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,d] <;>
    field_simp <;> ring

lemma inj2 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hn : finrank ℂ V ≤ 2) (L : V →ₗ[ℂ] ℂ × ℂ)
    (u v : V) (h : (L u).1 * (L v).2 - (L u).2 * (L v).1 ≠ 0) :
    Function.Injective L := by
  have he := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto2 L u v h),finrank_top,finrank_prod,finrank_self] at he
  have hk : finrank ℂ (LinearMap.ker L) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
end
end Gap.Laughlin.Rigidity
