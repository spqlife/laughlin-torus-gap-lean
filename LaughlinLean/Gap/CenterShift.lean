import Gap.HolomorphicIntegral
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable (P : Period)
lemma shift_complex {f : ℂ → ℂ} (hf : Continuous f) (hp : ∀ k z, f (z+P.vec k) = f z) (t : ℂ) :
    (∫ z, f (P.posC z + t) ∂P.rho) = ∫ z, f (P.posC z) ∂P.rho := by
  have h (g : ℂ → ℝ) (hg : Continuous g) :
      (∫ z, g (f (P.posC z+t)) ∂P.rho) = ∫ z, g (f (P.posC z)) ∂P.rho := by
    have e (k : Lattice) (d : Plane) : g (f (coord (d+P.step k))) = g (f (coord d)) := by
      rw [map_add]
      exact congrArg g (hp k _)
    have h₁ (x y) : g (f (coord (x+P.p,y))) = g (f (coord (x,y))) := by
      simpa [step] using e (1,0) (x,y)
    have h₂ (x y) : g (f (coord (x,y+P.p))) = g (f (coord (x,y))) := by
      simpa [step] using e (0,1) (x,y)
    have u := P.shift (f := fun v => g (f (coord v))) (hg.comp (hf.comp coord.continuous)) h₁ h₂
      (coord.symm t)
    simpa only [map_add,ContinuousLinearEquiv.apply_symm_apply,add_comm t,posC] using u
  have h₁ : Integrable (fun z => f (P.posC z+t)) P.rho :=
    cint _ (hf.comp (P.posC_cont.add continuous_const))
  have h₂ : Integrable (fun z => f (P.posC z)) P.rho := cint _ (hf.comp P.posC_cont)
  apply Complex.ext
  · exact (integral_re h₁).symm.trans ((h _ Complex.continuous_re).trans (integral_re h₂))
  exact (integral_im h₁).symm.trans ((h _ Complex.continuous_im).trans (integral_im h₂))

/-- Reversing the two factors turns a holomorphic parameter into its conjugate. -/
theorem center_const {F G : ℂ → ℂ → ℂ}
    (hc : Continuous F.uncurry) (hd : ∀ z, Differentiable ℂ (fun a => F a z))
    (gc : Continuous G.uncurry) (gd : ∀ z, Differentiable ℂ (fun a => G a z))
    (gp : ∀ a k z, G a (z+P.vec k) = G a z)
    (hs : ∀ a z, conj (F a z) = G (-a) (z+a)) (a : ℂ) :
    (∫ z, F a (P.posC z) ∂P.rho) = ∫ z, F 0 (P.posC z) ∂P.rho := by
  have e (b) : conj (∫ z, F b (P.posC z) ∂P.rho) = ∫ z, G (-b) (P.posC z) ∂P.rho := by
    rw [← integral_conj]
    simp only [hs]
    exact P.shift_complex (gc.comp (continuous_const.prodMk continuous_id)) (gp _) b
  apply conj_rigid (f := fun b => ∫ z, F b (P.posC z) ∂P.rho)
  · exact compact_holo P.rho (f := fun b z => F b (P.posC z))
      (hc.comp (continuous_fst.prodMk (P.posC_cont.comp continuous_snd))) (fun z => hd _)
  simp only [e]
  exact (compact_holo P.rho (f := fun b z => G b (P.posC z))
    (gc.comp (continuous_fst.prodMk (P.posC_cont.comp continuous_snd))) (fun z => gd _)).comp
      differentiable_id.neg
#print axioms center_const
end
end Gap.Torus.Period
