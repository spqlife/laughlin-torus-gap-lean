import Proof82.Collision
import Extension.KernelBridge
import Extension.Conclusion

namespace Gap.Laughlin.Rigidity
noncomputable section
open Complex
lemma law_from_center (n : ℕ) (D : centerSpace) :
    QuotientLaw n (fun l => D.val l.sum) := by
  have hd : LevelTwo D.val := D.property
  refine ⟨fun _ hp => congrArg _ hp.sum_eq,?_,?_,?_,?_⟩
  · intro l _
    simp only [List.sum_cons]
    exact hd.diff.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => z+l.sum))
  · intro l _ a b
    simp only [List.sum_cons]
    exact hd.diff.comp (by fun_prop : Differentiable ℂ (fun t : ℂ => a+t+(b-t+l.sum)))
  · intro l _ z
    rw [List.sum_cons,List.sum_cons,add_right_comm,hd.hor]
  · intro l _ z
    rw [List.sum_cons,List.sum_cons,add_right_comm,hd.vert]
end
end Gap.Laughlin.Rigidity

namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock Gap.Laughlin Gap.Laughlin.Rigidity
section
variable {M : ℕ} (h : 32 ≤ M) (he : Even M)

/-- Remove the non-holomorphic one-body weight in unit-period coordinates. -/
def bare (z : ℂ) (i : Fin M) := Complex.exp (-((p h*z)^2/2)) * f h (p h*z) i

lemma bare_entire (i : Fin M) : Differentiable ℂ (fun z => bare h z i) :=
  Differentiable.mul (by fun_prop)
    ((differentiable_pi.mp (entire h) i).comp (by fun_prop : Differentiable ℂ (fun z : ℂ => p h*z)))

lemma dressed (z : ℂ) (i : Fin M) :
    orbit h z i = gauge (p h*z) * bare h z i := by
  simp only [orbit,sectionAt,Pi.smul_apply,smul_eq_mul,gauge,bare,← mul_assoc,
    mul_assoc (dress _) (Complex.exp _) (Complex.exp _),← Complex.exp_add,add_neg_cancel,
    Complex.exp_zero,mul_one]

lemma dressed_amp (m : ℕ) (x : Space (Fin M) m) (l : List ℂ) :
    Wave.amp (orbit h) m l x = weight h l * Wave.amp (bare h) m l x :=
  scale_amp (bare h) (orbit h) (fun z => gauge (p h*z)) (dressed h) m x l

include he in
lemma trial_in_bare {n : ℕ} (hm : M = 2*(n+2)) (l : List ℂ) (hl : l.length = n+1)
    (D : centerSpace) : trial l D ∈ LinearMap.range (synthesis (bare h)) := by
  have hd : LevelTwo D.val := D.property
  have hv (z) : slice D.val l (z+Complex.I) = Complex.exp (M*A z) * slice D.val l z := by
    rw [slice_v hd,hm,hl]
    push_cast
    ring_nf
  obtain ⟨v,hv'⟩ := (full_expansion h he
    (magnetic_lift h he (slice_diff hd l) (slice_h hd l) hv)).exists
  refine ⟨v,?_⟩
  funext z
  have hz : gauge (p h*z) ≠ 0 := by
    rw [gauge,dress_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ hz
  change gauge (p h*z) * (∑ i, bare h z i * v i) = gauge (p h*z) * slice D.val l z
  rw [Finset.mul_sum]
  simp only [← mul_assoc,← dressed,orbit,hv',lift_eq,mul_div_cancel_left₀ _ (p_ne h)]

theorem regular_quotients (n : ℕ) (hm : M = 2*(n+2)) : HasRegularQuotients h he n := by
  intro x
  have hc := (kernel_iff_collision h he x.val).mp x.property
  have hc' (z : ℂ) (l : List ℂ) : Wave.amp (bare h) (n+2) (z::z::l) x.val.val = 0 := by
    have heq := hc z l
    rw [dressed_amp] at heq
    exact (mul_eq_zero.mp heq).resolve_left (weight_ne h _)
  obtain ⟨D,hD⟩ := amp_factor (bare h) (bare_entire h) n
    (by rw [Fintype.card_fin]; exact hm.le) (trial_in_bare h he hm) x.val.val hc'
  refine ⟨fun l => D.val l.sum,law_from_center _ D,fun l hl => ?_⟩
  rw [dressed_amp,hD l hl,mul_assoc]
end

theorem half_kernel_eq_two (N : ℕ) (hn : 16 ≤ N) :
    Module.finrank ℂ (LinearMap.ker (halfFilling N hn)) = 2 :=
  half_kernel_eq_two_of_quotients N hn (regular_quotients _ _ _ (by omega))

theorem half_exact_ground_gap (N : ℕ) (hn : 16 ≤ N) :
    (0:ℂ) ∈ spectrum ℂ (halfFilling N hn) ∧
    Module.finrank ℂ (LinearMap.ker (halfFilling N hn)) = 2 ∧
    (∃ z : ℂ, z ∈ spectrum ℂ (halfFilling N hn) ∧ (381:ℝ)/2000 ≤ z.re) ∧
    ∀ z : ℂ, z ∈ spectrum ℂ (halfFilling N hn) →
      z.im = 0 ∧ (z = 0 ∨ (381:ℝ)/2000 ≤ z.re) := by
  obtain ⟨h0,_,hp,hg⟩ := half_ground_gap N hn
  exact ⟨h0,half_kernel_eq_two N hn,hp,hg⟩
end
end Gap.Torus.Period.Theta
