import Gap.OrbitSeries

namespace Gap.Torus.Period.SectionData
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Set Finset
set_option maxHeartbeats 900000
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (U : P.SectionData β)

def fourPoint (x : Space β (n+5)) (z w : Plane) :=
  ‖pair (n+1) (U.u w) (pair (n+3) (U.u z) x)‖^2

def half (d : Plane) : Plane := (d.1/2,d.2/2)
def centered (x : Space β (n+5)) (C d : Plane) :=
  U.fourPoint x (C-half d) (C+half d)

lemma four_cont (x : Space β (n+5)) : Continuous (U.fourPoint x).uncurry :=
  (cont_pair (U.u.continuous.comp continuous_snd)
    (cont_pair (U.u.continuous.comp continuous_fst) continuous_const)).norm.pow 2

lemma centered_cont (x : Space β (n+5)) : Continuous (U.centered x).uncurry := by
  have hh : Continuous half := by unfold half; fun_prop
  simpa only [Function.comp_def, Function.uncurry, centered] using (U.four_cont x).comp ((continuous_fst.sub (hh.comp continuous_snd)).prodMk
    (continuous_fst.add (hh.comp continuous_snd)))

lemma two_phases (x : Space β (n+5)) {z w z' w' : Plane} {c e : ℂ}
    (hc : ‖c‖ = 1) (he : ‖e‖ = 1) (hz : U.u z' = c • U.u z) (hw : U.u w' = e • U.u w) :
    U.fourPoint x z' w' = U.fourPoint x z w := by
  rw [fourPoint, fourPoint, hz, hw, pair_phase _ _ he]
  simp only [pair, LinearMap.comp_apply, ann_scalar, map_smul, norm_smul, hc, one_mul]

lemma center_change (x : Space β (n+5)) (d : Plane) :
    (∫ z, U.fourPoint x (P.point z) (P.point z + d) ∂P.rho) =
    ∫ z, U.centered x (P.point z) d ∂P.rho := by
  have e : (fun z => U.fourPoint x (P.point z) (P.point z + d)) =
      fun z => U.centered x (half d + P.point z) d := by
    funext z
    rw [centered, add_sub_cancel_left, add_right_comm,
      show half d + half d = d by ext <;> simp [half], add_comm d]
  rw [e]
  apply P.shift (f := fun C => U.centered x C d)
    (by simpa only [Function.comp_def, Function.uncurry,id] using (U.centered_cont x).comp (continuous_id.prodMk (continuous_const (y := d)))) _ _ (half d)
  · intro a b
    obtain ⟨c,hc,hz⟩ := U.horizontal (a-(half d).1) (b-(half d).2)
    obtain ⟨e,he,hw⟩ := U.horizontal (a+(half d).1) (b+(half d).2)
    rw [show a-(half d).1+P.p=a+P.p-(half d).1 by ring] at hz
    rw [show a+(half d).1+P.p=a+P.p+(half d).1 by ring] at hw
    exact U.two_phases x hc he hz hw
  · intro a b
    obtain ⟨c,hc,hz⟩ := U.vertical (a-(half d).1) (b-(half d).2)
    obtain ⟨e,he,hw⟩ := U.vertical (a+(half d).1) (b+(half d).2)
    rw [show b-(half d).2+P.p=b+P.p-(half d).2 by ring] at hz
    rw [show b+(half d).2+P.p=b+P.p+(half d).2 by ring] at hw
    exact U.two_phases x hc he hz hw

variable {U} (S : U.SeriesData)
theorem centered_Q (x : Space β (n+5)) :
    ((S.toFrame n).field x).Q =
    ∫ z, ∫ d, U.centered x (P.point z) (P.point d) ∂P.rho ∂P.rho := by
  let a := fun z d => U.fourPoint x (P.point z) (P.point z + P.point d)
  let b := fun z d => U.centered x (P.point z) (P.point d)
  have h₁ := P.point_cont.comp (continuous_fst (Y := P.Cell))
  have h₂ := P.point_cont.comp (continuous_snd (X := P.Cell))
  have ha : Continuous (Function.uncurry a) := by
    simpa only [Function.comp_def, Function.uncurry,a] using (U.four_cont x).comp (h₁.prodMk (h₁.add h₂))
  have hb : Continuous (Function.uncurry b) := by
    simpa only [Function.comp_def, Function.uncurry,b] using (U.centered_cont x).comp (h₁.prodMk h₂)
  have e : ((S.toFrame n).field x).Q = twice P.rho a := by
    apply integral_congr_ae
    filter_upwards with z
    exact (U.pair_shift (n+1) z (pair (n+3) (U.base z) x)).symm
  rw [e, twice, integral_integral_swap (f := a) (cint (P.rho.prod P.rho) ha),
    integral_integral_swap (f := b) (cint (P.rho.prod P.rho) hb)]
  exact integral_congr_ae (Eventually.of_forall fun d => U.center_change x (P.point d))

/-- Only the L = 0 expansion, independent of the 36-disk and the local second moment. -/
theorem disk_of_series (x : Space β (n+5)) (G : ∀ D, GensGram D)
    (v : ℕ → C(P.Cell, Space β (n+1)))
    (expansion : ∀ z, CircleExpansion (U.centered x (P.point z)) (fun j => v j z))
    (match0 : ∀ j < 16, (∫ z, ‖v j z‖^2 ∂P.rho) = 2 * zeroPart j (G j)) :
    1.954 * zZero G ≤ ((S.toFrame n).field x).Q := by
  let g := fun z d => U.centered x (P.point z) (P.point d)
  have hg : Continuous (Function.uncurry g) := by
    simpa only [Function.comp_def, Function.uncurry,g] using (U.centered_cont x).comp
      ((P.point_cont.comp continuous_fst).prodMk (P.point_cont.comp continuous_snd))
  have hi : Continuous (fun z => ∫ d, g z d ∂P.rho) := by
    simpa using continuous_parametric_integral_of_continuous (μ := P.rho) hg isCompact_univ
  let a := fun j z => (0.977:ℝ)*‖v j z‖^2
  have ha (j) (_ : j ∈ range 16) : Integrable (a j) P.rho :=
    cint _ (continuous_const.mul ((v j).continuous.norm.pow 2))
  have eq : 1.954*zZero G = ∫ z, ∑ j ∈ range 16, a j z ∂P.rho := by
    rw [zZero, mul_sum, integral_finset_sum _ ha]
    refine sum_congr rfl fun j hj => ?_
    dsimp only [a]
    rw [integral_const_mul, match0 _ (mem_range.mp hj)]
    ring
  rw [eq, centered_Q]
  apply integral_mono (integrable_finset_sum _ ha) (cint _ hi)
  intro z
  have hc : Continuous (U.centered x (P.point z)) := by
    simpa only [Function.comp_def, Function.uncurry,id] using (U.centered_cont x).comp ((continuous_const (y := P.point z)).prodMk continuous_id)
  refine le_trans ?_ (P.restrict_disk hc (fun _ => sq_nonneg _))
  refine le_trans ?_ (cutoff hc 5 (by norm_num) (fun j => ‖v j z‖^2) 16 ?_)
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (weight5 j (by have := mem_range.mp hj; omega)) (sq_nonneg _)
  · intro r hr
    have h := circle_series (expansion z) r hr.1
    exact (h.summable.sum_le_tsum _ (fun j _ => by unfold pdf; positivity)).trans_eq h.tsum_eq

#print axioms centered_Q
#print axioms disk_of_series
end
end Gap.Torus.Period.SectionData
