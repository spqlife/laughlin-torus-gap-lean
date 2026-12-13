import Gap.Gauge

namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open Set
open scoped ENNReal
variable (P : Period)
def shifts : AddSubgroup Plane where
  carrier := Set.range P.step
  add_mem' := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i+j, by ext <;> simp [step,add_smul]⟩
  zero_mem' := ⟨0, by simp [step]⟩
  neg_mem' := by
    rintro _ ⟨i,rfl⟩
    exact ⟨-i, by ext <;> simp [step]⟩

def labels : Lattice ≃ P.shifts := Equiv.ofInjective P.step (by
  intro i j h
  exact Prod.ext ((zsmul_left_strictMono P.pos).injective (congrArg Prod.fst h))
    ((zsmul_left_strictMono P.pos).injective (congrArg Prod.snd h)))

instance : Countable P.shifts := Countable.of_equiv Lattice P.labels

lemma tiles : IsAddFundamentalDomain P.shifts (P.I ×ˢ P.I) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
    fun x => P.labels.bijective.existsUnique_iff.mpr ?_
  obtain ⟨i,hi,ui⟩ := existsUnique_add_zsmul_mem_Ioc P.pos x.1 P.a
  obtain ⟨j,hj,uj⟩ := existsUnique_add_zsmul_mem_Ioc P.pos x.2 P.a
  change ∃! k, P.step k + x ∈ P.I ×ˢ P.I
  simp only [add_comm _ x]
  exact ⟨(i,j),⟨hi,hj⟩,fun k hk => Prod.ext (ui _ hk.1) (uj _ hk.2)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma cell_integral {f : Plane → E} (hf : Continuous f) :
    (∫ z, f (P.point z) ∂P.rho) = π⁻¹ • ∫ z in P.I ×ˢ P.I, f z := by
  rw [rho, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), area,
    integral_map (f := fun z => f (P.point z)) P.fold_meas.aemeasurable
      (hf.comp P.point_cont).aestronglyMeasurable]
  congr 1
  apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
  intro z hz
  exact congrArg f (Prod.ext (P.wrap_val hz.1) (P.wrap_val hz.2))

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma box_integrable {f : Plane → E} (hf : Continuous f) : IntegrableOn f (P.I ×ˢ P.I) := by
  rw [IntegrableOn, P.boundary]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem plane_sum {f : Plane → E} (hf : Continuous f) (hi : Integrable f) :
    HasSum (fun k => ∫ z, f (P.point z + P.step k) ∂P.rho) (π⁻¹ • ∫ w, f w) ∧
    Summable (fun k => ∫ z, ‖f (P.point z + P.step k)‖ ∂P.rho) := by
  let g := fun k : Lattice => fun x => f (x + P.step k)
  have hg (k) : Continuous (g k) := hf.comp (continuous_id.add continuous_const)
  have h (k) : IntegrableOn (g k) (P.I ×ˢ P.I) := P.box_integrable (hg k)
  have hsum : Summable (fun k => ∫ x in P.I ×ˢ P.I, ‖g k x‖) := by
    have hu := P.tiles.lintegral_eq_tsum'' (fun x => ENNReal.ofReal ‖f x‖)
    rw [← P.labels.tsum_eq, ← ofReal_integral_eq_lintegral_ofReal hi.norm
      (Eventually.of_forall (fun _ => norm_nonneg _))] at hu
    apply summable_of_sum_le (c := ∫ x, ‖f x‖) (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro s
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => norm_nonneg _))).mp
    rw [hu, ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (sum_le_sum fun k _ => le_of_eq ?_) (ENNReal.sum_le_tsum s)
    rw [ofReal_integral_eq_lintegral_ofReal (h k).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    change _ = ∫⁻ x in P.I ×ˢ P.I, ENNReal.ofReal ‖f (P.step k + x)‖
    simp only [g,add_comm (P.step k)]
  have he : (∫ w, f w) = ∑' k, ∫ x in P.I ×ˢ P.I, g k x := by
    rw [P.tiles.integral_eq_tsum'' f hi, ← P.labels.tsum_eq]
    apply tsum_congr
    intro k
    change (∫ x in P.I ×ˢ P.I, f (P.step k+x)) = _
    simp only [g,add_comm (P.step k)]
  have hs : Summable (fun k => ∫ x in P.I ×ˢ P.I, g k x) :=
    Summable.of_norm_bounded _ hsum (fun _ => norm_integral_le_integral_norm _)
  constructor
  · rw [he]
    have e (k) := P.cell_integral (hg k)
    simp only [g] at e ⊢
    simp only [e]
    exact hs.hasSum.const_smul _
  · have e (k) := P.cell_integral (hg k).norm
    simp only [g] at e
    simp only [e]
    exact hsum.const_smul _

theorem unfold_integral {f : Plane → E} (hf : Continuous f) (hi : Integrable f) :
    (∫ z, ∑' k, f (P.point z + P.step k) ∂P.rho) = π⁻¹ • ∫ w, f w := by
  obtain ⟨h,h'⟩ := P.plane_sum hf hi
  rw [← h.tsum_eq]
  exact (integral_tsum_of_summable_integral_norm
    (F := fun k z => f (P.point z + P.step k))
    (fun _ => cint _ (hf.comp (P.point_cont.add continuous_const))) h').symm

#print axioms tiles
#print axioms unfold_integral
end
end Gap.Torus.Period
