import Gap.TransportCenter
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

open scoped InnerProductSpace
namespace Landau
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  (L : P.Landau β) (x : Space β (n+5))

lemma pairing_joint : Continuous (L.pairing x).uncurry := by
  have ha := L.section_cont.comp (continuous_fst (X := ℂ) (Y := ℂ))
  have hb := L.section_cont.comp (continuous_snd (X := ℂ) (Y := ℂ))
  exact (cont_ann hb (cont_pair ha continuous_const)).inner (𝕜 := ℂ)
    (cont_ann ha (cont_pair hb continuous_const))

lemma uniform_pairing : ∃ C, ∀ z w, ‖L.pairing x (P.posC z) (coord w)‖ ≤ C := by
  have hmap : Continuous (fun p : P.Cell × P.Cell => (P.posC p.1,P.posC p.2)) :=
    (P.posC_cont.comp continuous_fst).prodMk (P.posC_cont.comp continuous_snd)
  have hc := (L.pairing_joint x).comp hmap
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun z w => ?_⟩
  let k : Lattice := (toIocDiv P.pos P.a w.1,toIocDiv P.pos P.a w.2)
  have he : P.posC (P.fold w) + P.vec k = coord w := by
    rw [posC,vec,← map_add]
    exact congrArg coord (Prod.ext (toIocMod_add_toIocDiv_zsmul P.pos P.a w.1)
      (toIocMod_add_toIocDiv_zsmul P.pos P.a w.2))
  rw [← he,pairing,L.magnetic,overlap_phase _ _ _ (L.B.chi_norm _ _),norm_mul,
    Boundary.chi_norm,one_mul]
  exact h (z,P.fold w) (Set.mem_univ _)

def shifted (z : P.Cell) (d : Plane) := L.flatSingle x (P.point z) (P.point z+d)
attribute [local fun_prop] Complex.continuous_conj
lemma shifted_cont : Continuous (L.shifted x).uncurry := by
  have h : Continuous (fun p : P.Cell × Plane => coord (P.point p.1 + p.2)) :=
    coord.continuous.comp ((P.point_cont.comp continuous_fst).add continuous_snd)
  have h' := P.posC_cont.comp (continuous_fst (X := P.Cell) (Y := Plane))
  have h₀ : Continuous (fun p : P.Cell × Plane => 4 * flat (P.posC p.1) (coord (P.point p.1+p.2))) := by
    have hp := P.posC_cont
    have hq := P.point_cont
    unfold flat
    fun_prop
  have hh := (L.pairing_joint x).comp (h'.prodMk h)
  have hf := Complex.continuous_re.comp (h₀.mul hh)
  exact hf

lemma shifted_int : Integrable (L.shifted x).uncurry (P.rho.prod volume) := by
  obtain ⟨C,h⟩ := L.uniform_pairing x
  refine ((integrable_const (μ := P.rho) (4*C)).mul_prod
    (radialG_int (show (0:ℝ) < 1/2 by norm_num))).mono' (L.shifted_cont x).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
  rcases p with ⟨z,d⟩
  change ‖L.flatSingle x (P.point z) (P.point z + d)‖ ≤ 4*C * radialG (1/2) d
  rw [flatSingle,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,flat_norm,map_add,add_sub_cancel_left,← map_add]
  refine (mul_le_mul_of_nonneg_left (h z (P.point z+d))
    (by positivity : 0 ≤ 4 * exp (-‖coord d‖^2/2))).trans ?_
  rw [radialG,show -(1/2:ℝ) * ‖coord d‖^2 = -‖coord d‖^2/2 by ring]
  exact le_of_eq (by ring)

def average (d : Plane) := ∫ z, L.shifted x z d ∂P.rho

lemma average_cont : Continuous (L.average x) := by
  have he := (L.shifted_cont x).comp continuous_swap
  have hc : Continuous (Function.uncurry fun d z => L.shifted x z d) := he
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := P.rho) hc isCompact_univ

theorem single_polar :
    L.singlePlane x = π⁻¹ * ∫ r in Set.Ioi 0, r *
      ∫ θ in angles, L.average x (polarCoord.symm (r,θ)) := by
  have hi : Integrable (L.average x) := (L.shifted_int x).integral_prod_right
  have h : L.singlePlane x = π⁻¹ * ∫ d, L.average x d := by
    unfold singlePlane
    rw [integral_const_mul]
    exact congrArg (π⁻¹ * ·) (integral_integral_swap (f := L.shifted x) (L.shifted_int x))
  rw [h,polar_total (L.average_cont x) hi]
  rfl
#print axioms single_polar
end Landau
end
end Gap.Torus.Period
