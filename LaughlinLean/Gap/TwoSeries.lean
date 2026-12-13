import Gap.FourShift
import Gap.RadialSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
namespace Landau
open SymFour
variable (L : P.Landau β) (x : Space β (n+5))

def twoMode (j k : ℕ) : C(P.Cell,Space β (n+1)) :=
  ⟨fun z => annihilate (n+1) (L.S.jet j z) (L.oneMode x k z),
    cont_ann (L.S.jet j).continuous (L.oneMode x k).continuous⟩

def splitMode (T j : ℕ) : C(P.Cell,Space β (n+1)) :=
  ((weightRoot j:ℂ)⁻¹ * (weightRoot (T-j):ℂ)⁻¹) • L.twoMode x j (T-j)

lemma split_weight (T j : ℕ) :
    fac T j * modeEnergy (L.splitMode x T) j = ((L.S.toFrame n).field x).two j (T-j) := by
  change _ = ∫ z, ‖L.twoMode x j (T-j) z‖^2 ∂P.rho
  simp only [fac,modeEnergy,splitMode,ContinuousMap.smul_apply,norm_smul,norm_mul,norm_inv,
    weightRoot,mul_pow,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ j.factorial),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ (T-j).factorial),integral_const_mul]
  field_simp

lemma split_trace (T) :
    SymFour.trace T (L.splitMode x T) =
      ∑ j ∈ range (T+1), ((L.S.toFrame n).field x).two j (T-j) := by
  exact sum_congr rfl fun j _ => L.split_weight x T j

def velocity (a : ℂ) (T : ℕ) : C(P.Cell,Space β (n+1)) :=
  ∑ j ∈ range (T+1), a^j • L.splitMode x T j

lemma velocity_series (a z) :
    Series (fun T => L.velocity x a T z)
      (fun t => L.moving4 x (P.posC z) (a*t) t) := by
  intro t
  let y := pair (n+3) (sectionAt L.f (P.posC z)) x
  have h := (L.jets z t).map (annLine (n := n+2) y)
    (annLine (n := n+2) y).continuous_of_finiteDimensional
  refine (collect (ann_product (L.jets z (a*t)) h)).congr_fun fun T => ?_
  simp only [velocity,ContinuousMap.sum_apply,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [splitMode,twoMode,oneMode,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
    annLine,Function.comp_def,LinearMap.coe_mk,AddHom.coe_mk,ann_scalar,map_smul,smul_smul,y]
  congr 1
  rw [show t^T = t^i*t^(T-i) by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))],
    mul_pow]
  ring

lemma moving4_cont (a : ℂ) :
    Continuous (Function.uncurry fun z d => L.moving4 x (P.posC z) (a*d) d) := by
  have h := P.posC_cont.comp (continuous_fst (X := P.Cell) (Y := ℂ))
  have hv := L.section_cont.comp h
  have hg := germ_cont L.entire.continuous
  have ha := hg.comp (h.prodMk ((continuous_const (y := a)).mul continuous_snd))
  have hb := hg.comp (h.prodMk continuous_snd)
  exact cont_ann ha (cont_ann hb (cont_pair hv continuous_const))

lemma relative4_cont (h v : ℂ) :
    Continuous (Function.uncurry fun z d => L.relative4 x (P.posC z) (h*d) (v*d)) := by
  have hmap : Continuous (fun p : P.Cell × ℂ => (P.posC p.1,h*p.2,v*p.2)) :=
    (P.posC_cont.comp continuous_fst).prodMk
      ((continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_snd))
  have he := (L.relative_cont x).comp hmap
  exact he

lemma four_average (a : ℂ) (r : ℝ) :
    (averageNorm P fun z θ => L.moving4 x (P.posC z) (a*orbit r θ) (orbit r θ)) =
      exp (‖(a+1)/2‖^2 * r^2) * averageNorm P (fun z θ =>
        L.relative4 x (P.posC z) (-(a+1)*orbit r θ) (2*(a-1)*orbit r θ)) := by
  have h (d : ℂ) : (∫ z, ‖L.moving4 x (P.posC z) (a*d) d‖^2 ∂P.rho) =
      exp (‖(a+1)/2‖^2 * ‖d‖^2) * ∫ z, ‖L.relative4 x (P.posC z) (-(a+1)*d) (2*(a-1)*d)‖^2 ∂P.rho := by
    simp only [moving4_norm,integral_const_mul,relative_shift,
      show (a*d+d)/2 = (a+1)/2*d by ring, norm_mul ((a+1)/2),mul_pow,
      show -(a*d+d) = -(a+1)*d by ring,show 2*(a*d-d)=2*(a-1)*d by ring]
  simp only [averageNorm,h,orbit_norm,sq_abs,integral_const_mul]
  ring

theorem four_coeff (a : ℂ) :
    ∀ T, modeEnergy (L.velocity x a) T = convolutionExp
      (modeEnergy (fun D => L.coeff4 x D (-(a+1)) (2*(a-1)))) (‖(a+1)/2‖^2) T := by
  apply radial_unique
  intro r
  have h := radial_series (L.velocity x a) _ (L.moving4_cont x a) (L.velocity_series x a) r
  rw [L.four_average x] at h
  refine ⟨_,h,exp_series _ ?_⟩
  exact radial_series _ _ (L.relative4_cont x _ _) (fun z => L.relative4_series x z _ _) r
#print axioms four_coeff
end Landau
end
end Gap.Torus.Period
