import Gap.ThetaPoisson
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace Theta
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

lemma vec_sum (P : Period) (k l : Lattice) : P.vec (k+l) = P.vec k + P.vec l := by
  rw [vec,vec,vec,← map_add]
  congr 1
  ext <;> simp [step,add_smul]

lemma term_translate (he : Even M) (z w : ℂ) (k l : Lattice) :
    (boundary h).term z (w+(square M h).vec k) l * (boundary h).chi k w =
      (boundary h).term z w (k+l) := by
  let P := square M h
  have hχ : phase (w+P.vec k) (P.vec l) * phase w (P.vec k) =
      phase w (P.vec (k+l)) := by
    rw [← mul_one (phase w (P.vec (k+l))),← square_phase h he k l]
    simp only [phase,vec_sum,map_add,← Complex.exp_add,P]
    congr 1
    ring
  simp only [Boundary.term,Boundary.chi,boundary,one_mul,mul_assoc,add_assoc,vec_sum]
  rw [vec_sum] at hχ
  rw [hχ]

lemma kernel_translate (he : Even M) (z w : ℂ) (k : Lattice) :
    kernel (sectionAt (f h) z) (sectionAt (f h) (w+(square M h).vec k)) =
      kernel (sectionAt (f h) z) ((boundary h).chi k w • sectionAt (f h) w) := by
  have heq := (expansion h he z (w+(square M h).vec k)).mul_right ((boundary h).chi k w)
  have hr := (Equiv.addLeft k).hasSum_iff.mpr (expansion h he z w)
  have heq' : HasSum ((boundary h).term z w ∘ Equiv.addLeft k)
      (kernel (sectionAt (f h) z) (sectionAt (f h) (w+(square M h).vec k)) *
        (boundary h).chi k w) := heq.congr_fun (fun l => (term_translate h he z w k l).symm)
  have ha := heq'.unique hr
  let u := sectionAt (f h) z
  let v := sectionAt (f h) w
  let d := (boundary h).chi k w
  have hc : d * conj d = 1 := by
    rw [Complex.mul_conj',show ‖d‖ = 1 from Boundary.chi_norm _ _ _]
    norm_num
  have hs : kernel u (d • v) = conj d * kernel u v := by
    simpa using kernel_scale 1 d u v
  rw [hs,← ha]
  calc
    _ = 1 * kernel u (sectionAt (f h) (w+(square M h).vec k)) := (one_mul _).symm
    _ = _ := by rw [← hc]; dsimp only [u,d]; ring

lemma kernel_separate {β : Type*} [Fintype β] (u v : β → ℂ)
    (hu : kernel u u = kernel u v) (hv : kernel v u = kernel v v) : u = v := by
  have h₀ : kernel (u-v) (u-v) = 0 := by
    have he : kernel (u-v) (u-v) = kernel u u - kernel u v - (kernel v u - kernel v v) := by
      simp only [kernel,Pi.sub_apply,map_sub,mul_sub,sub_mul,sum_sub_distrib]
      ring
    rw [he,hu,hv,sub_self,sub_self,sub_self]
  rw [kernel_self,Complex.ofReal_eq_zero] at h₀
  have h := (sum_eq_zero_iff_of_nonneg (f := fun i => ‖(u-v) i‖^2)
    (fun _ _ => sq_nonneg _)).mp h₀
  funext i
  simpa [sub_eq_zero] using h i (mem_univ _)

theorem magnetic (he : Even M) (k : Lattice) (w : ℂ) :
    sectionAt (f h) (w+(square M h).vec k) = (boundary h).chi k w • sectionAt (f h) w := by
  apply kernel_separate
  · exact kernel_translate h he _ w k
  have hh := kernel_translate h he w w k
  have hs (a : ℂ) (u v : Fin M → ℂ) : kernel (a • u) v = a * kernel u v := by
    simpa using kernel_scale a 1 u v
  rw [hs,hs,hh]

def model (he : Even M) : (square M h).Landau (Fin M) where
  B := boundary h
  f := f h
  entire := entire h
  magnetic := magnetic h he
  expansion := expansion h he
#print axioms magnetic
#print axioms model
end Theta
end
end Gap.Torus.Period
