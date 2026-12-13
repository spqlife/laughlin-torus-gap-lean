import Gap.ThetaOrbitals
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace Theta
local notation "ii" => Complex.I
variable {M : ℕ} (h : 32 ≤ M)

def correlate (z w : ℂ) (l t : ℤ) :=
  waveAt h z (t-M*l) * conj (waveAt h w t)

def align : ℤ × ℤ ≃ ℤ × ℤ where
  toFun u := (u.2-u.1,u.2)
  invFun u := (u.2-u.1,u.2)
  left_inv u := by simp
  right_inv u := by simp

lemma prod_conj {a b : ℤ → ℂ} {x y : ℂ} (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun u : ℤ × ℤ => a (u.2-u.1) * conj (b u.2)) (x * conj y) := by
  have h : HasSum (fun i => conj (b i)) (conj y) := hb.map (starRingEnd ℂ) Complex.continuous_conj
  have hs := summable_mul_of_summable_norm (f := a) (g := fun i => conj (b i))
    ha.summable.norm h.summable.norm
  exact align.hasSum_iff.mpr (ha.mul h hs)

lemma residue_product (z w : ℂ) (i : Fin M) :
    HasSum (fun u : ℤ × ℤ => correlate h z w u.1 (i.val + (M:ℤ)*u.2))
      (sectionAt (f h) z i * conj (sectionAt (f h) w i)) := by
  refine (prod_conj (residue_series h z i) (residue_series h w i)).congr_fun fun u => ?_
  simp only [correlate]
  rw [show (i.val:ℤ) + M * (u.2-u.1) = i.val + M*u.2 - M*u.1 by ring]

lemma sum_finite {α γ : Type*} [Fintype α] (g : α × γ → ℂ)
    (hg : ∀ i, Summable (fun j => g (i,j))) : Summable g := by
  apply Summable.of_norm
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun i => (hg i).norm,(hasSum_fintype _).summable⟩

lemma full_product (z w) : kernel (sectionAt (f h) z) (sectionAt (f h) w) =
    ∑' l : ℤ, ∑' t : ℤ, correlate h z w l t := by
  letI : NeZero M := ⟨(mpos h).ne'⟩
  let e := (Equiv.prodComm (Fin M) ℤ).trans (Int.divModEquiv M).symm
  let g := fun (i : Fin M) (u : ℤ × ℤ) => correlate h z w u.1 (i.val + (M:ℤ)*u.2)
  have hg (i) : Summable (g i) := (residue_product h z w i).summable
  have hf (l : ℤ) : (∑' t : ℤ, correlate h z w l t) =
      ∑ i : Fin M, ∑' n : ℤ, g i (l,n) := by
    rw [← e.tsum_eq]
    have he (v : Fin M × ℤ) : e v = v.1.val + (M:ℤ)*v.2 := by
      change v.2 * (M:ℤ) + v.1.val = _
      ring
    simp only [he]
    have hh := sum_finite (fun v : Fin M × ℤ => g v.1 (l,v.2)) (fun i => (hg i).prod_factor l)
    exact hh.tsum_prod.trans (tsum_fintype _)
  simp only [hf]
  rw [Summable.tsum_finsetSum (fun i _ => (hg i).prod)]
  refine sum_congr rfl fun i _ => ?_
  exact (residue_product h z w i).tsum_eq.symm.trans (hg i).tsum_prod
#print axioms full_product
end Theta
end
end Gap.Torus.Period
