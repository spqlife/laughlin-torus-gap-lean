import Proof83.Green
import Extension.ThetaBasis
namespace Gap.Torus.Period.Kinetic
noncomputable section
open Complex
open scoped ComplexConjugate
variable {P : Period} {B : P.Boundary} {f : ℂ → ℂ} {e : ℂ}

def Solves (B : P.Boundary) (e : ℂ) (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ Twisted B f ∧ ∀ z, lap f z = e * f z

def levels (B : P.Boundary) : Set ℂ := {e | ∃ f, Solves B e f ∧ f ≠ 0}

/-- Full eigenspace at a least classical energy, including its zero vector. -/
def Ground (B : P.Boundary) (f : ℂ → ℂ) : Prop :=
  ∃ e ∈ levels B, (∀ d ∈ levels B, e.re ≤ d.re) ∧ Solves B e f

lemma Solves.balance (hs : Solves B e f) (z : ℂ) :
    conj e * (mass P z f : ℂ) =
      (mass P z (lowerOp f) : ℂ) + 2 * (mass P z f : ℂ) := by
  obtain ⟨hf,ht,he⟩ := hs
  have h := green_identity z hf hf ht ht
  have hh : pairing f (lap f) = fun z => conj e * pairing f f z := by
    funext w
    simp only [pairing,he,map_mul]
    ring
  rwa [hh,box_mul,mass_eq,mass_eq] at h

lemma Solves.balance_real (hs : Solves B e f) (z : ℂ) :
    (e.re - 2) * mass P z f = mass P z (lowerOp f) := by
  have hr := congrArg Complex.re (hs.balance z)
  simp only [Complex.mul_re,Complex.conj_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,
    Complex.re_ofNat] at hr
  linear_combination hr

theorem lower_bound (he : e ∈ levels B) : e.im = 0 ∧ 2 ≤ e.re := by
  obtain ⟨f,hf,hn⟩ := he
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have hp := mass_pos P z hf.1.continuous hz
  have hi := congrArg Complex.im (hf.balance z)
  simp only [Complex.mul_im,Complex.conj_im,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    Complex.im_ofNat,zero_mul,add_zero] at hi
  constructor
  · exact neg_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hp.ne')
  · have h := (mass_nonneg P z (lowerOp f))
    rw [← hf.balance_real z] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hp)

theorem solves_two_iff : Solves B 2 f ↔ MagneticZero B f := by
  constructor
  · intro hs
    refine ⟨hs.1.differentiable (by norm_num),fun z => ?_,hs.2.1⟩
    rw [← lower_eq]
    by_contra hne
    have hp := mass_pos P z (lower_smooth hs.1).continuous hne
    rw [← hs.balance_real z,Complex.re_ofNat,sub_self,zero_mul] at hp
    exact lt_irrefl _ hp
  · intro hm
    have hs : ContDiff ℝ 2 f := by
      obtain ⟨g,hg,rfl⟩ := (magnetic_zero_iff B f).mp hm
      exact section_smooth hg.1
    have h0 : lowerOp f = 0 := funext fun z => (lower_eq f z).trans (hm.2.1 z)
    refine ⟨hs,hm.2.2,fun z => ?_⟩
    have h := factorization hs z
    have hz : upperOp 0 z = 0 := by simp [upperOp,cov,grad]
    rw [h0,hz] at h
    exact (sub_eq_zero.mp h.symm).symm

theorem ground_iff (h2 : (2:ℂ) ∈ levels B) : Ground B f ↔ MagneticZero B f := by
  constructor
  · rintro ⟨e,he,hm,hf⟩
    obtain ⟨hi,hr⟩ := lower_bound he
    have hle := hm 2 h2
    rw [Complex.re_ofNat] at hle
    have heq : e = 2 := Complex.ext (by simpa using le_antisymm hle hr) (by simpa using hi)
    exact solves_two_iff.mp (heq ▸ hf)
  · exact fun hm => ⟨2,h2,fun d hd => by simpa using (lower_bound hd).2,solves_two_iff.mpr hm⟩

open Gap.Torus.Period.Theta
theorem attained {M : ℕ} (h : 32 ≤ M) (he : Even M) : (2:ℂ) ∈ levels (Theta.boundary h) := by
  let i : Fin M := ⟨0,by omega⟩
  let g := fun z => Theta.f h z i
  refine ⟨sectionAt g,solves_two_iff.mpr ((magnetic_zero_iff _ _).mpr
    ⟨g,(model h he).orbital_lll i,rfl⟩),?_⟩
  intro e
  exact origin_ne h i (congrFun e 0)
end
end Gap.Torus.Period.Kinetic
