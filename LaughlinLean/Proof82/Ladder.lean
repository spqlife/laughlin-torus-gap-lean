import Extension.Reconstruction
namespace Gap.Torus.Period
noncomputable section
open Complex
open scoped ComplexConjugate

/-- Twice the Wirtinger derivative with respect to the conjugate coordinate. -/
def dbar2 (s : ℂ → ℂ) (z : ℂ) := fderiv ℝ s z 1 + Complex.I * fderiv ℝ s z Complex.I

lemma cauchy_riemann {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar2 f z = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hf,dbar2]
  constructor
  · rintro ⟨L,hL⟩
    rw [← hL]
    change L 1 + Complex.I * L Complex.I = 0
    have h : L Complex.I = Complex.I * L 1 := by simpa using L.map_smul Complex.I (1:ℂ)
    rw [h,← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel]
  · intro he
    let L := fderiv ℝ f z
    have e : L Complex.I = Complex.I * L 1 := by
      change L 1 + Complex.I * L Complex.I = 0 at he
      linear_combination -Complex.I * he + L Complex.I * I_sq
    refine ⟨(1 : ℂ →L[ℂ] ℂ).smulRight (L 1),?_⟩
    apply ContinuousLinearMap.ext
    intro w
    change w * L 1 = L w
    have hw : w.re • (1:ℂ) + w.im • Complex.I = w := by simp [Complex.real_smul]
    conv_rhs => rw [← hw,map_add,map_smul,map_smul,e]
    simp only [Complex.real_smul]
    linear_combination -(L 1) * (Complex.re_add_im w)

def undress (s : ℂ → ℂ) (z : ℂ) := exp ((z * conj z) / 2) * s z

lemma section_undress (s : ℂ → ℂ) : sectionAt (undress s) = s := by
  funext z
  simp only [sectionAt,smul_eq_mul,undress,dress_eq,neg_div,← mul_assoc,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

lemma undress_section (f : ℂ → ℂ) : undress (sectionAt f) = f := by
  funext z
  simp only [sectionAt,smul_eq_mul,undress,dress_eq,neg_div,← mul_assoc,
    ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

lemma section_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℝ (sectionAt f) := by
  have hc : Differentiable ℝ (fun z : ℂ => conj z) := conjCLE.differentiable
  simp only [show sectionAt f = fun z => exp (-(z * conj z)/2) * f z by
    funext z; simp only [sectionAt,dress_eq,smul_eq_mul]]
  have hp : Differentiable ℝ (fun z : ℂ => z * conj z) := differentiable_id'.mul hc
  have hd : Differentiable ℝ (fun z : ℂ => -(z * conj z)/2) := by
    simp only [div_eq_mul_inv]
    exact hp.neg.mul (differentiable_const _)
  exact hd.cexp.mul (hf.restrictScalars ℝ)

lemma undress_cr {s : ℂ → ℂ} (hs : Differentiable ℝ s) (z : ℂ) :
    DifferentiableAt ℂ (undress s) z ↔ dbar2 s z + z * s z = 0 := by
  let q := fun w : ℂ => w * conjCLE w * (2:ℂ)⁻¹
  have hp := (differentiableAt_id' (𝕜 := ℝ) (x := z)).mul conjCLE.differentiableAt
  have hq : DifferentiableAt ℝ q z := hp.mul_const _
  have he : undress s = fun w => exp (q w) * s w := by
    funext w
    simp [undress,q,div_eq_mul_inv]
  rw [he,cauchy_riemann (hq.cexp.mul (hs z))]
  have hd : dbar2 (fun w => exp (q w) * s w) z = exp (q z) * (dbar2 s z + z * s z) := by
    rw [dbar2,dbar2,fderiv_mul hq.cexp (hs z),hq.hasFDerivAt.cexp.fderiv]
    have eq : fderiv ℝ q z = (2:ℂ)⁻¹ •
        (z • (conjCLE : ℂ →L[ℝ] ℂ) + conjCLE z • ContinuousLinearMap.id ℝ ℂ) := by
      unfold q
      rw [fderiv_mul_const hp,fderiv_mul differentiableAt_id' conjCLE.differentiableAt,
        fderiv_id',conjCLE.fderiv]
    rw [eq]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,conjCLE_apply,map_one,conj_I]
    ring_nf
    simp only [I_sq]
    ring
  rw [hd,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]

/-- Magnetic first-order equation in symmetric gauge, in dimensionless coordinates. -/
def MagneticZero {P : Period} (B : P.Boundary) (s : ℂ → ℂ) : Prop :=
  Differentiable ℝ s ∧ (∀ z, dbar2 s z + z * s z = 0) ∧
  ∀ k w, s (w+P.vec k) = B.chi k w * s w

theorem magnetic_zero_iff {P : Period} (B : P.Boundary) (s : ℂ → ℂ) :
    MagneticZero B s ↔ ∃ f, IsLLL B f ∧ s = sectionAt f := by
  constructor
  · rintro ⟨hs,hd,hb⟩
    refine ⟨undress s,⟨fun z => (undress_cr hs z).mpr (hd z),?_⟩,(section_undress s).symm⟩
    rw [section_undress]
    exact hb
  · rintro ⟨f,⟨hf,hb⟩,rfl⟩
    refine ⟨section_diff hf,fun z => (undress_cr (section_diff hf) z).mp ?_,hb⟩
    rw [undress_section]
    exact hf z
end
end Gap.Torus.Period
