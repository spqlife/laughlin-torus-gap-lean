import Proof83.Weak
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Gap.Fock Theta
open scoped InnerProductSpace
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (S : Submodule ℂ V) (A : Module.End ℂ V)

def restrictForm : Module.End ℂ S :=
  S.orthogonalProjection.toLinearMap.comp (A.comp S.subtype)

lemma restrict_inner (x y : S) :
    ⟪y,restrictForm S A x⟫_ℂ = ⟪y.val,A x.val⟫_ℂ :=
  S.inner_orthogonalProjection_eq_of_mem_left y _

theorem weak_eq : weak S A = spectrum ℂ (restrictForm S A) := by
  ext r
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨x,hx,he⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun hv => hx (congrArg Subtype.val hv)⟩
    apply ext_inner_left ℂ
    intro y
    rw [restrict_inner,he]
    rfl
  · intro hr
    obtain ⟨x,hx⟩ := hr.exists_hasEigenvector
    refine ⟨x,fun he => hx.2 (Submodule.coe_eq_zero.mp he),fun y => ?_⟩
    rw [← restrict_inner,hx.apply_eq_smul]
    rfl

theorem weak_finite : (weak S A).Finite := by
  rw [weak_eq]
  exact Module.End.finite_spectrum _

theorem weak_full (hall : ∀ x, x ∈ S) : weak S A = spectrum ℂ A := by
  ext r
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨x,hx,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x.val)
      ⟨Module.End.mem_eigenspace_iff.mpr (ext_inner_left ℂ (fun y => he ⟨y,hall y⟩)),hx⟩
  · intro hr
    obtain ⟨x,hx⟩ := hr.exists_hasEigenvector
    exact ⟨⟨x,hall x⟩,hx.2,fun y => congrArg (fun w => ⟪y.val,w⟫_ℂ) hx.apply_eq_smul⟩

variable (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
include hs in
theorem weak_nonzero (hw : ∃ x : S, ⟪x.val,A x.val⟫_ℂ ≠ 0) :
    ∃ r ∈ weak S A, r ≠ 0 := by
  rw [weak_eq]
  have sym (x y : S) : ⟪restrictForm S A x,y⟫_ℂ = ⟪x,restrictForm S A y⟫_ℂ := by
    rw [restrict_inner,← hs,← inner_conj_symm,restrict_inner,inner_conj_symm]
  apply has_nonzero
  · obtain ⟨x,hx⟩ := hw
    exact ⟨x,fun e => hx (by rw [← restrict_inner,e,inner_zero_right])⟩
  · intro x hx
    have he := sym x (restrictForm S A x)
    rw [hx,inner_zero_right] at he
    exact inner_self_eq_zero.mp he

include hs in
omit [FiniteDimensional ℂ ↥V] in
theorem weak_positive (hp : ∀ x, 0 ≤ (⟪x,A x⟫_ℂ).re) {r : ℂ} (hr : r ∈ weak S A) :
    r.im = 0 ∧ (r = 0 ∨ 0 < r.re) := by
  obtain ⟨x,hx,he⟩ := hr
  have hh := (inner_conj_symm (𝕜 := ℂ) (A x.val) x.val).trans (hs x.val x.val)
  rw [he,inner_smul_right,map_mul,inner_conj_symm] at hh
  have hc := mul_right_cancel₀ (inner_self_ne_zero.mpr hx) hh
  have hi := Complex.conj_eq_iff_im.mp hc
  have hv := Complex.conj_eq_iff_re.mp hc
  have h := hp x.val
  rw [he,inner_smul_right,← hv,Complex.re_ofReal_mul,
    show (⟪x.val,x.val⟫_ℂ).re = ‖x.val‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h
  have hn := nonneg_of_mul_nonneg_left h (pow_pos (norm_pos_iff.mpr hx) 2)
  exact ⟨hi,hn.eq_or_lt.imp_left (fun e => by rw [← hv,← e,Complex.ofReal_zero])⟩
end

variable {M n : ℕ} {d : ℝ} (h : 32 ≤ M) (he : Even M)
lemma symmetric (x y : Whole M n) :
    ⟪restricted h he n x,y⟫_ℂ = ⟪x,restricted h he n y⟫_ℂ :=
  hamiltonian_symmetric (ρ := (square M h).rho) (model h he).U.base x.val y.val

theorem compressed_pos {r : ℂ} (hr : r ∈ compressed h he d n) :
    r.im = 0 ∧ (r = 0 ∨ 0 < r.re) :=
  weak_positive _ _ (symmetric h he) (fun x =>
    hamiltonian_positive (ρ := (square M h).rho) (model h he).U.base x.val) hr

include he in
lemma all_short (x : Whole M n) : x ∈ short h (square M h).p n := by
  intro l j z
  have hz := (((magnetic_many_iff h _ _).mpr (toWave_many h he x)).2.2 l).2.2 j z
  simpa only [Boundary.chi,Theta.boundary,one_mul,vec,step,shift] using hz

theorem full_compression (n : ℕ) :
    compressed h he (square M h).p n = spectrum ℂ (restricted h he n) :=
  weak_full _ _ (all_short h he)
end
end Gap.Torus.Period.FiniteSquare
