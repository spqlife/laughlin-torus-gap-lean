import Extension.States
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace Gap.Torus.Period.Theta
noncomputable section
open Gap.Fock Real MeasureTheory Finset
open scoped InnerProductSpace
variable {M n : ℕ} (h : 32 ≤ M) (he : Even M)

theorem on_cell : Wave.ON (square M h).rho (model h he).U.base := orthonormal_cell h he

theorem norm_identity (x : sector (Fin M) n n) :
    Wave.mass (square M h).rho n (Wave.psi (model h he).U.base x.val) = ‖x.val‖^2 :=
  Wave.isometry _ _ (on_cell h he) _ x.property

theorem pair_identity (x : sector (Fin M) (n+2) (n+2)) :
    (⟪x,restricted h he n x⟫_ℂ).re =
      ((n:ℝ)+2)*(n+1) * ∫ z, Wave.mass (square M h).rho n
        (fun l => Wave.psi (model h he).U.base x.val (z::z::l)) ∂(square M h).rho :=
  Wave.contact_form _ _ (on_cell h he) _ x.property

theorem positive_witness (n : ℕ) :
    ∃ x, restricted h he n x ≠ 0 := by
  let i : Fin M := ⟨0,mpos h⟩
  let G := fun l : List ℂ => (l.map fun z => orbit h z i).prod
  let F := fun l : List ℂ => if l.length = n+2 then G l else 0
  have hs : Wave.Symmetric F := by
    intro l k hl
    have hg : G l = G k := (hl.map _).prod_eq
    simp only [F,hl.length_eq,hg]
  have hf : Wave.Slices (orbit h) F := by
    intro l
    by_cases hlen : l.length+1 = n+2
    · refine ⟨Pi.single i (G l),fun z => ?_⟩
      simp [Pi.single_apply,F,G,hlen]
    · exact ⟨0,fun z => by simp only [F,List.length_cons,if_neg hlen,Pi.zero_apply,mul_zero,sum_const_zero]⟩
  have ht := Wave.slices_tensor (n := n+2) _ (sampled h) (fun l hl => by simp [F,hl]) hs hf
  obtain ⟨x,hx,ex⟩ := Wave.onto_amp (independent h) ht hs
  refine ⟨⟨x,hx⟩,fun hz => ?_⟩
  have hz' := (kernel_iff_collision h he _).mp hz 0 (List.replicate n 0)
  have ht' := (ex (0::0::List.replicate n 0)).symm.trans hz'
  have hne := origin_ne h i
  simp [F,G,orbit,List.prod_replicate,hne] at ht'

lemma has_nonzero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (H : V →ₗ[ℂ] V) (hp : ∃ x, H x ≠ 0)
    (hs : ∀ x, H (H x) = 0 → H x = 0) :
    ∃ z : ℂ, z ∈ spectrum ℂ H ∧ z ≠ 0 := by
  obtain ⟨x,hx⟩ := hp
  haveI : Nontrivial (LinearMap.range H) :=
    Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨H x,⟨x,rfl⟩,hx⟩)
  let T : Module.End ℂ (LinearMap.range H) := H.rangeRestrict.comp (LinearMap.range H).subtype
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he : H v.val = z • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hn : v.val ≠ 0 := fun e => hv.2 (Submodule.coe_eq_zero.mp e)
  have hev : Module.End.HasEigenvector H z v.val := ⟨Module.End.mem_eigenspace_iff.mpr he,hn⟩
  refine ⟨z,(Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum,fun e => ?_⟩
  rw [e,zero_smul] at he
  obtain ⟨w,hw⟩ := v.property
  rw [← hw] at he hn
  exact hn (hs w he)

theorem positive_spectrum (n : ℕ) : ∃ z : ℂ, z ∈ spectrum ℂ (restricted h he n) ∧ z ≠ 0 := by
  refine has_nonzero (restricted h he n) (positive_witness h he n) ?_
  intro x hx
  let H := hamiltonian (square M h).rho (model h he).U.base n
  have hh : H (H x.val) = 0 := congrArg Subtype.val hx
  have ht : ⟪H x.val,H x.val⟫_ℂ = ⟪x.val,H (H x.val)⟫_ℂ :=
    hamiltonian_symmetric (ρ := (square M h).rho) (model h he).U.base x.val (H x.val)
  rw [hh,inner_zero_right] at ht
  exact Submodule.coe_eq_zero.mp (inner_self_eq_zero.mp ht)

theorem half_kernel_lower (N : ℕ) (hn : 16 ≤ N) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (halfFilling N hn)) :=
  two_states (n := N-2) (M := 2*N) (by omega) (even_two_mul N) (by omega)

theorem half_ground_gap (N : ℕ) (hn : 16 ≤ N) :
    (0:ℂ) ∈ spectrum ℂ (halfFilling N hn) ∧
    2 ≤ Module.finrank ℂ (LinearMap.ker (halfFilling N hn)) ∧
    (∃ z : ℂ, z ∈ spectrum ℂ (halfFilling N hn) ∧ (381:ℝ)/2000 ≤ z.re) ∧
    ∀ z : ℂ, z ∈ spectrum ℂ (halfFilling N hn) →
      z.im = 0 ∧ (z = 0 ∨ (381:ℝ)/2000 ≤ z.re) := by
  have hk := half_kernel_lower N hn
  refine ⟨?_,hk,?_,fun _ hz => half_filling_gap N hn hz⟩
  · apply Module.End.hasEigenvalue_iff_mem_spectrum.mp
    change Module.End.eigenspace (halfFilling N hn) 0 ≠ ⊥
    rw [Module.End.eigenspace_zero]
    intro e
    rw [e] at hk
    simp at hk
  · obtain ⟨z,hz,hne⟩ := positive_spectrum (M := 2*N) (by omega) (even_two_mul N) (N-2)
    exact ⟨z,hz,((half_filling_gap N hn hz).2.resolve_left hne)⟩

end
end Gap.Torus.Period.Theta
