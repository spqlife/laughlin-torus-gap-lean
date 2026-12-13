import Gap.Spectrum

/-! Restrict the integrated Hamiltonian to exact particle number. -/
namespace Gap.Fock
noncomputable section
open Finset MeasureTheory
variable (β : Type*) [Fintype β]

def sector (n k : ℕ) : Submodule ℂ (Space β n) where
  carrier := {x | ∀ v : Config β n, (∑ i, v.val i) ≠ k → x v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy v hv
    rw [PiLp.add_apply,hx v hv,hy v hv,add_zero]
  smul_mem' := by
    intro a x hx v hv
    rw [PiLp.smul_apply,hx v hv,smul_zero]

variable {β} [DecidableEq β] {n k : ℕ}

lemma count_inc (i : β) (v : Config β n) :
    (∑ l, (inc i v).val l) = (∑ l, v.val l)+1 := by
  simp [inc,sum_add_distrib]

lemma lower_sector (i : β) {x : Space β (n+1)} (h : x ∈ sector β (n+1) (k+1)) :
    lower n i x ∈ sector β n k := by
  intro v hv
  rw [lower_eval, h (inc i v) (by rw [count_inc]; omega), mul_zero]

lemma raise_sector (i : β) {x : Space β n} (h : x ∈ sector β n k) :
    raise n i x ∈ sector β (n+1) (k+1) := by
  intro v hv
  rw [raise_eval]
  split
  next hp =>
    have e := count_inc i (dec i v hp)
    rw [inc_dec] at e
    rw [h _ (by omega), mul_zero]
  next => rfl

lemma ann_sector (z : β → ℂ) {x : Space β (n+1)} (h : x ∈ sector β (n+1) (k+1)) :
    annihilate n z x ∈ sector β n k := by
  rw [annihilate_eval]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (lower_sector i h)

lemma create_sector (z : β → ℂ) {x : Space β n} (h : x ∈ sector β n k) :
    create n z x ∈ sector β (n+1) (k+1) := by
  rw [create_eval]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (raise_sector i h)

theorem vertex_sector (z : β → ℂ) (x : Space β (n+2)) (h : x ∈ sector β (n+2) (k+2)) :
    vertex n z x ∈ sector β (n+2) (k+2) :=
  create_sector z (create_sector z (ann_sector z (ann_sector z h)))

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ] (u : C(Z, β → ℂ))

theorem preserves_number (x : Space β (n+2)) (h : x ∈ sector β (n+2) (k+2)) :
    hamiltonian ρ u n x ∈ sector β (n+2) (k+2) := by
  intro v hv
  let ev : Space β (n+2) →L[ℂ] ℂ := PiLp.proj 2 (fun _ => ℂ) v
  change ev (∫ z, vertex n (u z) x ∂ρ) = 0
  rw [← ev.integral_comp_comm (vertex_int ρ u x)]
  have hz (z : Z) : ev (vertex n (u z) x) = 0 := vertex_sector (u z) x h v hv
  simp only [hz,integral_zero]

def fixedHamiltonian (n k : ℕ) :
    sector β (n+2) (k+2) →ₗ[ℂ] sector β (n+2) (k+2) :=
  (hamiltonian ρ u n).restrict (preserves_number ρ u)

variable {ρ} {μ γ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure γ]
variable (P : Frame β n ρ μ γ)

-- For an actual nonzero eigenvector of the restriction, only the analytical
-- frame and channel data remain to be constructed. k+2 is the particle count.
theorem fixed_gap (x : sector β (n+5) (k+2)) (hx : x ≠ 0)
    (lam : ℝ) (hl : 0 < lam)
    (eig : fixedHamiltonian ρ P.u (n+3) k x = (lam : ℂ) • x)
    (C : P.Channels x.val) : (381:ℝ)/2000 ≤ lam := by
  apply P.eigenvalue x.val C (fun h => hx (Submodule.coe_eq_zero.mp h)) lam hl
  exact congrArg Subtype.val eig

#print axioms preserves_number
#print axioms fixed_gap
end
end Gap.Fock
