import Gap.Frame

namespace Gap.Fock
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexOrder
variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
  {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
  [OpensMeasurableSpace Z] {ρ μ γ : Measure Z} [IsFiniteMeasure ρ]

theorem hamiltonian_symmetric (u : C(Z, β → ℂ)) (x y : Space β (n+2)) :
    ⟪hamiltonian ρ u n x,y⟫_ℂ = ⟪x,hamiltonian ρ u n y⟫_ℂ := by
  have hi (v w : Space β (n+2)) :
      ⟪v, hamiltonian ρ u n w⟫_ℂ = ∫ z, ⟪v,vertex n (u z) w⟫_ℂ ∂ρ :=
    ((innerSL ℂ v).integral_comp_comm (vertex_int ρ u w)).symm
  rw [← inner_conj_symm, hi, hi, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp only [inner_conj_symm,vertex,LinearMap.comp_apply,
    pair_adjoint,pair_adjoint']

theorem hamiltonian_positive (u : C(Z, β → ℂ)) (x : Space β (n+2)) :
    0 ≤ (⟪x, hamiltonian ρ u n x⟫_ℂ).re := by
  change 0 ≤ test x (hamiltonian ρ u n x)
  rw [energy]
  exact integral_nonneg fun _ => sq_nonneg _

namespace Frame
variable [IsFiniteMeasure μ] [IsFiniteMeasure γ] (P : Frame β n ρ μ γ)

-- Remaining analytic assertions, written separately from the two
-- contraction identities that are proved by normal ordering.
structure Channels (x : Space β (n+5)) where
  X : ℕ → ℝ
  A : ∀ t, AuxGram t
  G : ∀ d, GensGram d
  err : ℝ
  ha : ∀ t, t < 4 → (A t).PosSemidef
  hg : ∀ d, d ≤ 30 → (G d).PosSemidef
  hx : ∀ m, 0 ≤ X m
  hx1 : X 1 = 0
  single : twice ρ (fun z w => singleTerm (P.u z) (P.u w) x) =
    ∑' m, exchange m * X m
  double : (1-1/10^9)*(P.field x).h ≤
    twice ρ (fun z w => doubleTerm (P.u z) (P.u w) x)
  disk : 1.954 * zZero G ≤ (P.field x).Q
  aux : auxValue A =
    (etaNum:ℝ)/scale*(P.field x).h + (∑' m, coeff m * X m) + fourValue G + err
  small : err ≤ (1/10^5) * (∑' m, cost m * X m)
  three : ∀ j, (P.field x).one j = mixture X j
  four : ∀ k ≤ 30, (∑ j ∈ range (k+1), (P.field x).two j (k-j)) = modeMass G k

theorem energy_eq (x : Space β (n+5)) :
    (P.field x).h = (⟪x,hamiltonian ρ P.u (n+3) x⟫_ℂ).re :=
  (energy ρ P.u x).symm

theorem quadratic_bound (x : Space β (n+5)) (C : P.Channels x) :
    0.1905 * (⟪x,hamiltonian ρ P.u (n+3) x⟫_ℂ).re + 0.00746 * (P.field x).Q ≤
    ‖hamiltonian ρ P.u (n+3) x‖^2 := by
  rw [← P.energy_eq]
  apply (P.field x).comparison _ C.err C.X C.A C.G C.ha C.hg C.hx C.hx1
    _ C.disk C.aux C.small C.three C.four
  have h := square_energy (n := n+1) ρ P.u x
  change ‖hamiltonian ρ P.u (n+3) x‖^2 = (P.field x).Q + _ + _ at h
  rw [h, C.single]
  linarith only [C.double]

-- The state need not be normalized. Positivity of its norm and λ suffices.
theorem eigenvalue (x : Space β (n+5)) (C : P.Channels x)
    (hx : x ≠ 0) (lam : ℝ) (hpos : 0 < lam)
    (eig : hamiltonian ρ P.u (n+3) x = (lam : ℂ) • x) :
    (381:ℝ)/2000 ≤ lam := by
  have h := P.quadratic_bound x C
  rw [eig,inner_smul_right,Complex.re_ofReal_mul,← RCLike.re_to_complex,
    inner_self_eq_norm_sq,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hpos,mul_pow] at h
  apply le_of_mul_le_mul_right _ (show 0 < lam*‖x‖^2 from
    mul_pos hpos (pow_pos (norm_pos_iff.mpr hx) _))
  linarith only [h,(P.field x).Q_nonneg]

#print axioms hamiltonian_symmetric
#print axioms hamiltonian_positive
#print axioms quadratic_bound
#print axioms eigenvalue
end Frame
end
end Gap.Fock
