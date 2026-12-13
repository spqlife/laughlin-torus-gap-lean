import Proof82.Analytic
namespace Gap.Laughlin.Rigidity
noncomputable section
open Complex Filter Topology Module

def ev (u v : ℂ) : centerSpace →ₗ[ℂ] ℂ × ℂ where
  toFun D := (D.val u,D.val v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma even_center (D : centerSpace) (u : ℂ) : D.val (-u) = D.val u := by
  let E : centerSpace := ⟨C,C_law⟩
  let B : centerSpace := ⟨R,R_law⟩
  have h : (ev 0 c E).1 * (ev 0 c B).2 - (ev 0 c E).2 * (ev 0 c B).1 ≠ 0 := by
    change C 0 * R c - C c * R 0 ≠ 0
    rw [R_zero,mul_zero,sub_zero]
    exact mul_ne_zero C_ne R_ne
  let L : (ℂ × ℂ) →ₗ[ℂ] centerSpace :=
    (LinearMap.fst ℂ ℂ ℂ).smulRight E + (LinearMap.snd ℂ ℂ ℂ).smulRight B
  have hs : Function.Surjective (ev 0 c ∘ₗ L) := by
    apply onto2 _ (1,0) (0,1)
    simpa [L] using h
  obtain ⟨⟨s,t⟩,hs'⟩ := hs (ev 0 c D)
  have eq : s • E + t • B = D := inj2 center_finrank.le (ev 0 c) E B h hs'
  rw [← eq]
  change s * C (-u) + t * R (-u) = s * C u + t * R u
  rw [R_even,C,C,mul_neg,jacobiTheta₂_neg_left]

def probe (u z : ℂ) := T (c+u+z) * T (c+u-z)
lemma probe_law (u : ℂ) : LevelTwo (probe u) where
  diff := (T_diff.comp (by fun_prop : Differentiable ℂ (fun z => c+u+z))).mul
    (T_diff.comp (by fun_prop : Differentiable ℂ (fun z => c+u-z)))
  hor z := by
    have h := T_h (c+u-z-1)
    rw [sub_add_cancel] at h
    rw [probe,probe,← add_assoc,T_h,← sub_sub,h.symm]
  vert z := by
    rw [probe,probe,← add_assoc,T_v,← sub_sub,T_back,mul_mul_mul_comm,← Complex.exp_add]
    congr 2
    unfold A
    ring

lemma two_zeros (D : centerSpace) (u v : ℂ) (hu : D.val u = 0) (hv : D.val v = 0)
    (hc : C u ≠ 0) (hp : T (c+u+v) ≠ 0) (hm : T (c+u-v) ≠ 0) : D = 0 := by
  have h0 : T c = 0 := by
    have hz := R_zero
    simpa [R] using hz
  apply inj2 center_finrank.le (ev u v) ⟨C,C_law⟩ ⟨probe u,probe_law u⟩
  · change C u * probe u v - C v * probe u u ≠ 0
    rw [probe,probe,add_sub_cancel_right,h0,mul_zero,mul_zero,sub_zero]
    exact mul_ne_zero hc (mul_ne_zero hp hm)
  · exact Prod.ext hu hv

lemma genR : Generic (fun z => R z ≠ 0) := generic_ne R_law.diff ⟨c,R_ne⟩
lemma genC : Generic (fun z => C z ≠ 0) := generic_ne C_law.diff ⟨0,C_ne⟩
lemma genT : Generic (fun z => T z ≠ 0) := by
  apply generic_ne T_diff
  exact ⟨c+c,left_ne_zero_of_mul R_ne⟩

/-- Recover a symmetric two-variable function from one zero slice.
The only auxiliary evaluations are at b and w = -a-2b-2s. -/
theorem pair_rigid (F : ℂ → ℂ → ℂ) (s a : ℂ) (l : List ℂ)
    (hs : ∀ x y, F x y = F y x)
    (hd : ∀ y, Differentiable ℂ (fun x => F x y))
    (ha : ∀ x, F x a = 0) (hr : row l a ≠ 0)
    (h : Generic (fun b => ∃ D : centerSpace, ∀ t,
      F t b = D.val (t+b+s) * (R (t-b)*row l t))) :
    ∀ x y, F x y = 0 := by
  let w := fun b : ℂ => -a-2*b-2*s
  have iw : Function.Injective w := by
    intro x y e
    unfold w at e
    linear_combination -e/2
  have cw : Continuous w := by unfold w; fun_prop
  let u := fun b => a+w b+s
  let v := fun b => b+w b+s
  have ih : ∀ᶠ b in 𝓝[≠] (0:ℂ), ∀ x, F x (w b) = 0 := by
    filter_upwards [h 0,generic_pull h w cw iw,
      generic_pull genR (fun b => a-b) (by fun_prop) (by intro x y e; dsimp at e; linear_combination -e),
      generic_pull genR (fun b => a-w b) (by fun_prop) (by intro x y e; apply iw; dsimp at e; linear_combination -e),
      generic_pull genR (fun b => b-w b) (by fun_prop)
        (by intro x y e; dsimp [w] at e; linear_combination e/3),
      generic_ne (row_diff l) (row_ne l) 0,
      generic_pull genC u (by unfold u; fun_prop) (by intro x y e; dsimp [u,w] at e; linear_combination -e/2),
      generic_pull genT (fun b => c+u b+v b) (by unfold u v; fun_prop)
        (by intro x y e; dsimp [u,v,w] at e; linear_combination -e/3),
      generic_pull genT (fun b => c+u b-v b) (by unfold u v; fun_prop)
        (by intro x y e; dsimp [u,v,w] at e; linear_combination -e)]
      with b hb hw h1 h2 h3 h4 h5 h6 h7
    obtain ⟨B,hB⟩ := hb
    obtain ⟨D,hD⟩ := hw
    have hz : B.val (a+b+s) = 0 := by
      apply (mul_eq_zero.mp ((hB a).symm.trans ((hs a b).trans (ha b)))).resolve_right
      exact mul_ne_zero h1 hr
    have hu : D.val (u b) = 0 := by
      apply (mul_eq_zero.mp ((hD a).symm.trans ((hs a _).trans (ha _)))).resolve_right
      exact mul_ne_zero h2 hr
    have hv : D.val (v b) = 0 := by
      have e : F b (w b) = 0 := by
        rw [hs,hB,show w b+b+s = -(a+b+s) by unfold w; ring,even_center,hz,zero_mul]
      exact (mul_eq_zero.mp ((hD b).symm.trans e)).resolve_right (mul_ne_zero h3 h4)
    have dz := two_zeros D _ _ hu hv h5 h6 h7
    intro x
    rw [hD,dz]
    exact zero_mul _
  intro x y
  have eq : (fun b => F (w b) x) = fun _ => 0 := by
    apply extend ((hd x).comp (by unfold w; fun_prop : Differentiable ℂ w)) (differentiable_const 0) (x := 0)
    filter_upwards [ih] with b hb using (hs _ _).trans (hb x)
  have e := congrFun eq ((-a-2*s-y)/2)
  dsimp only [w] at e
  rw [show -a-2*((-a-2*s-y)/2)-2*s = y by ring] at e
  exact (hs _ _).trans e
end
end Gap.Laughlin.Rigidity
