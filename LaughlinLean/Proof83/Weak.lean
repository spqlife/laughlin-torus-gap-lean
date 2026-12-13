import Proof83.Tile
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Real Gap.Fock Theta
open scoped InnerProductSpace
set_option maxHeartbeats 200000
variable {M n k : ℕ} {d g b : ℝ} (h : 32 ≤ M) (he : Even M)

abbrev Whole (M n : ℕ) := sector (Fin M) (n+2) (n+2)

def short (d : ℝ) (n : ℕ) : Submodule ℂ (Whole M n) where
  carrier := {x | deck d (toWave h (n+2) x)}
  zero_mem' := by intro l j z; simp
  add_mem' := by
    intro x y hx hy l j z
    simp only [map_add,Pi.add_apply,mul_add]
    rw [show toWave h (n+2) x ((z+shift d j)::l) = _ from hx l j z,
      show toWave h (n+2) y ((z+shift d j)::l) = _ from hy l j z]
  smul_mem' := by
    intro a x hx l j z
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    rw [show toWave h (n+2) x ((z+shift d j)::l) = _ from hx l j z,mul_left_comm]

def weak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : Submodule ℂ E}
    (S : Submodule ℂ V) (A : Module.End ℂ V) : Set ℂ :=
  {r | ∃ x : S, x.val ≠ 0 ∧ ∀ y : S, ⟪y.val,A x.val⟫_ℂ = ⟪y.val,r • x.val⟫_ℂ}

def compressed (d : ℝ) (n : ℕ) : Set ℂ :=
  weak (short h d n) (restricted h he n)

include he in
lemma unit_inj (m : ℕ) : Function.Injective (toWave h m) := by
  intro x y e
  have ev : Even M := by
    exact he
  exact ((unitary_iff h ev _).mp (toWave_many h ev y)).unique e rfl

lemma polar_on_subspace (V : Submodule ℂ (Whole M n)) (q r : (List ℂ → ℂ) → ℝ) (a : ℝ)
    (hqr : ∀ x : V, q (toWave h _ x.val) = a * r (toWave h _ x.val)) (x y : V) :
    polarForm q (toWave h _ y.val) (toWave h _ x.val) =
      (a:ℂ) * polarForm r (toWave h _ y.val) (toWave h _ x.val) := by
  have h0 (z) (hz : z ∈ V) := hqr ⟨z,hz⟩
  have h1 := h0 _ (V.add_mem y.property x.property)
  have h2 := h0 _ (V.sub_mem y.property x.property)
  have h3 := h0 _ (V.add_mem y.property (V.smul_mem Complex.I x.property))
  have h4 := h0 _ (V.sub_mem y.property (V.smul_mem Complex.I x.property))
  simp only [polarForm,← map_smul,← map_add,← map_sub,h1,h2,h3,h4,Complex.ofReal_mul]
  ring

variable (hp : (square M h).p = k*d)
include he hp

theorem short_many (x : short h d n) : many d (n+2) (toWave h _ x.val) :=
  (many_iff h hp).mpr ⟨(magnetic_many_iff h _ _).mpr (toWave_many h he _),x.property⟩

lemma short_onto {F} (hf : many d (n+2) F) : ∃ x : short h d n, toWave h _ x.val = F := by
  obtain ⟨x,rfl,_⟩ := on_cover h he hp hf
  exact ⟨⟨x,((many_iff h hp).mp hf).2⟩,rfl⟩

lemma pull (hk : 0 < k) (hg : 0 < g) (hb : 0 < b) (e : ℂ) (x y : short h d n) :
    polarForm (physicalContactD d g b n) (toWave h _ y.val) (toWave h _ x.val) =
      e * polarForm (physicalNormD d b (n+2)) (toWave h _ y.val) (toWave h _ x.val)
    ↔ ⟪y.val,restricted h he n x.val⟫_ℂ =
      ⟪y.val,(((2 * (unitArea b / (k:ℝ)^2) / g : ℝ):ℂ) * e) • x.val⟫_ℂ := by
  let a := unitArea b / (k:ℝ)^2
  have ha : 0 < a := div_pos (unitArea_pos hb) (by positivity)
  have hq (t : short h d n) : physicalContactD d g b n (toWave h _ t.val) =
      (g*a^(n+1)) * unorderedForm h n (toWave h _ t.val) := by
    rw [physicalContactD,tile_contact h he hp (short_many h he hp t)]
    unfold a
    rw [div_pow]
    field_simp
    ring
  have hr (t : short h d n) : physicalNormD d b (n+2) (toWave h _ t.val) =
      a^(n+2) * normForm h (n+2) (toWave h _ t.val) := by
    rw [physicalNormD,tile_norm h he hp (short_many h he hp t)]
    unfold a
    rw [div_pow]
    field_simp
    ring
  rw [polar_on_subspace h _ _ _ _ hq,polar_on_subspace h _ _ _ _ hr,
    inner_smul_right (𝕜 := ℂ) y.val x.val (((2*a/g:ℝ):ℂ)*e),
    contact_matrix h he y.val x.val,← norm_polar h he y.val x.val]
  change _ ↔ _ = (((2*a/g:ℝ):ℂ)*e) * _
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat]
  exact cancel_area _ _ (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr hg.ne') n _ _ _

theorem compressed_iff (hk : 0 < k) (hg : 0 < g) (hb : 0 < b) (e : ℂ) :
    eigen d n g b e ↔ ((2 * (unitArea b / (k:ℝ)^2) / g : ℝ):ℂ) * e ∈
      compressed h he d n := by
  constructor
  · rintro ⟨F,hF,hne,hw⟩
    obtain ⟨x,rfl⟩ := short_onto h he hp hF
    refine ⟨x,fun hx => hne (by rw [hx,map_zero]),?_⟩
    exact fun y => (pull h he hp hk hg hb e x y).mp (hw _ (short_many h he hp y))
  · rintro ⟨x,hx,heq⟩
    refine ⟨_,short_many h he hp x,?_,?_⟩
    · intro h0
      exact hx (unit_inj h he _ (h0.trans (map_zero _).symm))
    · intro G hG
      obtain ⟨y,rfl⟩ := short_onto h he hp hG
      exact (pull h he hp hk hg hb e x y).mpr (heq y)
end
end Gap.Torus.Period.FiniteSquare
