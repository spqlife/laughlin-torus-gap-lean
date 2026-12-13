import Gap.AnnihilationSeries
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def Series (v : ℕ → E) (f : ℂ → E) := ∀ t : ℂ, HasSum (fun i => t^i • v i) (f t)

lemma Series.unique [FiniteDimensional ℂ E] {v w : ℕ → E} {f : ℂ → E}
    (hv : Series v f) (hw : Series w f) : v = w := by
  have he (u) (hu : Series u f) (i) : extract (fun θ => f (orbit 1 θ)) i = u i := by
    refine extract_sum _ _ (fun θ => ?_) i
    simpa only [orbit_pow,Complex.ofReal_one,one_pow,mul_one] using hu (orbit 1 θ)
  exact funext fun i => (he v hv i).symm.trans (he w hw i)

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
lemma Series.ann {a : ℕ → β → ℂ} {u : ℂ → β → ℂ} {b : ℕ → Space β (n+1)}
    {y : ℂ → Space β (n+1)} (ha : Series a u) (hb : Series b y) :
    Series (fun T => ∑ i ∈ range (T+1), annihilate n (a i) (b (T-i)))
      (fun d => annihilate n (u d) (y d)) := by
  intro t
  refine (collect (ann_product (ha t) (hb t))).congr_fun fun T => ?_
  rw [smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ann_scalar,map_smul,smul_smul,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma Series.endAnn {a : ℕ → β → ℂ} {u : ℂ → β → ℂ}
    (ha : Series a u) (x : Space β (n+1)) :
    Series (fun i => annihilate n (a i) x) (fun d => annihilate n (u d) x) := by
  intro t
  have h := (ha t).map (annLine x) (annLine x).continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul] at h
  exact h

def quad (x : Space β (n+5)) (a b c d : β → ℂ) :=
  annihilate (n+1) a (annihilate (n+2) b (annihilate (n+3) c (annihilate (n+4) d x)))

lemma swap₁ (x : Space β (n+5)) (a b c d : β → ℂ) :
    quad x a b c d = quad x b a c d := mixed_comm _ _ _
lemma swap₂ (x : Space β (n+5)) (a b c d : β → ℂ) :
    quad x a b c d = quad x a c b d := by unfold quad; rw [mixed_comm c b]
lemma swap₃ (x : Space β (n+5)) (a b c d : β → ℂ) :
    quad x a b c d = quad x a b d c := by unfold quad; rw [mixed_comm d c]
lemma quad_smul (x : Space β (n+5)) (a b c d : β → ℂ) (A B C D : ℂ) :
    quad x (A • a) (B • b) (C • c) (D • d) =
      (A*B*C*D) • quad x a b c d := by
  simp only [quad,ann_scalar,map_smul,smul_smul,mul_assoc]
  congr 1
  ring

def sum4 {F : Type*} [AddCommMonoid F] (T : ℕ) (f : ℕ → ℕ → ℕ → ℕ → F) :=
  ∑ i ∈ range (T+1), ∑ j ∈ range (T-i+1), ∑ k ∈ range (T-i-j+1), f i j k (T-i-j-k)

def homogeneous (x : Space β (n+5)) (v : ℕ → β → ℂ) (a b c d : ℂ) (T) :=
  sum4 T fun i j k l => (a^i*b^j*c^k*d^l) • quad x (v i) (v j) (v k) (v l)

lemma quad_series (x : Space β (n+5)) {f : ℂ → β → ℂ} (hf : Differentiable ℂ f) (a b c d) :
    Series (homogeneous x (taylor f) a b c d)
      (fun t => quad x (f (a*t)) (f (b*t)) (f (c*t)) (f (d*t))) := by
  have h (z : ℂ) : Series (fun j => z^j • taylor f j) (fun t => f (z*t)) := by
    intro t
    simpa only [mul_pow,mul_smul,smul_comm (t^_)] using taylor_sum hf (z*t)
  have he := (h a).ann ((h b).ann ((h c).ann ((h d).endAnn (n := n+4) x)))
  simp only [map_sum] at he
  unfold homogeneous sum4
  simp only [← quad_smul]
  exact he
#print axioms quad_series
end SymFour
end
end Gap.Torus.Period
