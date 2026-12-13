import Extension.Center
import Mathlib.Analysis.Complex.Liouville

/-! Descent at fixed total coordinate. No division by J occurs here. -/
namespace Gap.Laughlin
noncomputable section
open Complex Function

lemma torus_constant {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hx : Periodic f 1) (hy : Periodic f I) (z w : ℂ) : f z = f w := by
  let box := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let pos := fun p : ℝ × ℝ => (p.1:ℂ) + p.2 * I
  have hc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  apply hd.apply_eq_apply_of_bounded _ z w
  apply (hc.image (hd.continuous.comp (by fun_prop : Continuous pos))).isBounded.subset
  rintro _ ⟨u,rfl⟩
  have mem (x : ℝ) : Int.fract x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨(Int.fract u.re,Int.fract u.im),⟨mem _,mem _⟩,?_⟩
  have p : pos (Int.fract u.re,Int.fract u.im) = u - ⌊u.re⌋ • (1:ℂ) - ⌊u.im⌋ • I := by
    simp only [pos,Int.fract,Complex.ofReal_sub,Complex.ofReal_intCast,zsmul_eq_mul]
    linear_combination Complex.re_add_im u
  rw [Function.comp_apply,p,hy.sub_zsmul_eq,hx.sub_zsmul_eq]

/-- Laws of an already extended quotient for exactly n+1 particles.
Only the coordinate and relative complex lines needed by the proof occur. -/
structure QuotientLaw (n : ℕ) (G : List ℂ → ℂ) : Prop where
  perm : ∀ {l k : List ℂ}, l.length = n+1 → l.Perm k → G l = G k
  axis : ∀ l : List ℂ, l.length = n → Differentiable ℂ (fun z => G (z::l))
  line : ∀ (l : List ℂ), l.length+1 = n → ∀ a b : ℂ,
    Differentiable ℂ (fun t : ℂ => G ((a+t)::(b-t)::l))
  hor : ∀ (l : List ℂ), l.length = n → ∀ z : ℂ, G ((z+1)::l) = G (z::l)
  vert : ∀ (l : List ℂ), l.length = n → ∀ z : ℂ,
    G ((z+I)::l) = exp (2*A (z+l.sum)) * G (z::l)

variable {n : ℕ} {G : List ℂ → ℂ}

lemma QuotientLaw.transfer (h : QuotientLaw n G) (a b : ℂ) (l : List ℂ)
    (hl : l.length+1 = n) : G (a::b::l) = G ((a+b)::0::l) := by
  have len (v : ℂ) : (v::l).length = n := hl
  have swap (u v : ℂ) : G (u::v::l) = G (v::u::l) :=
    h.perm (by simp [hl]) (List.Perm.swap _ _ _)
  let f := fun t : ℂ => G ((a+t)::(b-t)::l)
  have hx : Periodic f 1 := by
    intro t
    dsimp [f]
    rw [← add_assoc,← sub_sub,h.hor _ (len _),swap]
    have e := h.hor _ (len (a+t)) (b-t-1)
    rw [sub_add_cancel] at e
    rw [← e,swap]
  have hy : Periodic f I := by
    intro t
    dsimp [f]
    rw [← add_assoc,← sub_sub,h.vert _ (len _),swap (a+t) (b-t-I),swap (a+t) (b-t)]
    have e := h.vert _ (len (a+t)) (b-t-I)
    rw [sub_add_cancel] at e
    rw [e,List.sum_cons,List.sum_cons,show a+t+(b-t-I+l.sum) = b-t-I+(a+t+l.sum) by ring]
  simpa [f] using torus_constant (h.line l hl a b) hx hy 0 b

lemma QuotientLaw.gather (h : QuotientLaw n G) (a : ℂ) (l k : List ℂ)
    (hl : l.length + k.length = n) :
    G (a::(l++k)) = G ((a+l.sum)::(List.replicate l.length 0 ++ k)) := by
  induction l generalizing a k with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons] at hl
    rw [List.cons_append,h.transfer _ _ _ (by simp only [List.length_append]; omega)]
    have hp : (0::(l++k)).Perm (l++0::k) := List.perm_middle.symm
    rw [h.perm (by simp only [List.length_cons,List.length_append]; omega) (hp.cons (a+b)),
      ih (a+b) (0::k) (by simp only [List.length_cons]; omega),
      List.sum_cons,← add_assoc,List.length_cons,List.replicate_succ,List.cons_append]
    exact h.perm (by simp only [List.length_cons,List.length_append,List.length_replicate]; omega)
      (List.perm_middle.cons _)

def centerSlice (n : ℕ) (G : List ℂ → ℂ) (z : ℂ) := G (z :: List.replicate n 0)

lemma QuotientLaw.level (h : QuotientLaw n G) : LevelTwo (centerSlice n G) where
  diff := h.axis _ (List.length_replicate ..)
  hor := h.hor _ (List.length_replicate ..)
  vert z := by
    simpa [centerSlice,List.sum_replicate] using h.vert (List.replicate n 0) (by simp) z

theorem QuotientLaw.factor (h : QuotientLaw n G) (l : List ℂ) (hl : l.length = n+1) :
    G l = centerSlice n G l.sum := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    have e : l.length = n := Nat.succ.inj hl
    simpa [centerSlice,e] using h.gather a l [] (by simp [e])

theorem unique_center (h : QuotientLaw n G) :
    ∃! D : centerSpace, ∀ l : List ℂ, l.length = n+1 → G l = D.val l.sum := by
  refine ⟨⟨centerSlice n G,h.level⟩,h.factor,?_⟩
  intro D hD
  apply Subtype.ext
  funext z
  simpa [centerSlice,List.sum_replicate] using (hD (z :: List.replicate n 0) (by simp)).symm

theorem quotient_zero (h : QuotientLaw n G) (h0 : coeff (centerSlice n G) 0 = 0)
    (h1 : coeff (centerSlice n G) 1 = 0) : ∀ l : List ℂ, l.length = n+1 → G l = 0 := by
  intro l hl
  rw [h.factor l hl,center_zero h.level h0 h1]
  rfl
end
end Gap.Laughlin
