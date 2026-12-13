import Proof83.Bottom
import Proof82.FinitePrefix
namespace Gap.Torus.Period.FiniteSquare
noncomputable section
open Real MeasureTheory Kinetic Gap.Fock
local notation "ii" => Complex.I

/-- Side in the z-plane, for the actual particle number N. -/
def side (N : ℕ) := √(π * (2*N))
def shift (d : ℝ) (j : Lattice) : ℂ := coord (j.1 • d, j.2 • d)
def rule (d : ℝ) (f : ℂ → ℂ) := ∀ j z, f (z + shift d j) = phase z (shift d j) * f z
def state (d : ℝ) (f : ℂ → ℂ) :=
  ContDiff ℝ 2 f ∧ rule d f ∧ ∀ z, lap f z = 2 * f z
def many (d : ℝ) (m : ℕ) (F : List ℂ → ℂ) :=
  (∀ l, l.length ≠ m → F l = 0) ∧ Wave.Symmetric F ∧ ∀ l, state d (fun z => F (z::l))

def avg (d : ℝ) (f : ℂ → ℝ) : ℝ :=
  π⁻¹ * ∫ x : ℝ in (0:ℝ)..d, ∫ y : ℝ in (0:ℝ)..d, f (x+y*ii)
def massD (d : ℝ) : ℕ → (List ℂ → ℂ) → ℝ
  | 0, F => ‖F []‖^2
  | n+1, F => avg d (fun z => massD d n (fun l => F (z::l)))

def normD (d : ℝ) (m : ℕ) (F : List ℂ → ℂ) := massD d m F
def contactD (d : ℝ) (n : ℕ) (F : List ℂ → ℂ) :=
  (((n:ℝ)+2)*(n+1)/2) * avg d (fun z => massD d n (fun l => F (z::z::l)))

/-- Physical areas in z coordinates. There are n+2 area elements in
the norm and n+1 after restricting to the contact diagonal. -/
def physicalNormD (d b : ℝ) (m : ℕ) (F : List ℂ → ℂ) := unitArea b ^ m * normD d m F
def physicalContactD (d g b : ℝ) (n : ℕ) (F : List ℂ → ℂ) :=
  (g * unitArea b ^ (n+1)) * contactD d n F

def eigen (d : ℝ) (n : ℕ) (g b : ℝ) (e : ℂ) : Prop :=
  ∃ F, many d (n+2) F ∧ F ≠ 0 ∧ ∀ G, many d (n+2) G →
    Theta.polarForm (physicalContactD d g b n) G F =
      e * Theta.polarForm (physicalNormD d b (n+2)) G F

def energies (N : ℕ) (g b : ℝ) : Set ℂ :=
  {e | eigen (side N) (N-2) g b e}

lemma physical_size (N : ℕ) (b : ℝ) :
    (√2*b*side N)^2 = 4*π*N*b^2 := by
  rw [side,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  ring

lemma shiftX (d : ℝ) : shift d (1,0) = (d:ℂ) := by
  simp [shift,coord,Complex.equivRealProdCLM_symm_apply]
lemma shiftY (d : ℝ) : shift d (0,1) = (d:ℂ)*ii := by
  simp [shift,coord,Complex.equivRealProdCLM_symm_apply]

lemma periods {d : ℝ} {f : ℂ → ℝ} {P : Period} {k : ℕ}
    (hp : P.p = k*d) (hf : Continuous f)
    (hr : ∀ j z, f (z + shift d j) = f z) :
    (∫ t, f (P.posC t) ∂P.rho) = (k:ℝ)^2 * avg d f := by
  have step {g : ℝ → ℝ} (hg : Continuous g) (ht : Function.Periodic g d) :
      (∫ x in P.a..P.a+P.p, g x) = (k:ℝ) * ∫ x in (0:ℝ)..d, g x := by
    have h := ht.intervalIntegral_add_zsmul_eq (k:ℤ) P.a (fun a b => hg.intervalIntegrable a b)
    rw [ht.intervalIntegral_add_eq P.a 0,zero_add,zsmul_eq_mul,zsmul_eq_mul] at h
    simpa only [hp,Int.cast_natCast] using h
  let g := fun x y : ℝ => f (x+y*ii)
  have cy (x : ℝ) : Continuous (g x) := hf.comp (by fun_prop : Continuous fun y : ℝ => (x:ℂ)+y*ii)
  have hy (x : ℝ) : Function.Periodic (g x) d := by
    intro y
    dsimp only [g]
    rw [Complex.ofReal_add,add_mul,← add_assoc,← shiftY d,hr]
  have cx : Continuous (fun x => ∫ y in (0:ℝ)..d, g x y) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1:ℂ)+p.2*ii)
  have hx : Function.Periodic (fun x => ∫ y in (0:ℝ)..d, g x y) d := by
    intro x
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [g]
    rw [Complex.ofReal_add,add_right_comm,← shiftX d,hr]
  have eq : (∫ t, f (P.posC t) ∂P.rho) =
      π⁻¹ * ∫ x in P.a..P.a+P.p, ∫ y in P.a..P.a+P.p, g x y := by
    have hc := hf.comp coord.continuous
    have h := P.cell_integral hc
    have hi := P.box_integrable hc
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ hi,smul_eq_mul] at h
    have hle : P.a ≤ P.a+P.p := le_add_of_nonneg_right P.pos.le
    simp only [intervalIntegral.integral_of_le hle]
    simpa only [g,posC,Function.comp_apply,coord,Complex.equivRealProdCLM_symm_apply,I] using h
  rw [eq]
  simp_rw [fun x => step (cy x) (hy x)]
  rw [intervalIntegral.integral_const_mul,step cx hx,avg]
  unfold g
  ring

lemma avg_smul (d c : ℝ) (f : ℂ → ℝ) :
    avg d (fun z => c * f z) = c * avg d f := by
  simp only [avg,intervalIntegral.integral_const_mul]
  ring

variable {d : ℝ} {n : ℕ} {F : List ℂ → ℂ}

lemma many.tail (hf : many d (n+1) F) (a : ℂ) : many d n (fun l => F (a::l)) := by
  refine ⟨fun l h => hf.1 _ (by simpa),fun {_ _} p => hf.2.1 (p.cons a),fun l => ?_⟩
  rw [show (fun z => F (a::z::l)) = fun z => F (z::a::l) from
    funext fun _ => hf.2.1 (List.Perm.swap ..)]
  exact hf.2.2 _

lemma many.translate (hf : many d n F) (l : List ℂ) (j : Lattice) (z : ℂ) :
    F ((z+shift d j)::l) = phase z (shift d j) * F (z::l) := (hf.2.2 l).2.1 j z

lemma many.twice (hf : many d n F) (l : List ℂ) (j : Lattice) (z : ℂ) :
    F ((z+shift d j)::(z+shift d j)::l) = phase z (shift d j)^2 * F (z::z::l) := by
  rw [hf.translate,hf.2.1 (List.Perm.swap (z+shift d j) z l),hf.translate,pow_two,mul_assoc]

lemma rule_cover {k : ℕ} {P : Period} (hp : P.p = k*d) (j : Lattice) :
    shift d (k • j) = P.vec j := by
  unfold shift vec step
  congr 1
  ext <;> simp [hp,nsmul_eq_mul,zsmul_eq_mul] <;> ring

variable {M : ℕ} (h : 32 ≤ M)
def deck (d : ℝ) (F : List ℂ → ℂ) := ∀ l, rule d (fun z => F (z::l))

lemma many_iff {k : ℕ} (hp : (square M h).p = k*d) :
    many d n F ↔ Theta.MagneticMany h n F ∧ deck d F := by
  constructor
  · intro hf
    refine ⟨⟨hf.1,hf.2.1,fun l => solves_two_iff.mp ⟨(hf.2.2 l).1,?_,(hf.2.2 l).2.2⟩⟩,
      fun l => (hf.2.2 l).2.1⟩
    intro j z
    simp only [Boundary.chi,Theta.boundary,one_mul,← rule_cover hp]
    exact hf.translate _ _ _
  · rintro ⟨hg,hd⟩
    exact ⟨hg.1,hg.2.1,fun l => ⟨(solves_two_iff.mpr (hg.2.2 l)).1,hd l,
      (solves_two_iff.mpr (hg.2.2 l)).2.2⟩⟩

end
end Gap.Torus.Period.FiniteSquare
