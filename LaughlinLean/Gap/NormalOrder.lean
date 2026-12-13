import Gap.AuxWeights
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
open scoped InnerProductSpace
open SymFour
variable {P : Period} {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

def raised (u : C(P.Cell, β → ℂ)) (v : C(P.Cell,Space β n)) : C(P.Cell,Space β (n+1)) :=
  ⟨fun z => create n (u z) (v z),cont_create u.continuous v.continuous⟩
def lowered (u : C(P.Cell, β → ℂ)) (v : C(P.Cell,Space β (n+1))) : C(P.Cell,Space β n) :=
  ⟨fun z => annihilate n (u z) (v z),cont_ann u.continuous v.continuous⟩

lemma order_gram (u v : C(P.Cell, β → ℂ)) (a b : C(P.Cell,Space β (n+1)))
    (c : C(P.Cell,ℂ)) (d : ℝ) (he : ∀ z, kernel (u z) (v z) = d + c z) :
    dotR (raised u a) (raised v b) = dotR (lowered v a) (lowered u b) +
      d * dotR a b + Commutator.defect P.rho c a b := by
  let f := fun z => ⟪lowered v a z,lowered u b z⟫_ℂ
  let g := fun z => (d:ℂ) * ⟪a z,b z⟫_ℂ
  let h := fun z => ⟪a z,c z • b z⟫_ℂ
  have hf : Integrable f P.rho := ip_int _ _
  have hg : Integrable g P.rho := (ip_int a b).const_mul _
  have hh : Integrable h P.rho :=
    cint _ (a.continuous.inner (𝕜 := ℂ) (c.continuous.smul b.continuous))
  have eq : ip (raised u a) (raised v b) = (∫ z, f z + g z + h z ∂P.rho) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [raised,lowered,ContinuousMap.coe_mk,f,g,h]
    rw [mixed_adjoint,mixed_ccr,inner_add_right,mixed_adjoint',he,inner_smul_right,inner_smul_right,add_mul,add_assoc]
  rw [dotR,eq,integral_add (show Integrable (fun z => f z + g z) P.rho from hf.add hg) hh,integral_add hf hg,Complex.add_re,Complex.add_re,
    show (∫ z, h z ∂P.rho).re = _ from (integral_re hh).symm]
  simp only [g,integral_const_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

lemma defect_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : C(P.Cell,E)) (c : C(P.Cell,ℂ)) (a b : ℝ) :
    Commutator.defect P.rho c ((a:ℂ) • u) ((b:ℂ) • v) =
      a*b*Commutator.defect P.rho c u v := by
  rw [Commutator.defect,Commutator.defect,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_comm (c z)]
  simp only [test_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,zero_mul,sub_zero,mul_assoc]
  ring

namespace Landau
variable (L : P.Landau β) (x : Space β (n+5))

def auxVec (t : ℕ) (a : Index) :=
  (wt t a:ℂ) • raised (L.S.jet a.i) (L.piece x a.p a.j)
def errVec (a b : Index) :=
  Commutator.defect P.rho (deltaJet L.S a.i b.i) (triple L.S x a.p a.j) (triple L.S x b.p b.j)
lemma piece_sc (p j) : L.piece x p j = (sc p j:ℂ) • triple L.S x p j := by
  simp only [piece,sc,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv]
lemma lower_piece (p j k) : lowered (L.S.jet k) (L.piece x p j) =
    (weightRoot k:ℂ) • L.piece4 x p j k := by
  rw [piece4,smul_inv_smul₀ (root_ne _)]
  rfl

lemma ordered (t) (a b : Index) :
    dotR (L.auxVec x t a) (L.auxVec x t b) =
      wt t a * wt t b * ((weightRoot b.i * weightRoot a.i) *
        dotR (L.piece4 x a.p a.j b.i) (L.piece4 x b.p b.j a.i) +
        (if b.i = a.i then 1 else 0) * dotR (L.piece x a.p a.j) (L.piece x b.p b.j) +
        sc a.p a.j * sc b.p b.j * L.errVec x a b) := by
  have he (z) : kernel (L.S.jet a.i z) (L.S.jet b.i z) =
      ((if b.i = a.i then 1 else 0:ℝ):ℂ) + deltaJet L.S a.i b.i z := by
    by_cases h : b.i = a.i
    · simp [deltaJet,h]
    simp [deltaJet,h,Ne.symm h]
  rw [auxVec,auxVec,dotR_smul,order_gram _ _ _ _ _ _ he,lower_piece,lower_piece,dotR_smul,
    piece_sc,piece_sc,defect_scale]
  rfl
#print axioms ordered
end Landau
end
end Gap.Torus.Period
