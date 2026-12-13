import Gap.Landau
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate

namespace Landau
variable {P : Period} {β : Type*} [Fintype β] (L : P.Landau β)

lemma origin_ne : sectionAt L.f 0 ≠ 0 := by
  obtain ⟨a,ha,hu,he⟩ := L.S.images 0
  have h := P.diagonal _ a ha hu he
  change |density (sectionAt L.f (coord 0)) - 1| ≤ _ at h
  intro hz
  norm_num [hz,density] at h

theorem cocycle (k l : Lattice) :
    L.B.alpha (k+l) = L.B.alpha l * phase (P.vec k) (P.vec l) * L.B.alpha k := by
  have hv : P.vec (k+l) = P.vec k + P.vec l := by
    rw [vec,vec,vec,← map_add]
    congr 1
    ext <;> simp [step,add_smul]
  have h := L.magnetic (k+l) 0
  rw [hv,← add_assoc,L.magnetic,L.magnetic,smul_smul] at h
  have hh := (smul_left_injective ℂ L.origin_ne) h
  simpa [Boundary.chi,phase] using hh.symm

theorem square_sign {M : ℕ} {hM : 32 ≤ M} (A : (square M hM).Landau β) :
    A.B.alpha (1,1) = (-1:ℂ)^M * A.B.alpha (1,0) * A.B.alpha (0,1) := by
  let Q := square M hM
  have h₁ : Q.vec (1,0) = (Q.p:ℂ) := by
    apply Complex.ext <;> simp [vec,step,coord]
  have h₂ : Q.vec (0,1) = (Q.p:ℂ) * Complex.I := by
    apply Complex.ext <;> simp [vec,step,coord]
  have hp : (Q.p:ℂ)^2 = (π:ℂ) * M := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ π*(M:ℝ)))
  have h : phase (Q.vec (0,1)) (Q.vec (1,0)) = (-1:ℂ)^M := by
    rw [h₁,h₂,phase,map_mul,Complex.conj_ofReal,Complex.conj_I,
      show (↑Q.p*Complex.I*↑Q.p - ↑Q.p*(↑Q.p * -Complex.I))/2 =
        (Q.p:ℂ)^2 * Complex.I by ring,hp,
      show (π:ℂ)*M*Complex.I = M*(π*Complex.I) by ring,
      Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have e := A.cocycle (0,1) (1,0)
  rw [show ((0,1):Lattice)+(1,0) = (1,1) by decide, h,mul_comm _ ((-1:ℂ)^M)] at e
  exact e

theorem odd_obstruction {M : ℕ} {hM : 32 ≤ M} (A : (square M hM).Landau β)
    (ho : Odd M) (hx : A.B.alpha (1,0) = 1) (hy : A.B.alpha (0,1) = 1) :
    A.B.alpha (1,1) ≠ 1 := by
  rw [A.square_sign,hx,hy,ho.neg_pow]
  norm_num
#print axioms odd_obstruction
end Landau
end
end Gap.Torus.Period
