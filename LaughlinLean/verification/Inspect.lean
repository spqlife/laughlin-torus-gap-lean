import Gap.HalfFilling
open Gap Gap.Fock Gap.Torus Gap.Torus.Period
#print Theta.halfFilling
#print Theta.contact
#print fixedHamiltonian
#print Theta.model
#print Theta.f
#print Theta.arg
#print Theta.center
#print Theta.c
#print rho
#print vertex
#check Theta.half_filling_gap
#check Theta.spectrum_gap
#check Landau.fixed_landau_gap
#print axioms Theta.half_filling_gap
example (z : ℂ) (hz : z ∈ spectrum ℂ (Theta.halfFilling 16 (by decide))) :
    z.im = 0 ∧ (z = 0 ∨ (381:ℝ)/2000 ≤ z.re) :=
  Theta.half_filling_gap 16 (by decide) hz
example (z : ℂ) (hz : z ∈ spectrum ℂ (Theta.halfFilling 17 (by decide))) (h0 : z ≠ 0)
    (hs : z.re < 0.1905) : False := by
  have h := ((Theta.half_filling_gap 17 (by decide) hz).2.resolve_left h0)
  linarith
