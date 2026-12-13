import Proof83.AllSizes

open Gap.Torus.Period Gap.Torus.Period.Kinetic Gap.Torus.Period.FiniteSquare
#print grad
#print pot
#print cov
#print lap
#print phase
#print FiniteSquare.shift
#print rule
#print FiniteSquare.state
#print side
#print Gap.Fock.Wave.Symmetric
#print many
#print avg
#print FiniteSquare.massD
#print normD
#print contactD
#print physicalNormD
#print physicalContactD
#print Theta.polarForm
#print eigen
#print energies
#print positiveRe
#check green_identity
#check least_level
#check physical_size
#check cover_iff
#check large_iff
#check uniform_gap
#check square_torus_gap

example {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    (0:ℂ) ∈ energies 2 g b ∧ ∃ e ∈ energies 2 g b, 0 < e.re :=
  ⟨zero_energy (N := 2) (by decide) hg hb,positive_energy (N := 2) (by decide) hg hb⟩

example {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    ∃ Δ, IsLeast (positiveRe 15 g b) Δ := least_positive (N := 15) (by decide) hg hb

example {g b : ℝ} (hg : 0 < g) (hb : 0 < b) (e : ℂ) :
    e ∈ energies 16 g b ↔ e ∈ Theta.magneticSpec 16 (by decide) g b :=
  large_iff 16 (by decide) hg hb e
