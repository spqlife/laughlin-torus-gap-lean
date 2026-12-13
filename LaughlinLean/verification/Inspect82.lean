import Proof82.FinitePrefix
open Gap.Laughlin Gap.Laughlin.Rigidity Gap.Torus.Period Gap.Torus.Period.Theta
#print Admissible
#check factor
#check amp_factor
#print HasRegularQuotients
#check regular_quotients
#check half_kernel_eq_two
#check half_exact_ground_gap
#print Many
#print physicalArea
#print physicalContact
#print PhysicalEigen
#check physical_spectrum_iff
#check physical_wave_gap

example : Module.finrank ℂ (LinearMap.ker (halfFilling 16 (by decide))) = 2 :=
  half_kernel_eq_two 16 (by decide)

example {e : ℂ} (h : PhysicalEigen (M := 32) (by decide) 14 1 1 e) (hne : e ≠ 0) :
    (381:ℝ)/(8000*Real.pi) ≤ e.re := by
  simpa using ((physical_wave_gap 16 (by decide) (by norm_num) (by norm_num) h).2.resolve_left hne)

#print dbar2
#print MagneticZero
#print MagneticMany
#print MagneticEigen
#print magneticSpec
#check magnetic_zero_iff
#check magnetic_spectrum_iff
#check magnetic_ground_gap

example {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    ∃ e ∈ magneticSpec 16 (by decide) g b, 0 < e.re :=
  (magnetic_ground_gap 16 (by decide) hg hb).2.1
#check finite_prefix_gap
