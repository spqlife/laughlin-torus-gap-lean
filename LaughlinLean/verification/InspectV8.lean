import Extension.Polarized
open Gap Gap.Fock Gap.Torus Gap.Torus.Period
#print IsLLL
#print Wave.amp
#print Wave.mass
#print Wave.psi
#print Wave.Tensor
#print Theta.state
#print Laughlin.R
#print Laughlin.C
#print Theta.restricted
#check Theta.full_expansion
#check Theta.orthonormal_cell
#check Theta.norm_identity
#check Theta.pair_identity
#check Theta.kernel_iff_collision
#check Theta.half_ground_gap

example : (0:ℂ) ∈ spectrum ℂ (Theta.halfFilling 16 (by decide)) :=
  (Theta.half_ground_gap 16 (by decide)).1
example : 2 ≤ Module.finrank ℂ (LinearMap.ker (Theta.halfFilling 17 (by decide))) :=
  Theta.half_kernel_lower 17 (by decide)
#print Theta.Many
#print Theta.toWave
#print Theta.unorderedForm
#check Theta.strict_equivalence
#check Theta.physical_factor
#check Theta.norm_polar
#check Theta.contact_matrix
#check Theta.operator_iff
#check Theta.operator_unique
#check Theta.wave_zero_iff
#print Theta.Represents
