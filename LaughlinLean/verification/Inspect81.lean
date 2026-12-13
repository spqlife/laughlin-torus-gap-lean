import Extension.KernelBridge
open Gap.Laughlin Gap.Torus.Period.Theta
#print QuotientLaw
#check center_finrank
#check unique_center
#print HasRegularQuotients
#check half_kernel_eq_two_of_quotients
example (hq : HasRegularQuotients (M := 32) (by decide) (by decide) 14) :
    Module.finrank ℂ (LinearMap.ker (halfFilling 16 (by decide))) = 2 :=
  half_kernel_eq_two_of_quotients 16 (by decide) hq
