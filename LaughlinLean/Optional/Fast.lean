import Gap.Kernel

/-! Legacy theorem names, now obtained from the kernel-checked blocks. -/
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
theorem assembly_fast : checkAssembly = true := kernelAssembly

theorem assembly_matches (D i j : ℕ) (hD : D < 16)
    (hi : i < (gens D).length) (hj : j < (gens D).length) :
    matchEntry D i j :=
  unpack assembly_fast D i j hD hi hj

#print axioms assembly_matches
end Gap
