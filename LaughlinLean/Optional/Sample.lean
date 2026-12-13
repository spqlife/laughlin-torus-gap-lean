import Gap.Assemble
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
theorem block0 : compD 0 = true := by decide +kernel
#print axioms block0
end Gap
