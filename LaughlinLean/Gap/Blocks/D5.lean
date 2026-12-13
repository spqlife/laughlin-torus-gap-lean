import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match5 : quickBlock 5 = true := by decide +kernel
#print axioms match5
end Gap
