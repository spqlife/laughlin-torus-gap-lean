import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match15 : quickBlock 15 = true := by decide +kernel
#print axioms match15
end Gap
