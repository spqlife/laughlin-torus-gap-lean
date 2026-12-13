import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match11 : quickBlock 11 = true := by decide +kernel
#print axioms match11
end Gap
