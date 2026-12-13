import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match14 : quickBlock 14 = true := by decide +kernel
#print axioms match14
end Gap
