import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match1 : quickBlock 1 = true := by decide +kernel
#print axioms match1
end Gap
