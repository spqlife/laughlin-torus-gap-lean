import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match2 : quickBlock 2 = true := by decide +kernel
#print axioms match2
end Gap
