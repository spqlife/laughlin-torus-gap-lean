import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match13 : quickBlock 13 = true := by decide +kernel
#print axioms match13
end Gap
