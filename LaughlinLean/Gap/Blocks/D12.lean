import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match12 : quickBlock 12 = true := by decide +kernel
#print axioms match12
end Gap
