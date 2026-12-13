import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match0 : quickBlock 0 = true := by decide +kernel
#print axioms match0
end Gap
