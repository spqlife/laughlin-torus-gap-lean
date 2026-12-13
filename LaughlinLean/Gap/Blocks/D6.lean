import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match6 : quickBlock 6 = true := by decide +kernel
#print axioms match6
end Gap
