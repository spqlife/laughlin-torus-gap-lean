import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match10 : quickBlock 10 = true := by decide +kernel
#print axioms match10
end Gap
