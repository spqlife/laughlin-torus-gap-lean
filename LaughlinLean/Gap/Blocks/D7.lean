import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match7 : quickBlock 7 = true := by decide +kernel
#print axioms match7
end Gap
