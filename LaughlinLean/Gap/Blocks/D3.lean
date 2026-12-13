import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match3 : quickBlock 3 = true := by decide +kernel
#print axioms match3
end Gap
