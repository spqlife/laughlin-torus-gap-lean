import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match4 : quickBlock 4 = true := by decide +kernel
#print axioms match4
end Gap
