import Gap.Quick
namespace Gap
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
theorem match8 : quickBlock 8 = true := by decide +kernel
#print axioms match8
end Gap
