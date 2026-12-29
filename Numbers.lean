import Data
namespace Moon
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem tested : checkData data = true := by native_decide
#print axioms tested
end Moon
