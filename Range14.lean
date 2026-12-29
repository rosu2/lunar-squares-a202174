import Data
import StreamFinal
namespace Moon
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem checked14 : Scatter.lowerTest 14 data = true := by native_decide
#print axioms checked14
end Moon
