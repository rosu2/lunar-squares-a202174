import Data
import Boost
namespace Moon
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem checked12 : Boost.lowerTest 12 data = true := by native_decide
#print axioms checked12
end Moon
