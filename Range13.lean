import Data
import Sparse
namespace Moon
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem checked13 : Sparse.lowerTest 13 data = true := by native_decide
#print axioms checked13
end Moon
