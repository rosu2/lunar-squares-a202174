import Endgame
namespace Moon
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
theorem finiteCheck : Packed.check 16 (10^30) data = true := by native_decide
theorem allMinima :
    data.length = 2002 ∧ ∀ i, ∀ hi : i < data.length, Least (i+1) data[i] :=
  Packed.complete finiteCheck
#print axioms allMinima
end Moon
