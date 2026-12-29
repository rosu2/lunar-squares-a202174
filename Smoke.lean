import Endgame
open Moon
example : Packed.check 6 (10^12) data = true := by native_decide
example : Packed.check 6 (10^12) (data.set 10 55555555556) = false := by native_decide
