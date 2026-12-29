import LargeCompare
import Range14
namespace Moon
theorem bounds14 : ∀ i, ∀ hi : i < data.length, ∃ z, Least (i+1) z ∧
    min data[i] (10^(2*14)) ≤ z ∧ z ≤ data[i] := (certificationL checked14).1

theorem minima14 : ∀ r ∈ confirmed 14, Least r.2 r.1 :=
  (certificationL checked14).2

theorem size14 : (confirmed 14).length = 1978 := by native_decide
#print axioms bounds14
#print axioms minima14
#print axioms size14
end Moon
