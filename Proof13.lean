import SparseCompare
import Range13
namespace Moon
theorem bounds13 : ∀ i, ∀ hi : i < data.length, ∃ z, Least (i+1) z ∧
    min data[i] (10^(2*13)) ≤ z ∧ z ≤ data[i] := (certificationS checked13).1

theorem minima13 : ∀ r ∈ confirmed 13, Least r.2 r.1 :=
  (certificationS checked13).2

theorem size13 : (confirmed 13).length = 1851 := by native_decide
#print axioms bounds13
#print axioms minima13
#print axioms size13
end Moon
