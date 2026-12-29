import Compare
import Range12
namespace Moon
theorem bounds12 : ∀ i, ∀ hi : i < data.length, ∃ z, Least (i+1) z ∧
    min data[i] (10^(2*12)) ≤ z ∧ z ≤ data[i] := (certification checked12).1

theorem minima12 : ∀ r ∈ confirmed 12, Least r.2 r.1 :=
  (certification checked12).2

theorem size12 : (confirmed 12).length = 1393 := by native_decide
#print axioms bounds12
#print axioms minima12
#print axioms size12
end Moon
