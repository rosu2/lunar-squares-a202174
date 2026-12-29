import Link
import Numbers
namespace Moon
theorem counts2002 :
    data.length = 2002 ∧ ∀ i, ∀ hi : i < data.length,
      0 < data[i] ∧ data[i] < 10^32 ∧ Exactly (i+1) data[i] ∧
      ∃ z, Least (i+1) z ∧ z ≤ data[i] ∧ ∀ d ≥ 16, solve d 2002 (i+1) = some z :=
  verified tested
#print axioms counts2002
end Moon
