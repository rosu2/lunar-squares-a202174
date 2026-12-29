import Endgame
namespace Moon.Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem kernelBound : data.all (fun y => decide (y < cut)) = true := by decide +kernel
#print axioms kernelBound
theorem completeWithBound (p : check 16 (10^30) data = true) :
    data.length = 2002 ∧ ∀ i, ∀ hi : i < data.length, Least (i+1) data[i] := by
  refine ⟨counts2002.1,?_⟩
  intro i hi
  have a := counts2002.2 i hi
  refine ⟨a.1,a.2.2.1,?_⟩
  intro y _ t
  by_cases b : y < data[i]
  · have l : data[i] < cut := of_decide_eq_true (List.all_eq_true.mp kernelBound _ (List.getElem_mem hi))
    exact safeOK p i hi y t (Nat.lt_trans b a.2.1) (capOK (Nat.lt_trans b l))
  omega
#print axioms completeWithBound
example : checkData (data.set 10 1) = false := by native_decide
end Moon.Packed
