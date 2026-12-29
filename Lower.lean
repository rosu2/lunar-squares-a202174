import Frontier
namespace Moon
set_option maxHeartbeats 2000000

def finalCount (K : Nat) (r : Rows) := min (K+1) (tally r (fun u => u != 0))
def safe (ys : Array Nat) (K : Nat) (a : Rows × Nat) : Bool :=
  let n := finalCount K a.1
  n == 0 || (ys[n-1]?.getD 0 ≤ a.2)
def lowerTest (d : Nat) (ys : List Nat) : Bool :=
  let a := ys.toArray
  (frontier d ys.length (ix d) (nx d) 9).toList.all (safe a ys.length)

theorem safeOK {d : Nat} {ys : List Nat} (h : lowerTest d ys = true)
    (i : Nat) (hi : i < ys.length) (y : Nat) (t : Exactly (i+1) y) (b : y < 10^(2*d)) :
    ys[i] ≤ y := by
  let ts := canon (2*d) 9 y
  have l : ts.length = 9 := canonLength _ _ _
  have e : (roots d ts).length = i+1 := by
    obtain ⟨xs,nd,len,ok⟩ := t
    have eq (x) : x ∈ roots d ts ↔ x ∈ xs := (rootSpec b l rfl x).trans (ok x).symm
    have u := (rootsND (d:=d) l).length_le_of_subset
      (show roots d ts ⊆ xs from fun x h => (eq x).mp h)
    have v := nd.length_le_of_subset (show xs ⊆ roots d ts from fun x h => (eq x).mpr h)
    omega
  have r : result d ys.length (vec d ys.length ts) = i+1 := by rw [correctCount,e]; omega
  have sub : finalMasks d ⊆ masks d := fun _ h => (List.mem_filter.mp h).1
  have q : Live d ys.length (vec d ys.length ts) :=
    traceLive sub (by unfold result at r; omega) (by unfold result at r; omega)
  obtain ⟨z,g,w⟩ := frontierOK ts q
  rw [l] at g
  have u := List.all_eq_true.mp h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr g)
  have f : finalCount ys.length (fast d ys.length (ix d) ts) = i+1 := by
    unfold finalCount ix
    rw [fastOK d ys.length ts (fun u => u != 0)]
    exact r
  have a : Fits (2*d) 9 y := ⟨b,fun j => by have := dl y j; omega⟩
  have c : ts.sum = y := cost a
  simp [safe,f,List.getElem?_eq_getElem hi] at u
  omega

theorem lowerBound {d : Nat} {ys : List Nat} (h : lowerTest d ys = true)
    (i : Nat) (hi : i < ys.length) (y : Nat) (t : Exactly (i+1) y) :
    min ys[i] (10^(2*d)) ≤ y := by
  by_cases b : y < 10^(2*d)
  · have := safeOK h i hi y t b; omega
  omega
#print axioms lowerBound
end Moon
