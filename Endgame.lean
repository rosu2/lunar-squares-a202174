import Engine
import Window
namespace Moon.Packed
open Moon.Scatter
set_option maxHeartbeats 2000000

theorem last {d cap : Nat} {ys : List Nat} (h : check d cap ys = true)
    {ts : List Nat} (l : ts.length = 9) (q : Live d ys.length (vec d ys.length ts))
    (bound : ts.tail.sum < cap) :
    ∃ z, z ≤ ts.sum ∧ safe ys.toArray ys.length
      (Sparse.trim (fast d ys.length (ix d) ts), z) = true := by
  cases ts with
  | nil => simp at l
  | cons t ts =>
    have L : ts.length = 8 := by simp at l; exact l
    obtain ⟨m,g⟩ := Sparse.branch q
    obtain ⟨z,hz,w⟩ := covered ts (traceStep q).1 bound
    rw [L] at hz
    unfold check at h
    simp only [Stream.goodNx,cacheOK] at h
    have u := List.all_eq_true.mp h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hz)
    simp only [decoder] at u
    unfold finalPass at u
    have j := List.all_eq_true.mp u t m
    simp only [child,Sparse.move,Sparse.optEq,Sparse.stepTrim] at j
    rw [fast] at g ⊢
    refine ⟨t+z,by simp; omega,?_⟩
    simpa only [g,↓reduceIte] using j

theorem capOK {y : Nat} (b : y < cut) :
    (canon 32 9 y).tail.sum < 10^30 := by
  have t : y < 10^32 := Nat.lt_trans b (by decide)
  have f : Fits 32 (8+1) y := ⟨t,fun i => by have := dl y i;omega⟩
  rw [canon,List.tail_cons,cost (splitRoot f).1]
  have A := sep y 30
  have B := sep y 31
  have C := sep (drop1 32 y) 30
  have D := sep (drop1 32 y) 31
  have H := Nat.div_eq_of_lt t
  have G := Nat.div_eq_of_lt (splitRoot f).1.1
  rw [dropD t] at C D
  simp only [cut,Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at *
  omega
theorem safeOK {d cap : Nat} {ys : List Nat} (h : check d cap ys = true)
    (i : Nat) (hi : i < ys.length) (y : Nat) (t : Exactly (i+1) y) (b : y < 10^(2*d))
    (bc : (canon (2*d) 9 y).tail.sum < cap) :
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
  obtain ⟨z,w,u⟩ := last h l q bc
  have f : finalCount ys.length (Sparse.trim (fast d ys.length (ix d) ts)) = i+1 := by
    unfold finalCount ix
    rw [Sparse.tallyTrim,fastOK d ys.length ts (fun u => u != 0)]
    exact r
  have a : Fits (2*d) 9 y := ⟨b,fun j => by have := dl y j; omega⟩
  have c : ts.sum = y := cost a
  simp [safe,f,List.getElem?_eq_getElem hi] at u
  omega

theorem complete (p : check 16 (10^30) data = true) :
    data.length = 2002 ∧ ∀ i, ∀ hi : i < data.length, Least (i+1) data[i] := by
  refine ⟨counts2002.1,?_⟩
  intro i hi
  have a := counts2002.2 i hi
  refine ⟨a.1,a.2.2.1,?_⟩
  intro y _ t
  by_cases b : y < data[i]
  · have l : data[i] < cut := of_decide_eq_true (List.all_eq_true.mp inside _ (List.getElem_mem hi))
    exact safeOK p i hi y t (Nat.lt_trans b a.2.1) (capOK (Nat.lt_trans b l))
  omega
#print axioms complete
end Moon.Packed
