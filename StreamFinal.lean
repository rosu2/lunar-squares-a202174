import Scatter
namespace Moon.Scatter
set_option maxHeartbeats 2000000
abbrev Env := Nat → List Nat
def process (K : Nat) (a : Index) (s : Dict) (y t : Nat) :=
  let r := reduced K s (getF a t)
  if liveR K r then some (r,t+y) else none
theorem child (d K : Nat) (r : Rows) (y t : Nat) :
    process K (ix d) (scatter (dest d) ∅ r) y t = Sparse.move d K (ix d) ((r,y),t) := by
  have s : getF (ix d) t ⊆ masks d := by
    rw [ix,lookup]; exact fun _ h => (binaryOK d).mem_iff.mp (List.mem_filter.mp h).1
  simp only [process,Sparse.move,Sparse.optEq,reducedOK r _ s]
def chunk (d K : Nat) (a : Index) (b : Next) (f : Env) (acc : Table) (w : Rows × Nat) :=
  let s := scatter f ∅ w.1
  roll (process K a s w.2) acc (Boost.todo d b w.1)
theorem chunkEq (d K : Nat) (b : Next) :
    chunk d K (ix d) b (dest d) = Sparse.chunk d K (ix d) b := by
  funext acc w
  unfold chunk Sparse.chunk roll
  rw [List.foldl_map]
  simp only [child]
def walk (d K : Nat) (a : Index) (b : Next) (f : Env) : Nat → Table
 | 0 => put ∅ start 0
 | n+1 => (walk d K a b f n).toList.foldl (chunk d K a b f) ∅
theorem walkEq (d K : Nat) (b : Next) (n : Nat) :
    walk d K (ix d) b (dest d) n = Sparse.walk d K (ix d) b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,chunkEq,ih]; rfl

def finalPass (d K : Nat) (a : Index) (b : Next) (f : Env) (ys : Array Nat) (w : Rows × Nat) :=
  let s := scatter f ∅ w.1
  (Boost.todo d b w.1).all fun t => match process K a s w.2 t with
    | none => true
    | some q => safe ys K q
def lowerTest (d : Nat) (ys : List Nat) : Bool :=
  let a := ys.toArray
  let b := Stream.cacheNX d (Stream.cached d (Stream.memo d (binary d)))
  let f := succs d (cache d (binary d))
  (walk d ys.length (ix d) b f 8).toList.all (finalPass d ys.length (ix d) b f a)

theorem lastStep {d : Nat} {ys : List Nat} (h : lowerTest d ys = true)
    {ts : List Nat} (l : ts.length = 9) (q : Live d ys.length (vec d ys.length ts)) :
    ∃ z, z ≤ ts.sum ∧ safe ys.toArray ys.length
      (Sparse.trim (fast d ys.length (ix d) ts), z) = true := by
  cases ts with
  | nil => simp at l
  | cons t ts =>
    have L : ts.length = 8 := by simp at l; exact l
    obtain ⟨m,g⟩ := Sparse.branch q
    obtain ⟨z,hz,w⟩ := Sparse.frontierOK ts (traceStep q).1
    rw [L] at hz
    unfold lowerTest at h
    simp only [Stream.goodNx,cacheOK,walkEq] at h
    have u := List.all_eq_true.mp h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hz)
    unfold finalPass at u
    have j := List.all_eq_true.mp u t m
    simp only [child,Sparse.move,Sparse.optEq,Sparse.stepTrim] at j
    rw [fast] at g ⊢
    refine ⟨t+z,by simp; omega,?_⟩
    simpa only [g,↓reduceIte] using j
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
  obtain ⟨z,w,u⟩ := lastStep h l q
  have f : finalCount ys.length (Sparse.trim (fast d ys.length (ix d) ts)) = i+1 := by
    unfold finalCount ix
    rw [Sparse.tallyTrim,fastOK d ys.length ts (fun u => u != 0)]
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
end Moon.Scatter
