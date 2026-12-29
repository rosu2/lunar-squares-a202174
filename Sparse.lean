import Speed2
namespace Moon.Sparse
set_option maxHeartbeats 2000000
def trim (a : Rows) := a.filter (fun r => r.2 != 0)
theorem tallyTrim (a : Rows) (p : Nat → Bool) : tally (trim a) p = tally a p := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.2 = 0 <;> simp [trim,tally,e] at ih ⊢ <;> simp [ih]
theorem stepTrim (d K : Nat) (a : Rows) (us : List Nat) :
    fastStep d K (trim a) us = fastStep d K a us := by
  simp [fastStep,tallyTrim]
theorem liveTrim (K : Nat) (a : Rows) (h : liveR K a = true) : liveR K (trim a) = true := by
  obtain ⟨r,m,b⟩ := List.any_eq_true.mp h
  have e : 0 < r.2 ∧ r.2 ≤ K := of_decide_eq_true b
  exact List.any_eq_true.mpr ⟨r,List.mem_filter.mpr ⟨m,by simp; omega⟩,b⟩

def dot (u : Nat) : Nat → Rows → Nat
 | n, [] => n
 | n, x::xs => dot u (if subsetB u x.1 then n+x.2 else n) xs
theorem dotEq (u n : Nat) (a : Rows) : dot u n a = n + tally a (subsetB u) := by
  induction a generalizing n with
  | nil => simp [dot,tally]
  | cons x xs ih => rw [dot,ih]; simp only [tally,List.map_cons,List.sum_cons]; split <;> omega

def opt (d K : Nat) (a : Rows) (us : List Nat) : Rows :=
  if a.all (fun r => valid d r.1) then
    let w := coded d a
    us.map fun u => (u,min (K+1) (dot (compress d u) 0 w))
  else fastStep d K a us
theorem optEq (d K : Nat) (a : Rows) (us : List Nat) : opt d K a us = fastStep d K a us := by
  rw [← quickEq]; simp [opt,quicker,dotEq]
theorem branch {d K t : Nat} {ts : List Nat} (h : Live d K (vec d K (t::ts))) :
    t ∈ Boost.todo d (Boost.nx d) (trim (fast d K (ix d) ts)) ∧ liveR K (trim (fast d K (ix d) (t::ts))) = true := by
  obtain ⟨u,m,g,b⟩ := h
  simp only [vec,plus] at g b
  split at g
  · rename_i e
    simp only [e,↓reduceIte] at b
    have eq : tally (trim (fast d K (ix d) ts)) (belowB d u) = total (vec d K ts) (preds d u) := by
      rw [tallyTrim]; exact fastOK d K ts (belowB d u)
    rw [← eq] at g b
    obtain ⟨r,z,s⟩ := tallyPos (by omega : 0 < tally (trim (fast d K (ix d) ts)) (belowB d u))
    constructor
    · rw [Boost.todo,inUniq]
      apply List.mem_flatMap.mpr
      refine ⟨_,z,?_⟩
      rw [Boost.nx,Boost.optEq,Boost.future,inUniq]
      exact List.mem_map.mpr ⟨u,supCover m s,e⟩
    · apply liveTrim
      rw [tallyTrim] at g b
      rw [liveR,List.any_eq_true,fast,fastStep]
      have j : u ∈ getF (ix d) t := by
        rw [ix,lookup]
        exact List.mem_filter.mpr ⟨(binaryOK d).mem_iff.mpr m,beq_iff_eq.mpr e⟩
      exact ⟨_,List.mem_map.mpr ⟨u,j,rfl⟩,decide_eq_true ⟨g,b⟩⟩
  · omega
def move (d K : Nat) (a : Index) (u : (Rows × Nat) × Nat) :=
  let r := trim (opt d K u.1.1 (getF a u.2))
  if liveR K r then some (r,u.2+u.1.2) else none

def chunk (d K : Nat) (a : Index) (b : Next) (acc : Table) (w : Rows × Nat) :=
  roll (move d K a) acc ((Boost.todo d b w.1).map fun t => (w,t))
def walk (d K : Nat) (a : Index) (b : Next) : Nat → Table
 | 0 => put ∅ start 0
 | n+1 => (walk d K a b n).toList.foldl (chunk d K a b) ∅
theorem addChunk {d K : Nat} {a : Index} {b : Next} {acc : Table} {r : Rows} {y : Nat}
    (xs : List (Rows × Nat)) (h : Has acc r y ∨ ∃ w ∈ xs, ∃ t ∈ Boost.todo d b w.1,
      ∃ z, move d K a (w,t) = some (r,z) ∧ z ≤ y) :
    Has (xs.foldl (chunk d K a b) acc) r y := by
  induction xs generalizing acc with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with g|⟨w,m,t,f,z,e,l⟩
    · left; exact rollOK (.inl g)
    · rcases List.mem_cons.mp m with he|hm
      · subst w; left; apply rollOK; right
        exact ⟨_,List.mem_map.mpr ⟨t,f,rfl⟩,z,e,l⟩
      · exact .inr ⟨w,hm,t,f,z,e,l⟩
theorem frontierOK {d K : Nat} (ts : List Nat) (h : Live d K (vec d K ts)) :
    Has (walk d K (ix d) (Boost.nx d) ts.length) (trim (fast d K (ix d) ts)) ts.sum := by
  induction ts with
  | nil => exact putOK ∅ start 0
  | cons t ts ih =>
    obtain ⟨m,q⟩ := branch h
    obtain ⟨z,g,l⟩ := ih (traceStep h).1
    simp only [List.length_cons,walk]
    apply addChunk
    right
    have j := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr g
    refine ⟨(_,z),j,t,m,t+z,?_,?_⟩
    · rw [fast] at q
      simp [move,q,fast,optEq,stepTrim]
    · simp; omega
def lowerTest (d : Nat) (ys : List Nat) : Bool :=
  let a := ys.toArray
  (walk d ys.length (ix d) (Stream.cacheNX d (Stream.cached d (Stream.memo d (binary d)))) 9).toList.all (safe a ys.length)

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
  unfold lowerTest at h
  simp only [Stream.goodNx] at h
  have u := List.all_eq_true.mp h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr g)
  have f : finalCount ys.length (trim (fast d ys.length (ix d) ts)) = i+1 := by
    unfold finalCount ix
    rw [tallyTrim,fastOK d ys.length ts (fun u => u != 0)]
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
end Moon.Sparse
