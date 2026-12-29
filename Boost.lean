import Speed
namespace Moon.Boost
set_option maxHeartbeats 2000000
def future (d v : Nat) := uniq ((supers d v).map (sq d))
def indexNext (d : Nat) (us : List Nat) : Next :=
  us.foldr (fun u a => a.insert u (future d u)) ∅
def options (d : Nat) (a : Next) (v : Nat) :=
  match a[v]? with
  | some w => w
  | none => future d v

theorem optEq (d : Nat) (us : List Nat) (v : Nat) :
    options d (indexNext d us) v = future d v := by
  induction us with
  | nil => simp [options,indexNext]
  | cons u us ih =>
    change options d ((indexNext d us).insert u (future d u)) v = _
    by_cases e : u = v
    · subst u; simp [options]
    · simp [options,Std.HashMap.getElem?_insert,e] at ih ⊢; exact ih

def todo (d : Nat) (a : Next) (r : Rows) :=
  uniq (r.flatMap (fun x => options d a x.1))

def nx (d : Nat) := indexNext d (binary d)
theorem branch {d K t : Nat} {ts : List Nat} (h : Live d K (vec d K (t::ts))) :
    t ∈ todo d (nx d) (fast d K (ix d) ts) ∧ liveR K (fast d K (ix d) (t::ts)) = true := by
  obtain ⟨u,m,g,b⟩ := h
  simp only [vec,plus] at g b
  split at g
  · rename_i e
    simp only [e,↓reduceIte] at b
    have eq : tally (fast d K (ix d) ts) (belowB d u) = total (vec d K ts) (preds d u) :=
      fastOK d K ts (belowB d u)
    rw [← eq] at g b
    obtain ⟨r,z,s⟩ := tallyPos (by omega : 0 < tally (fast d K (ix d) ts) (belowB d u))
    constructor
    · rw [todo,inUniq]
      apply List.mem_flatMap.mpr
      refine ⟨_,z,?_⟩
      rw [nx,optEq,future,inUniq]
      exact List.mem_map.mpr ⟨u,supCover m s,e⟩
    · rw [liveR,List.any_eq_true,fast,fastStep]
      have j : u ∈ getF (ix d) t := by
        rw [ix,lookup]
        exact List.mem_filter.mpr ⟨(binaryOK d).mem_iff.mpr m,beq_iff_eq.mpr e⟩
      exact ⟨_,List.mem_map.mpr ⟨u,j,rfl⟩,decide_eq_true ⟨g,b⟩⟩
  · omega
def moves (d : Nat) (a : Next) (b : Table) :=
  b.toList.flatMap fun w => (todo d a w.1).map fun t => (w,t)
def move (d K : Nat) (a : Index) (u : (Rows × Nat) × Nat) :=
  let r := quicker d K u.1.1 (getF a u.2)
  if liveR K r then some (r,u.2+u.1.2) else none
def frontier (d K : Nat) (a : Index) (b : Next) : Nat → Table
 | 0 => put ∅ start 0
 | n+1 => roll (move d K a) ∅ (moves d b (frontier d K a b n))

theorem frontierOK {d K : Nat} (ts : List Nat) (h : Live d K (vec d K ts)) :
    Has (frontier d K (ix d) (nx d) ts.length) (fast d K (ix d) ts) ts.sum := by
  induction ts with
  | nil => exact putOK ∅ start 0
  | cons t ts ih =>
    obtain ⟨m,q⟩ := branch h
    obtain ⟨z,g,l⟩ := ih (traceStep h).1
    simp only [List.length_cons,frontier]
    apply rollOK
    right
    have j := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr g
    refine ⟨((_,z),t),List.mem_flatMap.mpr ⟨_,j,List.mem_map.mpr ⟨t,m,rfl⟩⟩,t+z,?_,?_⟩
    · rw [fast] at q
      simp [move,q,fast,quickEq]
    · simp; omega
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
end Moon.Boost
