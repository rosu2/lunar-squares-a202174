import Sup
namespace Moon
set_option maxHeartbeats 2000000
abbrev Table := Std.HashMap Rows Nat
def put (a : Table) (r : Rows) (y : Nat) := a.insert r (min y (a[r]?.getD y))
def Has (a : Table) (r : Rows) (y : Nat) := ∃ z, a[r]? = some z ∧ z ≤ y
theorem putOK (a : Table) (r : Rows) (y : Nat) : Has (put a r y) r y :=
  ⟨min y (a[r]?.getD y),by simp [put],by omega⟩
theorem stays {a : Table} {r : Rows} {y : Nat} (h : Has a r y) (s : Rows) (x : Nat) :
    Has (put a s x) r y := by
  obtain ⟨z,g,l⟩ := h
  by_cases e : s = r
  · subst s; exact ⟨min x z,by simp [put,g],by omega⟩
  · exact ⟨z,by simp [put,Std.HashMap.getElem?_insert,e,g],l⟩

def roll {α : Type} (f : α → Option (Rows × Nat)) (a : Table) (xs : List α) :=
  xs.foldl (fun b u => match f u with
    | some (r,y) => put b r y
    | none => b) a

theorem rollOK {α : Type} {f : α → Option (Rows × Nat)} {xs : List α}
    {a : Table} {r : Rows} {y : Nat}
    (h : Has a r y ∨ ∃ u ∈ xs, ∃ z, f u = some (r,z) ∧ z ≤ y) :
    Has (roll f a xs) r y := by
  induction xs generalizing a with
  | nil => simpa [roll] using h
  | cons x xs ih =>
    unfold roll; rw [List.foldl_cons]
    apply ih
    rcases h with g|⟨u,m,z,e,l⟩
    · left; split
      · exact stays g _ _
      · exact g
    · rcases List.mem_cons.mp m with he|hm
      · subst u; rw [e]; left
        obtain ⟨v,j,k⟩ := putOK a r z
        exact ⟨v,j,by omega⟩
      · exact .inr ⟨u,hm,z,e,l⟩

def moves (d : Nat) (a : Next) (b : Table) :=
  b.toList.flatMap fun w => (todo d a w.1).map fun t => (w,t)
def move (d K : Nat) (a : Index) (u : (Rows × Nat) × Nat) :=
  let r := fastStep d K u.1.1 (getF a u.2)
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
      simp [move,q,fast]
    · simp; omega
end Moon
