import Boost
namespace Moon.Stream
set_option maxHeartbeats 2000000
-- Cache exact mask squares. A missing key falls back to the direct operation.
abbrev Memo := Std.HashMap Nat Nat
def memo (d : Nat) (us : List Nat) : Memo :=
  us.foldr (fun u a => a.insert u (sq d u)) ∅
def cached (d : Nat) (a : Memo) (v : Nat) :=
  match a[v]? with
  | some w => w
  | none => sq d v
theorem cachedEq (d : Nat) (us : List Nat) :
    cached d (memo d us) = sq d := by
  funext v
  induction us with
  | nil => simp [cached,memo]
  | cons u us ih =>
    change cached d ((memo d us).insert u (sq d u)) v = _
    by_cases e : u = v
    · subst u; simp [cached]
    · simp [cached,Std.HashMap.getElem?_insert,e] at ih ⊢; exact ih
def cacheNX (d : Nat) (f : Nat → Nat) : Next :=
  (binary d).foldr (fun u a => a.insert u (uniq ((supers d u).map f))) ∅
theorem goodNx (d : Nat) : cacheNX d (cached d (memo d (binary d))) = Boost.nx d := by
  rw [cachedEq]; rfl

def chunk (d K : Nat) (a : Index) (b : Next) (acc : Table) (w : Rows × Nat) :=
  roll (Boost.move d K a) acc ((Boost.todo d b w.1).map fun t => (w,t))
theorem chunks (d K : Nat) (a : Index) (b : Next) (xs : List (Rows × Nat)) (acc : Table) :
    xs.foldl (chunk d K a b) acc = roll (Boost.move d K a) acc
      (xs.flatMap fun w => (Boost.todo d b w.1).map fun t => (w,t)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons]
    unfold roll
    rw [List.foldl_append]
    rfl
def walk (d K : Nat) (a : Index) (b : Next) : Nat → Table
 | 0 => put ∅ start 0
 | n+1 => (walk d K a b n).toList.foldl (chunk d K a b) ∅
theorem walkEq (d K : Nat) (a : Index) (b : Next) (n : Nat) :
    walk d K a b n = Boost.frontier d K a b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,chunks]; rfl

def test (d : Nat) (ys : List Nat) : Bool :=
  let a := ys.toArray
  let b := cacheNX d (cached d (memo d (binary d)))
  (walk d ys.length (ix d) b 9).toList.all (safe a ys.length)
theorem testEq (d : Nat) (ys : List Nat) : test d ys = Boost.lowerTest d ys := by
  unfold test; simp only [goodNx,walkEq]; rfl
#print axioms testEq
end Moon.Stream
