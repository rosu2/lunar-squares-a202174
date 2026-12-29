import StreamFinal
namespace Moon.Packed
open Moon.Scatter
set_option maxHeartbeats 3000000
abbrev Key := Array Nat
abbrev Store := Std.HashMap Key Nat
def code (K : Nat) (r : Rows) : Key := (r.map fun x => x.1*(K+2)+x.2).toArray
def decode (K : Nat) (k : Key) : Rows := k.toList.map fun n => (n/(K+2),n%(K+2))
theorem inverse {K : Nat} {r : Rows} (h : ∀ x ∈ r, x.2 ≤ K+1) :
    decode K (code K r) = r := by
  unfold decode code
  simp only [List.map_map, List.toList_toArray]
  conv => rhs; rw [← List.map_id r]
  apply List.map_congr_left
  rintro ⟨u,v⟩ m
  have l : v ≤ K+1 := h _ m
  change ((u*(K+2)+v)/(K+2),(u*(K+2)+v)%(K+2)) = (u,v)
  rw [Nat.mul_comm u,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega),Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
theorem decoder (d K : Nat) (ts : List Nat) :
    let r := Sparse.trim (fast d K (ix d) ts)
    decode K (code K r) = r := by
  apply inverse
  intro x m
  have f := (List.mem_filter.mp m).1
  cases ts with
  | nil => simp [fast,start] at f; subst x; simp
  | cons t ts =>
    rw [fast,fastStep] at f
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp f
    simp; omega

def save (a : Store) (r : Key) (y : Nat) := a.insert r (min y (a[r]?.getD y))
def holds (a : Store) (r : Key) (y : Nat) := ∃ z, a[r]? = some z ∧ z ≤ y
theorem saveOK (a : Store) (r : Key) (y : Nat) : holds (save a r y) r y :=
  ⟨min y (a[r]?.getD y),by simp [save],by omega⟩
theorem stays {a : Store} {r : Key} {y : Nat} (h : holds a r y) (s : Key) (x : Nat) :
    holds (save a s x) r y := by
  obtain ⟨z,g,l⟩ := h
  by_cases e : s = r
  · subst s; exact ⟨min x z,by simp [save,g],by omega⟩
  · exact ⟨z,by simp [save,Std.HashMap.getElem?_insert,e,g],l⟩

def update (K cap : Nat) (f : Nat → Option (Rows × Nat)) (b : Store) (t : Nat) :=
  if t < cap then
    match f t with
    | some (r,y) => save b (code K r) y
    | none => b
  else b

theorem rolled {f : Nat → Option (Rows × Nat)} {xs : List Nat} {K cap : Nat}
    {a : Store} {r : Rows} {y : Nat}
    (h : holds a (code K r) y ∨ ∃ u ∈ xs, u < cap ∧ ∃ z, f u = some (r,z) ∧ z ≤ y) :
    holds (xs.foldl (update K cap f) a) (code K r) y := by
  induction xs generalizing a with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with g|⟨u,m,l,z,e,p⟩
    · left; unfold update; split
      · split
        · exact stays g _ _
        · exact g
      · exact g
    · rcases List.mem_cons.mp m with he|hm
      · subst u; left
        simp only [update,l,↓reduceIte,e]
        obtain ⟨v,j,k⟩ := saveOK a (code K r) z
        exact ⟨v,j,by omega⟩
      · exact .inr ⟨u,hm,l,z,e,p⟩

def chunk (d K cap : Nat) (a : Index) (b : Next) (f : Env) (acc : Store) (w : Key × Nat) :=
  let r := decode K w.1
  let s := scatter f ∅ r
  (Boost.todo d b r).foldl (update K cap (process K a s w.2)) acc
def walk (d K cap : Nat) (a : Index) (b : Next) (f : Env) : Nat → Store
 | 0 => save ∅ (code K start) 0
 | n+1 => (walk d K cap a b f n).toList.foldl (chunk d K cap a b f) ∅

theorem many {d K cap : Nat} {a : Index} {b : Next} {f : Env} {acc : Store} {r : Rows} {y : Nat}
    (xs : List (Key × Nat))
    (h : holds acc (code K r) y ∨ ∃ w ∈ xs, ∃ t ∈ Boost.todo d b (decode K w.1),
      t < cap ∧ ∃ z, process K a (scatter f ∅ (decode K w.1)) w.2 t = some (r,z) ∧ z ≤ y) :
    holds (xs.foldl (chunk d K cap a b f) acc) (code K r) y := by
  induction xs generalizing acc with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with g|⟨w,m,t,u,l,z,e,p⟩
    · left; exact rolled (.inl g)
    · rcases List.mem_cons.mp m with he|hm
      · subst w; left; exact rolled (.inr ⟨t,u,l,z,e,p⟩)
      · exact .inr ⟨w,hm,t,u,l,z,e,p⟩

theorem covered {d K cap : Nat} (ts : List Nat) (h : Live d K (vec d K ts)) (l : ts.sum < cap) :
    holds (walk d K cap (ix d) (Boost.nx d) (dest d) ts.length)
       (code K (Sparse.trim (fast d K (ix d) ts))) ts.sum := by
  induction ts with
  | nil => exact saveOK ∅ (code K start) 0
  | cons t ts ih =>
    rw [List.sum_cons] at l
    obtain ⟨m,q⟩ := Sparse.branch h
    obtain ⟨z,g,w⟩ := ih (traceStep h).1 (by omega)
    simp only [List.length_cons,walk]
    apply many; right
    refine ⟨_,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr g,t,?_,by omega,t+z,?_,?_⟩
    · simpa only [decoder] using m
    · rw [fast] at q
      simp only [decoder,child,Sparse.move,Sparse.optEq,Sparse.stepTrim,fast,q,↓reduceIte]
    · simp; omega
end Moon.Packed
