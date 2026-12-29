import Sparse
namespace Moon.Scatter
set_option maxHeartbeats 2000000
-- Sparse scatter. Precompute every admissible successor only once.
def dest (d v : Nat) := uniq ((supers d v).filter (belowB d · v))
theorem destOK {u d : Nat} (v : Nat) (b : u ∈ masks d) :
    u ∈ dest d v ↔ belowB d u v = true := by
  rw [dest,inUniq,List.mem_filter]
  exact ⟨And.right,fun t => ⟨supCover b t,t⟩⟩
theorem destND (d v : Nat) : (dest d v).Nodup := by unfold dest uniq Std.HashSet.toList; apply Std.HashMap.nodup_keys

def cache (d : Nat) (us : List Nat) : Next :=
  us.foldr (fun u a => a.insert u (dest d u)) ∅
def succs (d : Nat) (a : Next) (v : Nat) :=
  match a[v]? with
  | some w => w
  | none => dest d v
theorem cacheOK (d : Nat) (us : List Nat) : succs d (cache d us) = dest d := by
  funext v
  induction us with
  | nil => simp [succs,cache]
  | cons u us ih =>
    change succs d ((cache d us).insert u (dest d u)) v = _
    by_cases e : u = v
    · subst u; simp [succs]
    · simp [succs,Std.HashMap.getElem?_insert,e] at ih ⊢; exact ih

abbrev Dict := Std.HashMap Nat Nat
def weight (a : Dict) (u : Nat) := a[u]?.getD 0
def accumulate (n : Nat) (a : Dict) (i : Nat) := a.insert i (weight a i + n)
theorem adding (n u : Nat) (a : Dict) (us : List Nat) (nd : us.Nodup) :
    weight (us.foldl (accumulate n) a) u = weight a u + if u ∈ us then n else 0 := by
  induction us generalizing a with
  | nil => simp
  | cons i us ih =>
    rw [List.nodup_cons] at nd
    rw [List.foldl_cons,ih _ nd.2]
    by_cases e : i = u
    · subst i; simp [nd.1,accumulate,weight]
    · simp [accumulate,weight,Std.HashMap.getElem?_insert,e,Ne.symm e]

def scatter (f : Nat → List Nat) (a : Dict) (r : Rows) :=
  r.foldl (fun b x => (f x.1).foldl (accumulate x.2) b) a
theorem scatterOK {d u : Nat} (a : Dict) (r : Rows) (b : u ∈ masks d) :
    weight (scatter (dest d) a r) u = weight a u + tally r (belowB d u) := by
  induction r generalizing a with
  | nil => simp [scatter,tally]
  | cons x xs ih =>
    change weight (scatter (dest d) ((dest d x.1).foldl (accumulate x.2) a) xs) u = _
    rw [ih,adding _ _ _ _ (destND _ _)]
    simp [tally,Nat.add_assoc,destOK x.1 b]

def reduced (K : Nat) (a : Dict) (us : List Nat) : Rows :=
  us.filterMap fun u =>
    let c := min (K+1) (weight a u)
    if c = 0 then none else some (u,c)
theorem reducedOK {d K : Nat} (r : Rows) (us : List Nat) (s : us ⊆ masks d) :
    reduced K (scatter (dest d) ∅ r) us = Sparse.trim (fastStep d K r us) := by
  induction us with
  | nil => rfl
  | cons x xs ih =>
    have e := scatterOK ∅ r (s (by simp : x ∈ x::xs))
    have t := ih (fun _ h => s (by simp [h]))
    simp only [show weight ∅ x = 0 by simp [weight],Nat.zero_add] at e
    unfold reduced Sparse.trim fastStep at *
    simp only [List.filterMap_cons,List.map_cons,List.filter_cons,e,t]
    split <;> simp_all
end Moon.Scatter
