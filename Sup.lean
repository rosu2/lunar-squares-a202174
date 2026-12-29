import Fast
namespace Moon
set_option maxHeartbeats 2000000
-- Supersets of one support, in decimal mask notation
def supers : Nat → Nat → List Nat
 | 0,_ => [0]
 | d+1,v => (supers d (v/10)).flatMap fun a =>
      if v%10 = 0 then [10*a,10*a+1] else [10*a+1]

theorem supCover {u v d : Nat} (m : u ∈ masks d) (h : belowB d u v = true) :
    u ∈ supers d v := by
  have f := inMask.mp m
  clear m
  unfold belowB at h
  rw [decide_eq_true_eq] at h
  induction d generalizing u v with
  | zero => have := f.1; simp at this; simp [this,supers]
  | succ d ih =>
    have b := f.1; rw [Nat.pow_succ] at b
    have q : Fits d 1 (u/10) :=
      ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr b,fun i => by rw [← ds]; exact f.2 _⟩
    have r (i : Fin d) : dig (v/10) i.val ≤ dig (u/10) i.val := by
      rw [← ds,← ds]; exact h ⟨i.val+1,by omega⟩
    have g := h ⟨0,by omega⟩
    have a := f.2 0
    simp [dig] at g a
    rw [supers]
    apply List.mem_flatMap.mpr
    refine ⟨_,ih r q,?_⟩
    split <;> simp <;> omega

abbrev Next := Std.HashMap Nat (List Nat)
def future (d v : Nat) := ((supers d v).map (sq d)).eraseDups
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
  (r.flatMap (fun x => options d a x.1)).eraseDups

theorem tallyPos {a : Rows} {p : Nat → Bool} (h : 0 < tally a p) :
    ∃ r ∈ a, p r.1 = true := by
  induction a with
  | nil => simp [tally] at h
  | cons x xs ih =>
    by_cases e : p x.1 = true
    · exact ⟨_,by simp,e⟩
    · have g : 0 < tally xs p := by simpa [tally,e] using h
      obtain ⟨r,m,q⟩ := ih g
      exact ⟨r,by simp [m],q⟩
def ix (d : Nat) := build (sq d) (binary d)
def nx (d : Nat) := indexNext d (binary d)
def liveR (K : Nat) (a : Rows) := a.any fun r => decide (0 < r.2 ∧ r.2 ≤ K)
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
    · rw [todo,List.mem_eraseDups]
      apply List.mem_flatMap.mpr
      refine ⟨_,z,?_⟩
      rw [nx,optEq,future,List.mem_eraseDups]
      exact List.mem_map.mpr ⟨u,supCover m s,e⟩
    · rw [liveR,List.any_eq_true,fast,fastStep]
      have j : u ∈ getF (ix d) t := by
        rw [ix,lookup]
        exact List.mem_filter.mpr ⟨(binaryOK d).mem_iff.mpr m,beq_iff_eq.mpr e⟩
      exact ⟨_,List.mem_map.mpr ⟨u,j,rfl⟩,decide_eq_true ⟨g,b⟩⟩
  · omega
end Moon
