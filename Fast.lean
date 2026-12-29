import A202174_General
namespace Moon
set_option maxHeartbeats 2000000

def binary : Nat → List Nat
 | 0 => [0]
 | d+1 => (binary d).flatMap fun x => [10*x,10*x+1]

theorem binaryOK (d : Nat) : (binary d).Perm (masks d) := by
  have nd (n) : (binary n).Nodup := by
    induction n with
    | zero => simp [binary]
    | succ n ih =>
      rw [binary]
      apply uniqueFlat ih
      · intro u _; simp
      · intro u _ v _ x a b; simp at a b; omega
  apply (List.perm_ext_iff_of_nodup (nd d) (List.Pairwise.filter _ List.nodup_range)).mpr
  intro x
  change x ∈ binary d ↔ x ∈ masks d
  rw [inMask]
  induction d generalizing x with
  | zero =>
    simp only [binary,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by decide,by simp⟩
    · intro h; have := h.1; simp at this; exact this
  | succ d ih =>
    rw [binary,List.mem_flatMap]
    constructor
    · rintro ⟨a,b,h⟩
      have f := (ih a).mp b
      have e := f.1
      simp at h
      refine ⟨by rw [Nat.pow_succ]; omega,fun i => ?_⟩
      cases i with
      | zero => simp [dig]; omega
      | succ i => rw [ds,show x/10 = a by omega]; exact f.2 i
    · intro f
      have t := f.1
      rw [Nat.pow_succ] at t
      have r := f.2 0
      simp [dig] at r
      refine ⟨x/10,(ih _).mpr ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr t,
        fun i => by rw [← ds];exact f.2 _⟩,?_⟩
      simp; omega

abbrev Index := Std.HashMap Nat (List Nat)
def getF (a : Index) (t : Nat) := a[t]?.getD []
def build (key : Nat → Nat) (xs : List Nat) : Index :=
  xs.foldr (fun u a => a.insert (key u) (u :: getF a (key u))) ∅
theorem lookup (key : Nat → Nat) (xs : List Nat) (t : Nat) :
    getF (build key xs) t = xs.filter (fun u => key u == t) := by
  induction xs with
  | nil => simp [getF,build]
  | cons x xs ih =>
    change getF ((build key xs).insert (key x) (x :: getF (build key xs) (key x))) t = _
    by_cases e : key x = t
    · simp [e,getF] at ih ⊢; exact ih
    · simp [e,getF,Std.HashMap.getElem?_insert] at ih ⊢; exact ih

abbrev Rows := List (Nat × Nat)
def tally (a : Rows) (p : Nat → Bool) :=
  (a.map (fun r => if p r.1 then r.2 else 0)).sum
def Rep (d : Nat) (a : Rows) (v : Vec) :=
  ∀ p : Nat → Bool, tally a p = total v ((masks d).filter p)

theorem sumPerm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h g => exact h.trans g

theorem repRows {d : Nat} {us : List Nat} (v : Vec) (sel : Nat → Bool)
    (e : us.Perm ((masks d).filter sel)) (z : ∀ u, sel u = false → v u = 0) :
    Rep d (us.map fun u => (u,v u)) v := by
  intro p
  unfold tally total
  rw [List.map_map,sumPerm (e.map _)]
  generalize masks d = ms
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    by_cases a : sel x = true <;> by_cases b : p x = true <;>
      simp [a,b,Function.comp_def] at ih ⊢ <;> first | exact ih | simp [z x (by simp_all),ih]

def belowB (d u v : Nat) := decide (∀ i : Fin d, dig v i.val ≤ dig u i.val)
def fastStep (d K : Nat) (a : Rows) (us : List Nat) : Rows :=
  us.map fun u => (u,min (K+1) (tally a (belowB d u)))
def start : Rows := [(0,1)]
def fast (d K : Nat) (a : Index) : List Nat → Rows
 | [] => start
 | t::ts => fastStep d K (fast d K a ts) (getF a t)

theorem startOK (d : Nat) : Rep d start initial.2 := by
  have f : [0].Perm ((masks d).filter fun u => u == 0) := by
    apply (List.perm_ext_iff_of_nodup (by simp)
      (List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range))).mpr
    have h : 0 ∈ masks d := inMask.mpr ⟨Nat.pow_pos (by decide),by simp⟩
    change ∀ x, x ∈ [0] ↔ x ∈ (masks d).filter (fun u => u == 0)
    intro x; simp only [List.mem_singleton,List.mem_filter,beq_iff_eq]; grind
  exact repRows initial.2 _ f (by intro i hi; simp at hi; simp [initial,hi])

theorem fastOK (d K : Nat) (ts : List Nat) :
    Rep d (fast d K (build (sq d) (binary d)) ts) (vec d K ts) := by
  induction ts with
  | nil => exact startOK d
  | cons t ts ih =>
    rw [fast,lookup,vec]
    have h := (binaryOK d).filter (fun u => sq d u == t)
    unfold fastStep
    have e := repRows (plus d K t (vec d K ts)) _ h
      (by intro u hu; simp at hu; simp [plus,hu])
    have same : (List.filter (fun u => sq d u == t) (binary d)).map
        (fun u => (u,min (K+1) (tally (fast d K (build (sq d) (binary d)) ts) (belowB d u)))) =
        (List.filter (fun u => sq d u == t) (binary d)).map
        (fun u => (u,plus d K t (vec d K ts) u)) := by
      apply List.map_congr_left
      intro i hi
      have g : sq d i = t := by simpa using (List.mem_filter.mp hi).2
      rw [ih (belowB d i),plus]
      simp only [g,↓reduceIte]; rfl
    rw [same]; exact e
end Moon
