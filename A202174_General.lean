import Std
/- Decimal lunar squares, A202174.  Standalone reference dynamic program.
   All integers are natural numbers. Masks use decimal digits 0 and 1.
   Only solve and its dependencies are used for computation. -/
namespace Moon
set_option maxHeartbeats 2000000

-- Decimal encoding and removing a layer
def dig (x i : Nat) := x / 10^i % 10
def pack (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | d+1 => f 0 + 10 * pack (fun i => f (i+1)) d
def Fits (d h x : Nat) := x < 10^d ∧ ∀ i, dig x i ≤ h
def sqDigit (x i : Nat) : Nat → Nat
 | 0 => min (dig x i) (dig x 0)
 | j+1 => max (min (dig x i) (dig x (j+1))) (sqDigit x (i+1) j)
def Square (x y : Nat) := ∀ k, dig y k = sqDigit x 0 k
def sq (d x : Nat) := pack (sqDigit x 0) (2*d)
def mask (d x : Nat) := pack (fun i => min 1 (dig x i)) d
def drop1 (d x : Nat) := pack (fun i => dig x i - 1) d
def Sub (a b : Nat) := ∀ i, dig a i ≤ dig b i

@[simp] theorem dz (i : Nat) : dig 0 i = 0 := by simp [dig]
theorem dl (x i : Nat) : dig x i < 10 := Nat.mod_lt _ (by decide)
theorem ds (x i : Nat) : dig x (i+1) = dig (x/10) i := by
  simp only [dig,Nat.pow_succ',Nat.div_div_eq_div_mul]
theorem high {x d i : Nat} (b : x < 10^d) (t : d ≤ i) : dig x i = 0 := by
  unfold dig
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) t))]

theorem packLT {f : Nat → Nat} (b : ∀ i, f i < 10) (d : Nat) : pack f d < 10^d := by
  induction d generalizing f with
  | zero => simp [pack]
  | succ d ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i => b _)
    have := b 0
    rw [pack,Nat.pow_succ]; omega

theorem read {f : Nat → Nat} (b : ∀ i, f i < 10) {d : Nat}
    (z : ∀ i, d ≤ i → f i = 0) (i : Nat) : dig (pack f d) i = f i := by
  induction d generalizing i f with
  | zero => rw [pack,dz,z i (by omega)]
  | succ d ih =>
    rw [pack]
    cases i with
    | zero => simp [dig,Nat.mod_eq_of_lt (b 0)]
    | succ i =>
      rw [ds,Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (b 0), Nat.zero_add]
      exact ih (fun j => b _) (fun j h => z (j+1) (by omega)) i

theorem encode {x d : Nat} (b : x < 10^d) : pack (dig x) d = x := by
  induction d generalizing x with
  | zero => simp [pack]; simp at b; omega
  | succ d ih =>
    rw [Nat.pow_succ] at b
    rw [pack,show (fun i => dig x (i+1)) = dig (x/10) from funext (ds x),
      ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr b)]
    simpa [dig] using Nat.mod_add_div x 10

theorem dext {x y : Nat} (a : ∀ i, dig x i = dig y i) : x = y := by
  let n := x+y
  have t : n < 10^n := Nat.lt_pow_self (by decide)
  have u : x < 10^n := by unfold n at *; omega
  have v : y < 10^n := by unfold n at *; omega
  exact (encode u).symm.trans ((congrArg (fun f => pack f n) (funext a)).trans (encode v))

theorem packAdd (f g : Nat → Nat) (d : Nat) :
    pack (fun i => f i + g i) d = pack f d + pack g d := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    omega

theorem maskD {x d : Nat} (b : x < 10^d) (i : Nat) :
    dig (mask d x) i = min 1 (dig x i) :=
  read (f:=fun j => min 1 (dig x j)) (by intro; omega)
    (fun j h => by rw [high b h]; rfl) i
theorem maskF {x d : Nat} (b : x < 10^d) : Fits d 1 (mask d x) :=
  ⟨packLT (f:=fun j => min 1 (dig x j)) (by intro; omega) d,
    fun i => by rw [maskD b]; omega⟩
theorem dropD {x d : Nat} (b : x < 10^d) (i : Nat) :
    dig (drop1 d x) i = dig x i - 1 :=
  read (f:=fun j => dig x j - 1) (fun j => by have := dl x j; omega)
    (fun j h => by rw [high b h]) i
theorem splitRoot {x d h : Nat} (b : Fits d (h+1) x) :
    Fits d h (drop1 d x) ∧ Sub (mask d (drop1 d x)) (mask d x) ∧
      drop1 d x + mask d x = x := by
  have t : drop1 d x < 10^d := packLT (f:=fun i => dig x i - 1)
    (fun i => by have := dl x i; omega) d
  refine ⟨⟨t,fun i => ?_⟩,fun i => ?_,?_⟩
  · rw [dropD b.1]; have := b.2 i; omega
  · rw [maskD t,dropD b.1,maskD b.1]; omega
  · unfold drop1 mask
    rw [← packAdd,show (fun i => dig x i - 1 + min 1 (dig x i)) = dig x by
      funext i; omega,encode b.1]

-- Adjoining a layer, projection through squaring, and the width bound
theorem joinRoot {x u d h : Nat} (b : Fits d h x) (a : Fits d 1 u)
    (s : Sub (mask d x) u) (l : h < 9) :
    Fits d (h+1) (x+u) ∧ mask d (x+u) = u ∧ drop1 d (x+u) = x ∧
    ∀ i, dig (x+u) i = dig x i + dig u i := by
  let f := fun i => dig x i + dig u i
  have small (i) : f i < 10 := by have := b.2 i; have := a.2 i; unfold f; omega
  have z (i) (t : d ≤ i) : f i = 0 := by unfold f; rw [high b.1 t,high a.1 t]
  have e : pack f d = x+u := by unfold f; rw [packAdd,encode b.1,encode a.1]
  have B := packLT small d
  rw [e] at B
  have D (i) : dig (x+u) i = dig x i + dig u i := by rw [← e]; exact read small z i
  refine ⟨⟨B,fun i => ?_⟩,dext (fun i => ?_),dext (fun i => ?_),D⟩
  · rw [D]; have := b.2 i; have := a.2 i; omega
  · rw [maskD B,D]; have p := s i; rw [maskD b.1] at p; have := a.2 i; omega
  · rw [dropD B,D]; have p := s i; rw [maskD b.1] at p; have := a.2 i; omega

theorem diagBound {d h x : Nat} (b : Fits d h x) (i j : Nat) :
    sqDigit x i j ≤ h ∧ (2*d ≤ i+j → sqDigit x i j = 0) := by
  induction j generalizing i with
  | zero => rw [sqDigit]; have := b.2 i; have z := high b.1 (i:=i); omega
  | succ j ih =>
    rw [sqDigit]
    have := ih (i+1)
    have p := b.2 i
    have z := high b.1 (i:=i)
    have w := high b.1 (i:=j+1)
    omega

theorem sqD {d x : Nat} (b : x < 10^d) : Square x (sq d x) := by
  have t : Fits d 9 x := ⟨b, fun i => by have := dl x i; omega⟩
  exact read (f:=sqDigit x 0) (fun i => by have := (diagBound t 0 i).1; omega)
    (fun i a => (diagBound t 0 i).2 (by omega))

theorem sqF {d h x : Nat} (b : Fits d h x) : Fits (2*d) h (sq d x) := by
  have t := sqD b.1
  exact ⟨packLT (f:=sqDigit x 0) (fun i => by rw [← t]; exact dl _ _) _,
    fun i => by rw [t]; exact (diagBound b 0 i).1⟩

theorem project {x d : Nat} (b : x < 10^d) :
    mask (2*d) (sq d x) = sq d (mask d x) ∧
    drop1 (2*d) (sq d x) = sq d (drop1 d x) := by
  have D : ∀ i j, min 1 (sqDigit x i j) = sqDigit (mask d x) i j ∧
      sqDigit x i j - 1 = sqDigit (drop1 d x) i j := by
    intro i j
    induction j generalizing i with
    | zero => simp only [sqDigit,maskD b,dropD b]; omega
    | succ j ih => simp only [sqDigit,maskD b,dropD b]; have := ih (i+1); omega
  have a : Fits d (8+1) x := ⟨b,fun i => by have := dl x i; omega⟩
  have l := (sqF a).1
  constructor
  · apply dext; intro i
    rw [maskD l,sqD b,sqD (maskF b).1]; exact (D 0 i).1
  · apply dext; intro i
    rw [dropD l,sqD b,sqD (splitRoot a).1.1]; exact (D 0 i).2

theorem diagSelf (x i j k : Nat) (a : i ≤ k) (b : i+j = k+k) :
    dig x k ≤ sqDigit x i j := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = k := by omega
    have : i = 0 := by omega
    simp [this,sqDigit]
  | succ j ih =>
    rw [sqDigit]
    by_cases t : i = k
    · have : j+1 = k := by omega
      rw [this,t]; omega
    · have := ih (i+1) (by omega) (by omega); omega

theorem extent {x y d : Nat} (s : Square x y) (l : y < 10^(2*d)) : x < 10^d := by
  have aux (n : Nat) : x < 10^(d+n) → x < 10^d := by
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro b
      have z := high l (i:=d+n+(d+n)) (by omega)
      rw [s] at z
      have a := diagSelf x 0 (d+n+(d+n)) (d+n) (by omega) (by omega)
      have t : dig x (d+n) = 0 := by omega
      rw [Nat.add_succ,Nat.pow_succ] at b
      have e := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 10) : 0 < 10^(d+n))).mpr
        (show x < 10 * 10^(d+n) by omega)
      unfold dig at t
      rw [Nat.mod_eq_of_lt e] at t
      apply ih
      have t1 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 10))).mp
        (show x / 10^(d+n) < 1 by omega)
      simpa using t1
  exact aux x (Nat.lt_of_le_of_lt (by omega : x ≤ d+x) (Nat.lt_pow_self (by decide)))

theorem zeroSq (d : Nat) : sq d 0 = 0 :=
  by
    apply dext
    intro i
    rw [dz]
    have f : Fits d 0 0 := ⟨Nat.pow_pos (by decide),by simp⟩
    have := (sqF f).2 i
    omega

-- An exact path semantics independent of the compressed vector
def masks (d : Nat) := (List.range (10^d)).filter
  (fun x => decide (∀ i : Fin d, dig x i.val ≤ 1))
theorem inMask {x d : Nat} : x ∈ masks d ↔ Fits d 1 x := by
  simp only [masks,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨b,t⟩
    refine ⟨b,fun i => ?_⟩
    by_cases h : i < d
    · exact t ⟨i,h⟩
    · rw [high b (by omega)]; decide
  · exact fun t => ⟨t.1,fun i => t.2 _⟩

def preds (d u : Nat) := (masks d).filter
  (fun v => decide (∀ i : Fin d, dig v i.val ≤ dig u i.val))
theorem inPred {d u v : Nat} : v ∈ preds d u ↔ v ∈ masks d ∧ Sub v u := by
  simp only [preds,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨b,t⟩
    refine ⟨b,fun i => ?_⟩
    by_cases h : i < d
    · exact t ⟨i,h⟩
    · rw [high (inMask.mp b).1 (by omega)]; omega
  · exact fun t => ⟨t.1,fun i => t.2 _⟩

def canon (w : Nat) : Nat → Nat → List Nat
 | 0,_ => []
 | h+1,y => mask w y :: canon w h (drop1 w y)

theorem cost {d h x : Nat} (a : Fits d h x) : (canon d h x).sum = x := by
  induction h generalizing x with
  | zero =>
    simp [canon]
    apply dext; intro i; rw [dz]; have := a.2 i; omega
  | succ h ih =>
    obtain ⟨b,_,e⟩ := splitRoot a
    rw [canon,List.sum_cons,ih b]; omega

def paths (d : Nat) : List Nat → Nat → List Nat
 | [],u => if u = 0 then [0] else []
 | t::ts,u => if sq d u = t then
    ((preds d u).flatMap (paths d ts)).map (· + u) else []

theorem inPath {d x u : Nat} {ts : List Nat} (l : ts.length ≤ 9) (m : u ∈ masks d) :
    x ∈ paths d ts u ↔ Fits d ts.length x ∧ mask d x = u ∧
      canon (2*d) ts.length (sq d x) = ts := by
  induction ts generalizing x u with
  | nil =>
    have z : mask d 0 = 0 := by
      apply dext; intro i; rw [maskD (Nat.pow_pos (by decide)),dz]; rfl
    have t : Fits d 0 x ↔ x = 0 := by
      constructor
      · intro f; apply dext; intro i; rw [dz]; have := f.2 i; omega
      · rintro rfl; exact ⟨Nat.pow_pos (by decide),by simp⟩
    simp only [paths,List.length_nil,t,canon]
    split <;> simp_all <;> omega
  | cons t ts ih =>
    simp only [List.length_cons] at l ⊢
    have h : ts.length < 9 := by omega
    rw [paths,canon]
    constructor
    · intro hx
      split at hx
      · rename_i e
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,hv,rz⟩ := List.mem_flatMap.mp hz
        obtain ⟨mv,sv⟩ := inPred.mp hv
        obtain ⟨fz,ez,cz⟩ := (ih (by omega) mv).mp rz
        subst v
        obtain ⟨f,em,ed,_⟩ := joinRoot fz (inMask.mp m) sv h
        refine ⟨f,em,?_⟩
        rw [(project f.1).1,(project f.1).2,em,ed,e,cz]
      · simp at hx
    · rintro ⟨f,em,e⟩
      rw [(project f.1).1,(project f.1).2,em] at e
      obtain ⟨et,ec⟩ := List.cons.inj e
      simp only [et,↓reduceIte]
      obtain ⟨g,s,r⟩ := splitRoot f
      rw [em] at s r
      have mv := inMask.mpr (maskF g.1)
      exact List.mem_map.mpr ⟨drop1 d x,List.mem_flatMap.mpr
        ⟨_,inPred.mpr ⟨mv,s⟩,(ih (by omega) mv).mpr ⟨g,rfl,ec⟩⟩,r⟩

theorem uniqueFlat {us : List Nat} {p : Nat → List Nat} (nd : us.Nodup)
    (single : ∀ u ∈ us, (p u).Nodup)
    (unique : ∀ u ∈ us, ∀ v ∈ us, ∀ x, x ∈ p u → x ∈ p v → u = v) :
    (us.flatMap p).Nodup := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨single _ (by simp),ih nd.2 (fun v hv => single v (by simp [hv]))
      (fun v hv w hw => unique v (by simp [hv]) w (by simp [hw])),?_⟩
    rintro x hx y hy rfl
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hy
    exact nd.1 ((unique u (by simp) v (by simp [hv]) _ hx h).symm ▸ hv)

theorem pathND {d : Nat} {ts : List Nat} (l : ts.length ≤ 9) (us : List Nat)
    (nd : us.Nodup) (ss : us ⊆ masks d) : (us.flatMap (paths d ts)).Nodup := by
  have uniq : ∀ u ∈ us, ∀ v ∈ us, ∀ x, x ∈ paths d ts u → x ∈ paths d ts v → u = v :=
    fun u hu v hv x a b => ((inPath l (ss hu)).mp a).2.1.symm.trans ((inPath l (ss hv)).mp b).2.1
  induction ts generalizing us with
  | nil => apply uniqueFlat nd _ uniq; intro u _; rw [paths]; split <;> simp
  | cons t ts ih =>
    apply uniqueFlat nd _ uniq
    intro u _
    rw [paths]
    split
    · have h : ts.length ≤ 9 := by simp at l; omega
      have sub : preds d u ⊆ masks d := fun _ a => (inPred.mp a).1
      have n : (preds d u).Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)
      have a := ih h _ n sub (fun v hv w hw x e f =>
        ((inPath h (sub hv)).mp e).2.1.symm.trans ((inPath h (sub hw)).mp f).2.1)
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {x y} ne e => ne (Nat.add_right_cancel e)) a
    · simp

-- Clipped vector counts and distinct positive integer roots
abbrev Vec := Nat → Nat
def total (v : Vec) (us : List Nat) := (us.map v).sum
def plus (d K t : Nat) (v : Vec) (u : Nat) :=
  if sq d u = t then min (K+1) (total v (preds d u)) else 0
def vec (d K : Nat) : List Nat → Vec
 | [] => fun u => if u = 0 then 1 else 0
 | t::ts => plus d K t (vec d K ts)

theorem sumClip {K : Nat} {v : Vec} {p : Nat → List Nat} {us : List Nat}
    (eq : ∀ u ∈ us, v u = min (K+1) (p u).length) :
    min (K+1) (total v us) = min (K+1) (us.flatMap p).length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have a := eq u (by simp)
    have b := ih (fun i h => eq i (by simp [h]))
    rw [show total v (u::us) = v u + total v us by simp [total],
      List.flatMap_cons,List.length_append]
    omega

theorem correctVec (d K : Nat) (ts : List Nat) (u : Nat) :
    vec d K ts u = min (K+1) (paths d ts u).length := by
  induction ts generalizing u with
  | nil => simp only [vec,paths]; split <;> simp <;> omega
  | cons t ts ih =>
    rw [vec,plus,paths]
    split
    · rw [List.length_map]; exact sumClip (fun i _ => ih i)
    · simp

def finalMasks (d : Nat) := (masks d).filter (fun u => u != 0)
def roots (d : Nat) (ts : List Nat) := (finalMasks d).flatMap (paths d ts)
def result (d K : Nat) (v : Vec) := min (K+1) (total v (finalMasks d))
theorem correctCount (d K : Nat) (ts : List Nat) :
    result d K (vec d K ts) = min (K+1) (roots d ts).length :=
  sumClip (fun i _ => correctVec d K ts i)

theorem positiveMask {x d : Nat} (b : x < 10^d) : mask d x ≠ 0 ↔ 0 < x := by
  constructor
  · intro a
    by_cases t : x = 0
    · subst x; apply False.elim; apply a; apply dext; intro i; rw [maskD b,dz]; rfl
    omega
  · intro a e
    have z : x = 0 := by
      apply dext; intro i
      have p := maskD b i
      rw [e,dz] at p; rw [dz]; omega
    omega

theorem rootIff {d x : Nat} {ts : List Nat} (l : ts.length = 9) :
    x ∈ roots d ts ↔ 0 < x ∧ x < 10^d ∧ canon (2*d) 9 (sq d x) = ts := by
  simp only [roots,List.mem_flatMap,finalMasks,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨u,⟨b,g⟩,p⟩
    obtain ⟨f,r,c⟩ := (inPath (by omega : ts.length ≤ 9) b).mp p
    rw [l] at c
    exact ⟨(positiveMask f.1).mp (r.symm ▸ g),f.1,c⟩
  · rintro ⟨a,b,c⟩
    have m := inMask.mpr (maskF b)
    refine ⟨_,⟨m,(positiveMask b).mpr a⟩,(inPath (by omega) m).mpr ?_⟩
    rw [l]; exact ⟨⟨b,fun i => by have := dl x i; omega⟩,rfl,c⟩

theorem rootsND {d : Nat} {ts : List Nat} (l : ts.length = 9) : (roots d ts).Nodup :=
  pathND (by omega) _ (List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range))
    (fun _ h => (List.mem_filter.mp h).1)

def Exactly (m y : Nat) := ∃ xs : List Nat, xs.Nodup ∧ xs.length = m ∧
    ∀ x, x ∈ xs ↔ 0 < x ∧ Square x y

theorem rootSpec {d y : Nat} (b : y < 10^(2*d)) {ts : List Nat}
    (l : ts.length = 9) (a : canon (2*d) 9 y = ts) (x : Nat) :
    x ∈ roots d ts ↔ 0 < x ∧ Square x y := by
  rw [rootIff l]
  constructor
  · rintro ⟨p,t,c⟩
    have f : Fits d 9 x := ⟨t,fun i => by have := dl x i; omega⟩
    have g : Fits (2*d) 9 y := ⟨b,fun i => by have := dl y i; omega⟩
    have e : sq d x = y := (cost (sqF f)).symm.trans
      ((congrArg List.sum (c.trans a.symm)).trans (cost g))
    exact ⟨p,e ▸ sqD t⟩
  · rintro ⟨p,s⟩
    have t := extent s b
    have e : sq d x = y := dext (fun i => (sqD t i).trans (s i).symm)
    exact ⟨p,t,by rw [e,a]⟩

theorem positiveResult {d m K : Nat} {ts : List Nat} (l : ts.length = 9)
    (p : 0 < m) (k : m ≤ K) (r : result d K (vec d K ts) = m) :
    0 < ts.sum ∧ ts.sum < 10^(2*d) ∧ Exactly m ts.sum := by
  rw [correctCount] at r
  have e : (roots d ts).length = m := by omega
  obtain ⟨x,hx⟩ : ∃ x, x ∈ roots d ts := by
    cases t : roots d ts with
    | nil => rw [t] at e; simp at e; omega
    | cons x xs => exact ⟨x,by simp⟩
  obtain ⟨g,t,c⟩ := (rootIff l).mp hx
  have f : Fits d 9 x := ⟨t,fun i => by have := dl x i; omega⟩
  have a := cost (sqF f)
  rw [c] at a
  have b := (sqF f).1
  have pos : 0 < sq d x := by
    by_cases z : sq d x = 0
    · have h := sqD t
      rw [z] at h
      have := extent (d:=0) h (by decide)
      simp at this; omega
    omega
  exact ⟨by omega,by omega,_,rootsND l,e,rootSpec (by omega : ts.sum < 10^(2*d)) l (by rw [a,c])⟩

-- Executable pruning and minimum-cost dominance
abbrev State := Nat × Vec
def Live (d K : Nat) (v : Vec) := ∃ u ∈ masks d, 0 < v u ∧ v u ≤ K
def EqV (d : Nat) (a b : Vec) := ∀ u ∈ masks d, a u = b u
def Below (d : Nat) (a b : State) := a.1 ≤ b.1 ∧ EqV d a.2 b.2

theorem reflB (d : Nat) (a : State) : Below d a a :=
  ⟨Nat.le_refl _,fun _ _ => rfl⟩
theorem transB {d : Nat} {a b c : State} (e : Below d a b) (f : Below d b c) :
    Below d a c := ⟨Nat.le_trans e.1 f.1,fun i h => (e.2 i h).trans (f.2 i h)⟩

theorem eqTotal {d : Nat} {a b : Vec} (e : EqV d a b) {us : List Nat} (s : us ⊆ masks d) :
    total a us = total b us := by
  unfold total
  rw [List.map_congr_left (fun i h => e i (s h))]

theorem traceLive {d K : Nat} {v : Vec} {us : List Nat} (s : us ⊆ masks d)
    (a : 0 < min (K+1) (total v us)) (b : min (K+1) (total v us) ≤ K) : Live d K v := by
  induction us with
  | nil => simp [total] at a
  | cons i us ih =>
    have t : total v (i::us) = v i + total v us := by simp [total]
    by_cases p : 0 < v i
    · exact ⟨i,s (by simp),p,by omega⟩
    exact ih (fun j h => s (by simp [h])) (by omega) (by omega)

theorem traceStep {d K t : Nat} {v : Vec} (a : Live d K (plus d K t v)) :
    Live d K v ∧ t ∈ (masks d).map (sq d) := by
  obtain ⟨u,h,p,b⟩ := a
  unfold plus at p b
  split at p
  · rename_i e
    simp only [e,↓reduceIte] at b
    exact ⟨traceLive (fun _ i => (inPred.mp i).1) p b,List.mem_map.mpr ⟨_,h,e⟩⟩
  · omega

def advance (d K t : Nat) (a : State) : State := (t+a.1,plus d K t a.2)
def expand (d K : Nat) (xs : List State) :=
  xs.flatMap fun a => ((masks d).map (sq d)).eraseDups.map fun t => advance d K t a

def liveB (d K : Nat) (v : Vec) := (masks d).any fun i => decide (0 < v i ∧ v i ≤ K)
def eqB (d : Nat) (v w : Vec) := (masks d).all fun i => decide (v i = w i)
def keep (d K : Nat) (xs : List State) := xs.filter fun a =>
  liveB d K a.2 && !(xs.any fun b => decide (b.1 < a.1) && eqB d b.2 a.2)

theorem kept {d K : Nat} {xs : List State} {a : State} :
    a ∈ keep d K xs ↔ a ∈ xs ∧ Live d K a.2 ∧
    ¬∃ b ∈ xs, b.1 < a.1 ∧ EqV d b.2 a.2 := by
  simp only [keep,List.mem_filter,Bool.and_eq_true,liveB,List.any_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,eqB,decide_eq_true_eq,Live,EqV]
  <;> simp

theorem cheaper {d K : Nat} {xs : List State} (a : State) (ha : a ∈ xs) (p : Live d K a.2) :
    ∃ b ∈ keep d K xs, Below d b a := by
  by_cases t : ∃ b ∈ xs, b.1 < a.1 ∧ EqV d b.2 a.2
  · obtain ⟨b,h,l,e⟩ := t
    have q : Live d K b.2 := by
      obtain ⟨u,m,r⟩ := p
      exact ⟨u,m,by rw [e u m]; exact r⟩
    obtain ⟨c,g,w⟩ := cheaper b h q
    exact ⟨c,g,transB w ⟨Nat.le_of_lt l,e⟩⟩
  · exact ⟨a,kept.mpr ⟨ha,p,t⟩,reflB _ _⟩
termination_by a.1

def initial : State := (0,fun u => if u = 0 then 1 else 0)
def dp (d K : Nat) : Nat → List State
 | 0 => [initial]
 | n+1 => keep d K (expand d K (dp d K n))
def eval (d K : Nat) (ts : List Nat) : State := (ts.sum,vec d K ts)
theorem sound {d K n : Nat} {a : State} (h : a ∈ dp d K n) :
    ∃ ts, ts.length = n ∧ a = eval d K ts := by
  induction n generalizing a with
  | zero =>
    simp [dp] at h
    exact ⟨[],rfl,h⟩
  | succ n ih =>
    rw [dp] at h
    obtain ⟨b,m,g⟩ := List.mem_flatMap.mp (kept.mp h).1
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨ts,l,rfl⟩ := ih m
    exact ⟨t::ts,by simp [l],rfl⟩

theorem cover {d K : Nat} (ts : List Nat) (h : Live d K (vec d K ts)) :
    ∃ a ∈ dp d K ts.length, Below d a (eval d K ts) := by
  induction ts with
  | nil => exact ⟨initial,by simp [dp],reflB _ _⟩
  | cons t ts ih =>
    rw [vec] at h
    obtain ⟨p,g⟩ := traceStep h
    obtain ⟨a,m,w⟩ := ih p
    have b : advance d K t a ∈ expand d K (dp d K ts.length) :=
      List.mem_flatMap.mpr ⟨a,m,List.mem_map.mpr ⟨t,List.mem_eraseDups.mpr g,rfl⟩⟩
    have eq : plus d K t a.2 = plus d K t (vec d K ts) := by
      funext u
      have e : total a.2 (preds d u) = total (vec d K ts) (preds d u) :=
        eqTotal w.2 (fun _ i => (inPred.mp i).1)
      simp [plus,e]
    obtain ⟨c,hc,q⟩ := cheaper (d:=d) (K:=K) _ b (by simp only [advance,eq]; exact h)
    exact ⟨c,hc,transB q ⟨Nat.add_le_add_left w.1 t,fun i _ => congrFun eq i⟩⟩

-- Global correctness and finite search limits

def candidates (d K m : Nat) :=
  ((dp d K 9).filter fun a => decide (result d K a.2 = m)).map Prod.fst

def solve (d K m : Nat) := (candidates d K m).min?

theorem canonLength (d h y : Nat) : (canon d h y).length = h := by
  induction h generalizing y with
  | zero => rfl
  | succ h ih => simp [canon,ih]

theorem candidateOK {d K m y : Nat} (p : 0 < m) (k : m ≤ K) (h : y ∈ candidates d K m) :
    0 < y ∧ y < 10^(2*d) ∧ Exactly m y := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,g⟩ := List.mem_filter.mp ha
  obtain ⟨ts,l,rfl⟩ := sound b
  exact positiveResult (d:=d) (K:=K) l p k (of_decide_eq_true g)

theorem better {d K m y : Nat} (p : 0 < m) (k : m ≤ K) (b : y < 10^(2*d))
    (t : Exactly m y) : ∃ z ∈ candidates d K m, z ≤ y := by
  let ts := canon (2*d) 9 y
  have l : ts.length = 9 := canonLength _ _ _
  have e : (roots d ts).length = m := by
    obtain ⟨xs,nd,len,ok⟩ := t
    have eq (x) : x ∈ roots d ts ↔ x ∈ xs := (rootSpec b l rfl x).trans (ok x).symm
    have u := (rootsND (d:=d) l).length_le_of_subset
      (show roots d ts ⊆ xs from fun x h => (eq x).mp h)
    have v := nd.length_le_of_subset (show xs ⊆ roots d ts from fun x h => (eq x).mpr h)
    omega
  have r : result d K (vec d K ts) = m := by rw [correctCount,e]; omega
  have sub : finalMasks d ⊆ masks d := fun _ h => (List.mem_filter.mp h).1
  have h : Live d K (vec d K ts) :=
    traceLive sub (by unfold result at r; omega) (by unfold result at r; omega)
  obtain ⟨a,ha,w⟩ := cover ts h
  rw [l] at ha
  have er : result d K a.2 = m := by
    unfold result
    rw [eqTotal w.2 sub]
    exact r
  have f : Fits (2*d) 9 y := ⟨b,fun i => by have := dl y i; omega⟩
  exact ⟨a.1,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true er⟩,rfl⟩,
    Nat.le_trans w.1 (Nat.le_of_eq (cost f))⟩

def Least (m y : Nat) := 0 < y ∧ Exactly m y ∧ ∀ z : Nat, 0 < z → Exactly m z → y ≤ z

theorem solve_some_iff {d K m y : Nat} (p : 0 < m) (k : m ≤ K) :
    solve d K m = some y ↔ y < 10^(2*d) ∧ Least m y := by
  rw [solve,List.min?_eq_some_iff]
  constructor
  · rintro ⟨hy,small⟩
    obtain ⟨q,b,t⟩ := candidateOK p k hy
    refine ⟨b,q,t,?_⟩
    intro z _ hz
    by_cases a : z < 10^(2*d)
    · obtain ⟨u,h,r⟩ := better p k a hz
      exact Nat.le_trans (small u h) r
    omega
  · rintro ⟨b,_,t,w⟩
    have ge (z) (h : z ∈ candidates d K m) : y ≤ z := by
      obtain ⟨a,_,g⟩ := candidateOK p k h
      exact w z a g
    obtain ⟨z,h,r⟩ := better p k b t
    exact ⟨Nat.le_antisymm r (ge z h) ▸ h,ge⟩

theorem solve_none_iff {d K m : Nat} (p : 0 < m) (k : m ≤ K) :
    solve d K m = none ↔ ∀ y : Nat, 0 < y → Exactly m y → 10^(2*d) ≤ y := by
  constructor
  · intro e y _ hy
    rw [solve,List.min?_eq_none_iff] at e
    apply Nat.le_of_not_gt
    intro b
    obtain ⟨z,h,_⟩ := better p k b hy
    simp [e] at h
  · intro h
    cases e : solve d K m with
    | none => rfl
    | some y =>
      obtain ⟨b,q,t,_⟩ := (solve_some_iff p k).mp e
      have := h y q t
      omega


-- Any existing witness suffices to fix a complete finite search.
theorem stabilizes {d K m y : Nat} (p : 0 < m) (k : m ≤ K) (q : 0 < y)
    (h : Exactly m y) (b : y < 10^(2*d)) :
    ∃ z, Least m z ∧ z ≤ y ∧ ∀ e ≥ d, solve e K m = some z := by
  cases t : solve d K m with
  | none =>
    have := (solve_none_iff p k).mp t y q h
    omega
  | some z =>
    obtain ⟨r,w⟩ := (solve_some_iff p k).mp t
    refine ⟨z,w,w.2.2 y q h,?_⟩
    intro e g
    exact (solve_some_iff p k).mpr ⟨Nat.lt_of_lt_of_le r
      (Nat.pow_le_pow_right (by decide) (by omega)),w⟩

#print axioms solve_some_iff
#print axioms solve_none_iff
#print axioms stabilizes
end Moon
