import Lower
namespace Moon
set_option maxHeartbeats 2000000
def uniq (xs : List Nat) := (Std.HashSet.ofList xs).toList
theorem inUniq {x : Nat} {xs : List Nat} : x ∈ uniq xs ↔ x ∈ xs := by
  simp [uniq]
-- Integer masks with on-the-fly validation.
def compress : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,x => min 1 (x%10) + 2 * compress n (x/10)
theorem bitEq (d x i : Nat) :
    (compress d x).testBit i = true ↔ i < d ∧ 0 < dig x i := by
  induction d generalizing i x with
  | zero => simp [compress]
  | succ d ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero,compress,decide_eq_true_eq]
      simp [dig]; omega
    | succ i =>
      rw [Nat.testBit_succ,compress,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega),Nat.zero_add,ih,ds]
      omega

def valid : Nat → Nat → Bool
 | 0,_ => true
 | n+1,x => (x%10 ≤ 1) && valid n (x/10)
theorem validOK {d x : Nat} (b : valid d x = true) (i : Nat) (h : i < d) : dig x i ≤ 1 := by
  induction d generalizing x i with
  | zero => omega
  | succ d ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at b
    cases i with
    | zero => simpa [dig] using b.1
    | succ i => rw [ds]; exact ih b.2 i (by omega)

def subsetB (w z : Nat) := (w &&& z) == z
theorem bitSub {d v : Nat} (u : Nat) (h : valid d v = true) :
    subsetB (compress d u) (compress d v) = belowB d u v := by
  apply Bool.eq_iff_iff.mpr
  rw [subsetB,beq_iff_eq,belowB,decide_eq_true_eq]
  constructor
  · intro e i
    have a := validOK h i.val i.isLt
    by_cases b : 0 < dig v i.val
    · have k := (bitEq d v i.val).mpr ⟨i.isLt,b⟩
      have j := congrArg (fun w => Nat.testBit w i.val) e
      simp only [Nat.testBit_and,k,Bool.and_true] at j
      have := (bitEq _ _ _).mp j
      omega
    omega
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases a : (compress d v).testBit i = true
    · obtain ⟨l,p⟩ := (bitEq _ _ _).mp a
      have b := (bitEq d u i).mpr ⟨l,Nat.lt_of_lt_of_le p (e ⟨i,l⟩)⟩
      simp [b]
    · simp [a]

def coded (d : Nat) (a : Rows) := a.map fun r => (compress d r.1,r.2)
def quicker (d K : Nat) (a : Rows) (us : List Nat) : Rows :=
  if a.all (fun r => valid d r.1) then
    let w := coded d a
    us.map fun u => (u,min (K+1) (tally w (subsetB (compress d u))))
  else fastStep d K a us
theorem quickEq (d K : Nat) (a : Rows) (us : List Nat) : quicker d K a us = fastStep d K a us := by
  unfold quicker; split
  · rename_i h
    unfold fastStep
    apply List.map_congr_left
    intro u _
    have e : tally (coded d a) (subsetB (compress d u)) = tally a (belowB d u) := by
      unfold tally coded
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro r m
      simp only [Function.comp_apply,bitSub u (List.all_eq_true.mp h r m)]
    simp only [e]
  · rfl
end Moon
