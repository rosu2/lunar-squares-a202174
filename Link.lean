import Data
namespace Moon
set_option maxHeartbeats 1200000
theorem testOK {d K : Nat} {y m : Nat}
    (h : test d K (build (sq d) (binary d)) (y,m) = true) :
    0 < y ∧ y < 10^(2*d) ∧ 0 < m ∧ m ≤ K ∧ Exactly m y := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨p,b,q,k⟩,e⟩ := h
  rw [fastOK d K (canon (2*d) 9 y) (fun u => u != 0)] at e
  change result d K (vec d K (canon (2*d) 9 y)) = m at e
  have t := (positiveResult (canonLength _ _ _) q k e).2.2
  have g : Fits (2*d) 9 y := ⟨b,fun i => by have := dl y i; omega⟩
  rw [cost g] at t
  exact ⟨p,b,q,k,t⟩

theorem indexed (ys : List Nat) (n i : Nat) (hi : i < ys.length) :
    (ys[i],n+i) ∈ ys.zipIdx n := by
  induction ys generalizing n i with
  | nil => simp at hi
  | cons y ys ih =>
    rw [List.zipIdx_cons]
    cases i with
    | zero => simp
    | succ i =>
      have a : i < ys.length := by simpa using hi
      apply List.mem_cons.mpr; right; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n+1) i a

theorem verified {ys : List Nat} (h : checkData ys = true) :
    ys.length = 2002 ∧ ∀ i, ∀ hi : i < ys.length,
      0 < ys[i] ∧ ys[i] < 10^32 ∧ Exactly (i+1) ys[i] ∧
      ∃ z, Least (i+1) z ∧ z ≤ ys[i] ∧ ∀ d ≥ 16, solve d 2002 (i+1) = some z := by
  simp only [checkData,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro i hi
  have a := h.2 _ (indexed ys 1 i hi)
  rw [Nat.add_comm 1 i] at a
  obtain ⟨p,b,q,k,w⟩ := testOK a
  exact ⟨p,b,w,stabilizes q k p w b⟩
#print axioms verified
end Moon
