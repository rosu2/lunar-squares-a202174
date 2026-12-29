import Final
namespace Moon
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def cut := 112 * 10^28
def boundRoot := 12 * 10^14

theorem leading {x y : Nat} (s : Square x y) (b : x < 10^16) :
    dig y 30 = dig x 15 ∧ dig y 29 = min (dig x 15) (dig x 14) ∧
    dig y 28 = max (dig x 14) (min (dig x 15) (dig x 13)) := by
  have z16 := high b (i:=16) (by decide)
  have z17 := high b (i:=17) (by decide)
  have z18 := high b (i:=18) (by decide)
  have z19 := high b (i:=19) (by decide)
  have z20 := high b (i:=20) (by decide)
  have z21 := high b (i:=21) (by decide)
  have z22 := high b (i:=22) (by decide)
  have z23 := high b (i:=23) (by decide)
  have z24 := high b (i:=24) (by decide)
  have z25 := high b (i:=25) (by decide)
  have z26 := high b (i:=26) (by decide)
  have z27 := high b (i:=27) (by decide)
  have z28 := high b (i:=28) (by decide)
  have z29 := high b (i:=29) (by decide)
  have z30 := high b (i:=30) (by decide)
  constructor
  · rw [s]
    simp only [sqDigit,Nat.reduceAdd,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,Nat.min_zero,Nat.zero_min,Nat.zero_max,Nat.max_zero,Nat.min_self]
    <;> omega
  constructor
  · rw [s]
    simp only [sqDigit,Nat.reduceAdd,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,Nat.min_zero,Nat.zero_min,Nat.zero_max,Nat.max_zero]
    <;> omega
  · rw [s]
    simp only [sqDigit,Nat.reduceAdd,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,Nat.min_zero,Nat.zero_min,Nat.zero_max,Nat.max_zero,Nat.min_self]
    <;> omega

theorem sep (x i : Nat) : dig x i + 10 * (x/10^(i+1)) = x/10^i := by
  rw [dig,Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem window {x y : Nat} (s : Square x y) :
    y < cut ↔ x < boundRoot := by
  have eq (a : x < 10^16) (b : y < 10^32) :
      y < cut ↔ x < boundRoot := by
    have z : dig y 31 = 0 := by
      rw [s]
      have z (i : Nat) (h : 16 ≤ i) := high a h
      simp only [sqDigit,Nat.reduceAdd,z 16 (by decide),z 17 (by decide),z 18 (by decide),z 19 (by decide),z 20 (by decide),z 21 (by decide),z 22 (by decide),z 23 (by decide),z 24 (by decide),z 25 (by decide),z 26 (by decide),z 27 (by decide),z 28 (by decide),z 29 (by decide),z 30 (by decide),z 31 (by decide),Nat.min_zero,Nat.zero_min,Nat.zero_max]
    have x16 := Nat.div_eq_of_lt a
    have y32 := Nat.div_eq_of_lt b
    have A := sep x 14
    have B := sep x 15
    have C := sep y 28
    have D := sep y 29
    have E := sep y 30
    have F := sep y 31
    have l := leading s a
    simp only [cut,boundRoot,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at *
    omega
  constructor
  · intro b
    have p : y < 10^(2*16) := Nat.lt_trans b (by decide)
    exact (eq (extent s p) p).mp b
  · intro h
    have a : x < 10^16 := Nat.lt_trans h (by decide)
    have e : y = sq 16 x := dext (fun i => (s i).trans (sqD a i).symm)
    have g : Fits 16 9 x := ⟨a,fun i => by have := dl x i;omega⟩
    exact (eq a (by rw [e]; exact (sqF g).1)).mpr h

def Restricted (m y : Nat) := ∃ xs : List Nat, xs.Nodup ∧ xs.length = m ∧
    ∀ x, x ∈ xs ↔ 0 < x ∧ x < boundRoot ∧ Square x y

theorem windowCount {m y : Nat} (b : y < cut) : Restricted m y ↔ Exactly m y := by
  have e (x) : (0 < x ∧ x < boundRoot ∧ Square x y) ↔ (0 < x ∧ Square x y) :=
    ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,(window t.2).mp b,t.2⟩⟩
  simp only [Restricted,Exactly,e]

theorem inside : data.all (fun y => decide (y < cut)) = true := by native_decide

theorem remaining (i : Nat) (hi : i < data.length) :
    Least (i+1) data[i] ↔
    ∀ y, 0 < y → y < data[i] → ¬ Restricted (i+1) y := by
  have e := counts2002.2 i hi
  have h : data[i] < cut := of_decide_eq_true (List.all_eq_true.mp inside _ (List.getElem_mem hi))
  constructor
  · intro l y p b r
    have := l.2.2 y p ((windowCount (Nat.lt_trans b h)).mp r); omega
  · intro w
    refine ⟨e.1,e.2.2.1,?_⟩
    intro y p g
    exact Nat.le_of_not_gt fun b => w y p b ((windowCount (Nat.lt_trans b h)).mpr g)
#print axioms window
#print axioms remaining
end Moon
