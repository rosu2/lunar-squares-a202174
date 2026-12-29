import Final
import StreamFinal
namespace Moon

def confirmed (d : Nat) := (data.zipIdx 1).filter fun r => decide (r.1 ≤ 10^(2*d))

theorem certificationL {d : Nat} (h : Scatter.lowerTest d data = true) :
    (∀ i, ∀ hi : i < data.length, ∃ z, Least (i+1) z ∧
      min data[i] (10^(2*d)) ≤ z ∧ z ≤ data[i]) ∧
    (∀ r ∈ confirmed d, Least r.2 r.1) := by
  constructor
  · intro i hi
    obtain ⟨_,_,_,z,t,b,_⟩ := counts2002.2 i hi
    exact ⟨z,t,Scatter.lowerBound h i hi z t.2.1,b⟩
  · rintro ⟨y,m⟩ hr
    obtain ⟨a,b⟩ := List.mem_filter.mp hr
    obtain ⟨l,t,e⟩ := List.mem_zipIdx a
    have lim : y ≤ 10^(2*d) := of_decide_eq_true b
    have hi : m-1 < data.length := by omega
    have s := counts2002.2 (m-1) hi
    rw [show m-1+1 = m by omega,← e] at s
    refine ⟨s.1,s.2.2.1,?_⟩
    intro z _ hz
    have f := Scatter.lowerBound h (m-1) hi z (by rw [show m-1+1 = m by omega]; exact hz)
    rw [← e] at f
    omega
#print axioms certificationL
end Moon
