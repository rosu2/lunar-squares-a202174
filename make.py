from pathlib import Path
t=Path('b202174.txt').read_text()
ys=[int(s.split()[1]) for s in t.splitlines()]
assert len(ys)==2002 and t==''.join(f'{m} {y}\n' for m,y in enumerate(ys,1))
with open('Data.lean','w') as f:
 print('import Fast\nnamespace Moon\nset_option maxRecDepth 10000\nset_option maxHeartbeats 5000000',file=f)
 print('def data : List Nat :=\n'+' ++\n'.join('  '+str(ys[i:i+32]) for i in range(0,len(ys),32)),file=f)
 print('''
def test (d K : Nat) (a : Index) (r : Nat × Nat) : Bool :=
  let y := r.1
  let m := r.2
  decide (0 < y ∧ y < 10^(2*d) ∧ 0 < m ∧ m ≤ K) &&
    (min (K+1) (tally (fast d K a (canon (2*d) 9 y)) (fun u => u != 0)) == m)
def checkData (ys : List Nat) : Bool :=
  let a := build (sq 16) (binary 16)
  (ys.length == 2002) && (ys.zipIdx 1).all (test 16 2002 a)
end Moon''',file=f)
