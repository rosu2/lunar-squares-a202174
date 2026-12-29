import Pack
namespace Moon.Packed
open Moon.Scatter
set_option maxHeartbeats 2000000

def check (d cap : Nat) (ys : List Nat) : Bool :=
  let a := ys.toArray
  let b := Stream.cacheNX d (Stream.cached d (Stream.memo d (binary d)))
  let f := succs d (cache d (binary (d-1)))
  let table := walk d ys.length cap (ix d) b f 8
  table.toList.all fun w => finalPass d ys.length (ix d) b f a (decode ys.length w.1,w.2)

end Moon.Packed
