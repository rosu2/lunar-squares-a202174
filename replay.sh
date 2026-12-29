#!/bin/sh
# Use a clean directory and Lean 4.36.0 on a 64-bit host.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
python3 make.py
for x in A202174_General Fast Sup Frontier Lower Speed Boost Speed2 Sparse Scatter StreamFinal Pack; do
  lean -t0 -o "$x.olean" -c "$x.c" "$x.lean"
  leanc -DLEAN_EXPORTING -O3 -fPIC -c "$x.c" -o "$x.o"
done
case "$(uname -s)" in
 Darwin) suffix=dylib ;;
 Linux) suffix=so ;;
 *) echo "Use macOS or Linux"; exit 1 ;;
esac
base="A202174_General.o Fast.o Sup.o Frontier.o Lower.o Speed.o Boost.o"
leanc -shared -o libBoost.$suffix $base
leanc -shared -o libSparse.$suffix $base Speed2.o Sparse.o
leanc -shared -o libLarge.$suffix $base Speed2.o Sparse.o Scatter.o StreamFinal.o
for x in Data Link Numbers Final Compare SparseCompare LargeCompare Window; do
  lean -s 65536 -t0 -o "$x.olean" "$x.lean"
done
lean -t0 -o Engine.olean -c Engine.c Engine.lean
lean -t0 -o Endgame.olean Endgame.lean
leanc -DLEAN_EXPORTING -O3 -fPIC -c Engine.c -o Engine.o
leanc -shared -o libEnd.$suffix $base Speed2.o Sparse.o Scatter.o StreamFinal.o Pack.o Engine.o
lean -t0 --load-dynlib=./libEnd.$suffix Smoke.lean
for d in "$@"; do
  case "$d" in
    12) lib=Boost ;;
    13) lib=Sparse ;;
    14) lib=Large ;;
    full) lean -s 65536 -t0 --load-dynlib=./libEnd.$suffix -o Full.olean Full.lean; continue ;;
    *) echo "Expected 12, 13, 14 or full"; exit 1 ;;
  esac
  lean -s 65536 -t0 --load-dynlib=./lib$lib.$suffix -o Range$d.olean Range$d.lean
  lean -t0 Proof$d.lean
done
