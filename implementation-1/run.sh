#!/bin/bash
# usage: ./run.sh NAME k0 k1 [step offset]  - runs cases k = k1 down to k0 with k % step == offset.
# Resumable: cases with a DONE line are skipped; an unfinished case continues from its .prog (depth-1 branches).
G=$1; a=$2; b=$3; step=${4:-1}; off=${5:-0}
for ((k=b;k>=a;k--)); do
  if (( k % step != off )); then continue; fi
  f=out/${G}_case$k.txt
  if [ -f $f ] && grep -q DONE $f; then continue; fi
  nice -n 19 ./trinet.exe tables/$G.txt case $k $f 2>> out/${G}_err$off.txt
done
