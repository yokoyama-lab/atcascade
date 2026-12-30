set -eu
g++ -O3 -std=c++17 -Wall -Wextra depth.cpp -o depth
trial(){
    test -e "$1-$2-$3.ok" && return 0
    ./depth "$1" "$2" "$3" >"$1-$2-$3.front" 2>"$1-$2-$3.stat"
    python3 -B exact.py <"$1-$2-$3.front" > "$1-$2-$3.res"
    grep -q "^DONE " "$1-$2-$3.stat"
    grep -q "^COMPLETE " "$1-$2-$3.res"
    touch "$1-$2-$3.ok"
}
case "$1" in
1361) trial 89 1 1; trial 89 2 1; trial 337 2 1; trial 337 2 2; trial 337 3 1; trial 7 1 1; trial 85 2 2; trial 95 2 1
grep -q "found False" 89-1-1.res
for f in 89-2-1 337-3-1 7-1-1 85-2-2; do grep -q 'found True' "$f.res"; done
;;
esac
for n in 4 5 6; do
  for m in $(seq 1 "$n"); do trial "$1" "$n" "$m"; done
  cat "$1"-"$n"-*.stat
  if grep -q 'found True' "$1"-"$n"-*.res; then break; fi
done
echo FINISHED >DONE
