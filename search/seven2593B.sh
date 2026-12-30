set -eu
g++ -std=c++17 -O3 -Wall -Wextra seven.cpp -o seven
./seven 89 2 1 11 > control89 2> control89.log
./seven 337 2 1 14 > control337 2> control337.log
grep -q '89 2 1 11' control89
grep -q '337 2 1 14' control337
./seven 89 1 1 0 > control1 2> control1.log
test ! -s control1
for m in 3 4 6 7; do
 ./seven 2593 7 $m 641 > $m.front 2> $m.stat
 grep -q 'DONE' $m.stat
 echo checked > $m.ok
done
