set -eu
g++ -O3 -std=c++17 screen.cpp -lgmpxx -lgmp -o screen
./screen 280 320 384 512 640 > screen.log
grep '640 5009' screen.log
