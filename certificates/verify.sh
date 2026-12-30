set -eu
g++ -std=c++17 -O3 proofcheck.cpp -lgmpxx -lgmp -o proofcheck
python3 -B check.py cert-2593-320.json cert-2593-640.json cert-5009-320.json cert-5009-640.json > checks.log
for t in 2593 5009; do
    for k in 320 640; do
        grep "^VERIFIED $t $k " checks.log
    done
done
if python3 -B check.py --mutate cert-5009-320.json > mutate.log 2>&1; then exit 1; fi
grep "AssertionError: ('nonzero weight', 5009, 320," mutate.log
python3 -B classes.py > classes.log
grep '^PASS' classes.log
