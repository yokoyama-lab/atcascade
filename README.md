# Axelsen–Thomsen cascades

Verification materials for *Five Constants in Garbage-Free Reversible Multiplication by Axelsen–Thomsen Cascades*, by Tetsuo Yokoyama. [日本語の案内](README.ja.md)

A stage either multiplies by an admissible constant or divides exactly by one. For example, multiplying by 2047 and dividing by 23 realizes multiplication by 89. Bit shifts do not count as stages. This repository accompanies the revision with exponent bound 640 for 2593 and 5009.

| Target | Minimum stages | Witness or necessary condition |
|---|---:|---|
| 89 | 2 | 2047 / 23 |
| 337 | 2 | 16513 / 49 |
| 1361 | 6 | Two numerator factors and four denominator factors, with two different factorizations |
| 2593 and 5009 | At least 8 if reachable | Each would require some exponent at least 641 |

The unrestricted reachability of the last two constants remains open. The lower bounds apply to this family of cascades.

## Start here

From the repository root, run `python3 verify.py quick` with Python 3.11 or later and assertions enabled. This checks the file manifest, the recorded coverage of all splits, peak and cost calculations, the six-prime relations and the integer continuations of the 3,434 saved candidates. It takes the candidates as input. To regenerate them, use the depth check.

Each command runs in a fresh temporary directory. A failed check exits with a nonzero status. Use a Unix-like environment with Bash, a C++17 compiler named `g++` with unsigned 128-bit integers, GNU MP with its C++ headers and libraries, and Lean 4.31.0 for the full suite. The Lean directory includes a toolchain pin. No Mathlib dependency is required.

| Command | What to expect |
|---|---|
| `python3 verify.py records` | File digests and the coverage of the 29 recorded splits |
| `python3 verify.py lean` | Counted witnesses, intermediate values, two lower bounds, a rejected 65 to 66 substitution and the worked examples |
| `python3 verify.py certificates` | Four verified integer certificates, rejection of a doubled nonzero weight and the six-prime checks |
| `python3 verify.py depth` | Recompute all 15 splits for 1361 at four to six slots, including empty slots, and compare candidate bytes and exact tails |
| `python3 verify.py seven` | Verify the certificates first, then recompute all 14 seven-slot splits for 2593 and 5009 |
| `python3 verify.py all` | Run the complete sequence once |

The two searches visit billions of states. Allow substantially more time for them than for the quick checks. A partial run gives no exclusion for an unfinished split.

## Connection to the paper

* **Sections 2–4.** [ATCascade.lean](lean/ATCascade.lean) defines `IsAT`, `ATProd` and `Reachable`. Its initial witnesses use two, three and seven stages. [Short.lean](lean/Short.lean) records the shorter witnesses of Theorem 1 as `short89`, `short337` and `short1361` using `Split`. [Second.lean](lean/Second.lean) proves `other1361` and `exchange`. The counted witnesses have no axiom dependencies. The two lower bounds `lower89` and `lower337` use the standard Lean axioms `propext` and `Quot.sound`. See the [axiom report](expected/short.log).
* **Section 6.** [depth.cpp](search/depth.cpp) retains a candidate whenever the two partial products agree in their low 64 bits. [exact.py](search/exact.py) looks for a witness using integers. [alltails.py](search/alltails.py) follows every saved candidate of the successful split. The historical final line `REVIEW` flags a departure from uniqueness. The [expected output](expected/tails.log) contains two checked identities after 25,438 visits. Each successful prefix leaves at most one unused digit. The search coverage and pruning arguments are computational and mathematical parts of the proof outside Lean.
* **Section 7.** [peak.py](checks/peak.py) checks peak coefficients and stage orders. [cost65.py](checks/cost65.py) and [cost_cross.py](checks/cost_cross.py) check the interior bit-slice cost certificate for 1361 through exponent 65. A weight fails at 66, which leaves optimality at larger exponents undecided by that certificate. [cost_bound.py](checks/cost_bound.py) derives necessary conditions only.
* **Section 8.** [check.py](certificates/check.py) and [proofcheck.cpp](certificates/proofcheck.cpp) check the supplied integer weights independently of certificate generation. [seven.cpp](search/seven.cpp) uses the exclusion through exponent 640 and retains every zero residue modulo 2 to the power 128. All 14 frontiers are empty. The seven-slot code shares its design with the earlier search.
* **Section 9.** [classes.py](certificates/classes.py) checks the restricted six-prime relations and the valuation calculations.
* **Worked examples.** [Examples.lean](lean/Examples.lean) checks the arithmetic of the 14 worked examples in Sections 2, 3 and 5 to 10. It also proves, for any number of stages, that 9 and 15 alone, or 7, 15 and 105 alone, cannot realize 5. Conclusions that rest on the theorem of Rotenberg et al. or on Theorem 6 are not formalized there.

The [split table](expected/search.tsv) records the target, slot count, numerator size, lower threshold for a large exponent, visits, maximum observed nonzero-residue valuation, number of candidates and the result of exact continuation. Threshold 0 means no exponent cutoff. A dash means no separate exact check was needed. The proof that the cases cover the problem is in the paper.

## Certificate format and optional regeneration

In each JSON file, `target` and `K` identify the claim. The integer `scale` multiplies the base valuation. Each entry of `terms` is a decimal block and an integer weight. The checker verifies pairwise coprimality, exact division and the residual coprimality conditions. The blocks may be composite. The base valuation is nonzero on the target while the adjusted valuation vanishes on every admissible generator in the specified range. This rules out any number of stages within that range.

For a slower Python-only certificate check, run `python3 check.py --pure cert-*.json` from the certificates directory. To regenerate the certificates, first make a disposable copy of that directory. Inside the copy run `bash first.sh`, then `python3 certgen.py 2593-320.tsv 5009-320.tsv 2593-640.tsv 5009-640.tsv`, then `bash verify.sh`. Generation writes new files in the working directory. Verification does not use the generation algorithm.
