# Collatz research handoff

Partial research for Left to Solve’s exact `CollatzConjecture.collatz_conjecture` target. The conjecture remains open. The snapshot preserves the Lean developments, the research log, and the arithmetic candidates for a possible sharper comparison bound. [Problem and exact statement](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)

## Lean results

Write `ReachesOne(n)` for convergence to 1. The central reduction is equivalent to the original conjecture. It asks whether `ReachesOne(n + 3)` implies `ReachesOne(n)` for every `n ≡ 17 (mod 18)`. The following restrictions assume `n = 9w − 1` is the **least failure of that implication in that residue class**. [Exact equivalence](ExactCollatz.lean#L768)

- **Cutoff.** Every positive input below `n/687` converges. More precisely, if `229(8m + 1) < 3n`, every positive input through `m` converges. The direct affine reduction uses 36 paths covering all residues of the parameter modulo 432. For `p = 6k + 3`, the path from `p + 1` to `p` only uses gap comparisons at lower starts at most `229p`. [Direct reduction](OddGapDirectReduction.lean) · [Exact rank](OddGapCutoff.lean) · [Pinned cutoff](ExactCollatz.lean#L1262)
- **Ternary valuation.** `3^14` cannot divide `w`. If `n + 1 = 3^16 z`, the failing orbit has a representative at `2^16 z − 1`, which lies inside the exact convergence cutoff. Partial ternary compression transports additional checked exclusions. For example, `16 | 2^k z` and `2^k z ≡ 17 (mod 27)` are impossible when `w = 3^k z`. [Compression](OddGapTernaryDescent.lean) · [Valuation bound](ExactCollatz.lean#L1388) · [Residue certificates](OddGapModerateRoutes.lean)
- **Reverse tripling.** If `w = 2^H u` and `2i + 17 ≤ H`, the odd-run site `x_i = 2^(H+2−i) 3^i u − 1` fails, while `3x_i`, `x_i + 1`, and every positive proper binary ancestor of `x_i` converge. [Run and ancestor lemmas](OddNineReverseLadder.lean) · [Pinned frontier theorem](ExactCollatz.lean#L1510)

## Remaining gap

The surviving binary and ternary classes still need a uniform descent or another contradiction. A smaller ordinary nonconvergent input does not by itself contradict minimality in the gap-three rank. It must lie below the proved cutoff or yield a smaller failure in the same comparison. The finite route searches left residual classes. The positive signed-cycle approach also needs a way to reach a suitable smaller comparison in every remaining class.

`odd-gap-direct-109-candidates.tsv` records 119 arithmetic candidate paths covering the parameter residues modulo 15,552. They were replayed with integer coefficient checks and have a proposed bound of `109p`. They await Lean verification. `NOTES.md` records other positive results, bounded searches, and unsuccessful directions. `SYRACUSE_CLOCK_BALANCE.md` is an exploratory analytic manuscript.

## Recheck the pinned development

The exact statement comes from [Formal Conjectures at revision `9097e2f90e66`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with Lean 4.33.1 and that revision’s dependency lockfile. The original statement is used as a type reference. The reported axioms for the pinned proofs are `propext`, `Classical.choice`, and `Quot.sound`.

In a checkout of the pinned Formal Conjectures revision, prepare its dependencies with `lake exe cache get`. Then run `python3 verify_handoff.py /path/to/formal-conjectures` from this snapshot. The verifier builds the local import closure of `ExactCollatz.lean` in dependency order and checks its axiom output. Add `--plan` to print the build order. `AXIOM_AUDIT.txt` records the final bounded check against the already prepared local dependencies.
