# Birch and Swinnerton-Dyer research handoff

This snapshot covers work on weak BSD over \(\mathbb Q\), with an audit of the formal statement of strong BSD over number fields. The conjecture remains open, including the complex order of the main test curve. [Weak BSD desk](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD) · [Strong BSD desk](https://lefttosolve.com/p/WeierstrassCurve.Affine.NumberField.strongBSD) · [Clay Mathematics Institute](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/)

## Main test curve

For \(E_{57715}: y^2=x^3-57715^2x\), four independent rational points and a 2-descent certify Mordell–Weil rank four and vanishing of the 2-primary Tate–Shafarevich group. Tunnell's exact representation counts give \(L(E,1)=0\), and the positive functional-equation sign gives \(L'(E,1)=0\). The directed enclosure certifies a nonzero fourth derivative and \(\lvert L''(E,1)\rvert<10^{-20}\). The analytic rank is two or four. An exact proof of \(L''(E,1)=0\) would settle weak BSD for this curve. [Derivation and source references](notes/congruent-rank-four-57715.md) · [Lean descent arithmetic](CongruentRankFour57715.lean) · [Directed enclosure](mellin_congruent_57715.py)

## Results and limits of the approaches

- **Ordinary cyclotomic order.** Exact modular-symbol computations show order four for the ordinary \(13\)-adic series. The finite-character values are nonzero away from the trivial character. The corresponding complex coefficient averages recover the complex germ, whose missing second derivative still requires a comparison theorem. [Ordinary calculation](notes/congruent-cyclotomic-jet-57715.md) · [Fixed-weight reconstruction](notes/congruent-principal-twist-reconstruction.md)
- **Mixed central values.** A three-scale combination of weighted twists of \(L(E,\chi,1)L(1,\chi)^4\) recovers the possible double-pole coefficient of \(L^{(13)}(E,s)\zeta^{(13)}(s)^4\). The rational weights can force the \(13\)-adic counterpart to converge to zero while preserving the complex limit. [Mixed moments and exact valuations](notes/congruent-point-motive-mixed-averages-57715.md) · [Lean cancellation](CongruentPointMotiveOrder.lean)
- **Quadratic twist averages.** Each member of a rational point family has at least a double zero. The continuation of the Euler-product limit of the averages has only a simple zero. Higher-dimensional Kummer counts give local Euler products with a specified order, and uniform control through the center remains the missing step. [Twist family, local counts and scaling limit](notes/congruent-kummer-twist-averages-57715.md) · [Lean algebra](CongruentTwistAverages.lean)
- **Other formulations and checks.** The collection records the CM Green function and algebraic point limits, Heegner and Selmer calculations, and finite prime sums encoding the same complex derivative. Notes include assumptions, control curves and routes that failed. [CM Green function](notes/congruent-57715-log-laplacian.md) · [Algebraic point limit](notes/congruent-cm-point-differences-57715.md) · [Smoothed prime formula](notes/bsd-smoothed-prime-derivatives.md) · [Selmer bridge audit](notes/selmer-rank-bridge-audit.md)
- **Strong BSD formalization.** At formal-conjectures pin `9097e2f90e66`, traversing the strong BSD statement itself picks up `sorryAx` via the local Mordell–Weil finite-generation instance used by the regulator. The audit isolates this dependency. Resolving the pin issue would allow the formal check to proceed and would leave the mathematical conjecture open. [Lean axiom audit](StrongBSDAudit.lean) · [Formal-conjectures issue #8549](https://github.com/google-deepmind/formal-conjectures/issues/8549)

## Reproduction and scope

Run these with Python 3 from this directory. The enclosure uses directed fixed-point arithmetic and may take longer than the exact representation count.

```sh
python3 congruent_57715_counts.py
python3 mellin_congruent_57715.py
```

Individual Lean checks can be run with `lake env lean` from a built formal-conjectures checkout at `9097e2f90e66` using Lean `v4.33.1`. Start with `CongruentRankFour57715.lean`, `CongruentPointMotiveOrder.lean` or `CongruentTwistAverages.lean`. Some exploratory files import other certificates or registered Left to Solve dependencies and require the corresponding modules in `LEAN_PATH`.

The Lean files certify specific finite identities or formalization audits. The analytic derivations in `notes/` are research notes with their stated hypotheses. This snapshot is a handoff of partial work and contains no claim of a universal BSD proof.
