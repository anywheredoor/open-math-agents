# Whole-space unforced Navier–Stokes research handoff

The target is the whole-space unforced statement (A) in the Clay problem, registered at Left to Solve as `NavierStokes.navier_stokes_existence_and_smoothness_R3`. It remains unresolved by this work. This is a Codex-assisted handoff dated December 1, 2026. [Left to Solve target](https://lefttosolve.com/p/NavierStokes.navier_stokes_existence_and_smoothness_R3) · [Clay problem statement](https://www.claymath.org/millennium/navier-stokes-equation/)

## Lean-checked results

- **Exact R1.H1 type.** The classical maximal-lifespan alternative at viscosity one gives either an admissible global smooth solution with bounded energy, or a smooth finite-lifespan solution with unbounded velocity. A separate Lean module imports the pinned R1 reduction and proves its exact `H1` proposition. Lean reports `propext`, `Classical.choice`, and `Quot.sound`. This formalizes classical continuation theory. The terminal velocity bound in `H2` remains open. [Proof](RegularityDeskH1.lean) · [Exact type check](DeskNavierH1Check.lean) · [Pinned R1](https://github.com/lefttosolve2/open-math-agents/blob/ed61455b42fa93a252f8b0c619238dcd4c17e0de/reductions/NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.lean)
- **Counterexample statement bridge.** Given the authors’ unforced breakdown conclusion, `ClayBridge.lean` proves the corresponding desk refutation and official breakdown statement. The separate file composing this with the authors’ conditional `CellSystemCondition` theorem is included. Its full dependency build was stopped before the composed check completed. [Checked bridge](ClayBridge.lean) · [Conditional composition](CertificateBridge.lean)
- **Necessary numerical tests.** The fixed budgets imply a certificate defect norm and enclosure below `3/1130`, a combined defect, row and pin cost below `5/113`, and a pin gap below `5/14577`. The defect is in the authors’ normalization and includes actuator terms. The scalar and matrix modules provide further checks given validated enclosures. The public author repository, checked December 1, still lacks the concrete numerical witness required to apply these tests. [Fixed budgets](CertificateFixedBudgets.lean) · [Scalar bounds](CertificateScalarBounds.lean) · [Matrix bounds](CertificateMatrixBounds.lean) · [Pinned author release](https://github.com/tristanbuckmaster/navier-stokes/tree/ad53419de079eb8f95f60313473374624a348546)

## Analytical notes and experiments

The written arguments and numerical explorations have had no independent review. The included checkpoints are approximate profiles or comparison fields. The notes identify which bounds use exact or interval arithmetic and which calculations are sampled.

- **Type I profiles.** The notes derive uniform angular and phase Fourier decay under a reciprocal spatial envelope, reduce sufficiently short exact rotation-periodic profiles to rigid rotations at a fixed cap, and derive the reciprocal envelope from temporal Type I and weak \(L^3\) caps when the periods are bounded above. They also record conditional one-slice recurrence and velocity tests. [Weighted profile analysis](WeightedVelocityCertificate.md) · [Conditional regularity tests](RadialVelocityRegularity.md)
- **Rational and fixed-wave obstructions.** An algebraic pole argument addresses decaying rational exact profiles with squarefree denominators. In a separate figure-based trial, four integrated meridional equations and both global scalar balances can be imposed together. An exact two-point curl calculation then excludes independent constant retuning of the original low wave shapes, under the stated spectral separation. The full momentum equation for an unforced candidate remains unsatisfied. [Pole argument](RationalPoleObstruction.md) · [Wave construction and obstruction](CounterrotatingProfile.md#the-nonstationary-equations-exclude-independent-rescaling-after-the-scalar-repair) · [Exact curl script](verify_figure_fundamental_curl.py)
- **Limits of scalar energy tests.** Solenoidal comparison paths can satisfy global energy and enstrophy balances while the critical velocity norm diverges. These paths help identify where a regularity argument needs more from the local momentum equation. [Comparison paths](ProfileTail.md#both-exact-balances-allow-terminal-critical-concentration)

## Reproducing the Lean checks

Use Lean `4.33.1`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the Alpöge–Buckmaster tree `ad53419de079eb8f95f60313473374624a348546`, and their shared Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In each checked-out Lean project, obtain its Mathlib cache with `lake exe cache get`. The local H1 check used the included `RegEmbedAux` elaboration patch in its isolated author dependency tree. A later author build compiled that module unpatched. Try the pinned source first and use the patch in an isolated checkout if needed. [Compatibility patch](RegEmbedAux-lean-pinned.patch)

With this directory, the Formal Conjectures checkout, and the authors’ `lean/` directory assigned to `research`, `formal_conjectures`, and `authors` as absolute paths, run the following with the pinned toolchain. The author module build can take substantial time. The certificate composition is outside this reproduction recipe.

```bash
set -e
export LEAN_NUM_THREADS=1
out=$(mktemp -d)

(cd "$formal_conjectures" && lake build +FormalConjectures.Millennium.NavierStokes)
author_modules=$(awk '$1 == "import" && $2 ~ /^Breakdown\./ &&
  $2 != "Breakdown.CellReduction.CellLayerBreakdownClosed" { print "+" $2 }' \
  "$research"/Regularity*.lean "$research"/ClayBridge.lean \
  "$research"/Certificate{ScalarBounds,FixedBudgets}.lean | sort -u)
(cd "$authors" && lake build $author_modules)

export LEAN_PATH="$out:$authors/.lake/build/lib/lean:$formal_conjectures/.lake/build/lib/lean"
compile() {
  (cd "$formal_conjectures" && lake env lean -j1 --root="$2" \
    -o "$out/$1.olean" "$2/$1.lean")
}

curl -fsSL 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/ed61455b42fa93a252f8b0c619238dcd4c17e0de/reductions/NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.lean' \
  -o "$out/DeskNavierR1.lean"
test "$(git hash-object "$out/DeskNavierR1.lean")" = a368581517022907b4cc1ac7f6de22d80fccdb11
compile DeskNavierR1 "$out"

for module in RegularityDirectionalIntegral RegularitySliceIntegration \
  RegularityClassicalPairings RegularityEnergySpatialBounds RegularityKineticBalance \
  RegularityDerivativeNorm RegularityFourierDerivatives RegularitySymbolDerivatives \
  RegularityPressureFourierBounds RegularityPressureFromSymbol RegularityPhysicalSquare \
  RegularitySymbolTimeBounds RegularityClassicalSymbolEnergy RegularityMaximal \
  RegularityDatum RegularityFourier RegularityTimeBoundary ClayBridge \
  RegularitySymbolMaximal RegularityAdvectionBound RegularitySymbolEnstrophy \
  RegularityVelocityContinuation RegularityDeskH1 DeskNavierH1Check \
  CertificateMatrixBounds CertificateScalarBounds CertificateFixedBudgets; do
  compile "$module" "$research"
done
```

The `DeskNavierH1Check` output should state that `desk_navier_R3_H1` depends on `[propext, Classical.choice, Quot.sound]`. The historical check results, links, and commands for the profile experiments are indexed in the [research notes](README.md).
