# The reciprocal Hasse–Weil Dirichlet series over the rationals

The exact Hasse–Weil series in the rational weak BSD target is zero-free on $\operatorname{Re}s>3/2$. The proof constructs the Dirichlet series for its reciprocal using the same local-polynomial definitions as the target. It uses the project's absolute convergence proof and requires no modularity input on this half-plane. [Lean proof](../HasseWeilReciprocal.lean) · [Existing convergence proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H4.lean)

## Reciprocal coefficients and convergence

At each finite place $v$ let $P_v(T)$ be Mathlib's local polynomial and $q_v$ the absolute norm. Define the integer arithmetic function $b_E$ by its formal Euler product $\prod_v P_v(q_v^{-s})$. The coefficient function $a_E$ from the target uses the inverse polynomials, so $a_E*b_E$ is the Dirichlet convolution unit. Lean proves this before taking any complex sums. For a fixed coefficient at $n$, the relevant divisor pairs of $n$ are finite. A common finite set of places stabilizes both sets of coefficients on these pairs, where the identity follows from $P_v^{-1}P_v=1$ in the power series ring.

The local polynomial has degree at most two. Its constant coefficient is 1, the linear coefficient is the negative of that of its inverse, and the quadratic coefficient is $q_v$ at good reduction and zero otherwise. Therefore every coefficient of degree $j$ is at most $(2\sqrt{q_v})^j$ in absolute value, using Hasse in degree one. The existing weighted Euler product estimate applies to $b_E$ as well as $a_E$. Both Dirichlet series converge absolutely throughout $\operatorname{Re}s>3/2$, so the Dirichlet convolution identity can be evaluated there and gives
$$
L(E,s)\sum_{n\ge1}b_E(n)n^{-s}=1.
$$
In particular, every continuation in the exact Lean target is nonzero throughout that half-plane. If $L$ is any such meromorphic continuation then $1/L$ is a meromorphic continuation of the reciprocal series. The standard meromorphic-order identity changes the sign of the order when taking the inverse.

## Effect on the completion

Given a completed function with $\Lambda(s)=c^s\Gamma(s)L(E,s)$ for $\operatorname{Re}s>3/2$ and $\Lambda(2-s)=\varepsilon\Lambda(s)$, the reciprocal identity and the nonvanishing Gamma factors show that $\Lambda$ has no zero outside $1/2\le\operatorname{Re}s\le3/2$. For this implication the completion formula is used only in its regular right half-plane.

For an entire completion with the stated right-half-plane agreement, Lean checks that $c^{-z}\Gamma(z)^{-1}\Lambda(z)$ satisfies the exact `HasseWeil.HasAnalyticContinuation` predicate. The reciprocal Gamma factor has exactly one zero at every nonpositive integer. Iterate the recurrence
$$
\Gamma(z)^{-1}=z\,\Gamma(z+1)^{-1}.
$$
At $z=-n$, the factor $z+n$ has a simple zero and the other factors in $\prod_{j=0}^n(z+j)\Gamma(z+n+1)^{-1}$ are nonzero. For an analytic completion, each $-n$ therefore gives a simple trivial zero of the uncompleted normalization $c^{-z}\Gamma(z)^{-1}\Lambda(z)$. The completion is itself nonzero there by reflection to $2+n$. This explains why an identity that multiplies the uncompleted function by a total pointwise Gamma function cannot be required at those integers.

The convergence and good-prime comparisons already have checked prerequisites in the project. This result supplies a reciprocal and full right-half-plane nonvanishing. It leaves formal construction of the modular completion and the comparison of the exact central order with Mordell–Weil rank open.

The guarded replay built the existing R3.H1.R2 reduction and its H4 solution, the latter under the local module name `BSDEllipticConvergence`. The final check of `HasseWeilReciprocal.lean` reported only `propext`, `Classical.choice`, and `Quot.sound` for every printed theorem.
