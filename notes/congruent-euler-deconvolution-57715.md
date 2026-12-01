# Growth of the complex quotient coefficients after Euler factor removal

For $E_{57715}$ and its rank-zero $(-3)$-twist at $13$, the complex total variation of the finite ordinary quotient grows at least as $Q^{1/8-\varepsilon}$ for every $\varepsilon>0$, where $Q$ is the wild conductor norm. The estimate combines a truncated inverse Dirichlet polynomial with the exact center functional equation. [Finite quotient and its phase symmetry](congruent-trace-dual-companion-57715.md) · [Gaussian first moments](congruent-central-wild-averages-57715.md)

## A companion moment uniform in every group label

Use $p=13$, $E=E_{57715}$, $E'=E^{(-3)}$, $\alpha=3-2i$, $Q=\mathrm N(\alpha^{m+1})$, and the principal group $G_m$ of order $p^m$. Let $\kappa_m(\mathfrak b)$ be the principal label of a Gaussian fractional ideal prime to $(\alpha)$, obtained from a generator modulo $\alpha^{m+1}$. At each primitive character $\chi$ write $X_m(\chi)=c_X L(\bar\psi\eta_\chi,1)$ and $Y_m(\chi)=c_Y L(\bar\psi'\eta_\chi,1)$, with $c_X/c_Y=\sqrt3$ in the trace-dual normalization. Write $c(\mathfrak b)=\bar\psi(\mathfrak b)/\mathrm N\mathfrak b$ and $c'(\mathfrak b)=\bar\psi'(\mathfrak b)/\mathrm N\mathfrak b$ for the center Dirichlet coefficients, extended by zero at bad primes. Their absolute values on ideals of norm $B$ are at most $B^{-1/2}$.

Set $U=Q^{1/4}$ and use the finite Dirichlet polynomial
\[
P_U(\chi)=\sum_{\substack{\mathrm N\mathfrak d\le U\\(\mathfrak d,\alpha)=1}}
\mu(\mathfrak d)c'(\mathfrak d)\chi(\kappa_m(\mathfrak d)),
\]
where $\mu$ is the ideal Möbius function. For any $g\in G_m$ set $A_m(g)=\mathbb E_m\chi(g)$, the average over the primitive characters. If a bar denotes projection from $G_m$ to $G_{m-1}$, then
\[
A_m(g)=\frac{p\,\mathbf1_{g=1}-\mathbf1_{\bar g=1}}{p-1}.
\]
Uniformly over all $g\in G_m$, one has
\[
c_Y^{-1}\mathbb E_m\chi(g)P_U(\chi)Y_m(\chi)
=A_m(g)+O_\varepsilon(Q^{-1/8+\varepsilon}). \tag{1}
\]

For the direct sum of the approximate functional equation, truncate its norm at $Q^{5/8}$, with arbitrary power saving. After multiplying by $P_U$, the direct coefficient at $\mathfrak e$ is
\[
c'(\mathfrak e)\sum_{\substack{\mathfrak d\mid\mathfrak e,\,\mathrm N\mathfrak d\le U\\\mathrm N(\mathfrak e/\mathfrak d)\le Q^{5/8}}}
\mu(\mathfrak d)V\bigl(\mathrm N(\mathfrak e/\mathfrak d)/Y\bigr),\qquad Y\asymp Q^{1/2},
\]
on ideals prime to $(\alpha)$ only. The smooth weight satisfies $V(x)=1+O(x^{1/2})$ at zero and is bounded on the positive axis. For $\mathrm N\mathfrak e\le U$, all divisors occur, so replacing the weights by $1$ leaves the unit-ideal coefficient. The error is $O(Y^{-1/2}\tau(\mathfrak e))$, since the factor $(\mathrm N\mathfrak e)^{-1/2}$ cancels the norm part of the weight error. Here $\tau$ counts ideal divisors. For $\mathrm N\mathfrak e>U$, the coefficient is bounded by $O_\varepsilon((\mathrm N\mathfrak e)^{-1/2+\varepsilon})$ using $\tau(\mathfrak e)\ll_\varepsilon (\mathrm N\mathfrak e)^\varepsilon$. This divisor bound follows by multiplicativity, splitting off finitely many primes of small norm and using $k+1\le2^k$ at the others.

The product is supported on ideals of norm at most $Q^{7/8}$. After averaging on primitive characters, the generators are restricted modulo $\alpha^m$ to at most $12$ Teichmüller classes translated by a representative of $g^{-1}$. At most one Gaussian generator of modulus at most $Q^{7/16}$ belongs to each class for large $Q$, since the lattice spacing is $\sqrt{Q/p}$. Thus at most $12$ ideals can contribute at any $g$. For the dual sum, each monomial in $P_U$ just translates the multiplicative label used in the Gauss expansion. The resulting $O(Q^{-1/4})$ bound is uniform in the label, since there are at most $12p$ permitted Gauss variables for each dual index. The sum of the absolute monomial coefficients is $O(U^{1/2})$ by Gaussian ideal counting and partial summation. The dual term therefore costs $O(Q^{-1/8})$. This proves (1). [Approximate functional equation and Gauss averaging](congruent-central-wild-averages-57715.md#a-first-moment-over-one-gaussian-axis)

## Two numerator tests at reciprocal phase labels

Take $g=1$ and $g=\kappa_m((3))$ in the analogous first moment for $X_m$. The bounds for the truncated product still apply: its coefficient at $\mathfrak e$ is a sum of terms $\mu(\mathfrak d)c'(\mathfrak d)c(\mathfrak e/\mathfrak d)V(\cdots)$, bounded by $O_\varepsilon((\mathrm N\mathfrak e)^{-1/2+\varepsilon})$. The averaging restriction for these two labels is that a generator of $\mathfrak e$, or three times such a generator, belongs to a Teichmüller class modulo $\alpha^m$. If this class is a Gaussian unit, the spacing bound gives equality with that unit. The only contribution is the unit ideal for $g=1$. For any other Teichmüller class, its cyclotomic polynomial of degree at most four is nonzero on the Gaussian integer in question and its evaluation is divisible by $\alpha^m$. This forces $\mathrm N\mathfrak e\gg Q^{1/4}$, with an absolute constant also for the factor three. This gives
\[
\begin{aligned}
c_X^{-1}\mathbb E_m P_U(\chi)X_m(\chi)&=1+O_\varepsilon(Q^{-1/8+\varepsilon}),\\
c_X^{-1}\mathbb E_m\chi(\kappa_m((3)))P_U(\chi)X_m(\chi)&=O_\varepsilon(Q^{-1/8+\varepsilon}).
\end{aligned} \tag{2}
\]

## Variation forced by the complex functional equation

Let $X_m/Y_m=\sum_{g\in G_m}r_m(g)g$ and $V_m=\sum_g|r_m(g)|$ in the complex embedding. Put $s_m(a)=\sum_g r_m(g)A_m(g/a)$, so compatibility and finite orthogonality give
\[
s_m(a)=\frac{p r_m(a)-r_{m-1}(\bar a)}{p-1}.
\]
Let $b_m=\kappa_m((3))^{-1}$. Pair (1) with $r_m$ at the two translated labels from (2). The exact quotient identity then gives
\[
s_m(1)=\sqrt3+O_\varepsilon((V_m+1)Q^{-1/8+\varepsilon}),\qquad
s_m(b_m)=O_\varepsilon((V_m+1)Q^{-1/8+\varepsilon}).
\]
On every character, the complex center functional equation at $13$ gives $\overline{(X_m/Y_m)(\chi)}=\chi(\kappa_m((3)))(X_m/Y_m)(\chi)$, with the trivial value zero. Fourier inversion yields $\overline{r_m(a)}=r_m(b_ma^{-1})$. The same symmetry holds for $s_m$ since the lower-level term has the same symmetry. In particular $s_m(b_m)=\overline{s_m(1)}$. The two estimates and this exact reflection force, for each fixed $0<\varepsilon<1/8$ and all sufficiently large $m$,
\[
\boxed{V_m\gg_\varepsilon Q^{1/8-\varepsilon}.}
\]
Thus the ordinary fourth-order vanishing cannot be passed to the complex reconstruction by a bounded-variation limit, even with a uniform approximation to the companion projector. The needed estimate concerns the signed coefficients and the specific second-derivative weights. [Ratio functional equation](congruent-3torsion-ordinary-57715.md#what-can-be-recovered-by-complex-limits-of-the-same-characters) · [Lean primitive projection identity](../CongruentLogPeriods.lean)
