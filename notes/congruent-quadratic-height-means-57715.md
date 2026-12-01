# Recovering the complex Mellin transform from quadratic Heegner height means

Let $E_j:y^2=x^3-j^2x$, $d=57715$, and $N=32d^2$. A single rank-zero companion $E_{35}$ supplies an arithmetic height for every twist in a quadratic first-moment family of $E_d$. The normalized height means recover every good Hecke coefficient and give a locally uniform reconstruction of the completed complex $L$-function. This yields an exact height-average formulation of the condition $L''(E_d,1)=0$. Its proof uses the first moment for prime labels only. [The rank-four test curve](congruent-rank-four-57715.md)

## One companion for the entire quadratic family

Take $R=N^2$ and let $\mathcal D$ be the set of negative squarefree integers $D$ that are unit squares modulo $4R$. These are fundamental discriminants and $\chi_D(p)=1$ at every $p\mid N$, including $2$. The twist $E_d^{\chi_D}$ has root number $-1$. Write $m=d/35=17\cdot97=1649$ and set $K_D=\mathbb Q(\sqrt{mD})$. The discriminant of $K_D$ is $mD$, because $(m,D)=1$ and $mD\equiv1\pmod4$. The residue checks
\[
m\equiv1\pmod8,\qquad m\equiv4\pmod5,\qquad m\equiv4\pmod7
\]
give split primes at all places above the level $32\cdot35^2$ of $E_{35}$. The twist of $E_{35}$ by $\chi_{mD}$ is isomorphic to $E_d^{\chi_D}$. The Tunnell counts $(8,24)$ at $35$ prove $L(E_{35},1)>0$. [Lean splitting congruences](../CongruentQuadraticHeightMeans.lean) · [Companion representation counts](../CongruentBadPrimeOldforms.lean) · [Tunnell's formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf)

Let $P_D$ be the projection to the $f_{35}$ component of the traced Heegner divisor for $K_D$ at level $32\cdot35^2$. Use the height normalization in equation (2.2) of Luo and Ramakrishnan. Since $|mD|>4$, the unit factor is one. Gross–Zagier and the base-change factorization give
\[
L'(E_d^{\chi_D},1)=C\frac{\widehat h(P_D)}{\sqrt{|D|}},\qquad
C=\frac{8\pi^2(f_{35},f_{35})}{\sqrt m\,L(E_{35},1)}>0.
\]
The constant cancels in every ratio below. Each derivative in the family is nonnegative. [Gross–Zagier normalization and the derivative moment](https://msp.org/pjm/1997/181-3/pjm-v181-n3-p13-s.pdf#page=4)

## Prime coefficients from weighted heights

Fix a nonnegative smooth compactly supported function $\Phi$ on $(0,\infty)$ with positive integral. For $\ell=1$ or a prime $\ell\nmid N$, define
\[
H_\ell(T)=\sum_{D\in\mathcal D}\Phi(|D|/T)\,\frac{\widehat h(P_D)}{\sqrt{|D|}}\,\chi_D(\ell).
\]
The derivative first moment gives $H_\ell(T)=A_\ell T\log T+B_\ell T+O_\ell(T^{13/14+\eta})$ for any fixed $\eta>0$. The leading constant $A_1$ is nonzero by the first-moment theorem and is positive by the height formula. The ratio of leading coefficients is
\[
\frac{A_\ell}{A_1}=r_\ell(a_\ell(d)),\qquad
r_\ell(a)=\frac{\ell^2 a}{(\ell+1)(\ell^2+\ell+1)-a^2}.
\]
This is the local factor of the Luo–Ramakrishnan moment at weight two. Equivalently, the even and odd prime-power sums are the even and odd parts of the local factor $(1-aX+\ell X^2)^{-1}$ at $X=1/\ell$. Their ratio with the squarefree-discriminant density correction is $\sum a_{\ell^{2j+1}}\ell^{-(2j+1)}/(\ell^{-1}+\sum a_{\ell^{2j}}\ell^{-2j})$, giving the displayed fraction. [Derivative moment (2.8)](https://msp.org/pjm/1997/181-3/pjm-v181-n3-p13-s.pdf#page=5) · [Local factor and density correction (3.9)–(3.10)](https://www.its.caltech.edu/~dinakar/papers/det.pdf)

In particular the exact limiting height biases at $13$, $29$ and $37$ are $-169/421$, $-841/2603$ and $1369/26731$, because the corresponding traces are $-6,-10,2$. A height-preserving pairing that reverses all the $\chi_D(13)$ values would force the first bias to vanish. These biases show that cancellation must use more than a sign-reversing pairing at one of these primes. [Lean checks for the local formula](../CongruentQuadraticHeightMeans.lean)

The two-scale difference $H_\ell(2T)-2H_\ell(T)$ has main term $2A_\ell T\log2$ and eliminates $B_\ell$. Its ratio to the corresponding difference for $\ell=1$ therefore converges to $r_\ell(a_\ell(d))$ at rate $O_\ell(T^{-1/14+\eta})$ for each fixed prime, with no uniformity in $\ell$ asserted. For all sufficiently large $T$, put $M_{\ell,T}$ equal to that ratio clipped to the interval $[-1,1]$. Clipping preserves the convergence and gives a uniform bound for every prime. The limiting ratio is itself in $[-1,1]$ because $H_\ell(T)/H_1(T)$ is a mean with nonnegative weights.

## A convergent arithmetic expression for $L''(E_d,1)$

For each split good prime $p$, let $r_p^0=r_p(a_p(1))$. The CM trace $a_p(1)$ is a nonzero even integer, and $|r_p^0|\ge 1/p$. Indeed $a_p(1)^2\le4p$ and $(p+1)(p^2+p+1)\le2p^3$ for $p\ge3$. As $r_p$ is odd and $a_p(d)=\chi_d(p)a_p(1)$, the normalized bias satisfies
\[
X_{p,T}:=M_{p,T}/r_p^0\longrightarrow\chi_d(p),\qquad |X_{p,T}|\le p.
\]
Let $a_n(1)$ denote the Fourier coefficients of the level-32 form. Restrict below to $n$ coprime to $N$ with $a_n(1)\ne0$. An inert prime cannot occur with odd valuation in such $n$, because its odd Hecke coefficients vanish. Set
\[
A_{n,T}=a_n(1)\prod_{p:\ v_p(n)\text{ odd}} X_{p,T},\qquad
J_n(z)=2\int_\alpha^\infty \cosh(z\log(w/\alpha))e^{-nw}\,dw,
\qquad \alpha=2\pi/\sqrt{N}.
\]
Then $A_{n,T}\to a_n(d)$ by coprime multiplicativity and twisting, and $|A_{n,T}|\le 2n^2$. The restriction on $n$ accounts for the elliptic additive Euler factors at the bad primes. The series
\[
F_T(z)=\sum_n A_{n,T} J_n(z)
\]
converges locally uniformly in $z$, and $F_T\to F$ locally uniformly, where $F(z)=\alpha\Lambda(E_d,1+z)$. Indeed on every disk $|z|\le s$ one has $|J_n(z)|\le C_{\alpha,s}e^{-\alpha n/2}$ by splitting $e^{-nw}$ into two equal factors and integrating the second against $(w/\alpha)^{\lceil s\rceil}$. The limiting series for $F$ is the exact folded Mellin integral. All products here use the individual prime height ratios, so this argument avoids invoking joint asymptotics for several quadratic characters. [Folded Mellin normalization and exact Fourier bounds](congruent-rank-four-57715.md#independent-fourier-enclosure)

Since $F(0)=F'(0)=0$ and the completion factor is one at the center, this gives the exact formula
\[
L''(E_d,1)=\lim_{T\to\infty}2\sum_n A_{n,T}
      \int_\alpha^\infty \log^2(w/\alpha)e^{-nw}\,dw.
\]
The derivative tail above any fixed cutoff $J$ is bounded in absolute value, uniformly in $T$, by $64\alpha^{-2}\sum_{n>J} n^2 e^{-\alpha n/2}$, using $\log^2(w/\alpha)\le(w/\alpha)^2$. The error below the cutoff tends to zero at the rate of the finitely many prime biases. This expresses the target derivative from heights of a fixed companion on varying fields, with explicitly separated truncation and first-moment limits.

## An exact mean-growth test for the outstanding vanishing

For $D\in\mathcal D$, let $F_D=\mathbb Q(\sqrt D)$, the Heegner field for the target curve itself. The field $K_D$ above supplies the companion height. Artin factorization, the exact central zero of $E_d$, and the negative sign of its twist give
\[
L^{(3)}(E_d/F_D,1)=3L''(E_d,1)\,L'(E_d^{\chi_D},1).
\]
All these third derivatives therefore have the same weak sign. In particular
\[
\lim_{T\to\infty}\frac{1}{T\log T}\sum_{D\in\mathcal D}
 \Phi(|D|/T)\,|L^{(3)}(E_d/F_D,1)|
 =3C A_1\,|L''(E_d,1)|.
\]
Thus an $o(T\log T)$ bound for this mean is equivalent to the desired exact vanishing. The first-moment and height identities determine the factors multiplying $L''(E_d,1)$. A new arithmetic bound for the cubic derivatives of the target base changes, or another use of the four rational point classes, is still needed to force the limiting value to be zero.

The same family supplies infinitely many fields over which the target has exact arithmetic rank five. Transport $P_D$ into $E_{35}(K_D)\otimes\mathbb Q$ by the elliptic quotient. Its trace is zero there because $E_{35}(\mathbb Q)$ has rank zero. A nonzero multiple of an anti-invariant representative has coordinates $(x,\sqrt{mD}\,y)$ with $x,y\in\mathbb Q$. The twist isomorphism then sends it to $(mx,m^2\sqrt D\,y)$ on $E_d(F_D)$, in the anti-invariant eigenspace. This describes a point $Q_D$ in the rationalized group. Its canonical height is a fixed positive multiple of $\widehat h(P_D)$, the normalization change coming from the elliptic quotient. [Lean verification of the twist equation](../CongruentQuadraticHeightMeans.lean)

The four certified rational points are orthogonal to $Q_D$ by Galois invariance of the Néron–Tate pairing. Using the same height normalization on all five points, their Gram determinant is the determinant for the four fixed points times $\widehat h(Q_D)$. Thus the height means above also recover the Fourier data from normalized Gram determinants of these five classes. Infinitely many $D$ give positive height since $A_1>0$ and the support of $\Phi(|D|/T)$ leaves every finite set as $T$ grows. For those $D$, the twist has analytic and arithmetic rank one by Gross–Zagier and Kolyvagin, so $E_d(F_D)$ has exact arithmetic rank five. The analytic order on this family is three if $L''(E_d,1)\ne0$ and five if it vanishes. This separates the original question from a possible shortage of arithmetic rank-five fields or nonzero companion heights.

The genus criterion gives an explicit prime subfamily beginning with $D=-1599$. In these fields the rank-five statement is accompanied by exact vanishing of the full $2$-primary Tate–Shafarevich group. [Explicit fields and isogeny descent](congruent-quadratic-rank-five-57715.md)
