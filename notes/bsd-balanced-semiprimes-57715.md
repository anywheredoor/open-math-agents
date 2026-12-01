# The second central derivative as a balanced semiprime limit

For \(E=E_{57715}\), there is a signed test over distinct primes of nearly equal logarithmic size. For each fixed \(\epsilon>0\) the test uses only \(p,q\) between \(X^{1/2-\epsilon}\) and \(X^{1/2+\epsilon}\). Its limit is a positive constant times \(L''(E,1)^2\). An arithmetic upper bound of zero for this limit would prove that this curve has analytic rank four.

## The prime series in a wider strip

Take \(E_1=E_{35}\), \(\chi=\chi_{1649}\), and \(S=\{2,5,7,17,97\}\) as in the [reflected prime calculation](bsd-reflected-prime-bessel-57715.md). Keep primes \(\ell\notin S\) with \(\chi(\ell)=-1\) and put
\[
 c_\ell=\frac{a_\ell(E)\log\ell}{\ell},\qquad
 d\mu(u)=\sum_\ell c_\ell\,\delta_{\log\ell}(du),\qquad
 M(z)=\int e^{-zu}d\mu(u).
\]
The series for \(M\) initially converges for \(\Re z>1/2\). Near \(z=0\) its only possible pole is simple and its residue is \(-r/2\), where \(r=\operatorname{ord}_{s=1}L(E,s)\in\{2,4\}\). The companion is nonzero at the center. [Exact rank and analytic alternatives](congruent-rank-four-57715.md)

Set \(K=\mathbf Q(i)\), let \(\theta\) be the unitary CM Hecke character of \(E\), and write \(\lambda=\chi\circ\mathrm N_K\). For \(w=1/2+z\),
\[
 M(z)=\sum_{\mathfrak p:\,\lambda(\mathfrak p)=-1}
 \theta(\mathfrak p)\log\mathrm N\mathfrak p\,(\mathrm N\mathfrak p)^{-w}.
 \tag{1}
\]
All prime ideals in this note omit those above \(S\). Each selected split rational prime has two prime ideals whose character sum is \(a_\ell/\sqrt\ell\), and an inert rational prime has norm \(\ell^2\) in \(K\) and \(\lambda(\mathfrak p)=1\).

For odd \(k\), define
\[
 B_k(w)=-\frac12\left(
 \frac{(L^{S}_{\theta^k})'}{L^{S}_{\theta^k}}(kw)-
 \frac{(L^{S}_{\theta^k\lambda})'}{L^{S}_{\theta^k\lambda}}(kw)\right).
\]
Each derivative is taken in the Hecke argument before substituting \(kw\). This selects exactly the odd powers at \(\lambda=-1\) in the logarithmic-derivative series. If \(m(k)\) is the integer Möbius function, then
\[
 M(z)=\sum_{k\ {\rm odd}} m(k) B_k(1/2+z).
 \tag{2}
\]
For \(\Re w>1\) the interchange is absolute. A term of exponent \(j\) at a selected prime ideal is zero for even \(j\), and for odd \(j\) its coefficient is multiplied by \(\sum_{k\mid j}m(k)=\mathbf1_{j=1}\). For any fixed odd \(A\ge3\), the tail \(k>A\) in (2) converges normally on \(\Re w>1/(A+2)\), using \(|\theta(\mathfrak p)|=1\) and a geometric series in the powers of each norm. This gives meromorphic continuation there, with poles only from the finitely many logarithmic derivatives.

## Removing the controlled poles

Write \(F_j(z)=\Lambda(E_j,1+z)/(\sqrt{N_j}/(2\pi))\), for \(E_0=E\), and put
\[
 C_0(z)=\frac{F_0(z)F_1(z)}{z^2},\qquad
 q_0=C_0(0)=\frac{L(E_1,1)L''(E,1)}2.
\]
The center is removable, and \(C_0\) is even and entire. For each \(k=3,5,\ldots,A\) and \(\omega=\theta^k,\theta^k\lambda\), take the completed incomplete Hecke function \(\Lambda_\omega^S\). This is the full completion multiplied by the finitely many removed Euler polynomials. The characters have nonzero angular weight \(k\), so these completions are entire. Define
\[
 C(z)=C_0(z)\prod_{k,\omega}
 \frac{\Lambda_\omega^S(k(1/2+z))\,
       \Lambda_\omega^S(k(1/2-z))}
      {\Lambda_\omega^S(k/2)^2}.
 \tag{3}
\]
The denominators are nonzero by the absolutely convergent Euler products at \(k/2>1\). Conjugating ideals gives real coefficients in the incomplete Dirichlet series. Thus \(C\) is even and real on the real axis and \(C(0)=q_0\). The extra factors cancel all logarithmic-derivative poles from \(k\ge3\) in (2), and the completed elliptic factors cancel those from \(k=1\) away from zero. In this strip the removed Euler polynomials for \(k=1\) are nonzero since \(\Re w>0\).

In the bilateral Laplace convention \(\widehat Q(z)=\int e^{-zv}Q(v)dv\), let \(Q\) be the inverse transform of \(C\), and set \(R=Q*Q\). On each fixed strip \(C\) decays exponentially on vertical lines by Stirling and polynomial growth of uncompleted Hecke \(L\)-functions. Shifting the line of inversion for the entire \(C\) gives \(Q\), and all its fixed derivatives, decay \(O_B(e^{-B|v|})\) for every fixed \(B>0\). The real functions \(Q,R\) are even, and
\[
 \int Q=q_0,\qquad \int R=q_0^2,\qquad \int R'=0.
\]

Fix \(0<\sigma<1/2-1/(A+2)\). The meromorphic transform \(C(z)M(z)\) has only the central pole in \(\Re z\ge-\sigma\), with residue \(-q_0\): the residue is \(-rq_0/2\) and \(q_0=0\) when \(r=4\). The transform \(zC(z)^2 M(z)^2\) has only a possible simple central pole with residue \(q_0^2\) by the same identity. Vertical strip bounds for these products follow by combining a logarithmic derivative with its matching completion before estimating. The derivatives and the gamma logarithmic terms then have only polynomial growth in addition to the exponential decay from the completions. The remaining tail of (2) is bounded on each closed substrip of its convergence region. Moving both inversion lines to \(\Re z=-\sigma\) proves
\[
 (\mu*Q)(t)=-q_0+O(e^{-\sigma t}),\qquad
 (\mu*\mu*R')(t)=q_0^2+O(e^{-\sigma t}).
 \tag{4}
\]
The convolutions on the initial lines are justified by Hasse and the arbitrarily fast exponential decay of the weights. The first estimate in (4) holds also for negative \(t\) with a larger constant. Convolution with \(Q'\) and \(\int Q'=0\) give
\[
 (\mu*R')(u)=O(e^{-\sigma u})\qquad(u\in\mathbb R).
 \tag{5}
\]

## The equal-prime contribution

At \(t=\log X\), the diagonal terms \(p=q\) in the second convolution in (4) sum to
\[
 \sum_\ell c_\ell^2 R'(t-2\log\ell)=\frac{q_0^2}{8}+o(1).
 \tag{6}
\]
For clarity, the fixed-character prime theorem gives
\[
 \sum_{\ell\le X}\frac{a_\ell(E)^2}{\ell}\log\ell
 =\frac X2+O(Xe^{-c\sqrt{\log X}}).
\]
The constant term is \(1/2\) because the selected split class has density \(1/4\) and its normalized squared trace has mean two. The error with this rate only needs finitely many characters. The squared trace is \(2+\theta(\mathfrak p)^2+\overline{\theta(\mathfrak p)}^2\) on split primes, so the angular terms are the fixed Hecke characters \(\theta^2,\theta^2\lambda\), and the count of the split class uses the fixed quadratic characters. Higher prime powers and inert prime ideals of norm \(\ell^2\) cost \(O(X^{1/2}\log^2(2X))\). A possible exceptional zero of a fixed finite-order character gives an error of fixed power smaller than \(X\), which satisfies the displayed estimate. [Fixed Hecke prime theorem, Lemma 4.5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7D104EEB4C57022750BB614A0FBCD73C/S2050508619000088a.pdf/primes-represented-by-incomplete-norm-forms.pdf#page=11)

Apply partial summation with test function \((\log x)R'(t-2\log x)/x\). For \(x\ge e^{t/4}\) the prime-counting remainder times the absolute derivative integrates to \(O((1+t)e^{-c'\sqrt t})\), since the integral of \(x\) times the absolute derivative is \(O(1+t)\) by integrability of the first moments of \(R',R''\). For \(2\le x<e^{t/4}\) the test function and its derivative have an arbitrarily fast exponential factor in \(t\), since \(t-2\log x\ge t/2\). The main term is
\[
 \frac12\int_2^\infty \frac{\log x}{x}R'(t-2\log x)dx
 =\frac18\int_{-\infty}^{t-2\log2}(t-v)R'(v)dv
 =\frac{q_0^2}{8}+o(1),
\]
using integration by parts and \(\int R=q_0^2\). This proves (6).

## Keeping only balanced distinct pairs

For \(0<\beta<\sigma/(\sigma+1/2)\), the sum of terms with \(p\le e^{\beta t}\) and unrestricted \(q\) satisfies
\[
 \left|\sum_{p\le e^{\beta t}}c_p(\mu*R')(t-\log p)\right|
 \ll (1+t)e^{-[\sigma-\beta(\sigma+1/2)]t}=o(1)
\]
by (5) and Hasse. The same estimate holds with \(p,q\) exchanged. Their intersection has \(t-\log(pq)\ge(1-2\beta)t\); choosing an arbitrarily strong exponential bound for \(R'\) makes that contribution \(o(1)\) absolutely. Removing \(p=q\) from either small-prime sum changes them by \(o(1)\) by the same intersection estimate.

For any fixed \(\epsilon'>0\), terms with \(|t-\log(pq)|>\epsilon't\) are also \(o(1)\) absolutely. Indeed for \(m=pq\), Hasse bounds each coefficient by \(4(\log m)^2/\sqrt m\) and there are at most two ordered decompositions into primes. Majorize \(|R'(t-\log m)|\) by \(O_B(e^{-B|t-\log m|})\) and sum over integers \(m\), choosing \(B\) large compared to \(1/\epsilon'\).

Now fix \(0<\epsilon<1/8\) and set \(\beta=\sigma=1/2-\epsilon/2\). Then \(\sigma-\beta(\sigma+1/2)=\sigma\epsilon/2>0\), and an odd \(A\) with \(A+2>2/\epsilon\) puts the inversion contour in the required strip. With \(X=e^t\), retain distinct selected primes \(p,q\ge X^\beta\) and \(|\log(pq)-\log X|\le(\epsilon/2)\log X\). Each is at most \(X^{1/2+\epsilon}\). Subtracting (6) from (4) and using the two truncation estimates gives the exact test
\[
 \boxed{\displaystyle
 \sum_{\substack{p\ne q,\ p,q\ge X^{1/2-\epsilon/2}\\
                 |\log(pq)-\log X|\le(\epsilon/2)\log X}}
 \frac{a_{pq}(E)\log p\log q}{pq}\,
 R'(\log(X/(pq)))
 \ \longrightarrow\
 \frac78 q_0^2=\frac7{32}L(E_1,1)^2 L''(E,1)^2 .}
 \tag{7}
\]
The sum runs over ordered pairs with the same prime selection as (1), and \(a_{pq}(E)=a_p(E)a_q(E)\) by coprime multiplicativity. Equation (7) uses one product weight and the distinct factors occur only near the square root of their product. The analytic argument determines the nonnegative limit as a multiple of the unknown derivative. It leaves open the arithmetic estimate that would force the limit to be zero. [Lean checks of Möbius inversion, the exponent saving and the residue constant](../BSDBalancedSemiprimes.lean)

## A polylogarithmic product window

For the same \(A\), let \(D_A=4+8\sum_{3\le k\le A,\ k\ {\rm odd}} k\). The faster bound
\[
 R'(v)=O_A\!\left(\exp(-c_A e^{|v|/D_A})\right)
 \tag{8}
\]
allows the product window in (7) to be replaced by \(X/(1+\log X)^h\le pq\le X(1+\log X)^h\) for any fixed \(h>D_A\).

To prove (8), estimate the Laplace multiplier \(zC(z)^2\) on \(|\Re z|=T\) for large \(T\). The completed Hecke functional equations reflect the factors whose arguments have large negative real parts. The removed Euler polynomials in these factors are \(O(e^{O_A(T)})\) on those lines. After reflection, each uncompleted \(L\)-factor is bounded by its absolutely convergent Euler series. The gamma arguments have real parts \(aT+O_A(1)\), with total slope \(D_A\), and imaginary parts of modulus \(a|\Im z|\). The base pair inside \(C_0(z)^2\) contributes total slope four, and the two characters at each \(k\), their mirrored factors, and the square give total slope \(8k\). By rotating the defining gamma integral through angle of magnitude \(\pi/4\), each gamma factor satisfies \(|\Gamma(x+iy)|\le 2^{x/2}\Gamma(x)e^{-\pi|y|/4}\) for \(x>0\). Stirling's real bound then shows
\[
 \int_{\mathbb R}|(\pm T+i\tau)\,C(\pm T+i\tau)^2|\,d\tau
 \ll_A \exp(D_A T\log T+O_A(T)).
\]
Invert on the line with sign opposite to \(v\), and take \(T\) to be a sufficiently small positive constant times \(e^{|v|/D_A}\). This gives (8).

In the discarded region \(|\log(pq/X)|>h\log(1+\log X)\), half of the exponential bound in (8) is at most \(\exp(-c_A(1+\log X)^{h/D_A}/2)\). The remaining half bounds \(e^{-B|\log(pq/X)|}\) for any fixed \(B\), up to a constant. Hasse and summation over the integer products as above then make this tail smaller than \(X^{-L}\) for every fixed \(L>0\). The small-factor estimate is unchanged. Thus the limit still uses only primes of size \(X^{1/2+O(\epsilon)}\), and the allowed products differ from \(X\) by at most the indicated polylogarithmic factors.

Allowing two separate weights on the factors places both primes in the same polylogarithmic window around \(\sqrt X\). Orthogonal weights make the equal-prime contribution vanish and also yield signed limits for any fixed number of distinct primes. [Orthogonal prime weights](bsd-orthogonal-prime-tuples-57715.md)
