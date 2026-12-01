# Signs of the Heegner height statistic for the second complex derivative

Let \(E:y^2=x^3-57715^2x\) and \(F=\mathbf Q(\sqrt{-2135455})\). The [Heegner height reconstruction](congruent-heegner-central-height-probe-57715.md) represents \(L''(E,1)\) by a signed Mellin pairing. Subtracting any real multiple of the known zero central-value statistic leaves both positive and negative contributions. In the limiting height distribution, each of those contributions has absolute integral exceeding \(10^{-14}\), whereas the integral of the full statistic has absolute value below \(10^{-20}\). This bound quantifies the cancellation any argument through these height statistics must control.

## Two local covariances

Use the height-weighted probability measure on exact-order anticyclotomic characters in the \(13\)-power tower. For any finite set of good split primes, their phases converge in law to a product measure, since the Fourier limits factor over the primes. Let \(\nu\) be the resulting product measure on the circle variables. For the reconstruction polynomials \(P_n\) of the earlier calculation, \(\|P_n\|_\infty\le \sigma_1(n)\) and \(\mathbb E_\nu P_n=a_n(E)\). Put \(\alpha=\pi/(2\sqrt2\cdot57715)\), and use

\[
 B_0(x)=2e^{-x},\qquad
 B_2(x)=2e^{-x}R(x),\qquad
 R(x)=\int_0^\infty e^{-v}\log^2(1+v/x)\,dv.
\]

The statistics are \(S_j=\sum_{n\ge1}P_nB_j(\alpha n)/n\), for \(j=0,2\). Both series are uniformly absolutely convergent. The folded Mellin transform and the exact lower vanishing give \(\mathbb E_\nu S_0=0\) and \(\mathbb E_\nu S_2=L''(E,1)\), with \(|L''(E,1)|<10^{-20}\) by the directed enclosure. These are also the limits for the corresponding height statistics at finite conductor. For this convergence one can truncate the uniformly convergent series, apply the fixed-prime Fourier limits to the finitely many variables, and then remove the truncation. The same argument applies to their positive and negative parts by continuity. [Height Fourier limits](congruent-heegner-pro13-height-moments-57715.md#the-height-fourier-estimate) · [Directed derivative enclosure](congruent-rank-four-57715.md#independent-fourier-enclosure)

For a good split prime \(\ell\), write \(z_\ell\) for its phase, \(a=a_\ell(E)\), \(r=a/(\ell+1)\) and \(g_\ell=\Re z_\ell-r\). Then \(\mathbb E_\nu g_\ell=0\) and \(\|g_\ell\|_\infty\le2\). The first two Fourier moments are \(r\) and \(ar/\ell-1/\ell\). Consequently

\[
 \operatorname{Var}_\nu(\Re z_\ell)=\frac{\ell-1}{2\ell}(1-r^2)>\frac14
\]

for either of the primes used below, by Hasse's bound. Define \(C_{\ell,j}=\mathbb E_\nu[g_\ell S_j]\), \(x=\alpha\ell\), and \(M_\ell=2e^{-x}(\ell+1)\operatorname{Var}_\nu(\Re z_\ell)/\ell\). The term \(n=\ell\) gives \(M_\ell\) for \(j=0\) and \(M_\ell R(x)\) for \(j=2\). Terms with \(\ell\nmid n\) contribute zero by independence. For \(n=\ell k\) with \((\ell,k)=1\), the local covariance is \((\ell+1)\operatorname{Var}_\nu(\Re z_\ell)\,a_k(E)\). This controls the tail within the first powers of \(\ell\) using \(|a_k(E)|\le\sigma_1(k)\le k^2\). [Local moments and recurrence](congruent-heegner-log-height-57715.md#local-factors-and-the-rank-threshold)

In detail, for \(x\ge8\) the sum over \(k\ge2\) with \((\ell,k)=1\), divided by either main term, is bounded in absolute value by

\[
 \sum_{k\ge2} k e^{-x(k-1)} < \frac1{100}.
\]

Here \(e^{-x}<1/256\) and \(R(xk)\le R(x)\). For \(n=\ell^2 k\), use the uniform bound on \(P_n\) and \(\|g_\ell\|_\infty\le2\). Dividing by the main term gives a bound \(8\ell^2 e^{-x(\ell-1)}\sum_{k\ge1}k e^{-x\ell(k-1)}\). This is at most \(16/64^2<1/100\), using \(\ell^2\le4^{\ell-1}\) and \(\ell\ge3\). Thus each covariance differs from its respective main term by less than \(1/50\) of that term. This also proves \(C_{\ell,0}>0\), so the ratio \(C_{\ell,2}/C_{\ell,0}\) lies between \(49R(x)/51\) and \(51R(x)/49\).

## A bound uniform in the central-value subtraction

Use \(\ell_1=420037\) and \(\ell_2=950009\), whose square roots of \(-2135455\) modulo the primes are \(72827\) and \(124751\), respectively. Their \(x\) values lie in \((8,9)\) and \((18,19)\). The elementary inequalities \(u/(1+u)\le\log(1+u)\le u\) give

\[
 \frac{2-26e^{-4}}{(x+4)^2}\le R(x)\le \frac{2}{x^2}.
\]

The lower bound restricts to \(0\le v\le4\), and \(2-26e^{-4}>3/2\). Thus the first probe ratio is greater than \(1/125\) and the second is less than \(7/1000\). Both \(C_{\ell,0}\) exceed \(10^{-10}\), since \((49/100)e^{-19}>(49/100)3^{-19}>10^{-10}\). [Lean checks of primes, scales and numerical comparisons](../CongruentHeegnerMellinSigns.lean)

For any \(b\in\mathbb R\), put \(S=S_2-bS_0\). At least one probe ratio differs from \(b\) by more than \(1/2000\). For that probe \(|\mathbb E_\nu(Sg_\ell)|>5\cdot10^{-14}\), so \(\mathbb E_\nu |S|>2.5\cdot10^{-14}\). Since \(|\mathbb E_\nu S|<10^{-20}\), both \(\mathbb E_\nu\max(S,0)\) and \(\mathbb E_\nu\max(-S,0)\) exceed \(10^{-14}\). In particular the height contribution has both signs for each fixed subtraction parameter, also at all sufficiently large finite conductors. The argument gives a lower bound on opposite-sign mass, while the exact signed cancellation \(\mathbb E_\nu S=L''(E,1)=0\) remains unresolved.

The same limiting lower bound holds after adding any integrable correction of mean zero that depends only on the phases outside the two probe primes. Such a correction has zero covariance with both probes by product independence. In particular arbitrary zero-mean corrections formed using only primes below \(420037\) preserve the obstruction.

## Uniformity at finite conductor

The subtraction parameter can even depend on the conductor. All four probe covariances converge, so for all sufficiently large conductors the first ratio still exceeds \(1/125\), the second is in \((0,7/1000)\), and both zeroth covariances exceed \(10^{-10}\). The two means have absolute value below \(10^{-19}\) at those conductors. If \(|b|\le1\), the previous covariance argument gives an absolute expectation of \(|S_2-bS_0|\) exceeding \(2.5\cdot10^{-14}\), which is at least \(1.25\cdot10^{-14}(1+|b|)\). If \(|b|>1\), the second probe ratio differs from \(b\) by more than \(|b|/2\). The same lower bound then follows from the second covariance alone. After subtracting the at most \(10^{-19}(1+|b|)\) contribution of the mean, each sign has mass exceeding \(6\cdot10^{-15}(1+|b|)\), uniformly in \(b\).

Consequently for all sufficiently large conductors each linear combination \(A S_2+B S_0\) with \(|A|+|B|=1\) has both sign masses exceeding \(6\cdot10^{-15}\). For \(A\ne0\) this follows by scaling the previous inequality with \(b=-B/A\). If \(A=0\), either probe gives absolute expectation exceeding \(5\cdot10^{-11}\) and the mean has absolute value below \(10^{-19}\), giving the two sign bounds directly.
