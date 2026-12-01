# A single CM character for the spectral derivatives

For $E:y^2=x^3-57715^2x$, project the complex torus period onto its invariant component under multiplication by $i$. The second central derivative is unchanged by this projection. The new component satisfies a scalar distribution law at every CM isogeny prime to the conductor, and those laws determine the whole complex spectral family from a single Fourier coefficient.

## Fourier projection and its normalization

Set $d=57715$, $M=4d$, and work on the unit torus $T=\mathbb C/\mathbb Z[i]$. Use the signed periodic Gaussian weight $W$ and its transform $\widehat W$ with positive exponential, so the source is at the points $-r/M$. Write $G$ for the signed Green potential, $D$ for the operator with Fourier multiplier $|k|^2/2$, and $V_t=(\partial_x-i\partial_y)D^tG$. In terms of the rational function of the signed divisor, $V_0=-\Omega A/(2\pi)$ with $A=df/(f\omega)$ and $\Omega$ the positive real period of the auxiliary curve. Put $V_t^+(z)=(V_t(z)+V_t(iz))/2$. At zero this leaves the value unchanged. Near each point away from the source and its rotation the families are entire in $t$: the successive lattice differences of the multiplier decrease its polynomial growth by arbitrarily many powers, and the source phase stays away from zero. [Signed Fourier coefficients and continued family](congruent-57715-log-laplacian.md#fourier-coefficients-of-the-source) · [Rational logarithmic derivative](congruent-log-norm-measures-57715.md)

On the Fourier support write $k=(1+i)n$, $n=a+ib$, with $(n,M)=1$. Define the finite CM character $\epsilon$ by $\epsilon(n)n$ being the primary associate of $n$, so $\psi((n))=\epsilon(n)n\chi_d(\mathrm Nn)$ is the Hecke character of $E$. In particular $\epsilon(i)=-i$. For $a$ odd and $b$ even, $\epsilon(n)=\chi_4(a-b)$. For $a$ even and $b$ odd, multiplication by $-i$ reduces to the first case and gives $\epsilon(n)=i\chi_4(a-b)$. It follows in both cases that
\[
\chi_4(a-b)=\frac{1-i}{2}\epsilon(n)+\frac{1+i}{2}\overline{\epsilon(n)}.
\]
In the Fourier coefficient of $V_t$, multiplication by $i$ on the argument acts on the first component by $-1$ and on the second by $+1$, because of the numerator $\bar n$ and $\epsilon(i)=-i$. Since $\chi_d(2)=-1$ and $(1-i)(1+i)/2=1$, the result is the exact simple coefficient
\[
\boxed{\widehat V_t^+((1+i)n)=-\frac{M}{4\pi}\overline{\psi((n))}\,(\mathrm Nn)^{t-1}.}
\]
All other coefficients vanish. Every ideal prime to the conductor has four Gaussian generators, so summing at zero recovers $V_t^+(0)=-(M/\pi)L(E,1-t)$. In particular the first two Taylor coefficients vanish at zero and $\partial_t^2V_t^+(0)|_{t=0}=-(M/\pi)L''(E,1)$. [Primary character convention](https://www.impan.pl/shop/en/publication/transaction/download/product/83450#page=3) · [Lean phase identities](../CongruentLogPeriods.lean)

## Distribution and uniqueness from the isogenies

For any Gaussian $\alpha$ prime to $M$, let $q=\mathrm N\alpha$, $S_\alpha V(z)=V(\alpha z)$ and $T_\alpha V(z)=\sum_{Q\in E_0[\alpha]}V(z+Q)$. Summing a character over the finite kernel kills all frequencies outside $\bar\alpha\mathbb Z[i]$ and multiplies the rest by $q$. Pullback sends the frequency $k$ to $\bar\alpha k$. The boxed formula gives
\[
T_\alpha V_t^+=\psi((\alpha))q^t S_\alpha V_t^+.
\]
This holds without requiring $\alpha\equiv1\pmod M$. In particular on the étale ordinary lines take $\alpha=3-2i$ at $13$ and $\alpha=5-2i$ at $29$. The two factors $\psi((\alpha))$ are $-3+2i$ and $-5+2i$, respectively, both units at the chosen embeddings. For $A^+(P)=(A(P)+A([i]P))/2$, the compatible ordinary coefficients can therefore be taken to be $\psi((\alpha))^{-n}A^+(Q)$ on $E_0[\alpha^n]$, with single-step degree $p$. Boundedness follows as before from good reduction and the separation of the étale $p$-power torsion from the prime-to-$p$ pole divisor. [Boundedness of the original étale distribution](congruent-log-norm-measures-57715.md#bounded-measures-on-the-étale-line)

The laws also characterize the complex distribution for fixed $t$ on the stated support. If $H$ is supported there in Fourier space and obeys the same laws, apply the law with $\alpha=\bar n$ and compare the coefficient at $(1+i)n$. This forces
\[
\widehat H((1+i)n)=\overline{\psi((n))}(\mathrm Nn)^{t-1}\widehat H(1+i).
\]
Thus it suffices to construct a distribution satisfying these isogeny laws on the given support and verify one coefficient. The corresponding statement for the first two derivatives uses the triangular relations obtained by differentiating, with the $t$-derivatives of the coefficient at $1+i$ set to zero. The raw laws have an ordinary continuity obstruction at degree $p$. If a $p$-adically continuous family of torsion samples obeyed the raw complex-style $q^t$ law at nonnegative integral weights, let $t=(p-1)p^m\to0$ and $q=p$. The right side tends to zero for any tame translate at which the family is continuous, while the left side tends to the nonzero degree-$p$ trace of $A^+$ at a translate with $A^+(\alpha P)\ne0$. A prime-to-$Mp$ torsion point with that property exists because $A^+$ is a nonzero rational function and only finitely many torsion translates are excluded. At tame degrees $q$ prime to $p$, the principal-unit part of $q^t$ is analytic and this particular obstruction is absent.

Writing $V_j^+=\partial_t^jV_t^+|_{t=0}$, the differentiated identity gives the exact primitive trace
\[
\sum_{Q\in E_0[\alpha^n]\setminus E_0[\alpha^{n-1}]}V_2^+(Q)
=\psi((\alpha))^{n-1}(\psi((\alpha))-1)V_2^+(0).
\]
Here $V_0^+(0)=V_1^+(0)=0$ eliminates both lower jets. Consequently a comparison that proves exact cancellation of even one such primitive trace, for $\psi((\alpha))\ne1$, would give the desired complex second-derivative vanishing for the test curve. [Lean subtraction of the two trace laws](../CongruentLogPeriods.lean)

## An obstruction to a fixed space of algebraic periods

On all torsion of order prime to $M$ define the normalized inverse-image trace on samples by
\[
(R_\alpha H)(P)=\psi((\alpha))^{-1}\sum_{[\alpha]Q=P}H(Q).
\]
The trace equality is $R_\alpha V_t^+=q^t V_t^+$. Every preimage in this formula again has order prime to $M$. For any $j\ge1$, differentiating a product of $j$ such trace differences gives
\[
(R_{\alpha_1}-1)\cdots(R_{\alpha_j}-1)V_j^+
= j!\prod_{r=1}^{j}\log\mathrm N\alpha_r\,V_0^+.
\]
Indeed the product on the whole family multiplies it by $\prod_r((\mathrm N\alpha_r)^t-1)$, with a zero of order $j$. This also shows that adding any linear combination of the lower spectral derivatives to $V_j^+$ has no effect on this test.

Normalize the samples by the scalar $-2\pi/\Omega$ so the zeroth sample is $A^+$, and choose one prime-to-$M$ torsion point $P$ with $A^+(P)\ne0$. If all the normalized $j$-th samples belonged to a single finite-dimensional vector space $B\subset\mathbb C$ over $\overline{\mathbb Q}$, the left side at $P$ would belong to $B$, since the trace uses only algebraic coefficients. Fix $j-1$ of the $\alpha_r$ to be a rational prime $\ell_0$ outside $M$. Take the remaining $\alpha_r$ to be each rational prime $\ell$ outside $M$ in turn. Dividing by $j!A^+(P)$ gives $(\log(\ell_0^2))^{j-1}\log(\ell^2)\in B$ for every such $\ell$. The real logarithms of distinct rational primes are linearly independent over $\mathbb Q$ by unique factorization and over $\overline{\mathbb Q}$ by Baker's theorem. This contradicts finite dimension. In particular there is no one period scalar making the second-derivative samples all algebraic, even after a fixed lower-derivative correction. This restriction applies to uniform comparison over all tame isogenies; it leaves the arithmetic of a single primitive trace open. [Baker's linear independence theorem](https://doi.org/10.1112/S0025579300003971)

## Finite twists on both CM axes

Let $\beta=\alpha^n$ for one of the odd prime-degree isogenies and $Q_x=x/\beta$ on the unit torus. Let $\chi$ be a primitive character of $(\mathbb Z[i]/\beta)^\times$ that is trivial on $\mu_4$, extended by zero off the units. Define
\[
\tau_\beta(\chi)=\sum_{x\bmod\beta}\chi(x)e^{2\pi i\operatorname{Re}(x/\beta)},
\quad\eta_\beta((a))=\chi(a),\quad\eta_{\bar\beta}((a))=\chi(\bar a)^{-1}.
\]
The finite Gauss transform at frequency $k$ gives $\tau_\beta(\chi)\chi(\bar k)^{-1}$ for a unit frequency and zero otherwise. Inserting $k=(1+i)a$ in the boxed formula therefore gives a complementary-axis identity
\[
\sum_{x\bmod\beta}\chi(x)V_t^+(Q_x)
=-\frac M\pi\tau_\beta(\chi)\chi(1-i)^{-1}L(\bar\psi\eta_{\bar\beta},1-t).
\]
This follows by absolute convergence for $\operatorname{Re}t<-1/2$ and by continuation at the prime-to-$M$ samples elsewhere. In particular, differentiating twice gives exactly the twisted complex second derivatives on that axis, with the same factor.

For comparison, periodizing the heat integral in the other direction expresses $V_t$ as the signed sum of $K_1^*(z+r/M,0,1+t;\mathbb Z[i])$ times
\[
-\frac{\Gamma(1+t)}{2\pi(2\pi^2)^t\Gamma(1-t)}.
\]
The formula follows from Poisson summation with heat factor $\pi/u$, then differentiating the shifted sum by $\partial_x-i\partial_y$. Averaging with $z\mapsto iz$ replaces $W(r)$ by $(W(r)-iW(ir))/2=\overline{\epsilon(r)}\chi_d(\mathrm Nr)/2$ on units. Insert the shifts $x/\beta$ and unfold in the absolute half-plane using $\delta=M\beta w+\beta r+Mx$. The weights modulo $M$ contribute $\overline{\epsilon(\beta)}^{-1}\chi_d(\mathrm N\beta)^{-1}$ and the weights modulo $\beta$ contribute $\chi(M)^{-1}$. The kernel scaling is $M^{1+2t}\beta(\mathrm N\beta)^t$ and the four associates combine with the $1/2$ in the signed projection. Thus the same finite sum is
\[
-\frac M\pi\psi((\beta))\chi(M)^{-1}
\left(\frac{M^2\mathrm N\beta}{2\pi^2}\right)^t
\frac{\Gamma(1+t)}{\Gamma(1-t)}L(\bar\psi\eta_{\beta},1+t).
\]
The conductor scale is $M^2/(2\pi^2)=\operatorname{cond}(E)/(4\pi^2)$. Equating the two expressions yields the dual functional equation with its Gauss factor and also accounts for the absence of the factor on the directly shifted axis at $t=0$. The rational samples at $t=0$ are the special case that can already be compared with the ordinary measure. The exact primitive trace for the second spectral derivative still calls for a comparison at that derivative order. [Eisenstein–Kronecker continuation](https://arxiv.org/pdf/0711.1701) · [Earlier direct character interpolation at $t=0$](congruent-log-norm-measures-57715.md#multiplicative-character-sums-and-the-central-katz-restriction)

## An exact reduction to two 3-torsion points

At the inert prime $3$, the same two finite Fourier formulas apply to $\beta=3$. The group $E_0[3]\setminus\{0\}$ has two orbits under the four Gaussian units, represented by $P_+=1/3$ and $P_-=(1+i)/3$ in unit torus coordinates. These are the two choices with $X^2=1+2/\sqrt3$ and $X^2=1-2/\sqrt3$, respectively. The positive choice follows because $P_+$ belongs to the real identity component and $X(P_+)>1$. The second orbit consists of the other four points. Since $\psi((3))=-3$, the trace law gives
\[
4\big(V_t^+(P_+)+V_t^+(P_-)\big)=(-3\cdot9^t-1)V_t^+(0).
\]
In particular the missing second derivative is exactly $\frac\pi M(V_2^+(P_+)+V_2^+(P_-))$.

The unique nontrivial character on the orbit quotient is $\chi(a+ib)=\chi_3(a^2+b^2)$ for the quadratic character modulo $3$. Its Gauss sum for the real coordinate is $3$: the sum over $b$ is $2$ at $a=0$ and $-1$ at each of $a=1,2$. Also $\chi(1-i)=-1$. The two Hecke twists in the finite formulas now coincide and give the quadratic twist $E'=E^{(-3)}$. Thus there are exact expressions for the individual samples
\[
V_t^+(P_\pm)=\frac M{8\pi}
\Big((3\cdot9^t+1)L(E,1-t)\ \pm\ 3L(E',1-t)\Big).
\]
The quadratic twist is the congruent-number curve for $173145=3d$. Its exact Tunnell counts are $448$ with even third coordinate and $320$ with odd third coordinate on the shell $2x^2+y^2+8z^2=173145$. The signed count is $128$, so $L(E',1)\ne0$ and its sign is positive. The two zeroth samples are therefore nonzero and opposite. Multiplying both families by $(\sqrt{\operatorname{cond}(E')}/(2\pi))^{-t}\Gamma(1-t)$ makes their first derivatives at zero individually vanish: it completes the difference for the rank-zero twist, while the sum already has a double zero from the untwisted curve. This reduces the remaining condition to a trace of just two second-order samples, after the zeroth and first orders on that packet are exactly controlled. It supplies a fixed tame packet to test geometric or motivic comparisons that need not work simultaneously at every isogeny. [3-torsion coordinates](congruent-log-norm-measures-57715.md#why-normalized-torsion-averages-fail) · [Tunnell count and formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf) · [Exact signed-shell evaluator](../congruent_tunnell_moments.py)
