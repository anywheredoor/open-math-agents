# Independent enclosure of the second completed derivative

Use the same $F(t)=f(it/\sqrt N)$ and completed normalization as the zero-isolation notes. The even Fricke relation extends to complex $t$ with positive real part and gives $F(1/t)=t^2 F(t)$. Thus $G(u)=u^2 e^u F(e^u)$ is even on $|\operatorname{Im}u|<\pi/2$, and $\Lambda''(1)=\int_{\mathbb R}G(u)\,du$.

Apply Trefethen and Weideman, Theorem 5.1, with strip half-width 1 and step $h=1/20$. For $u=x+iy$, $x\ge0$, $|y|<1$, put $t=e^x$. We have $|u|^2\le3t$, $\cos y\ge1/2$, and $\alpha=2\pi/\sqrt N>1/80$. The bound $|a_n|\le n^2$ and $nt\ge(n+t)/2$ give $|F(e^u)|\le 2\cdot321^3e^{-t/320}$. The integrand is bounded by $6\cdot321^3 t^2e^{-t/320}$, and by evenness the horizontal integral is bounded by $12\cdot321^3\cdot320^2<10^{14}$. The trapezoidal-rule error is at most $2\cdot10^{14}/(e^{40\pi}-1)<4\cdot10^{-34}$. The same pointwise bound verifies uniform decay across the strip. [The Exponentially Convergent Trapezoidal Rule](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf)

Retain 180 positive nodes through $u=9$, use evenness, and observe $G(0)=0$. On the omitted real tail $t=e^u\ge e^9>8000$ and $q=e^{-\alpha t}<1/4$. Then $|F(t)|\le\sum n^2q^n\le3q$, $|G(u)|\le6t^2e^{-t/80}$, and this majorant decreases. The error from omitting both discrete tails is bounded by the integral of the majorant from $u=9$ on both sides, at most $12\cdot80\cdot8080e^{-100}<8\cdot10^{-34}$. For the last inequality use $e^{5/2}>10$.

Use 8000 exact Fourier coefficients for retained nodes. For each $t\ge1$, $q=e^{-\alpha t}\le80/81$ and the omitted sum is bounded by $e^{-100t}\sum_{k\ge0}(8001+k)^2(80/81)^k$. The remaining geometric moment sum is less than $6\cdot10^9$. The contribution to $G$ is at most $12\cdot10^9 t^2 e^{-100t}\le12\cdot10^{-31}$. Multiplying by the total trapezoidal weights of the retained points bounds the Fourier truncation error by $3\cdot10^{-29}$. The script `mellin_second_derivative_234446.py` bounds the retained sum with directed fixed-point exponentials and Horner evaluation. The evaluated exact enclosure gives $|\Lambda''(1)|<10^{-28}$.

The Taylor tail also admits a smaller classical bound. Since $(\log t)^6/6!\le t$, its sum of absolute coefficients is at most $2\int_1^\infty |F(t)|t^2\,dt$. Split the exponential into two factors, bound one by $e^{-\alpha n/2}$ on $t\ge1$, and extend the other integral to $t=0$. This gives $32\alpha^{-3}\sum_{n\ge1} e^{-\alpha n/2}/n<10^{10}$ using $\alpha>1/80$ and $e^{-\alpha/2}\le160/161$. At $r=10^{-11}$, $B r^2>10^{-28}>5\cdot10^{-29}+10^{-34}>|A|+Cr^4$ and $2Cr^2<B$. The simple-pair dichotomy therefore applies independently on $|s-1|\le10^{-11}$. The $10^{-440}$ version continues to use the stronger reported bound.

## A precision-parameterized enclosure with a linear point-count cutoff

For a positive target precision $d$ in decimal digits let $b=\lceil10d/3\rceil$, $m=\lceil(b+55)/8\rceil$ and $h=1/m$. Choose a positive multiple $S$ of 3 with $4S/3\ge b+30+2k$, where $k$ is the binary length of $S$. The exact coefficients needed for the entire calculation have indices at most $80S=O(d)$. At a retained positive node $x=jh$, write $t=e^x$, $w=\alpha t$ and take $M=\lceil S/\underline w\rceil$, where $\underline w$ is the directed lower bound on $w$. Retain coefficients with indices less than $M$. End the node sum at the first node with directed lower bound $t\ge80S$. On retained nodes the replay verifies $\underline w\ge1/80$, $\underline w\ge w/2$, and $w\le2S$. [Directed replay with `--digits`](../mellin_second_derivative_234446.py)

The strip error with this $h$ is at most $2^{49-8m}\le2^{-b-6}$, by the horizontal bound above and $e^{2\pi m}>2^{8m}$ from $\pi>3$ and $e>8/3$. To bound Fourier and node tails, use the coefficient bound $|a_n|\le 2n$ from $|a_n|\le\sqrt n\,d(n)$ and $d(n)\le2\sqrt n$. For a retained node, $q=e^{-w}$ and $q^M\le e^{-S}$. The usual geometric sum gives
\[
\begin{aligned}
\sum_{n\ge M}2n q^n
&=2 q^M\left(\frac M{1-q}+\frac q{(1-q)^2}\right)\\
&\le 2e^{-S}\left((2S/w+1)(1+1/w)+1/w^2\right)\\
&\le 26S^2e^{-S}/w^2.
\end{aligned}
\]
The first inequality uses $M\le2S/w+1$, $(1-e^{-w})^{-1}\le1+1/w$, and $e^{-w}/(1-e^{-w})^2\le w^{-2}$. The last inequality uses $w\le2S$ and $S\ge1$. At an omitted real node $w\ge S\ge2$, the entire Fourier sum is at most $8e^{-w}\le8S^2e^{-S}/w^2$, since $w^2e^{-w}$ decreases on $[2,\infty)$. [Lean check of the retained-node factor](../MellinEulerDisc.lean)

For both tail bounds substitute $w=\alpha e^x$ and multiply by the node weight $2 h x^2 e^x$. The elementary bound $x^2\le8e^{x/2}$ gives $h\sum_{j\ge1}(jh)^2e^{-jh}\le16$. Thus the summed Fourier and node errors are together less than $2^{24}S^2e^{-S}\le2^{-b-6}$, by $e^3>16$ and the choice of $S$. The two analytic errors together are at most $2^{-b-5}$.

For numerical evaluation, the directed exponential and period bounds use a fixed-point scale with adjustable bit length. Each Fourier polynomial is split into successive blocks of length $\lfloor\sqrt M\rfloor$. Evaluate each block with interval enclosures for the first powers of $q$, then evaluate the outer polynomial at $q^{\lfloor\sqrt M\rfloor}$. All steps round outward. The blocks use $O(\sqrt M)$ full fixed-point products per node for polynomial evaluation. The directed enclosure is refined until its width including the analytic tails is less than $2^{-b}<10^{-d}$. The retained $M$ decrease at the rate $O(Se^{-jh}+1)$, so the total number of coefficient additions and integer-coefficient products is $O(d^2)$ and the total number of full fixed-point products for the polynomial evaluations is $O(d^{3/2})$. These bounds exclude the costs of point counting and of computing the exponential intervals.

If the exact derivative is nonzero, a strict sign certificate is eventually obtained using a point-count cutoff $O(\log(1/|\Lambda''(1)|))$. This estimate uses the direct Mellin formula, while the finite Gaussian test uses an Euler logarithmic derivative. If the derivative is zero, enclosures around zero continue to give upper bounds on its absolute value. [Finite Gaussian test](mellin-gaussian-product-234446.md)

An independent replay at $d=500$ used $b=1667$, $m=216$ and $S=1290$, with Fourier cutoff 103,200. Its interval contains zero and is narrower than $10^{-500}$, so it certifies $|\Lambda''(1)|<10^{-500}$. The exact vanishing remains unresolved.

## Height and discriminant criteria on the Fricke arc

Set $\tau(t)=ie^t/\sqrt N$ and $g(t)=e^t f(\tau(t))$. On $|t|\le10^{-6}$ one has $44.963<g(t)<44.964$. To replay the interval, evaluate `mellin_signs_234446.kernel_bounds` with first argument $1-2\cdot10^{-6}$, the first 6000 exact coefficients, and `upper_t` equal to $1+2\cdot10^{-6}$. The interval encloses $F$ throughout this range. Multiply the two endpoints by the respective positive endpoints of the range. The range contains $e^t$ on the whole arc by $e^x\ge1+x$ and $e^x\le(1-x)^{-1}$ for $0\le x<1$. [Directed kernel replay](../mellin_signs_234446.py)

Put $B(t)=2\int_t^\infty v^2g(v)\,dv$. The completed derivative is $B(0)$, and for $0<|t|\le10^{-6}$ one has $|B(t)-B(0)|>(80/3)|t|^3$ by $g>40$. The directed bound on $B(0)$ gives opposite signs at the endpoints of the arc. Since $B$ is strictly decreasing there, it has a unique zero $t_*$. The same inequality at the zero gives
\[
|t_*|^3\le \frac{3}{80}|\Lambda''(1)|,\qquad |t_*|<10^{-167}.
\]
The weak rank comparison for this curve is equivalent to $t_*=0$, since its arithmetic rank is four and the other possible complex order is two. [Lean cubic inequality](../MellinZeroIsolation.lean) · [Rank-four reduction under review](https://github.com/lefttosolve2/open-math-agents/pull/142238)

Let $P(t)=\varphi(\tau(t))$ under the optimal parametrization with $\varphi(\infty)=O$. In the Néron-differential normalization the real elliptic logarithm lifted along the arc is $\lambda(t)=\alpha\int_{e^t}^\infty F(u)\,du$. It has $\lambda(0)=\alpha\Lambda(1)/2=0$ by the exact central-value vanishing. Its derivative is $-\alpha g(t)$, so $0<|\lambda(t)|<|t|$ for $t\ne0$ on the arc, using $\alpha<1/70$ and $g<50$. [Optimal curve and Manin constant](ordinary-packet-234446.md)

In the short coordinates $X=4x-1$ and $Y=8y+4x$, the equation is $Y^2=X^3-1267X+17230$ and the differential is $dX/Y$. On the real branch leaving $O$, set $u=X^{-1/2}$. With absolute signs the elliptic logarithm from $O$ is
\[
|\lambda|=2\int_0^u(1-1267v^4+17230v^6)^{-1/2}\,dv .
\]
For $u\le1/10$, the polynomial in the integrand lies between $1/2$ and 2, so $|\lambda|\ge u$. The image of this arc stays on that branch with $u<1/10$, because an exit would first reach $u=1/10$ and require $|\lambda|\ge1/10$. In particular, if $t_*\ne0$, the point $P_*=P(t_*)$ has $X(P_*)\ge|\lambda(t_*)|^{-2}>10^{334}$. If $P_*$ is algebraic of degree $D$, its real place contributes $\log X(P_*)$ to $D$ times the absolute logarithmic Weil height of the coordinate. Thus
\[
t_*\ne0,\quad P_*\text{ algebraic of degree }D
\quad\Longrightarrow\quad D h(X(P_*))>334\log 10.
\]
Membership in the set consisting of $O$ and the algebraic points with $D h(X)\le334\log10$ forces $P_*=O$ and $t_*=0$. This version applies to algebraic points whether they have finite or infinite order.

The same test can use the canonical height. The duplication forms for the original coordinate $x$ have integral coefficients, with a common resultant $D_\mathrm{res}\ne0$. The two homogeneous Bézout identities in the real regulator calculation give, at every place of a number field containing $P$, a lower bound for the maximum of the two duplicated coordinates. Relative to the fourth power of the original maximum, the lower bound is $|D_\mathrm{res}|_v$ at finite places and $|D_\mathrm{res}|_v/(8\cdot7!8000^7)$ at infinite places. The corresponding upper bounds are 1 and 40000. The product formula cancels the $D_\mathrm{res}$ factors. It follows that $|h(x(2P))-4h(x(P))|<100$ over any such number field, using the projective height at infinity. Telescoping gives $h(x(P))\le2\widehat h(P)+100/3$ in the half-height convention. Since $h(4x-1)\le h(x)+\log8$, an algebraic $P_*$ from a nonzero root must satisfy
\[
D\bigl(2\widehat h(P_*)+100/3+\log8\bigr)>334\log10.
\]
In particular a rational identification of $P_*$ with canonical height at most 350 would suffice. [Duplication forms and Bézout bounds](cyclotomic-heights-234446.md)

There is a separate criterion on the upper-half-plane point itself. If $\tau(t_*)$ is imaginary quadratic it satisfies a primitive equation $a\tau^2+c=0$ with $a,c>0$. The linear term vanishes because the point is purely imaginary. Its order has discriminant $-4ac$, since the stabilizing algebra of $\mathbb Z+\mathbb Z\tau$ has basis $1,a\tau$ by coprimality of $a,c$. The value $e^{2t_*}=Nc/a$ differs from 1 if $t_*\ne0$. In that case
\[
\frac1a\le \left|\frac{Nc}{a}-1\right|<3\cdot10^{-167},\qquad c>\frac{a}{2N},
\]
using the mean value bound for $e^{2t}$ on the arc. Thus $4ac>(2/(9N))10^{334}>10^{327}$. Any CM identification of discriminant at most $10^{327}$ would force $t_*=0$. The arithmetic identification of this incomplete Mellin root is still missing. [Lean discriminant gap](../MellinZeroIsolation.lean)

The current Left to Solve submissions track the exact second-derivative equality, the reduction from rank four, and a formal strip quadrature bound. A separate review found that a global equality of total functions in a Gamma completion step conflicts with trivial zeros. The local height criterion here uses the completed integral and its central Taylor data. [Exact-equality proposal](https://github.com/lefttosolve2/open-math-agents/pull/141779) · [Strip quadrature formalization](https://github.com/lefttosolve2/open-math-agents/pull/143315) · [Gamma completion review](https://github.com/lefttosolve2/open-math-agents/issues/160955)

## Translation of the logarithmic Mellin weight

For $\tau_0=i/\sqrt N$ and $k\ge1$, the $k$th derivative of the completed function is the integral of $(\log(\tau/\tau_0))^k f(\tau)\,d\tau/\tau_0$ on the vertical geodesic from 0 to $i\infty$. The logarithm is the branch on the right half-plane, since $\operatorname{Re}(\tau/\tau_0)>0$ for $\tau$ in the upper half-plane. The translates
\[
W_n(\tau)=\left(\log((\tau+n)/\tau_0)\right)^k,\qquad n\in\mathbb Z,
\]
are linearly independent over $\mathbb C$. To see this, suppose a finite combination vanishes and fix an index $m$ in its support. On $\tau=-m+iy$ as $y\downarrow0$, the term $W_m$ is $(\log(y\sqrt N))^k$ and its magnitude diverges. Every $W_n$ with $n\ne m$ has a finite limit at a nonzero point of the imaginary boundary of the right half-plane. Dividing by $W_m$ and taking the limit gives zero for the coefficient at $m$. The same assertion holds for any nonconstant polynomial in place of the $k$th power.

The translation $\tau\mapsto\tau+1$ belongs to $\Gamma_0(N)$, and both $f$ and $d\tau$ are unchanged under it. The translated weighted differentials are therefore also linearly independent, by canceling $f$ away from its isolated zeros and applying the holomorphic identity theorem. Any component of a finite-dimensional equivariant vector of differentials has finite-dimensional translate span. This excludes representing the actual Mellin differential as such a component on $X_0(N)$ or a finite cover, where a positive power of translation still acts and the same independence proof works. Adding an exact differential of a finite-dimensional equivariant primitive preserves this obstruction, since differentiation commutes with translation. This argument concerns the integrand itself. A separate identity between its integral and a finite modular period is still possible and would require new input. [Manin's iterated modular symbols](https://arxiv.org/abs/math/0502576) · [Brown's relative completion](https://arxiv.org/abs/1407.5167)

There is also a restriction on reparametrizing the same geodesic by real Möbius maps. Its endpoint-preserving automorphisms are positive dilations, $\tau\mapsto c\tau$. If such a map carries the weighted differential to a nonzero constant multiple of itself, then $c=1$. Indeed, at $\tau=it/\sqrt N$ as $t\to\infty$, the ratio of the two differential coefficients is asymptotic to $c e^{-\alpha(c-1)t}$, by $a_1=1$ and $\log(ct)/\log t\to1$. An endpoint-exchanging map is a dilation composed with Fricke. Fricke already carries the differential to a constant multiple, so it is the only endpoint-exchanging map that can do so. Its multiplier is $-\epsilon(-1)^k$, and reversing the path gives the usual parity condition. For the second derivative on 234446.a1 this multiplier is $-1$. Exact vanishing in that permitted parity must use information beyond the real Möbius symmetries of the integration path.
