# The central zero cluster seen from the Euler-product point

For 234446.a1 let $\Lambda$ denote the completed $L$-function and set $f(u)=\Lambda(1+\sqrt u)$. Evenness makes $f$ entire in $u$. On the closed disk $|u-1|\le5/4$, it has exactly two zeros counted with multiplicity. One is $u=0$. The other is real and satisfies $|u_*|<2\cdot10^{-30}$. It coincides with zero exactly when $\Lambda''(1)=0$. The disk is centered at $s=2$ in the squared variable, and all its other possible zeros are excluded unconditionally.

## Directed Mellin bounds

Write $A=\Lambda''(1)/2$, $B=\Lambda^{(4)}(1)/4!$, $c_2=\Lambda^{(6)}(1)/6!$ and
$$
f(u)=u(A+uP(u)),\qquad P(u)=B+c_2u+\cdots.
$$
The [higher-moment recurrence](mellin-higher-moments-234446.md) proves that every coefficient of $P$ is positive. The [independent quadrature](mellin-independent-quadrature.md) gives $|A|<5\cdot10^{-29}$. At $r=4/5$, the [directed replay](../mellin_euler_disc_234446.py) certifies
$$
680<B<700,\qquad 850<c_2<870,\qquad 1770<P(r)<1800.
$$

Here are bounds for the error of less than one used for each of the three unscaled quadratures. Put $\alpha=2\pi/\sqrt{234446}$, $F(t)=f_E(it/\sqrt{234446})$ for the weight-two newform $f_E$, and $t=e^x$ for the real part $x\ge0$ of the logarithmic integration variable $w=x+iy$. The even integrands are $e^wF(e^w)$ multiplied by $w^4$, $w^6$, and $\cosh(\sqrt r\,w)-1$, respectively. The constant term of the last integral is zero because $\Lambda(1)=0$. On $|y|<1$, $\cos y\ge1/2$, $1/80<\alpha<1/70$, and $nt\ge(n+t)/2$ for $n,t\ge1$. With $|a_n|\le n^2$ this gives $|F(e^w)|<2\cdot321^3e^{-t/320}$. Each multiplier has absolute value at most $2160t$, using $(x+1)^6\le6!e^{x+1}$ and the exponential formula for $\cosh$. The horizontal $L^1$ bound is then less than $10^{17}$, including both halves by Fricke evenness. The integrands decay uniformly across the strip. The step $1/20$ trapezoidal error is bounded by $2\cdot10^{17}/(e^{40\pi}-1)<1/3$. [Trefethen–Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf)

On the omitted real nodes after $w=9$, $t\ge e^9>8000$ and $|F(t)|\le3e^{-t/80}$. A decreasing majorant for the integrands is $6480 t^2 e^{-t/80}$, and integrating it from $\log 8000$ on both sides gives total error at most $2\cdot6480\cdot80\cdot8080e^{-100}<1/3$. At retained nodes the Fourier tail after term 8000 is at most $6\cdot10^9e^{-100t}$ by the same geometric sum used in the independent second-derivative bound. The product with the multiplier and $t$ is at most $2160\cdot6\cdot10^9 t^2 e^{-100t}$, so the total Fourier error is less than $1/3$. Directed rounding is handled at each node by integer brackets. The script divides the first two integrals by $4!$ and $6!$, and converts the third integral into $P(r)=f(r)/r^2-A/r$ with the error on $A$ included.

## Exclusion of every other zero in the disk

For $|u|\le4/5$ and $\operatorname{Re}u\ge-1/4$, the positive coefficients give
$$
\operatorname{Re}P(u)\ge B-c_2/4-(P(4/5)-B-4c_2/5)
=2B+11c_2/20-P(4/5)>25.
$$
If $|u-1|\le5/4$ and a square root $z=x+iy$ of $u$ lies in $|x|\le13/25$, then $\operatorname{Re}u\ge-1/4$ and $|u|=2x^2-\operatorname{Re}u\le2(13/25)^2+1/4<4/5$. Any nonzero root in this part of the disk therefore satisfies $|u|<|A|/25<2\cdot10^{-30}$. In the rest of the disk the square roots give points strictly outside the critical strip, so the [reciprocal identity and reflection](hasse-weil-reciprocal.md) exclude zeros. The [local isolation result](mellin-higher-moments-234446.md) gives the multiplicities and reality of $u_*$. The real-part bound, its implication for the magnitude of a zero, and the limit classification below have [Lean lemmas](../MellinEulerDisc.lean).

## A trichotomy in coefficients at s = 2

Factor $f(u)=u(u-u_*)Q(u)$, taking $u_*=0$ when $f$ has a double zero at $u=0$. Then $Q$ is entire and nonzero on $|u-1|\le5/4$. For $n\ge1$ define $S_n=[v^{n-1}]f'(1-v)/f(1-v)$ and $\lambda=(1-u_*)^{-1}$. The logarithmic derivative gives
$$
S_n=1+\lambda^n+e_n,\qquad
|e_n|\le10^{17}(4/5)^{n-1}.
$$
To check the constant, first bound $|f(u)|$ below on $|u-1|=5/4$. In $|\operatorname{Re}z|\le13/25$ the positive real-part estimate and $|u|\ge1/4$ give $|f(u)|>1$. Otherwise reflect and take $s=1+z$ with $\sigma=\operatorname{Re}s>38/25$. The absolute Euler product gives $|L(E,s)|\ge\zeta(\sigma-1/2)^{-2}>51^{-2}$. Also $|\operatorname{Im}s|\le3/2$ because $|u|\le9/4$. The standard Gamma product gives
$$
|\Gamma(\sigma+iy)|\ \ge\ \Gamma(\sigma)
\exp\!\left(-\tfrac12 y^2\sum_{j\ge0}(\sigma+j)^{-2}\right)>1/81.
$$
Here $\Gamma(\sigma)\ge e^{-2}$ by restricting its integral to $[1,2]$, and the exponent is larger than $-5/4$ by the integral bound on the sum. The conductor multiplier has modulus greater than one. Thus $|f(u)|>10^{-6}$ everywhere on this circle. [DLMF, Gamma product formulas](https://dlmf.nist.gov/5.8)

The derivative satisfies $|f'(u)|\le|\Lambda'(1+z)|$ because $|2z|\ge1$ on the circle. In the folded Mellin derivative, $|\sinh(z\log t)|\le t^{3/2}$ and $\log t\le\sqrt t$. Hence
$$
|f'(u)|\le2\int_1^\infty |F(t)|t^2dt
\le32\alpha^{-3}\sum_{k\ge1}e^{-\alpha k/2}/k<10^{10}.
$$
The last inequality uses $e^{-\alpha/2}<160/161$. The rational terms $1/u$ and $1/(u-u_*)$ have absolute values at most four and five. Subtracting them bounds $|Q'/Q|$ on the circle by $10^{17}$. Cauchy's coefficient estimate now gives the claimed error bound.

Since $P(u_*)>25$ for real $u_*$, the sign of $u_*$ is opposite to that of $A$ when $A\ne0$. The exact limiting alternatives are
$$
\begin{array}{c|c|c}
A&\lim S_n&\limsup |S_{n+1}-S_n|^{1/n}\\\hline
0&2&\le4/5\\
>0&1&\lambda>99/100\\
<0&+\infty&\lambda>1.
\end{array}
$$
In the two nonzero cases, the leading term in the first difference is $(\lambda-1)\lambda^n$ and the error decays strictly faster. The rank-four comparison for this curve is therefore equivalent to eventual boundedness of $S_n$ together with $\liminf S_n>1$.

These coefficients can be computed from the exact Euler data. Near $v=0$ put $s=1+\sqrt{1-v}$ and $c=\sqrt{234446}/(2\pi)$. The function being expanded is
$$
\frac{\log c+\Gamma'(s)/\Gamma(s)+L'(E,s)/L(E,s)}{2\sqrt{1-v}},
$$
where $L'/L$ is the absolutely convergent prime-power sum. On $|v|\le1/2$, $\operatorname{Re}s-1/2>6/5$. Omitting primes greater than $X\ge3$ changes $S_n$ by at most $4\cdot2^{n-1}X^{-1/5}(5\log X+25)$, by Hasse, summing the geometric local tails, the integer integral bound and Cauchy. This makes each finite test effective. The exponent and limit tests still require control at arbitrarily large indices. The disk and error estimates do not force $\Lambda''(1)=0$.
