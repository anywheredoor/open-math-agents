# Complex orders of the exceptional cyclotomic twists of 234446.a1

All six primitive wild characters of conductor 27 give simple central zeros. The two characters of conductor 9 have central order one or two, with the same order for both. Thus the relative complex order from the real cubic layer to the real nonic layer is exactly six. The untwisted order remains two or four. [Exact central vanishing in the two small layers](supersingular-packet-234446.md) · [Untwisted zero isolation](mellin-independent-quadrature.md)

## The derivative formula

Let $q=9$ or $27$, $c=2\pi/(q\sqrt N)$ and $F_\chi(t)=\sum_{m\ge1}a_m\chi(m)e^{-cmt}$. The character $\chi$ is primitive, even, and determined by $\chi(4)=e^{2\pi i k/(q/3)}$. With $\tau(\chi)=\sum_a\chi(a)e^{2\pi i a/q}$, the additive-character expression is
\[
\tau(\bar\chi)F_\chi(t)=\sum_{a\bmod q}\bar\chi(a)f(a/q+it/(q\sqrt N)).
\]
The weight-two Fricke change of variables sends $a/q+i/(q\sqrt N t)$ to the expression at $b/q+it/(q\sqrt N)$ multiplied by $t^2$, where $b=-(aN)^{-1}\bmod q$. Substituting $b$ gives $F_\chi(1/t)=\epsilon_\chi t^2F_{\bar\chi}(t)$, with $\epsilon_\chi=\chi(-N)\tau(\chi)/\tau(\bar\chi)$ of modulus one. This identity extends to $\operatorname{Re}t>0$. Since the coefficients $a_m$ are real, $F_{\bar\chi}(t)=\overline{F_\chi(t)}$ for positive real $t$. The completed function is the Mellin integral with factor $t^{s-1}$. After differentiation and folding at $t=1$, put
\[
I_{\chi,j}=\int_1^\infty (\log t)^j F_\chi(t)\,dt,
\qquad
D_{\chi,j}=\tau(\bar\chi)\Lambda_\chi^{(j)}(1)
=\tau(\bar\chi) I_{\chi,j}+(-1)^j\chi(-N)\tau(\chi)\overline{I_{\chi,j}}.
\]
The Gauss factor and the completion factor at 1 are nonzero, so the least nonzero completed derivative has the same order as the uncompleted function. [Fricke identity for the translated cusps](mazur-tate-additive-limit.md)

## Directed quadrature

Use the full-line integrand $g_{\chi,j}(z)=z^j e^z F_\chi(e^z)$ and step $h=1/10$. It is analytic on $|\operatorname{Im} z|<\pi/2$ and satisfies $g_{\chi,j}(-z)=(-1)^j\epsilon_\chi g_{\bar\chi,j}(z)$. In the closed strip $|\operatorname{Im} z|\le1$, write $z=x+iy$ with $x\ge0$, set $t=e^x$, and put $\delta=c/2$. Then $|z|^j\le (x+1)^j\le3j!t$ and $\cos y\ge1/2$. The coefficient bound $|a_m|\le m^2$ gives the bound $3j!t^2\sum m^2 e^{-\delta mt}$, which also gives uniform decay. Its integral over $x\ge0$ is at most $6j!\delta^{-3}$. Indeed
\[
\int_1^\infty t\sum_{m\ge1}m^2 e^{-\delta mt}\,dt
=\sum_{m\ge1}(m/\delta+1/\delta^2)e^{-\delta m}\le 2\delta^{-3},
\]
using $\sum e^{-\delta m}\le\delta^{-1}$ and $\sum m e^{-\delta m}\le\delta^{-2}$. The reflection identity bounds the negative half-line in the same way. As $c>1/(80q)\ge1/2160$, the sum of the two horizontal integral bounds is at most $24j!(4320)^3$. The strip quadrature error is at most this quantity divided by $e^{20\pi}-1$, with $e^{20\pi}>(8/3)^{60}$. [Trefethen–Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf)

At retained positive nodes $x=kh$, omit indices $m$ only when $cme^x\ge80$. The coefficient bound $|a_m|\le 2m$ gives a uniform omitted Fourier tail at that node of at most $8 e^{-40}(ce^x)^{-2}$. This follows by keeping half the exponential and using the same bound for $\sum m e^{-\delta m}$. After folding and summing, its contribution is at most $16(2160)^2 e^{-40}h\sum_{k\ge1}(kh)^j e^{-kh}$. The last sum with the factor $h$ is at most $2^{j+1}j!$ by $x^j\le 2^j j!e^{x/2}$ and $e^{h/2}-1\ge h/2$. The nodes beyond $x=13$ have $ce^x/2>60$ and are bounded by the same argument with $e^{-60}$ in place of $e^{-40}$. All three errors are multiplied by at most 6 when bounding $D_{\chi,j}$, since $|\tau(\chi)|=\sqrt q<6$.

The retained nodes use fixed-point enclosures at scale $2^{192}$. Fourier terms at a node are grouped by $m\bmod q$ and evaluated by Horner with outward rounding. The base of each residue polynomial is $e^{-qce^x}$ and its prefactor is $e^{-ace^x}$ for residue $a$. The phase factors are bounded by the Machin formula for $\pi$ and alternating cosine tails. The reported rectangles use integer and rational arithmetic with directed rounding. [Replay](../mellin_twists_234446.py)

## Certified orders

The following rectangles enclose the indicated Gauss-scaled derivatives. Both endpoints of each displayed interval are integers with common denominator $10^9$.

| $q$ | $k$ | $j$ | Real part bounds | Imaginary part bounds |
| ---: | ---: | ---: | --- | --- |
| 9 | 1 | 1 | $[-17,17]$ | $[-17,17]$ |
| 9 | 1 | 2 | $[117803208329923,117803208330056]$ | $[204041142122097,204041142122229]$ |
| 27 | 1 | 1 | $[128346834083638,128346834083672]$ | $[152957800617272,152957800617306]$ |
| 27 | 2 | 1 | $[205572313477338,205572313477372]$ | $[36247945352699,36247945352733]$ |
| 27 | 4 | 1 | $[57278438185195,57278438185229]$ | $[-157371215535514,-157371215535481]$ |

Complex conjugation covers the other three conductor-27 characters and the other conductor-9 character. Let $r_9$ be the central order of either conductor-9 twist, so $r_9\in\{1,2\}$. For the real degree-$3^n$ cyclotomic layer $K_n$, factorization by Dirichlet characters and the nonvanishing at every higher conductor give
\[
\begin{aligned}
\operatorname{ord}_{s=1} L(E/K_1,s)&=\operatorname{ord}_{s=1}L(E,s)+2r_9,\\
\operatorname{ord}_{s=1} L(E/K_n,s)&=\operatorname{ord}_{s=1}L(E,s)+2r_9+6\qquad(n\ge2).
\end{aligned}
\]
The larger-layer orders lie in $\{10,12,14\}$. An exact order of 10 there would force rational order two, and an exact order of 14 would force rational order four. In order 12 the two unknown orders remain linked. The computed conductor-9 first derivative is enclosed around zero and still requires an exact decision. [Nonvanishing at higher wild conductors](supersingular-packet-234446.md)
