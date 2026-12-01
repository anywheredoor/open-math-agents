# The second derivative as a torus Green function

Let $d=57715$ and $M=4d$. Write $\chi_d(n)=(n/d)$ and $\chi_4$ for the odd character modulo four. On the integer square lattice define the $M$-periodic weight
\[
W(a,b)=\mathbf1_{a\ \mathrm{odd},\ b\ \mathrm{even}}\chi_4(a+b)\chi_d(a^2+b^2).
\]
It is odd in $a$ and even in $b$. The primary Gaussian generators of ideals away from two are exactly the terms with $a$ odd, $b$ even and $\chi_4(a+b)=1$. The norm is then $1\bmod4$, so the twist by $d$ on this support is $\chi_d(a^2+b^2)$. Conjugation cancels the imaginary parts. Pairing $a$ with $-a$ gives
\[
L(E_d,s)=\frac12\sum_{(a,b)\ne(0,0)} aW(a,b)(a^2+b^2)^{-s},\qquad \Re s>3/2.
\]
[Hecke character for the congruent-number family](https://www.impan.pl/shop/en/publication/transaction/download/product/83450#page=3)

## Exact identity

Use coordinates $z=(x,y)$ on $\mathbb R^2/M\mathbb Z^2$. For real $z$ near zero and $\Re t>1$ set
\[
F(t,z)=\sum_{w\in\mathbb Z^2,\ W(w)\ne0}W(w)|w+z|^{-2t}.
\]
Termwise differentiation gives $\partial_xF(t,0)=-4tL(E_d,1+t)$. To continue the identity, write
\[
\Gamma(t)F(t,z)=\int_0^\infty u^{t-1}H(u,z)\,du,
\qquad H(u,z)=\sum_w W(w)e^{-u|w+z|^2}.
\]
Let $\widehat W(k)=\sum_{r\bmod M}W(r)e^{2\pi i k\cdot r/M}$. Its constant coefficient is zero by the odd symmetry. Poisson summation on each residue class gives
\[
H(u,z)=\frac{\pi}{M^2u}\sum_{k\ne0}\widehat W(k)e^{-\pi^2|k|^2/(M^2u)}e^{2\pi i k\cdot z/M}.
\]
The original sum gives exponential decay as $u\to\infty$ locally in $z$ away from the weighted lattice points. The dual sum gives exponential decay as $u\to0$. Any fixed number of $z$ derivatives preserves these conclusions on such neighborhoods. Thus the integral is entire in $t$ there and the differentiated lattice identity continues to all $t$. The scalar functions here are finite sums of shifted Epstein zeta functions. [Eisenstein–Kronecker–Lerch continuation](https://www.math.nagoya-u.ac.jp/~furusho/paper/BFK.pdf#page=5)

Let $\Delta_+=-\partial_x^2-\partial_y^2$ on the torus and $\lambda_k=4\pi^2|k|^2/M^2$. Define the mean-zero periodic distribution $G$ by its Fourier coefficients $\widehat W(k)/\lambda_k$ at $k\ne0$. Its Laplacian is the signed point measure $M^2\sum_{r\bmod M}W(r)\delta_{-r}$, using Lebesgue-area normalization. For $\Re t<0$, the dual heat integral may be interchanged with the Fourier sum, since $\sum_{k\ne0}\lambda_k^{\Re t-1}$ converges. Substituting $v=\lambda_k/(4u)$ gives
\[
\Gamma(t)F(t,z)=\frac{4\pi}{M^2}4^{-t}\Gamma(1-t)(\Delta_+^tG)(z).
\]
The Fourier coefficients of $\Delta_+^tG$ have at most polynomial growth uniformly on compact sets in $t$, so they define an entire distribution-valued family. Near zero and near $t=0$ the displayed identity identifies this family with a smooth function in $z$ using the heat integral. One may therefore differentiate in $z$ and $t$ there. Using $t\Gamma(t)=\Gamma(1+t)$ yields
\[
\partial_x(\Delta_+^tG)(0)
=-\frac{M^2}{\pi}4^t\frac{\Gamma(1+t)}{\Gamma(1-t)}L(E_d,1+t).
\]
The exact Tunnell count gives $L(E_d,1)=0$, and even parity of the completed function then gives $L'(E_d,1)=0$. The second derivative satisfies
\[
\boxed{L''(E_d,1)=-\frac\pi{M^2}\,\partial_x\big((\log\Delta_+)^2G\big)(0).}
\]
The logarithm acts on the mean-zero Fourier modes by multiplication by $\log\lambda_k$. The first two identities also give $\partial_x G(0)=0$ and $\partial_x\big((\log\Delta_+)G\big)(0)=0$. The known fourth-derivative certificate makes weak BSD for this curve equivalent to the vanishing of the boxed quantity. [Descent and analytic certificates](congruent-rank-four-57715.md)

## Fourier coefficients of the source

Apply the Chinese remainder theorem to $4,5,7,17,97$. At an odd prime $q\mid d$ where $n_k=k_1^2+k_2^2\ne0\bmod q$, set $U=k_1a+k_2b$ and $V=-k_2a+k_1b$ modulo $q$. The additive phase is $e_q(cU)$ for a unit $c$ supplied by the Chinese remainder theorem. The quadratic weight is $\chi_q(n_k)\chi_q(U^2+V^2)$. For $U=0$ the sum in $V$ of the latter character is $q-1$. For $U\ne0$ it is $-1$, since the pairs with $Y^2=U^2+V^2$ are counted by the $q-1$ nonzero choices for $Y-V$ and the requirement $(Y-V)(Y+V)=U^2$. Thus the local Fourier coefficient is $q\chi_q(n_k)$, using $\sum_U e_q(cU)=0$. This formula also holds when $n_k=0\bmod q$. For the zero frequency the entire sum is zero by the same row sum. A nonzero isotropic frequency requires a square root $j$ of $-1$ in $\mathbb F_q$. In coordinates $X=a+jb,Y=a-jb$ the weight is $\chi_q(X)\chi_q(Y)$, and the phase depends on only one coordinate because the product of its two linear coefficients is zero. The sum of the quadratic character in the other coordinate gives zero. [Lean verification of the row sum and the nonisotropic Fourier coefficient](../CongruentGreenLocal.lean)

At modulus four the weight factors into $\chi_4(a)$ and $(-1)^{b/2}$ on even $b$. Its Fourier coefficient is $-4i\chi_4(k_1)\mathbf1_{k_2\ \mathrm{odd}}$, since $d^{-1}\equiv3\pmod4$. Multiplying all local factors gives
\[
\widehat W(k)=-iM\,\chi_4(k_1)\mathbf1_{k_2\ \mathrm{odd}}\chi_d(k_1^2+k_2^2).
\]
In particular, at $v=(1,1)$ the coefficient is $iM$ because $\chi_d(2)=-1$.

There is a constant check from the reflected Hecke series. For $\Re t<-1/2$, expand $\partial_x(\Delta_+^tG)(0)$ in its absolutely convergent Fourier series. The supported $k$ have two odd coordinates, so write uniquely $k=(a-b,a+b)$ with $a,b$ of opposite parity. Swapping $a$ and $b$ negates $k_1$ and the odd character $\chi_4(k_1)$, and preserves their product. Restrict to $a$ odd and $b$ even and multiply by two. On that half, $\widehat W(k)=iM W(a,b)$, $|k|^2=2(a^2+b^2)$, and the term involving $bW(a,b)$ cancels by changing the sign of $b$. The result is
\[
\partial_x(\Delta_+^tG)(0)
=-2\pi\, 2^{t+1}(4\pi^2/M^2)^{t-1}L(E_d,1-t).
\]
Comparing this with the continued lattice formula gives $\Gamma(1+t)L(E_d,1+t)=\alpha^{2t}\Gamma(1-t)L(E_d,1-t)$ with $\alpha=2\pi/\sqrt{32d^2}$. Thus the spectral symmetry gives the sign $+1$ and leaves the even second moment free.

## An obstruction to a finite isogeny identity for the kernel

Consider any finite linear combination of the distributions $\partial^\nu[G(Az+\delta)]$, where $A$ is multiplication by a nonzero Gaussian integer and $\delta$ is a torsion point of the torus. Choose a progression $m\equiv1\bmod B$ with $B$ divisible by $M$, the determinants of all the maps $A$, and $M$ times the orders of all the translations. The coefficient of $G(Az+\delta)$ at $mv$ is zero if $(A^{\mathsf T})^{-1}v\notin\mathbb Z^2$. Indeed, on this progression $m$ is invertible modulo the determinant. Otherwise it is the coefficient of $G$ at $m(A^{\mathsf T})^{-1}v$ times a constant translation phase. The residue class of the input frequency is fixed modulo $M$, its squared norm scales by $m^2$, and its translation phase is constant since $m\equiv1$ modulo the order of $\delta$. After differentiation, multiplying the output coefficient at $mv$ by $m^2$ gives a polynomial in $m$. This remains true after summing the finitely many terms.

For $(\log\Delta_+)^2G$, multiplying the coefficient at $mv$ by $m^2$ gives instead
\[
\frac{iM}{\lambda_v}\big(\log(\lambda_vm^2)\big)^2.
\]
It is unbounded and grows more slowly in absolute value than any positive power of $m$ along the progression. It cannot equal a polynomial there. Thus no finite combination of the stated torsion translations, CM isogeny pullbacks and ordinary derivatives of $G$ realizes this logarithmic kernel as a distribution. This obstruction concerns the full kernel on the torus. The arithmetic question is a specific derivative at zero, where extra relations among the weighted residues could still give cancellation.

The [torsion sampling calculation](congruent-57715-torsion-samples.md) expresses this derivative as a convergent weighted sum from algebraic values of a rational elliptic function. It identifies both the cancellation of the trivial field trace and the nonzero projections onto fixed nontrivial characters.
