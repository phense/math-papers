# Optimal one-sided smoothing in the prime number theorem

Peter Hense

2026-12-15

## Abstract

A one-sided average in the explicit formula moves the main term and attenuates the contribution of each zeta zero. We minimize the sum of the displacement cost and the absolute zero contributions over probability laws of the dilation, allowing the law to vary with the argument. Its first shape-dependent coefficient is the minimum of a renormalized Fourier integral over probability measures of mean one on the positive half-line. We prove that the minimizer is unique. Its density decreases from $2/\pi$ to zero on a finite interval and extends from that interval to an entire function of exponential type. A positive square-root expansion of the Fourier phase gives the supporting inequality against arbitrary measures. We express the minimum as an absolutely convergent series of rationals and prove $0.6123905<J_0<0.6123935$. A second variation determines the optimal cost through order $1/\log x$. At that order a change of shape gives a strictly positive saving beyond the optimal change of width. We give the resulting bounds for three prime counting functions and describe the Lean verification.

## 1. The two minimization problems

To bound $\psi(x)$ from above, one can average $\psi(xr)$ over $r\ge1$. Moving farther to the right costs $x\mathbb E(r-1)$ in the main term. It also brings more oscillation into each average $\mathbb E r^\rho$ coming from a zero $\rho$ of the zeta function. How much does one gain by choosing the distribution of $r$ freely? The same question arises to the left of $x$. Even when the mean displacement has been chosen, the distribution still affects the coefficient of $\sqrt x\log x$ in the bound.

Write $\mathcal P_a$ for the Borel probability measures on $[0,\infty)$ with first moment $a$, and put
$$
\begin{aligned}
 \phi_\mu(t)&=\int e^{itx}d\mu(x),&
 \kappa_\mu(t)&=\frac{|\phi_\mu(t)|-\mathbf1_{(0,1]}(t)}{t}\quad(t>0),\\
 J(\mu)&=\int_0^\infty\kappa_\mu(t)dt,&
 J_0&=\inf_{\mu\in\mathcal P_1}J(\mu).
\end{aligned} \tag{1}
$$
The angular frequency and the subtraction at one fix the additive constant. On $(0,1)$ the integrand lies between $-a$ and zero. We assign value $+\infty$ when the tail diverges. If $s\mu$ denotes the law of $sX$ for $X$ of law $\mu$, then
$$
 J(s\mu)=J(\mu)-\log s\qquad(s>0). \tag{2}
$$
Indeed, the change of variable replaces the cutoff one by $s$. We use the same notation for a density and its law when integrating a functional of the law.

**Theorem 1 (the half-line problem).** For every $a>0$ the minimum on $\mathcal P_a$ is $J_0-\log a$. There is exactly one minimizing law $\mu_a=a\mu_1$. It has density $g_a$ on an interval $(0,r_a)$ and zero elsewhere, with $r_a<6a$. The formula for $g_a$ extends to an entire function of exponential type. Its traces and derivatives satisfy
$$
\begin{gathered}
 g_a(0)=\frac{2}{\pi a},\qquad g_a(r_a)=0,\qquad
 g_a'(x)<0\quad(0\le x\le r_a),\\
 g_a'(r_a)<g_a'(0),\qquad
 r_a g_a'(r_a)^2+2g_a(0)g_a'(0)=0.
\end{gathered} \tag{3}
$$
For $S_\nu(x)=\nu((x,\infty))$ on $x\ge0$, extended by zero to the left, and $\nu\in\mathcal P_a$,
$$
 \frac{\lVert S_\nu-S_{\mu_a}\rVert_1^2}{a^2}
 +\frac{\lVert S_\nu-S_{\mu_a}\rVert_2^2}{a}
 \le C\bigl(J(\nu)-J_0+\log a\bigr). \tag{4}
$$
The constant $C$ is absolute. The same bound holds for $\sup_x|S_\nu(x)-S_{\mu_a}(x)|^2$. The power two of each distance is best possible near equality. Section 6 defines rational numbers $R_j$ by finite sums and minima for which
$$
 J_0=R_0+\sum_{j=0}^\infty(R_{j+1}-R_j),\qquad
 |R_j-J_0|\le 4^{-j}/12. \tag{5}
$$
The series converges absolutely. A separate pair of finite certificates gives
$$
 0.6123905<J_0<0.6123935. \tag{6}
$$

There is no regularity or support condition on the competitors beyond membership in $\mathcal P_a$. At $a=0$ the sole law is a point mass and the cost is infinite. The entire extension in Theorem 1 agrees with $g_a$ on the closed interval $[0,r_a]$. The density extended by zero has a jump at the origin.

For the arithmetic problem set $u=\log x$ and let $s=1$ or $-1$. Consider all laws $\nu$ of a positive random variable $r$ with $\mathbb E r<\infty$ and $s(r-1)\ge0$ almost surely. Define
$$
 Q_u(\nu)=2\pi\left(e^{u/2}\mathbb E|r-1|+
 \sum_\rho\frac{|\mathbb E r^\rho|}{|\rho|}\right),\qquad
 I_s(u)=\inf_\nu Q_u(\nu). \tag{7}
$$
Both signs of the imaginary part occur and each nontrivial zero occurs with multiplicity. A divergent sum costs infinity. The infimum is taken anew at every $u$.

Write $Z=u/2-\log u$ and set
$$
 K(\mu)=\int_0^\infty(\log t)\kappa_\mu(t)dt,\qquad K_0=K(\mu_1).
$$
The integrand is nonnegative. We shall see that $K_0$ is finite. Define
$$
 C_{*}=\lim_{Y\to\infty}\left(2\pi
 \sum_{|\mathrm{Im}\rho|\le2\pi Y}\frac1{|\rho|}-\log^2Y\right).
$$
Section 8 gives an absolutely convergent integral for this limit. A strictly positive constant $c$ is defined by a quadratic minimum in Section 9.

**Theorem 2 (optimal cost).** Assume that all nontrivial zeta zeros have real part $1/2$. For both signs, as $u\to\infty$,
$$
\begin{aligned}
 I_s(u)&=F(u)+o(u^{-1}),\\
 F(u)&=Z^2+u+2J_0Z+2K_0+C_{*}
       -\frac{2(\log u-J_0)^2+4c}{u}.
\end{aligned} \tag{8}
$$
At order $1/u$, adjusting the mean accounts for the square in the numerator. In the logarithmic coordinate of Section 11, keeping the limiting shape at all scales misses the saving $4c/u$.

Use $\psi(x)=\sum_{n\le x}\Lambda(n)$, $\theta(x)=\sum_{p\le x}\log p$ and $\pi(x)=\sum_{p\le x}1$. Write $\mathrm{li}$ for the logarithmic integral in the convention of Section 12.

**Corollary 3 (prime bounds).** Under the same hypothesis, as $x\to\infty$,
$$
\begin{aligned}
 \frac{2\pi}{\sqrt x}\max\bigl(|\psi(x)-x|,|\theta(x)-x+\sqrt x|\bigr)
 &\le F(u)+o(u^{-1}),\\
 \frac{2\pi}{\sqrt x}\left|(\pi(x)-\mathrm{li}(x)-b)u+\sqrt x\right|
 &\le F(u)+\frac{25\pi}{2u}+o(u^{-1})
\end{aligned} \tag{9}
$$
uniformly for $|b|\le2$. Each upper bound with $o(u^{-1})$ means that one may insert $\epsilon/u$ for every $\epsilon>0$ and all sufficiently large $x$. Section 13 identifies the precise theorem of the preceding paper that supplies the zeta hypothesis in the composed proof.

The lower bound in (8) applies to the sum of separate absolute values in (7). It leaves open how much cancellation between zeros could save in (9). For orientation, the first three orders of $F(u)$ are $u^2/4-u\log u+(1+J_0)u$. Thus (6) has a direct interpretation in a prime bound.

### 1.1. Related questions

The estimates of von Koch [1] and Schoenfeld [2] concern the size of the prime error on the critical-line hypothesis. A close asymptotic comparison is the expansion of the prime ideal bound (1.1) of Grenié and Molteni [3, pp. 2–3]. Over the rationals, their degree and root discriminant both equal one. In the normalization $2\pi/\sqrt x$ their bound for $|\psi(x)-x|$ starts with
$$
 u^2/4-u\log u+(1+\log \nu)u+O((\log u)^2),
 \qquad \nu=\tfrac12(\sqrt5-1)e^{\sqrt5}.
$$
Thus the first two terms already occur in that estimate. The coefficient $1+\log\nu$ there is about $2.755$, compared with $1+J_0$ here. The optimality statements refer to different choices of parameters. Grenié and Molteni optimize a truncation in their explicit bound. We vary the probability law in (7).

For an explicit range, Lee and Nosal [4] give $2\pi|\psi(x)-x|/\sqrt x\le u(u-\log u)/4$ for $x\ge101$ under the Riemann hypothesis. Our asymptotic argument supplies no numerical starting point for (9). The preceding paper [5] supplies the prime test and the estimates needed to pass from $\psi$ to the other two counting functions.

Helfgott [6] asks for a nonnegative density on the whole line minimizing an absolute first moment plus a multiple of the Fourier tail above a positive cutoff. On one side the moment fixes a scale. Subtracting the small-frequency divergence then gives (1). The side matters in the proof. Reflecting a convolution of two half-line densities gives a function that vanishes on the positive half-line. This fact will allow us to change a Fourier multiplier without changing its inverse on the interval of contact. Other Fourier extremal problems arising from prime sums include those of Carneiro, Milinovich, Quesada-Herrera and Ramos [7]. The positivity and moment constraints in (1) lead to a different equality problem.

Convexity alone gives little information about equality. For example, take sums of two independent uniform variables on $[-b,b]$ and translate by one, with $0<b\le1/2$. Their transforms are $e^{it}(\sin(bt)/(bt))^2$. All these laws have the same phase wherever the transforms are nonzero. We shall construct a phase for which a one-sided Fourier quotient rules out this degeneracy.

### 1.2. Why the unit interval appears

A decreasing probability density can be written as a mixture of uniform distributions on intervals starting at zero. If the interval lengths have a density $p$ before weighting by length, the Fourier transform of the mixture has numerator $1-\widehat p$. Its phase is therefore accessible through the first variation of an integral involving $|1-\widehat p|$. We minimize this auxiliary integral on a fixed interval. The point that needs proof is that the resulting phase tests every competitor in (1). Sections 2 and 3 obtain this from a strict inequality outside the interval. Section 4 then controls the part of a perturbation that the first variation cannot see.

In the prime problem the relevant coordinate is $|\log r|/\delta$, where $\delta=(\log x)/(2\pi\sqrt x)$. The number of zeros per unit height grows like the logarithm of the height. After rescaling, the constant part of that logarithm multiplies $J$ and the remaining part produces $K$. A change of shape of size $1/u$ has quadratic cost in $J$ and can give a linear saving in $K$. Sections 8–11 justify this balance uniformly over laws and explain the factor four in (8).

## 2. A phase with a positive inverse correction

We first construct a density on an interval of length one. Its mean will determine the scale in Theorem 1. For a nonnegative $L^2$ probability density $p$ on $[0,1]$ set
$$
 d=\int_0^1 xp(x)dx,\qquad
 f(x)=\frac1d\int_x^1p(y)dy\quad(0<x<1),\qquad
 m=\int xf(x)dx=\frac{\int x^2p(x)dx}{2d}.
$$
Extend $p,f$ by zero. Fubini gives $\int f=1$. With $\widehat v(t)=\int e^{itx}v(x)dx$, put
$$
 P=\widehat p,\quad B=1-P,\quad D=B/|B|,\quad
 W=1-D-i\mathrm{Im}P,\quad R=W^\vee,\quad H=(1-D)^\vee. \tag{10}
$$
We take $D=1$ at $B=0$. The inverse uses $e^{-itx}d\lambda(t)$ with $d\lambda=dt/(2\pi)$. Integration of the survival function gives
$$
 \widehat f(t)=\frac{iB(t)}{d\cdot t}\qquad(t\ne0). \tag{11}
$$
Thus the phase of $\widehat f$ for $t>0$ is $iD$. We shall choose $p$ so that $H$ is constant throughout $(0,1)$ and strictly below that constant to the right. Section 3 explains why these are the right conditions.

For the next lemma $p$ can be any nonnegative $L^1\cap L^2$ function on $[0,\infty)$ with mass at most one. Define
$$
 A(p)=\int (|B|-\mathrm{Re}B)d\lambda,\qquad
 h=\int H p=\int\mathrm{Re}((1-D)\overline P)d\lambda.
$$
Here $|1-D|\le2|P|$, by the reverse triangle inequality. Moreover
$$
 2\mathrm{Re}W=|1-D|^2,\qquad
 \mathrm{Im}W=(|B|-1)\mathrm{Im}D,\qquad |W|\le4|P|^2.
$$
Hence $H$ exists in $L^2$, $R$ is real and continuous, and $H=(p-\widetilde p)/2+R$ with $\widetilde p(x)=p(-x)$. Also $2(|B|-\mathrm{Re}B)=|P|^2-(|B|-1)^2$.

**Lemma 4 (phase estimate).** With $A=A(p)$,
$$
\begin{gathered}
 \lVert p\rVert_2^2/4\le A\le\lVert p\rVert_2^2/2,\qquad
 2A\le h=A+R(0)\le3A,\\
 R(x)\le h-A/10\quad(x\in\mathbb R),\qquad
 R(x)\ge (p*p)(x)/8+(p*\widetilde p)(x)/4\quad(x\ge0).
\end{gathered} \tag{12}
$$

*Proof.* Suppose first that the mass is strictly less than one. Use the root with positive real part and write
$$
 w=\sqrt{1-P},\quad q=1-w,\quad n=|q|^2,\quad
 r=|w|,\quad k=\mathrm{Re}(w)/r,\quad b=\mathrm{Re}(q^2/w).
$$
We have $0<r\le\sqrt2$ and $1/\sqrt2\le k\le1$. The power series $q=P/2+P^2/8+\cdots$ has positive coefficients by the binomial formula. So does $1/w=\sum_{j\ge0}q^j$, including its constant term. In a product of $P$ and $\overline P$ of total degree $j\ge2$ the frequency $L^1(d\lambda)$ norm is at most $\lVert p\rVert_2^2\lVert P\rVert_\infty^{j-2}$. The series below therefore admit termwise inversion. The inverse of each monomial is a continuous nonnegative convolution. For a pure power of $P$ it vanishes on $(-\infty,0]$, including zero by continuity.

Substitute $P=2q-q^2$ and $D=w/\overline w$. Direct multiplication gives
$$
\begin{aligned}
 L&=q^2/2+q^2/w,&
 G&=W+\overline L=q^2/2+n/\overline w,\\
 |B|-\mathrm{Re}B&=n-\mathrm{Re}(q^2),&
 \mathrm{Re}((1-D)\overline P)&=n(1+k/r)-\mathrm{Re}(q^2)-b.
\end{aligned} \tag{13}
$$
The inverse of $\overline L$ is nonnegative and vanishes on $[0,\infty)$. Thus $R\le G^\vee$ everywhere, with equality on that half-line. The two leading terms of $G$ give the convolution bound in (12).

The frequency integrals of $q^2$ and $q^2/w$ vanish by inversion at zero. Consequently $A=\int n d\lambda$ and $h=\int n(1+k/r)d\lambda$. Inverting $n$ at zero and retaining the first term gives $A\ge\lVert p\rVert_2^2/4$. The identity $h=A+R(0)$ follows also by subtracting the two integrands in the definitions. At zero the inverse of $n/\overline w$ is at least the inverse of $n$, hence $R(0)\ge A$. The other bound follows from $\mathrm{Re}W=2(1-k^2)\le2n$, since $n=1-k^2+(r-k)^2$.

To obtain a uniform gap below $h$, we estimate the corrected multiplier from (13) before taking absolute values in its two summands. We claim
$$
 |G|\le n(9/10+k/r)+b/2. \tag{14}
$$
Indeed $|G|^2=n^2/r^2+n^2/4+nb$. Expanding $(r|G|-n)^2\ge0$ gives $|G|\le n(1/r+r/8)+rb/2$ when $n>0$. Use $rb=nk-2r(1-k^2)$ to obtain
$$
 |G|-nk/r-b/2
 \le n\left(\frac{1-3k/2}{r}+\frac{k}{2}+\frac r8\right)+(1-r)(1-k^2).
$$
For $r\ge1$ this is at most $3n/4$. For $r\le1$ use $1-k^2\le n$ and $k\ge12/17$. The result is at most
$$
 n\left(1+\frac6{17}-\frac1{17r}-\frac{7r}8\right)\le 9n/10
$$
by the arithmetic-geometric mean inequality. At $n=0$ both sides of (14) vanish. Integrating (14) proves $R\le\int|G|d\lambda\le h-A/10$.

For mass one apply these inequalities to $\eta p$ and let $\eta$ increase to one. The exceptional set $P=1$ is null since equality in the triangle inequality at any nonzero frequency would concentrate the density on a countable set. The bounds by constant multiples of $|P|^2$ for the original integrands and $W$ give dominated convergence, uniform in the spatial variable for $R$. This limit uses no estimate for $1/w$ at zero. $\square$

## 3. Contact and the supporting inequality

**Lemma 5.** The functional $A$ attains its minimum among the $L^2$ probability densities on $[0,1]$. At every minimum,
$$
 p(x)=2(h-R(x))\quad\text{a.e. on }(0,1),\qquad
 1/20\le 2(h-R(x))\le2h\quad(x\ge0). \tag{15}
$$
In particular $H=h$ on the open interval almost everywhere and $H\le h-A/10$ to the right of one.

*Proof.* The simplex is closed and convex in $L^2[0,1]$. Lemma 4 bounds a minimizing sequence in that space. The integrand of $A$ is convex, and weak convergence on the interval implies pointwise convergence of the transforms by testing against sines and cosines. Weak sequential compactness and Fatou's lemma give a minimum.

For another density $p_1$ put $v=p_1-p$ and $V=\widehat v$. At $B\ne0$ the directional derivative of the integrand is $\mathrm{Re}((1-D)\overline V)$. Along the segment its absolute value is bounded by $2(|P|+|V|)|V|$, also a bound for the difference quotients by absolute continuity on the segment. This bound is integrable. Thus $\int H p_1\ge\int H p=h$. Taking normalized indicators of sets of positive measure yields $H\ge h$ almost everywhere on the interval. Since $H=p/2+R$ there, (12) gives $p\ge A/5\ge1/20$. Now $\int (H-h)p=0$ forces full contact. The remaining bounds follow from (12). $\square$

Use henceforth the continuous representative $p=2(h-R)$ on the closed interval, and use zero extension in all transforms. Let $\mu$ be the law with density $f$ defined at the start of Section 2. Its mean is $m$, and the transform formula (11) gives both $J(\mu)<\infty$ and $K(\mu)<\infty$.

**Lemma 6 (exact defect).** Let $\nu\in\mathcal P_a$ have finite cost, $v=S_\nu-S_\mu$, $V=\widehat v$, and $T=\int_1^\infty v$. For $t>0$ set
$$
 z_\nu=-i\overline D\phi_\nu,\qquad
 e_\nu(t)=\frac{|z_\nu|-\mathrm{Re}z_\nu}{t}.
$$
Then
$$
 J(\nu)-J(\mu)+\pi h(a-m)
 =\int_0^\infty e_\nu(t)dt+\pi\int_1^\infty(h-H)v
 \ge\int_0^\infty e_\nu(t)dt+\pi A T/10. \tag{16}
$$

*Proof.* The survival functions are bounded and integrable, so $v\in L^1\cap L^2$ and $\int v=a-m$. Fubini gives $\phi_\nu-\widehat f=itV$. Near zero $V$ is bounded, and on the tail it is integrable by finite cost of the two laws. Inversion gives a continuous version of $v$ vanishing on $(-\infty,0]$. Right continuity identifies this version on $[0,\infty)$, even if the competitor was initially allowed atoms. In particular $\int_0^\infty\mathrm{Re}V(t)dt=0$ by inversion at zero.

Put $\sigma=|\widehat f|$. Then $z_\nu=\sigma+t\overline D V$. The difference in (1) is the integral of $e_\nu+\mathrm{Re}(\overline D V)$. The second integral equals $-\pi\int H v$ by the preceding zero integral, symmetry and Plancherel. Subtract the contact level and use $v=S_\nu\ge0$ past one. $\square$

Taking $\nu=s\mu$ shows that $\pi hm(s-1)-\log s\ge0$ for every $s>0$. Its derivative at one is zero. Thus $\pi hm=1$, and (16) gives optimality at mean $m$. To recover the height, observe that
$$
 \mathrm{Re}((1-D)\overline{\widehat f})=\mathrm{Re}\widehat f.
$$
The left side is integrable by Cauchy-Schwarz. The even extension of $f$ from the right is continuous at zero with value $1/d$, and its transform is $2\mathrm{Re}\widehat f$. Inversion at zero and contact now give $1/d=2\int H f=2h$. In particular
$$
 2dh=1,\qquad m=2d/\pi,\qquad
 r_a=a/m,\qquad g_a(x)=r_a^{-1}f(x/r_a). \tag{17}
$$
For the support estimate use $\int|1-D|^2d\lambda=2R(0)=2(h-A)$ and $\int_0^1 H^2=h^2$. Hence $(h-1)^2+2A\le1$, so $h\le1+1/\sqrt2$ and $r_a=\pi ha<6a$. This also gives $p(0)=2A\le1$. The height and strict decrease in (3) follow from (15) and (17).

## 4. Why a common phase forces equality

Let $I=(0,1)$, and for real $v$ write $X_v=\mathrm{Im}(\overline D\widehat v)$. The real part in this rotated coordinate is the direction in which the modulus is locally linear. We need to control both components by $X_v$ alone.

**Lemma 7 (one-sided quotient).** If $v\in L^2(I)$ is real, has integral zero and is extended by zero, then
$$
 \lVert v\rVert_2^2\le C\int_0^\infty X_v^2dt. \tag{18}
$$

*Proof.* Write $V=\widehat v$, $G=V/B$. There is an absolute $b>0$ with $|B|\ge b\min(|t|,1)$. For $|t|\le2$ integrate the sine of constant sign using $p\ge1/20$ and $\sin y\ge y/3$ for $0\le y\le2$. For $|t|\ge2$ integrate $1-\cos(tx)$ against the same lower bound. Near zero $|V|\le|t|\lVert v\rVert_2$ by the mean-zero condition. Hence $\int|G|^2dt\le C\lVert v\rVert_2^2$.

To prove $\int VG dt=0$, observe that $F=VG$ is integrable and $BF=V^2$ inverts to $v*v$, which is continuous and vanishes on $(-\infty,0]$. There $F^\vee=p*F^\vee$, and every argument in that convolution is again nonpositive. Iteration gives $F^\vee=(P^nF)^\vee$ there. Since $|P|<1$ off zero, dominated convergence gives $F^\vee(0)=0$.

Now $|B|^2\le2\mathrm{Re}B$, so
$$
 |V|^2\le 2\mathrm{Re}(V\overline G)
 =2\mathrm{Re}(VG)+4\mathrm{Im}V\mathrm{Im}G.
$$
Since $|V||\mathrm{Im}G|=|G||X_v|$, integration, Cauchy-Schwarz and Plancherel prove (18). $\square$

The auxiliary density is itself unique. For a second minimizer $q$ take $v=q-p$. By contact the integral with respect to $\lambda$ of $|1-\widehat q|-\mathrm{Re}((1-\widehat q)\overline D)$ equals $A(q)-A(p)=0$. This nonnegative defect vanishes almost everywhere. Its vanishing implies $X_v=0$, so (18) gives $p=q$.

For a general law $\nu$ of mean $m$, let $w=S_\nu-S_\mu$ and $\Delta=J(\nu)-J(\mu)$. We can assume finite cost. Write
$$
 T=\int_1^\infty w,\qquad
 r=\mathbf1_{[1,\infty)}w-T\mathbf1_I,\qquad v=w-r.
$$
Then $T\le m\le1$, $T\le C\Delta$ by (16), $\lVert r\rVert_1\le2T$ and $\lVert r\rVert_2^2\le2T$. The function $v$ meets the hypotheses of (18). For $t>0$ the identity $\mathrm{Im}z_\nu=tX_w$ gives
$$
 X_w^2\le 2|\phi_\nu| e_\nu/t. \tag{19}
$$
Above any fixed $\eta>0$ the integral of $X_v^2$ is thus at most $4\Delta/\eta+2\pi\lVert r\rVert_2^2$. Below $\eta$ use $|X_v|\le t\lVert v\rVert_2$. Taking $\eta$ small enough to absorb the latter contribution in (18) gives $\lVert v\rVert_2^2\le C\Delta$. Since $\lVert v\rVert_1\le\lVert v\rVert_2$, the same estimate holds for the sum of the squared $L^1$ and $L^2$ norms of $w$. Truncating the tail before using the mean-zero estimate has avoided any second moment assumption on $\nu$.

One can also control the largest pointwise difference with the same exponent. Inversion of the odd part gives, for $x\ge0$,
$$
 |w(x)|=|w(x)-w(-x)|\le\frac2\pi\int_0^\infty|\mathrm{Im}\widehat w|dt.
$$
Below one use $\lVert w\rVert_1$. Above one the integrand is at most $|X_w|+2|P||\widehat w|$. The second term has integral $O(\sqrt\Delta)$ by Plancherel. By (19) and (16) the first has integral at most
$$
 \left(2\int_1^\infty|\phi_\nu(t)|dt/t\right)^{1/2}\sqrt\Delta
 \le\sqrt{2(J(\mu)+\Delta+m)\Delta}.
$$
For $\Delta\le1$ this gives the claimed estimate, and for $\Delta>1$ use $|w|\le1$.

Dilation by $a/m$ proves (4) and the uniform bound, using $m=1/(\pi h)$ bounded away from zero. The survival function determines the law by right continuity. This proves uniqueness in Theorem 1. To see the sharpness of the exponent, take any nonzero smooth $v$ supported inside $I$ with integral zero. The densities $f-\epsilon v'$ are admissible for small $|\epsilon|$ and their survival differences are $\epsilon v$. In (16) the exterior term vanishes. The inequality $|\sigma+y|\le\sigma+\mathrm{Re}y+|y|^2/(2\sigma)$ for $\sigma>0$ bounds the deficit by $\epsilon^2\int_0^\infty t|\widehat v|^2/(2\sigma)dt$. This is finite after division by $\epsilon^2$ since $1/\sigma=O(1+t)$ by Lemma 7 and (11). Each of the three distances is proportional to $|\epsilon|$.

## 5. The endpoints and continuation through them

### 5.1. Moving the right endpoint

Write $p_s(x)=p(x/s)/s$, $s>0$. Its action is $A(p)/s$. For the change in phase set
$$
 E(s)=\int\frac{|B(st)|}{2}|D(st)-D(t)|^2d\lambda(t).
$$
Expansion of the square and Plancherel give
$$
 E(s)=(1/s-1)A+\int(h-H)p_s.
$$
For $s>1$ it follows by (15) that
$$
 \frac{E(1/s)}{s-1}=A,\qquad
 \frac{sE(s)}{s-1}=-A+\frac1{2(s-1)}\int_1^s 2(h-R(x))p(x/s)dx.
$$
After a variable change, $sE(s)$ and $E(1/s)$ have identical squared phase differences with weights $|B(t)|$ and $|B(t/s)|$. Their ratio of weights tends uniformly to one off zero. Indeed $p_{1/s}-p$ has mass zero, support in $[0,1]$ and $L^1$ norm tending to zero. The difference of the transforms is bounded by that norm times $\min(|t|,2)$, whereas $|B|$ has the lower bound used in Lemma 7. Thus the limits of the two quotients agree. Continuity gives $p(1)^2=4A=2p(0)$. Since $0<p(0)\le1$, $p(1)>p(0)$. Substituting $g_a'(x)=-p(x/r_a)/(d r_a^2)$ proves the slope assertions of (3).

### 5.2. A frequency estimate

We first show $\sup_t|tP(t)|<\infty$ without assuming differentiability. For fixed $t$ choose $|z|=1$ so that $\mathrm{Re}(zP(t))=|P(t)|$. Test (15) with $v(x)=\mathbf1_I(x)\mathrm{Re}(ze^{itx})$, and put $V=\widehat v$. Then
$$
 \pi |P(t)|=2\pi h\int v-\int_{\mathbb R}\mathrm{Re}(\overline{W(y)}V(y))dy.
$$
Here $|t\int v|\le2$, $|V|\le1$, $\int|V|^2dy\le2\pi$, and $|tV(y)|\le4$ for $2|y|\le|t|$, by the two translates of $\widehat{\mathbf1_I}$.

Choose $a\ge2$ with $\int_{|y|\ge a}|P(y)|^2dy\le1/128$. For a finite cutoff $T$ put $l(t)=\min(T,|t|)$ and $M=\sup l|P|$. If $l(t)|V(y)|>2a$ then $|y|\ge a$ and $l(t)\le2l(y)$. Thus in all cases
$$
 l(t)|W(y)V(y)|\le 2a|W(y)|+
 M\left(64\mathbf1_{|y|\ge a}|P(y)|^2+|V(y)|^2/4\right).
$$
In the exceptional case this uses $|W|\le4|P|^2$ and $8xy\le64x^2+y^2/4$. Integration gives $\pi M\le4\pi h+2a\lVert W\rVert_1+(1+\pi)M/2$. The bound is independent of $T$, as required.

### 5.3. All derivatives from one quadratic identity

A derivative of a zero extension produces jumps. We keep those jumps separate throughout the induction. In this subsection put $s=-it$, $d_0=1-D$. The relations $|D|=1$ and $D(1-\overline P)\in\mathbb R$ give
$$
 2W=(d_0-P)\overline{d_0}+d_0\overline P,\qquad
 d_0=W+(P-\overline P)/2. \tag{20}
$$
All frequency $L^2$ norms here use $dt$. A boundary term is a finite real linear combination of $e^{ikt}$ with integral $k$. Its inverse is supported on the integers. Represent a symbol $U_0$ by successive pairs $(U_j,A_j)$ where $A_0=0$, $U_j\in L^2$, $A_j$ is a boundary term and
$$
 sU_j=U_{j+1}+A_{j+1}.
$$
Conjugating the starting symbol replaces both entries at order $j$ by $(-1)^j$ times their conjugates. For another such sequence $(V_j,B_j)$, the product $U_0V_0$ has pair of order $n+1$
$$
 (U_n sV_0,0)+\sum_{j=0}^{n-1}A_{j+1}(V_{n-j},B_{n-j}). \tag{21}
$$
At order zero take $(U_0V_0,0)$. Multiplication by $s$ on $U_n$ in the first term produces the next first term and the last summand of the next sum after using $sV_0=V_1+B_1$. Multiplication on each $V_{n-j}$ produces the other summands. This verifies the recursion. The products used here have bounded starting symbols and bounded $sV_0$ by Section 5.2.

For $W$ the inverse of its ordinary part on $I$ starts at $h-p/2$. If $sW_n=W_{n+1}+A_{n+1}$, distributional differentiation on $I$ gives the next derivative of $p$ as $p_{n+1}=-2W_{n+1}^\vee|_I$, since the integer masses vanish there. More explicitly, testing against a smooth function supported in $I$ kills each boundary term by inversion at the integers. A function with this weak derivative differs from its integral primitive by a constant and has an absolutely continuous representative on $[0,1]$. Starting with $p_0=p$ this gives
$$
 s\widehat p_n=\widehat p_{n+1}+p_n(0)-e^{it}p_n(1).
$$
Thus the pairs for $W$ and $P$ through order $n$ determine the pair for $W$ at order $n+1$ by (20) and (21). The restriction just proved then determines the next pair for $P$. There is no assumption of smoothness at the next order.

For completeness we bound the growth. Measure a pair by the maximum of the $L^2$ norm of its first entry and the supremum norm of the second. Take $a\ge24$ with $|sP|\le a$, put $b=128a^2$ and set
$$
 M_0=a,\qquad M_{n+1}=b(512b)^n\mathrm{Cat}_n ,
$$
where $\mathrm{Cat}_0=1$ and $\mathrm{Cat}_{n+1}=\sum_{i=0}^n\mathrm{Cat}_i\mathrm{Cat}_{n-i}$. We claim that $M_n$ bounds the pair for $W$ and $\lVert p_n\rVert_2$. At zero use $|W|\le4|P|^2$ and $\lVert p\rVert_2\le2$. At positive orders $\lVert p_n\rVert_2\le2\lVert W_n\rVert_2/\sqrt{2\pi}$. The trace bound $\sup|p_j|\le\lVert p_j\rVert_2+2\lVert p_{j+1}\rVert_2$ follows by integrating the derivative from a point where $|p_j|\le\lVert p_j\rVert_2$. Hence the pair for $P$ at order $n$ is bounded by $6M_n$, those for $d_0$ and $d_0-P$ by $7M_n$ and $13M_n$.

Using $16M_j$ for either factor and $3a$ for $|sV_0|$, (21) bounds either product at the next order by
$$
 48aM_n+256\sum_{j<n}M_{j+1}M_{n-j}\le M_{n+1}.
$$
Indeed $M_{n+1}\ge128aM_n$ and for $n\ge1$ the sum without the coefficient is $M_{n+1}/512$. This closes the induction. The continuous representatives now satisfy $p_n'=p_{n+1}$ up to both one-sided traces. Since $\mathrm{Cat}_n\le4^n$, their suprema are at most $3b(2048b)^n$. Taylor's integral remainder tends to zero on $[0,1]$, and the series at zero converges on the plane with an exponential bound. Taking a primitive, a difference and a dilation gives the asserted continuation of $g_a$.

## 6. An exact series with rational terms

The preceding construction characterizes the minimizer by a contact equation. We now eliminate the unknown function from the definition of the value. The discretization acts on the length of a random interval. Rounding a point sampled inside that interval would produce atoms and infinite cost.

### 6.1. Rounding the length

For a nonnegative random length $X$ of law $\xi$, mean $d>0$ and finite second moment, put $f_\xi=S_\xi/d$. Formula (11) holds with $P=\phi_\xi$ and the mean of $f_\xi$ is $\mathbb E X^2/(2d)$. Round $X$ to one of its two adjacent integers with conditional expectation $X$, and let $\eta$ be the resulting law. Its mean is $d$ and its second moment increases by $\mathbb E[\tau(1-\tau)]\le1/4$, where $\tau=X-\lfloor X\rfloor$.

**Lemma 8.** We have $J(f_\eta)\le J(f_\xi)$.

*Proof.* Put $\Lambda(x)=(1-|x|)_+$, $W_0(t)=|1-e^{it}|^2/t^2$ with $W_0(0)=1$, and $t_k=t-2\pi k$. Then
$$
 \sum_{j\in\mathbb Z}\Lambda(x-j)e^{ijt}
   =\sum_{k\in\mathbb Z} W_0(t_k)e^{it_k x},\qquad \sum_k W_0(t_k)=1.
$$
Indeed, remove the factor $e^{itx}$ from the first sum to get a periodic function of $x$. Its Fourier coefficients are the indicated values of the transform of the triangle, by integrating over the translated periods. The series converges absolutely and the second identity follows at $x=0$. Taking expectation gives $\phi_\eta(t)=\sum_k W_0(t_k)\phi_\xi(t_k)$. Periodicity of $\phi_\eta$ and convexity of the modulus yield, for $0<|t|\le\pi$,
$$
 \sum_k\frac{|1-\phi_\eta(t_k)|}{t_k^2}
 =\frac{|1-\phi_\eta(t)|}{|1-e^{it}|^2}
 \le\sum_k\frac{|1-\phi_\xi(t_k)|}{t_k^2}.
$$
By (11) these are the two periodized costs before subtraction, multiplied by $d$. Take their difference before integration. The common subtractions cancel and the difference is absolutely integrable on the line by finite cost and finite mean. Integration over one period and symmetry prove the claim. $\square$

For integer lengths between zero and $N$, the density on bin $(i,i+1)$ is $b_i=\Pr(X>i)/d$. Thus $b_0\ge\cdots\ge b_{N-1}\ge0$, $\sum b_i=1$. Conversely every such histogram is obtained by taking probabilities $(b_{j-1}-b_j)/b_0$ at $1\le j\le N$, with $b_N=0$. Write $B_b(z)=\sum_{i<N}b_i z^i$, $w(t)=2\sin(t/2)$ and define
$$
 T(b)=\int_0^\pi\frac{1-|B_b(e^{it})|}{w(t)}dt.
$$
The histogram transform is $B_b(e^{it})(e^{it}-1)/(it)$. Since $\sum_k1/t_k^2=1/w(t)^2$, folding gives
$$
 J(b)=\log4-T(b),\qquad
 H_j=\int_0^\pi\frac{1-\cos(jt)}{w(t)}dt
 =\sum_{l=1}^j\frac2{2l-1}. \tag{22}
$$
For the constant, remove $(0,\epsilon)$ from the positive axis. The other copies of that strip contribute $O(\epsilon^2)$ since $\sum_{k\ne0}1/t_k^2$ is bounded there. The integral of $1/w$ from $\epsilon$ to $\pi$ is $-\log\tan(\epsilon/4)$. Adding $\log\epsilon$ gives the limit $\log4$. The formula for $H_j$ follows by consecutive differences, whose integrands are $\sin((j-1/2)t)$.

Fix an integer $a\ge1$ and $N=6a$. Impose the mean budget
$$
 \sum_{i<N}(i+1/2)b_i\le a_+=a+1/(12a).
$$
Dilate the length law of $p$ by $a/m$. Its mean is $\pi a/2$ by (17), and the support lies below $N$. Rounding adds at most $1/(4\pi a)$ to the mean of the survival density. Lemma 8 therefore gives a feasible $b$ with $\log(4a)-T(b)\le J_0$. Conversely every feasible $b$ satisfies
$$
 \log(4a)-T(b)\ge J_0-\log(a_+/a)\ge J_0-1/(12a^2) \tag{23}
$$
by scaling at its actual mean.

### 6.2. Removing the real variables

Use the integers
$$
 K=144N^3a^2,\qquad r=(144a^3)^2,\qquad s=36a^2.
$$
Enumerate all nonnegative integer vectors $(l_1,\ldots,l_N)$ with $\sum j l_j=K$ and $\sum j^2l_j\le2K a_+$. For each vector put $b_i=K^{-1}\sum_{j>i}l_j$, $C(z)=1-B_b(z)B_b(1/z)$. Define
$$
 \beta_0=1,\quad \beta_{k+1}=\frac{2k+1}{2k+2}\beta_k,\quad c_k=\beta_k-\beta_{k+1},
$$
and use Laurent coefficient extraction to form
$$
\begin{aligned}
 G_r(l)&=-\sum_{k=0}^{r-1} c_k\sum_{j\in\mathbb Z}H_{|j|}[z^j]C(z)^{k+1},\\
 R_j&=\left.\left(\sum_{i=s}^{4as-1}\frac1i-\max_l G_r(l)\right)\right|_{a=2^j}.
\end{aligned} \tag{24}
$$
Only $|j|\le(k+1)(N-1)$ occur in the inner sum. We prove (5) with these definitions.

First take the real histogram supplied by Lemma 8, and put $u_j=K(b_{j-1}-b_j)$. Then $\sum j u_j=K$ and $\sum j^2u_j\le2Ka_+$. Round all $u_j$ down and add the remaining mass $K-\sum j\lfloor u_j\rfloor$ to the first coordinate. This preserves the first constraint and decreases $\sum(j^2-j)u_j$. The resulting vector $l$ proves nonemptiness. Its polynomial $\widetilde B$ satisfies
$$
 K(B_b-\widetilde B)=\sum_{j=2}^N (u_j-l_j)\sum_{i=0}^{j-1}(z^i-1).
$$
Since $|z^i-1|\le i w(t)$ on the semicircle, the loss in $T$ is at most $\pi N^3/K\le1/(36a^2)$.

Next put $S_r(x)=1-\sum_{k<r}c_k(1-x^2)^{k+1}$. On $[0,1]$,
$$
 0\le S_r(x)-x\le\beta_r(1-x),\qquad (r+1)\beta_r^2\le1.
$$
Indeed the recurrence gives $S_r-xS_r'=\beta_r(1-x^2)^r$. Hence $S_r/x$ is decreasing and $(S_r-\beta_r)/x$ increasing on $(0,1]$ in the weak sense. Evaluate at one and use $S_r(0)=\beta_r$. The bound for $\beta_r$ follows by induction. Each positive power of $C$ has coefficient sum zero. Equation (22) therefore identifies $G_r$ with the integral of $(1-S_r(|B_b|))/w$. The error is at most $\beta_r T(b)$, finite because the approximation preserves the zero at $t=0$. We have $T(b)\le4a$ by (23), $J_0\ge-1$ from (1), and $\log(4a)\le2a$. Thus the second loss is at most $1/(36a^2)$.

Finally the sum of reciprocals in (24) exceeds $\log(4a)$ by at most $1/s$, by the two rectangle sums. The three upper errors add to $1/(12a^2)$. The opposite inequality follows directly from (23), since the polynomial gain underestimates $T$. This proves (5) by telescoping, with absolute convergence by the geometric error bound. It also constructs the law. Choose the lexicographically first maximizing vector and divide the histogram variable by its actual mean $\sum j^2l_j/(2K)$. The resulting mean-one law has deficit at most $1/(6a^2)$ by (23) and (24). Equation (4) gives convergence of its survival functions in both norms.

## 7. A finite enclosure

The number of vectors in (24) makes direct evaluation costly. We prove (6) by two much smaller witnesses. The integer arrays are part of the proof files accompanying this article. We give their normalizations and the inequalities to check so that verification can use ordinary integer convolution independently of the search for the witnesses.

### 7.1. Lower certificate

Take $a=256$, $N=1536$, and a real Laurent polynomial $L(z)=\sum_{j=0}^d c_j z^{j-m}$ with $\sum c_j=1$. Set
$$
 r_k=\sum_{i-j=k}c_i c_j,\quad
 D_i=\sum_j c_j H_{|j-m-i|},\quad
 P_-=\tfrac12\sum_k\max(-r_k,0)H_{|k|}.
$$
If $D_i\le\alpha+\beta(i+1/2)$ for $0\le i<N$ and $\beta\ge0$, then
$$
 J_0\ge\log(4a)-\alpha-\beta a_+-P_-. \tag{25}
$$
Indeed for $B=B_b$ we have $|B|\le1$ and
$$
 \mathrm{Re}(B\overline L)-|B|\le (|L|-1)_+
 \le\tfrac12(|L|^2-1)_+
 \le\tfrac12\sum_k\max(-r_k,0)(1-\cos kt).
$$
The last inequality uses $\sum r_k=1$. Integrate after adding $1-\mathrm{Re}(B\overline L)$ and dividing by $w$. Equation (22) gives $T(b)\le\sum b_i D_i+P_-$. Apply this to the histogram from Lemma 8.

The array in `DualData.lean` consists of $11777$ integers $l_j=M c_j$ with $M=10^{15}$ and $m=6144$. Within each block of at most 32 entries the digits have width 56 bits, least significant first, with $2^{55}$ subtracted from each digit. Use $R=10^{18}$, $q=7680$ and $u_n=\sum_{j=1}^n\lfloor 2R/(2j-1)\rfloor$. The checks are
$$
\begin{aligned}
 \sum l_j&=M,\\
 \sum |l_j|&\le5272923791004518=:S,\\
 \sum_k\max(-M^2r_k,0)&\le23851797469437676536344=:E,\\
 \sum_j l_j u_{|j-m-i|}&\le A_0+B_0(2i+1)\quad(0\le i<N),\\
 A_0&=5319080144694368468208825580134460,\\
 B_0&=1953124303356636323906978840576.
\end{aligned}
$$
Since $|RH_n-u_n|\le n$, use $\alpha=(A_0+Sq)/(MR)$ and $\beta=2B_0/(MR)$. In (22) the term $l=1$ contributes $2$. For $j\ge1$ the block $2^{j-1}<l\le2^j$ contributes at most $2^{j-1}\cdot 2/(2^j+1)<1$. The correlations in $P_-$ have $|k|\le11776<2^{14}$, so $H_{|k|}\le2+14=16$. Thus $P_-\le8E/M^2$. Substitution in (25) gives the strict lower endpoint of (6).

### 7.2. Upper certificate

For a real polynomial $F=\sum f_j z^j$ with $F(1)=1$ write $C(F)=\sum_{i,j}f_i f_j H_{|i-j|}$. Take two such polynomials $U,V$, put $W=BV$ and $UV=\sum e_j z^j$. Then
$$
 |B|\le |B||UV|+\sum_{j\ge1}|e_j|(1-\cos jt)
 \le (|U|^2+|W|^2)/2+\sum_{j\ge1}|e_j|(1-\cos jt).
$$
The first step uses $1-|UV|\le1-\mathrm{Re}(UV)$ and $|B|\le1$ on a positive remainder. Integrate the difference from one using (22). For a histogram of mean $a$ this yields
$$
 J_0\le\log(4a)-\tfrac12(C(U)+C(W))+\sum_{j\ge1}|e_j|H_j. \tag{26}
$$
The file `PrimalData.lean` gives 372 nonnegative length weights. The associated bin weights, obtained by tail summation, add up to $10^{14}$ and give a histogram of mean $128$ after normalization. The coefficient arrays for $U,V$ have denominator $10^{14}$ and degrees at most $2688,3200$. They sum to one after normalization. The checks with the same harmonic table, allowing $n/R$ error at distance $n$ times the absolute correlation coefficient, give
$$
\begin{aligned}
 C(U)&\ge5.6259316260830649,\\
 C(W)&\ge5.6259316710649703,\\
 \sum_{j\ge1}|e_j|&\le328976963092501122174/10^{28}.
\end{aligned}
$$
Since $\deg(UV)\le2688+3200=5888<2^{13}$, the same block estimate gives $H_j\le2+13=15$ for every index in the last sum of (26). Equation (26) gives the strict upper endpoint of (6). In both certificates one may use $0.6931471803<\log2<0.6931471808$, for instance by summing $2\sum_{j\ge0}3^{-2j-1}/(2j+1)$ through $j=10$ and bounding the rest geometrically.

The formal calculation packs signed convolutions in radix $2^{136}$ for (25) and $2^{192}$ for (26). For inputs $u,v$ it checks $2\lVert u\rVert_1\lVert v\rVert_1$ below the radix before extracting centered digits of the product. This bound makes each coefficient recoverable without a carry, successively by reduction and division. The two polynomial inequalities hold at every frequency. No interpolation between sampled moduli and no claim of numerical optimality enter the certificate. This finishes the proof of Theorem 1.

## 8. From the zeros to two Fourier integrals

The density of zeros varies logarithmically with height. Keeping this variation produces the second functional $K$ and ultimately changes the optimal shape. The estimate in this section does not require the critical-line hypothesis.

Write $\rho_k$ for the zeros in the upper half-plane in increasing order of ordinate $\gamma_k$, starting at $k=0$ and repeating multiplicities. For $y\ge1$ put
$$
 b(y)=y(\log y-1)+1,\quad k(y)=\lfloor b(y)\rfloor,\quad
 s(y)=\gamma_{k(y)}/(2\pi),\quad w(y)=2\pi/|\rho_{k(y)}|.
$$
The Riemann-von Mangoldt formula [8, 9] for the number $N(T)$ of ordinates in $(0,T)$ gives $N(2\pi y)=b(y)+O(\log(2y))$. Equivalently $s(y)=y+O(1)$. To see this, compare $N$ at $2\pi(y\pm C)$ for a fixed sufficiently large $C$. The main terms differ from $b(y)$ by $\pm(C+o(1))\log y$, which dominates the error and the unit rounding. Enlarge the constant on the initial compact interval. Since $\gamma_0>0$ and $0<\mathrm{Re}\rho_k<1$, we obtain
$$
 s(y)\asymp y,\qquad w(y)=1/y+O(y^{-2}).
$$
The substitution $b=b(y)$ has derivative $\log y$ and gives $\int_1^\infty a_{k(y)}\log y dy=\sum_{k\ge0}a_k$ for nonnegative sequences. Consequently
$$
 C_{*}=2\int_1^\infty\log y (w(y)-1/y)dy. \tag{27}
$$
This integral converges absolutely. Replacing the cutoff $s(y)\le Y$ by $y\le Y$ costs $O((\log Y)/Y)$ because the two differ only within bounded distance of $Y$. This proves agreement with the limit in Section 1.

**Lemma 9 (uniform zero sum).** Let $0\le F\le1$ on $[0,\infty)$, $F(0)=1$, and let $M\ge1$ bound both the Lipschitz constant of $F$ and $tF(t)$. For $0<H\le1$ put $Z=\log(1/H)$. Then
$$
\begin{aligned}
 \mathcal S_F(H)&=2\pi\sum_\rho\frac{F(H|\mathrm{Im}\rho|/(2\pi))}{|\rho|}\\
 &=Z^2+2ZJ_F+2K_F+C_{*}+O(MH^{1/3}),
\end{aligned} \tag{28}
$$
with an absolute implicit constant. The functionals $J_F,K_F$ use $F$ in place of $|\phi|$ in (1) and in $K$.

*Proof.* The sum converges by the decay assumption and the integral representation above. Subtract $2\int_1^\infty F(Hy)(\log y)dy/y$ and (27). The difference is the integral against $2\log y dy$ of
$$
 w(y)F(Hs(y))-F(Hy)/y-(w(y)-1/y).
$$
This is $O(MH/y)$ by writing it as $w(y)(F(Hs(y))-F(Hy))+(w(y)-1/y)(F(Hy)-1)$. It is also $O(M/(Hy^2))$ by decay. Take the geometric mean of two copies of the first estimate and one of the second. The resulting bound $O(MH^{1/3}y^{-4/3})$ is integrable against $\log y dy$. In the main integral substitute $t=Hy$ and split off $\mathbf1_{t\le1}$. Its contribution is $Z^2$. Extending the remaining integrals down to zero costs at most $2M\int_0^H\log(H/t)dt=2MH$. $\square$

Now take $H=u e^{-u/2}$, so $Z=u/2-\log u$, and set $\delta=H/(2\pi)$. For any half-line probability $\xi$ of finite mean $a$ define the model cost
$$
 \mathcal B_u(\xi)=ua+\mathcal S_{|\phi_\xi|}(H).
$$
For compact trials with $|\phi_\xi(t)|\le M/t$ and bounded means, (28) applies directly. A lower bound must cover moving laws without any common decay. If $a>u$ the first term alone exceeds $u^2$. Otherwise convolve $\xi$ with $\mu_{u^{-4}}$ and call the result $\xi'$. The modulus decreases at every frequency. By (11) and (17) the modulus of the new transform is at most $2u^4/t$, and its Lipschitz constant is bounded by the new mean $a'=a+u^{-4}$. It follows uniformly that
$$
 \mathcal B_u(\xi)\ge Z^2+C_{*}+ua'+2ZJ(\xi')+2K(\xi')-o(u^{-1}). \tag{29}
$$
Indeed the extra displacement costs $u^{-3}$, and $u^4H^{1/3}=o(u^{-1})$. Thus all subsequent lower estimates may use finite $J$ and $K$.

## 9. The quadratic problem for changes of shape

Return to the reference law $\mu$ of mean $m$ on the unit interval. For $\nu\in\mathcal P_m$ with finite $J,K$ put
$$
 \Delta=J(\nu)-J(\mu),\qquad G_L(\nu)=L\Delta+K(\nu)-K(\mu).
$$
The scale $L$ will tend to infinity. Write $\mathcal V$ for the real functions $v\in L^2(I)$ of integral zero for which the zero extension satisfies $\int t^2|\widehat v(t)|^2dt<\infty$. This is the mean-zero subspace of $H^1_0(I)$ by the Fourier derivative criterion. We will use the Fourier condition directly. With $V=\widehat v$, $\sigma=|\widehat f|$ and $X_v$ as in Section 4, define
$$
\begin{aligned}
 q(t)&=\frac{t}{2\sigma(t)},&
 Q(v)&=\int_0^\infty q(t)X_v(t)^2dt,\\
 \ell(v)&=\int_0^\infty\log t \mathrm{Re}(\overline D V)dt,&
 c&=-\inf_{v\in\mathcal V}(Q(v)+\ell(v)).
\end{aligned} \tag{30}
$$
The coefficient in (8) uses the interval of length one here, before dilation to mean one.

**Lemma 10.** For real mean-zero $v\in L^2(I)$, finiteness of $Q$ is equivalent to membership in $\mathcal V$. On that space $Q$ is equivalent to the squared $H^1$ norm. The infimum in (30) is attained at exactly one $v_{*}$, and $c>0$.

*Proof.* The bounds on $B$ in Lemma 7 and (11) give $C^{-1}t^2\le q(t)\le C(1+t^2)$ for $t>0$. As in Section 4, use $|V|\le t\lVert v\rVert_2$ below a small cutoff in (18), and bound $X_v^2$ by a constant times $qX_v^2$ above it. This gives $\lVert v\rVert_2^2\le C Q(v)$. The estimate $|t(1-D)|\le2|tP|\le C$ gives
$$
 t^2(\mathrm{Im}V)^2\le 2t^2 X_v^2+C|V|^2.
$$
To recover the entire derivative we need a one-sided identity. For $a>0$ write $\lambda_a=\int e^{-ax}v(x)dx$ and $w_a(t)=t^2/(1+(t/a)^2)$. Then
$$
 \int_{\mathbb R}w_a|V|^2dt+\pi a^3\lambda_a^2
   =2\int_{\mathbb R}w_a(\mathrm{Im}V)^2dt. \tag{31}
$$
Indeed $\int V^2dt=0$ by inversion of $v*v$ at zero, while
$$
 \int_{\mathbb R}\frac{2a}{a^2+t^2}\mathrm{Re}(V^2)dt=2\pi\lambda_a^2
$$
by the transform of $e^{-a|x|}$ and $e^{-a|x+y|}=e^{-ax}e^{-ay}$ on the support. Subtract the weighted identity after writing $w_a=a^2-a^4/(a^2+t^2)$. Drop the square in (31) and let $a\to\infty$. This proves necessity and the lower norm bound without assuming endpoint traces. The upper bound follows from the estimate on $q$.

The functional $\ell$ is continuous by Cauchy-Schwarz since $\log t/\sqrt{1+t^2}$ is square integrable. The space is complete for the norm defined by $Q$, being a closed subspace for the equivalent Fourier norm. Riesz representation gives a unique solution of $2Q(v_{*},w)=-\ell(w)$, where $Q(v,w)$ denotes the polarized form. Expanding the square gives
$$
 Q(v)+\ell(v)+c=Q(v-v_{*}),\qquad c=Q(v_{*}).
$$

To prove strict positivity we establish a cancellation also needed for the moving-law limit. For a real one-sided $w\in L^1\cap L^2$ with transform $V$ satisfying $(1+|\log t|)V\in L^1(0,\infty)$,
$$
 \int_0^\infty\log t \mathrm{Re}V(t)dt
 =-\frac\pi2\int_0^\infty\mathrm{Im}V(t)dt. \tag{32}
$$
Convolving with $\mathbf1_{x>0}e^{-ax}$ at zero gives $\int_0^\infty\mathrm{Re}(V/(a-it))dt=0$. Multiplication by $a$ and passage to infinity give $\int_0^\infty\mathrm{Re}V=0$. Integrate the resolvent identity from $1/R$ to $R$ and subtract it from $\log R$ times the last identity. The multipliers of the real and imaginary parts are respectively
$$
 \frac12\log\frac{R^{-2}+t^2}{1+R^{-2}t^2},\qquad
 \arctan(Rt)-\arctan(t/R).
$$
Their absolute values are bounded by $|\log t|$ and $\pi/2$. Dominated convergence proves (32).

By Section 5.2, $\mathbf1_{t>0}(\log t)(D-1)\in L^2$. Thus (32) and Plancherel give a fixed real $r\in L^2$ with
$$
 \ell(w)=-\frac\pi2\int_0^\infty\mathrm{Im}\widehat w(t)dt+\int r w\qquad(w\in\mathcal V).
$$
For a smooth test supported inside $I$ the first integral is $\int_I w(x)/x dx$, as follows by inserting $e^{-at}$ and letting $a\downarrow0$ in the kernel $x/(a^2+x^2)$. Choose the difference of two smooth probability densities in disjoint subintervals of $I$, the positive one to the left. Its integral against $1/x$ is strictly positive. For $w_d(x)=w(x/d)/d$, $0<d\le1$, this integral grows as $1/d$, whereas $|\int r w_d|=O(d^{-1/2})$. Hence $\ell\ne0$, proving $c>0$. $\square$

## 10. Justifying the second variation over all laws

**Proposition 11.** Over laws of mean $m$ with finite $J$ and $K$,
$$
 \lim_{L\to\infty}\inf_\nu L G_L(\nu)=-c. \tag{33}
$$
For each $\epsilon>0$ the upper estimate $L G_L\le-c+\epsilon$ can be realized for all sufficiently large $L$ on $[0,1]$ with a bound $|\phi_\nu(t)|\le M_\epsilon/t$ independent of $L$.

*Proof.* The lower bound has to control the signed variation of $K$. Write $w=S_\nu-S_\mu$, $W=\widehat w$ in this section. Equation (32) applies to $W$ since $itW=\phi_\nu-\widehat f$ and both costs are finite. Define
$$
 R_\nu(t)=(\log t)\mathrm{Re}W+\tfrac\pi2\mathrm{Im}W
              -(\log t)(\kappa_\nu-\kappa_\mu).
$$
Its integral is $K(\mu)-K(\nu)$. On $(0,1]$ its absolute value is at most $(2-2\log t)\lVert w\rVert_1$ by the reverse triangle inequality. Above one use $\kappa_\nu-\kappa_\mu=e_\nu+\mathrm{Re}(\overline D W)$ and $|1-D|\le2|P|$ to get
$$
 R_\nu\le A_1|W|+2|X_w|,\qquad A_1=2(\log t+2)|P(t)|.
$$
Here $A_1\in L^2(1,\infty)$ by Section 5.2. Equation (19) gives $X_w^2\le2\kappa_\nu e_\nu$ on this range. Replacing the modulus by its bound one would lose integrability. For $l\ge0$, Young's inequality gives
$$
 l R_\nu\le |W|^2+l^2 A_1^2+e_\nu+2l^2\kappa_\nu\qquad(t>1). \tag{34}
$$
Since $\int_1^\infty\kappa_\nu\le J(\nu)+m$, integration using (4), (16) and Plancherel gives, for fixed positive $C_1,C_2$,
$$
 l(K(\mu)-K(\nu))\le C_1\Delta+C_2 l^2\quad(0\le l\le1).
$$
Here the low-frequency contribution $4l\lVert w\rVert_1$ is absorbed by the same two terms. Taking $l=2C_1/L$ yields
$$
 G_L(\nu)\ge L\Delta/2-C/L\qquad(L\ge2C_1). \tag{35}
$$

Consider any sequence $L\to\infty$ along which $L G_L$ is bounded above, passing to a subsequence realizing its lower limit. Then $L^2\Delta$ is bounded. Set $v_L=Lw$ and $V_L=\widehat v_L$. By (4) and (16) the $L^1$ and $L^2$ norms of $v_L$ are bounded and the $L^1$ mass of $v_L$ outside $I$ is $O(1/L)$. Extract a weak $L^2(I)$ limit $v$ of the restrictions. Testing with sine and cosine on $I$ and using the exterior bound gives $V_L(t)\to V(t)=\widehat v(t)$ at every $t$, including $V(0)=0$.

For each $t>0$ we have exactly
$$
 L(z_\nu-\sigma)=t\overline D V_L,\qquad
 L^2e_\nu(|z_\nu|+\mathrm{Re}z_\nu)=t X_{v_L}^2.
$$
The second factor on the left tends to $2\sigma>0$. Thus $L^2e_\nu\to qX_v^2$. Fatou and (16) give finite $Q(v)$, so Lemma 10 gives $v\in\mathcal V$. Also $Le_\nu\to0$. Consequently $L R_\nu$ converges to
$$
 (\log t)\mathrm{Re}V+\tfrac\pi2\mathrm{Im}V
                 -(\log t)\mathrm{Re}(\overline D V),
$$
whose integral is $-\ell(v)$ by (32).

For the signed term pointwise convergence alone would be insufficient. For $0<\eta\le1$ apply Fatou to
$$
 L^2e_\nu-L R_\nu+\eta |V_L|^2+2\kappa_\nu/\eta.
$$
Above one this is bounded below by $-A_1^2/\eta$, by multiplying (34) at $l=1/(\eta L)$ by $\eta L^2$. Below one it is bounded below by $-C(2-2\log t)-2m/\eta$. Both bounds are integrable. The last term has integral $2J(\nu)/\eta\to2J(\mu)/\eta$, exactly the integral of its limit. The square term has integral $O(\eta)$ uniformly. Dropping its nonnegative limit and using (16) gives
$$
 Q(v)+\ell(v)\le\liminf L G_L(\nu)+O(\eta).
$$
Letting $\eta$ decrease to zero proves the lower half of (33).

For the reverse inequality we must perturb a density that vanishes at its right endpoint. Take $v=v_{*}$, choose $0<d\le1/6$, $r=1-3d$, and set
$$
 c_d=d^{-1}\mathbf1_{(0,d)},\quad v_r(x)=v(x/r)/r,\quad
 h=c_d*v_r,\quad w=c_d*h,\quad g(x)=(h(x-d)-h(x))/d.
$$
Then $g=-w'$ almost everywhere, $\int g=\int xg=0$ since $\int w=0$, and $w,g$ are supported in $[0,1-d]$. The function $g$ is bounded by the averaging formula. Also $\widehat g=it\widehat w$ and $\widehat w=\widehat c_d^2 V(rt)$, so $t|\widehat g|$ is bounded for fixed $d$. Since $f(x)\ge(1-x)/(20\int yp(y)dy)$ on $I$, the density $f+g/L$ is nonnegative for sufficiently large $L$. It has mass one, mean $m$ and the asserted Fourier decay. Its survival difference is $w/L$.

The exterior term of (16) vanishes. For $\sigma>0$ and complex $y$, the inequality $|\sigma+y|\le\sigma+\mathrm{Re}y+|y|^2/(2\sigma)$ follows by the tangent bound for the square root. This bounds $L^2e_\nu$ by $q|\widehat w|^2$. The absolute logarithmic variation after multiplication by $L$ is bounded by $|\log t||\widehat w|$. Dominated convergence therefore gives $L G_L\to Q(w)+\ell(w)$. Finally substitute $t=s/r$ in these two integrals. We have $\widehat w(s/r)=\widehat c_d(s/r)^2V(s)\to V(s)$, bounded in modulus by $|V(s)|$. A common integrable majorant is a constant times
$$
 (1+s^2)|V(s)|^2+(1+|\log s|)|V(s)|.
$$
Let $d\downarrow0$ to recover $Q(v_{*})+\ell(v_{*})=-c$. Choosing $d$ first for a prescribed tolerance gives the uniform bound claimed in the proposition. $\square$

## 11. The width and the actual dilation law

### 11.1. Isolating the scalar parameter

Changing the subtraction interval as in (2) gives
$$
 K(s\xi)=K(\xi)-J(\xi)\log s+\tfrac12\log^2 s \qquad(s>0). \tag{36}
$$
Indeed, after substitution the extra integral of $(\log t-\log s)/t$ between the two cutoffs contributes the last term with the sign displayed. For a law $\xi$ of mean $a>0$, set $\nu=(m/a)\xi$. Introduce
$$
 D_u=2(\log u-J_0),\quad a_{*}=1-D_u/u,\quad
 F_0(u)=F(u)+4c/u,\quad L=Z-\log a+\log m.
$$
By (2) and (36) the continuous part of (28) including displacement satisfies
$$
\begin{aligned}
 Z^2+C_{*}+ua+2ZJ(\xi)+2K(\xi)-F_0(u)
     &= B_u(a)+2G_L(\nu),\\
 B_u(a)&=u(a-1)-2(Z+J_0)\log a+\log^2a+D_u^2/(2u).
\end{aligned} \tag{37}
$$
For instance, replacing $\nu$ by $\mu$ gives $J=J_0-\log a$ and $K=K_0-J_0\log a+\tfrac12\log^2a$. For the difference from this reference shape (36) contributes $-\log(a/m)\Delta$, explaining the shift in $L$.

Since $ua_{*}=2(Z+J_0)$, the difference between the first two terms of $B_u$ at $a$ and at $a_{*}$ equals
$$
 ua_{*}(a/a_{*}-1-\log(a/a_{*}))\ge u(\sqrt a-\sqrt{a_{*}})^2
$$
by $\log y\le y-1$ applied to the square root. For $z=D_u/u\in[0,1/2]$, summing the logarithm series gives $|-z-(1-z)\log(1-z)+z^2/2|\le2z^3$ and $\log^2(1-z)\le4z^2$. Hence
$$
 B_u(a_{*})=o(1/u),\qquad B_u(a)\ge u(\sqrt a-\sqrt{a_{*}})^2-o(1/u) \tag{38}
$$
uniformly, since $2uz^3+4z^2=o(1/u)$.

In the regularized lower bound (29) the mean lies between $u^{-4}$ and $u+u^{-4}$. Throughout this interval $L=u/2+O(\log u)$. Therefore Proposition 11 gives $2G_L\ge-4c/u-o(1/u)$ uniformly. The uniformity follows from the infimum in (33), since its lower estimate holds for every sufficiently large real $L$. Equations (37) and (38) prove the lower bound $F(u)-o(1/u)$ for the model. For the upper bound take $a=a_{*}$ and dilate the trials of Proposition 11 by $a_{*}/m$. Their supports lie in $[0,8]$ eventually and their Fourier decay is uniform for each fixed tolerance. Apply (28), then send the tolerance to zero after taking the upper limit of $u$ times the difference. This proves
$$
 \inf_\xi\mathcal B_u(\xi)=F(u)+o(1/u).
$$
With the shape fixed to a dilation of $\mu_1$, $G_L=0$. On this restricted family the same lower argument can use (28) directly for $u^{-4}\le a\le u$, with $M=O(u^4)$. If $a<u^{-4}$, convolution in (29) leaves the mean at most $2u^{-4}$, and the width penalty in (38) excludes such laws. Thus the restricted infimum is $F_0(u)+o(1/u)$.

### 11.2. Removing the square-root bias

We now use the hypothesis on the real parts of the zeros. For an admissible law $\nu$ in (7) let $d_\nu=\mathbb E_\nu|r-1|$, $A=\mathbb E\sqrt r$. Define a probability $\xi$ by
$$
 \int g(y)d\xi(y)=A^{-1}\mathbb E\left[\sqrt r g(|\log r|/\delta)\right].
$$
Then $|A-1|\le d_\nu$ and $A\delta a\le d_\nu$ for $a=\int y d\xi$, because $\sqrt r|\log r|\le|r-1|$ by $2|\sinh(v/2)|\ge|v|$. For $\rho=1/2+i\gamma$ the identity
$$
 \mathbb E r^\rho=A\phi_\xi(s\delta\gamma)
$$
is exact. It follows that $Q_u(\nu)\ge A\mathcal B_u(\xi)$. If $Q_u>u^2$ the desired lower estimate already holds. Otherwise $d_\nu\le u^2 e^{-u/2}/(2\pi)$ and the change in the lower bound from the factor $A$ is $o(1/u)$.

Conversely, for any of the compact upper trials $\xi$ above, put $C_s=\int e^{-s\delta y/2}d\xi$ and use the law given by
$$
 \int g(r)d\nu_s(r)=C_s^{-1}\int e^{-s\delta y/2}g(e^{s\delta y})d\xi(y).
$$
The bias recovers $\xi$ exactly and $A=C_s^{-1}\le e^{4\delta}$. Since $0\le y\le8$,
$$
 d_{\nu_s}=C_s^{-1}\int |e^{s\delta y/2}-e^{-s\delta y/2}|d\xi(y)\le\delta a e^{8\delta}.
$$
Hence $Q_u(\nu_s)\le e^{8\delta}\mathcal B_u(\xi)$, again with error $o(1/u)$ on these trials. This proves Theorem 2 for both signs.

## 12. Transfer to prime counting functions

The compact upper trials satisfy $1/2\le r\le2$ eventually. We need an inequality at each real $x$, including each prime power. Put $\Psi_1(y)=\int_0^y\psi(t)dt$. For $x\ge5$ monotonicity on the interval with endpoints $xr,(x+s)r$ gives
$$
 s\psi(x)\le\frac{\Psi_1((x+s)r)-\Psi_1(xr)}{r}.
$$
For $s=-1$ the right side is the negative of the mean to the left. The unit difference avoids any convention for a derivative at a jump.

We use the integrated explicit formula [9] for $y>1$,
$$
 \Psi_1(y)=\tfrac12 y^2-y\log(2\pi)+C
  -\mathrm{Re}\sum_\rho\frac{y^{\rho+1}}{\rho(\rho+1)}
  -\sum_{n\ge1}\frac{y^{1-2n}}{2n(2n-1)}.
$$
The constant cancels. The last sum is bounded by one for $y\ge2$, by comparison with $\sum_{n\ge1}2^{1-2n}$. Expanding the logarithms in the equivalent form $\tfrac12\log((y+1)/(y-1))+\tfrac y2\log(1-y^{-2})$ of this positive sum gives the coefficients displayed above. Each integrated zero series is absolutely convergent by the zero count. After division by $r$ its terms are bounded in modulus by a summable sequence times $\sqrt r$ on the critical line. We may therefore take the expectation before estimating the difference for each zero. The difference contributes the real part, with a minus sign, of
$$
 \mathbb E r^\rho\cdot\frac1\rho\int_x^{x+s}t^\rho dt.
$$
Its modulus is at most $(\sqrt x+1)|\mathbb E r^\rho|/|\rho|$. Using only the bound for this last integral before averaging would leave a divergent sum of reciprocal ordinates.

The quadratic term gives $(sx+1/2)r$, the linear term $-s\log(2\pi)$. Consequently
$$
 s(\psi(x)-x)\le x d_\nu+5+|\log(2\pi)|
       +(\sqrt x+1)\sum_\rho\frac{|\mathbb E r^\rho|}{|\rho|}.
$$
After multiplication by $2\pi/\sqrt x$, the excess over $Q_u$ is $O((1+u^2)e^{-u/2})$ on the upper trials. Applying the two signs proves the first assertion for $\psi$.

For the other functions we use two explicit consequences of [5]. On the same zero hypothesis the prime-power estimate gives $\psi(x)-\theta(x)=\sqrt x+x^{1/3}+O(x^{3/10})$ for $x\ge1$. The last two terms are $o(\sqrt x/u)$. With $\mathrm{li}(x)=\int_2^x dt/\log t$, the signed transfer in [5] gives, for $x\ge e^{80}$ and every offset $b$ with $|b|\le2$,
$$
 \left|(\pi(x)-\mathrm{li}(x)-b)\log x-(\theta(x)-x)\right|
 \le\frac{25}{4}\frac{\sqrt x}{\log x}.
$$
Adding $\sqrt x$ to both centered quantities and applying the triangle inequality proves (9). The extra allowance in the second line of (9) comes entirely from this last transfer. More precisely, [5] puts the difference inside the absolute value strictly between $-25\sqrt x/(4u)$ and $-\sqrt x/u$. Thus for a different centering one can add $29\sqrt x/(8u)$ inside the prime-counting absolute value in (9) and replace $25\pi/(2u)$ on the right by $21\pi/(4u)$. This follows by subtracting the midpoint of the interval. It changes neither the optimization problem nor the coefficient $c$.

## 13. Formal statements and dependencies

The default Lean 4.36.0 import `OneSidedSmoothing` (revision b43ef667eb05) exports the closed theorem `optimal_smoothing`. It quantifies over both signs, all positive means and all positive tolerances.

The core omits the prime test and the PaperLib RH registration. Its definition `extendedJ` uses the extended real value $+\infty$ in the absence of integrability. `Entire.optimal_density` gives the shape, all laws of prescribed positive mean and the equality condition. For finite cost, `Best.stability` gives (4) and `Response.kolmogorov` gives the pointwise bound. The exponent example is analytic. `exact_series` identifies the infimum with the real constant `seriesValue` used throughout the package. `Histogram.exact_rational_series` proves (5) with the finite prescription (24), and `Histogram.certified_interval` proves (6). The data for Section 7 are in `DualData.lean` and `PrimalData.lean`. The command `python3 checks/certificates.py` recomputes the two certificates by direct sums of integers and fractions.

The spectral constant is the integral (27). `Prime.shapeConstant_eq` identifies the second shape constant with $K_0$. The Fourier condition on the zero extension defines the space in (30). The proof of attainment in Lean uses the compactness argument of Section 10 on a minimizing sequence. The theorem `Response.prime_correction` has the critical-line hypothesis and the sign as explicit inputs. Its conclusion is convergence of $u(I_s(u)-F_0(u))$ to $-4c$. Lean takes the infimum over summable zero contributions. The compact trials give eventual nonemptiness, which justifies this convention in (7).

Zenodo archives the Lean sources of [5] with the preprint (version 1.0.0). Lake imports three results from the corresponding Git revision 36276967fa29. The theorem `rh_from_prime_sums` supplies the exact Mathlib proposition `RiemannHypothesis`. It applies the two-dilation test at $1,2$ to the averaged prime comparison of [10], which uses the rational arithmetic and geometric comparisons in [11]. The other two inputs, `Single.power_residual` and `signed_transfer`, are the estimates quoted in Section 12. The three inputs discharge the hypothesis of Theorem 2 and Corollary 3. We use Mathlib [12] for the zeta predicate and Fourier analysis, and Tau Ceti [13] for the logarithmic integral with lower endpoint two. The formal bound uses (9) as displayed. The alternative centering in Section 12 is an analytic corollary.

Run `lake build` and `bash checks/verify.sh` in the Lean directory. The checker traces the main theorem and 28 other results used in the paper. All 1,845 explicit declarations occur in these proofs. Including generated declarations, the 245 modules supply 3,082 local roots. Replay from an empty Lean kernel checked 126,757 declarations including dependencies. Nanoda independently checked 128,288 declarations in the full export. The following lines are the output of `#print axioms` for selected statements.

```text
'MathPapers.OneSidedSmoothing.Entire.optimal_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.OneSidedSmoothing.Histogram.exact_rational_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.OneSidedSmoothing.Histogram.certified_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.OneSidedSmoothing.Response.prime_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.rh_from_prime_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.OneSidedSmoothing.FromPaper02.exact_second_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.OneSidedSmoothing.optimal_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For comparison, `checks/Pillar.lean` uses the registered PaperLib statement [9]. With private names displayed, the cost limit then gives

```text
'MathPapers.OneSidedSmoothing.PillarComparison.sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.PaperLib.NumberTheory.LSeries.RiemannHypothesis.0.PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx]
```

This extra axiom occurs only in the comparison. The default import and the independent export exclude the comparison.

**AI-assistance disclosure.** Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and text. OpenAI Codex assisted with the mathematical arguments, Lean implementation, numerical checks and drafting. The Lean 4.36.0 kernel independently checked the formal proofs. The `#print axioms` reports above record the dependencies.

## References

1. [Helge von Koch. Sur la distribution des nombres premiers. Acta Mathematica 24 (1901), 159–182.](https://doi.org/10.1007/BF02403071)

2. [Lowell Schoenfeld. Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II. Mathematics of Computation 30 (1976), 337–360.](https://doi.org/10.1090/S0025-5718-1976-0457374-X)

3. [Loïc Grenié and Giuseppe Molteni. Explicit versions of the prime ideal theorem for Dedekind zeta functions under GRH, II. arXiv:1602.03515v3 (2017).](https://arxiv.org/abs/1602.03515v3)

4. [Ethan Simpson Lee and Paweł Nosal. Sharper bounds for the error in the prime number theorem assuming the Riemann Hypothesis. arXiv:2312.05628v4 (2025).](https://arxiv.org/abs/2312.05628v4)

5. Peter Hense. [The prime number theorem via averaged prime sums.](https://github.com/phense/math-papers/tree/36276967fa29b4339d96ed1c6cc76cd13a48bd5f/02-von-koch-prime-error) Version 1.0.0 (2026). Zenodo, preprint and Lean sources. [DOI 10.5281/zenodo.25211110](https://doi.org/10.5281/zenodo.25211110).

6. [H. A. Helfgott. Fourier optimization problem related to the Prime Number Theorem. MathOverflow, question 433612 (2022).](https://mathoverflow.net/questions/433612/fourier-optimization-problem-related-to-the-prime-number-theorem)

7. [Emanuel Carneiro, Micah B. Milinovich, Emily Quesada-Herrera and Antonio Pedro Ramos. Fourier optimization, the least quadratic non-residue, and the least prime in an arithmetic progression. arXiv:2404.08380v2 (2025).](https://arxiv.org/abs/2404.08380v2)

8. E. C. Titchmarsh. The Theory of the Riemann Zeta-Function. Second edition, revised by D. R. Heath-Brown. Oxford University Press (1986).

9. [Google DeepMind. Formal Papers, PaperLib. Revision 5db6070952ae (2026). BacklundZeroCount, ZetaZeroOrdinates and ChebyshevPsi1.](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib)

10. [Peter Hense. The Lindelöf hypothesis via averaged prime sums. Preprint and Lean sources, revision 30e956de5b79 (2026), Sections 3–5.](https://github.com/phense/math-papers/tree/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis) [Lean 4 proof, version 1.0.0. Zenodo, DOI 10.5281/zenodo.25193490.](https://doi.org/10.5281/zenodo.25193490)

11. [OpenAI. The extended Riemann hypothesis for Dedekind zeta functions. Lean sources, revision 0a7d702ba75d (2026). Primes, Price, Activation, Comparison and DigitSum.](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis)

12. [The Mathlib Community. Mathlib, version 4.36.0, revision fc4f59e577fe (2026).](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib)

13. [Tau Ceti Project. Tau Ceti, LogIntegral. Revision d91980bdc255 (2026).](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/LogIntegral.lean)
