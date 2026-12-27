# One-Sided Fourier Optimization at Finite Bandwidth

Peter Hense

2026-12-26

## Abstract

Among probability measures on the nonnegative half-line with mean $a>0$, we minimize the integral of the characteristic-function modulus against $dt/t$ up to frequency $T$, after subtraction of the common divergence at zero. The number of atoms of every minimizer is bounded above and below by absolute constant multiples of $1+aT$. All minimizers share a finite set of possible locations, the mass at zero and the terminal modulus $r_a(T)$. To count the contacts we compare the optimal phase with $-i$ at high frequencies. A triangular Fourier average bounds the mass of short intervals even for near minimizers. Integrating $r_a(t)$ with the same subtraction recovers the full-band minimum. Sampling at $n$ geometrically spaced values of $1+at$ gives an error of order $\log^2(n+1)/n$, with a further explicit bound for inexact inputs. Lean 4 verifies the three theorems unconditionally.

**MSC 2020.** 42A38, 42A82, 49K30, 60E10, 68V20

**Keywords.** Fourier optimization, characteristic functions, finite support, moment constraints, numerical integration

## 1. The finite-band problem

Let $\mathcal P_a$ denote the set of Borel probability measures on $[0,\infty)$ with finite first moment $a$. We use angular frequencies. For $\nu\in\mathcal P_a$ and $0<T<\infty$ put

$$
\phi_\nu(t)=\int e^{itx}d\nu(x),\qquad
J_T(\nu)=\int_0^T
\frac{|\phi_\nu(t)|-\mathbf 1_{t\le1}}{t}dt.
\tag{1}
$$

The subtraction removes a divergence common to all the laws. Indeed $|\phi_\nu(t)-1|\le a|t|$. Write $J(\nu)$ for the integral to infinity, allowing $+\infty$, and set

$$
V_a(T)=\inf_{\nu\in\mathcal P_a}J_T(\nu),\qquad
M_a=\inf_{\nu\in\mathcal P_a}J(\nu),\qquad J_{\ast} = M_1.
$$

Hense [1] studied the full-band problem while optimizing a one-sided average in the prime number theorem. The minimizing law has a decreasing density on a bounded interval. Cutting the integral off at any finite frequency forces every minimizer to be discrete. How many atoms does it take to attain the minimum exactly? And what information about the full integral survives if we retain just the last Fourier modulus at each cutoff?

### 1.1. Support and endpoint data

For the rest of the paper $a,T>0$ unless a different range is specified. We write $D=\max(1,aT)$ and use the closed support of a measure.

**Theorem 1 (Support and concentration).** The infimum $V_a(T)$ is attained. There is a finite set $E_{a,T}$ such that every minimizer $\nu$ satisfies

$$
\begin{gathered}
0\in\mathrm{supp}(\nu)\subseteq E_{a,T}\subseteq
[0,512\max(a,1/T)),\\
\max(2,D/2048)\le|\mathrm{supp}(\nu)|
\le|E_{a,T}|\le 1+696D.
\end{gathered}
\tag{2}
$$

Both $\nu(\lbrace 0\rbrace)$ and $|\phi_\nu(T)|$ are independent of the minimizer. The mass at zero is at least $\frac{1}{1+21D}$. If $\epsilon\ge0$ and $\eta\in\mathcal P_a$ satisfies $J_T(\eta)\le V_a(T)+\epsilon/(aT)$, then for every real $x$,

$$
\eta(\lbrace x\rbrace)\le\frac{2048+128\epsilon}{D},\qquad
\eta([x-1/T,x+1/T])\le\frac{4096+256\epsilon}{D}.
\tag{3}
$$

In particular $(1+aT)/4096\le|\mathrm{supp}(\nu)|\le697(1+aT)$. Even when $aT<1$, the positive atom at zero and the positive mean force at least two points. The common set in (2) leaves open whether the minimizing law is unique.

### 1.2. Recovering the full minimum

For every $t>0$ choose a minimizer $\nu_t$ at bandwidth $t$ and mean $a$. Put $r_a(t)=|\phi_{\nu_t}(t)|$ and $r=r_1$. Thus $\phi_{\nu_t}(t)$ uses the law optimized for the frequency at which we evaluate it.

**Theorem 2 (Diagonal integral).** We have $r_a(t)=r(at)<1$, and $r_a$ is $a$-Lipschitz. For any choice of the laws,

$$
\begin{aligned}
V_a(T)&=\int_0^T\frac{r_a(t)-\mathbf 1_{t\le1}}{t}dt,\\
M_a=J_{\ast}-\log a&=\int_0^\infty\frac{r_a(t)-\mathbf 1_{t\le1}}{t}dt.
\end{aligned}
\tag{4}
$$

The integrals converge absolutely. With $v=r_a(T)$ the tail without subtraction satisfies

$$
\frac{v^2}{2}\le-\log(1-v)-v
\le \int_T^\infty\frac{r_a(t)}{t}dt
\le\log\left(1+\frac{2\pi}{aT}\right)\le\frac{2\pi}{aT}.
\tag{5}
$$

There is no measurability condition on $t\mapsto\nu_t$. Only the scalar $r_a$ enters the integrals. For $T<1$ the tail of the second integrand in (4) equals the integral in (5) plus $\log T$.

### 1.3. Finitely many observations

Let $0=x_0<x_1<\cdots<x_n$ with $n$ a positive integer. For $1\le k\le n$ take bandwidth $x_k/a$, set $\Delta_k=x_k-x_{k-1}$, and write $v_k$ for the observed modulus at that bandwidth. Define

$$
B_n=\log(x_n/a)+\sum_{k=1}^n\frac{\Delta_k}{x_k}(v_k-1).
\tag{6}
$$

**Theorem 3 (Sampling and stability).** For exact observations $v_k=r_a(x_k/a)$ the following bounds hold.

$$
\begin{aligned}
x_k&=k\sqrt{2\pi/n},
& |B_n-M_a|&\le\sqrt{2\pi/n},\\
x_k&=(n+1)^{k/n}-1,
& |B_n-M_a|&\le
\max\left(\frac{2\log(n+1)(2+\log n)}{n},\frac{2\pi}{n}\right).
\end{aligned}
\tag{7}
$$

For any $\eta\in\mathcal P_a$ one has

$$
\bigl(|\phi_\eta(T)|-r_a(T)\bigr)^2
\le 4aT\bigl(J_T(\eta)-V_a(T)\bigr).
\tag{8}
$$

More generally, suppose $v_k=|\phi_{\eta_k}(x_k/a)|$ with $\eta_k\in\mathcal P_a$ and $J_{x_k/a}(\eta_k)\le V_a(x_k/a)+e_k$. Then (7) holds with $\sum_{k=1}^n(\Delta_k/x_k)\sqrt{4x_ke_k}$ added to each error bound.

The estimate counts observations. At the final bandwidth $n/a$ of the second grid, Theorem 1 already requires order $n$ atoms for an exact optimizer. The work of finding a minimizing law or certifying a proposed cost gap is a separate question.

### 1.4. Relation to earlier work

Hense [1, Theorem 1 and Lemmas 4–6] determines $M_a$ and constructs the phase used below. We derive the estimates we need in Sections 2 and 3, extending the phase comparison to signed measures. Helfgott [2] asks a related question for densities on the whole line, with a penalty on the absolute first moment and an integral above a positive cutoff. In (1) the mean fixes the scale on a half-line, and the band starts at zero.

The derivative of the monotone majorant of Carneiro and Littmann [3, Theorem 1] supplies a signed kernel. Section 3 expresses its Fourier transform in terms of an orthogonal projection. The resulting bound by one allows us to test a modulus with this kernel.

Dytso, Yagli, Poor, and Shamai (Shitz) [4, Theorem 1] relate the number of mass points for a peak-constrained Gaussian channel to zeros of an output-density level set. Li [5, Section III] uses stationarity at interior contacts in a heat-flow analysis of that channel. Barletta and Dytso [6, Theorems 1 and 2] study the smallest support that attains a prescribed accuracy in capacity. In our problem the spatial domain is unbounded. Once we localize all contacts, the frequency cutoff gives derivative bounds for counting them. For the lower count, (3) controls every law in a cost sublevel, including laws with a continuous part.

A supporting line for the mean constraint links the two questions. In Sections 4–6 its slope determines the terminal modulus and enters the identity for the mass at zero. In Sections 7 and 8 the same slope, divided by the bandwidth, gives the derivative that we integrate and sample.

## 2. A phase for the full band

A density $p$ on $(0,1)$ gives a decreasing function by averaging the interval indicators $\mathbf 1_{0<x<y}$ against $p(y)dy$. For $t>0$ the Fourier transform of this average is $i(1-\widehat p(t))/t$. To find a phase that tests every competing law, we follow Hense [1, Lemmas 4 and 5] and choose $p$ by minimizing an integral involving $1-\widehat p$. The signed test in Section 3 requires control of the inverse transform on both sides of the interval. We use the conventions

$$
\widehat u(t)=\int_{\mathbb R}e^{itx}u(x)dx,\qquad
Y^\vee(x)=\int_{\mathbb R}e^{-itx}Y(t)d\lambda(t),
\qquad d\lambda(t)=\frac{dt}{2\pi}.
$$

We use the same forward convention for finite measures and the $L^2$ extensions of both maps. All functions defined on $(0,1)$ are extended by zero unless specified otherwise.

### 2.1. A one-sided correction

Let $p\ge0$ belong to $L^2(0,1)$, with $\int p\le1$. Put

$$
\begin{gathered}
P=\widehat p,\quad B=1-P,\quad \omega=B/|B|,\quad
W=1-\omega-i\mathrm{Im}P,\\
R=W^\vee,\quad H=(1-\omega)^\vee,\quad
A=\int (|B|-\mathrm{Re}B)d\lambda,\quad
h=\int H p .
\end{gathered}
\tag{9}
$$

Take $\omega=1$ at $B=0$. Since $|\omega-B|=\bigl|1-|B|\bigr|\le |P|$, we have $|1-\omega|\le2|P|$. Also

$$
\begin{aligned}
2(|B|-\mathrm{Re}B)&=|P|^2-(|B|-1)^2,\\
2\mathrm{Re}W&=|1-\omega|^2,\qquad
\mathrm{Im}W=(|B|-1)\mathrm{Im}\omega .
\end{aligned}
$$

Thus $|W|\le4|P|^2$, $R$ is real and continuous, and $H$ is real with
$H(x)=(p(x)-p(-x))/2+R(x)$ almost everywhere. Plancherel gives

$$
h=\int\mathrm{Re}\bigl((1-\omega)\overline P\bigr)d\lambda=A+R(0).
\tag{10}
$$

To see the last equality, expand $\mathrm{Re}((1-\omega)\overline P)=|B|-\mathrm{Re}B+1-\mathrm{Re}\omega$ and use $\mathrm{Re}W=1-\mathrm{Re}\omega$. We need the estimates

$$
\frac14\lVert p\rVert_2^2\le A\le\frac12\lVert p\rVert_2^2,\qquad
R(x)\le h-A/10\quad(x\in\mathbb R).
\tag{11}
$$

The upper bound for $A$ follows from the first square identity. To prove the other bounds, first suppose $\int p=\alpha<1$. Set

$$
w=\sqrt{1-P},\quad z=1-w,\quad N=|z|^2,\quad
\rho=|w|,\quad \kappa=\frac{\mathrm{Re}w}{\rho},\quad
b=\mathrm{Re}(z^2/w).
$$

The root has positive real part, $0<\rho\le\sqrt2$ and $1/\sqrt2\le\kappa\le1$. The binomial series $z=P/2+P^2/8+\cdots$ has positive coefficients, with coefficient of $P^j$ equal to $\binom{2j}{j}/(4^j(2j-1))$ for $j\ge1$. The expansion $1/w=\sum_{\ell\ge0}z^\ell$ also has nonnegative coefficients. For total degree $j\ge2$,

$$
\int |P|^j d\lambda\le\alpha^{j-2}\lVert p\rVert_2^2.
$$

The products used below start in degree two and converge absolutely in $L^1(d\lambda)$. Indeed their scalar majorants converge at $\alpha<1$, and the case $\alpha=0$ is trivial. Each monomial in $P,\overline P$ of degree at least two inverts to a continuous nonnegative convolution of copies of $p$ and its reflection. The first two factors are in $L^2$, and the remaining factors are in $L^1$. A pure power of $P$ of degree at least two has inverse zero on the negative half-line, hence also at zero by continuity.

We may therefore increase $R$ by adding the inverse of a reflected series with positive coefficients. We choose the series to simplify the remaining multiplier. Substitution of $P=2z-z^2$ and $\omega=w/\overline w$ yields

$$
\begin{aligned}
L_0&=z^2/2+z^2/w,&
Y&=W+\overline{L_0}=z^2/2+N/\overline w,\\
|B|-\mathrm{Re}B&=N-\mathrm{Re}(z^2),\\
\mathrm{Re}\bigl((1-\omega)\overline P\bigr)
&=N(1+\kappa/\rho)-\mathrm{Re}(z^2)-b .
\end{aligned}
\tag{12}
$$

The correction $\overline{L_0}$ has nonnegative inverse, so $R\le Y^\vee$ everywhere. The pure terms $z^2$ and $z^2/w$ integrate to zero by inversion at the origin. Hence $A=\int N d\lambda$ and $h=\int N(1+\kappa/\rho)d\lambda$. In the inverse of $N=z\overline z$ at zero, the first term $|P|^2/4$ already gives the lower bound in (11).

Estimating the two summands of $Y$ separately would lose the cancellation in their cross term. We claim

$$
|Y|\le N(9/10+\kappa/\rho)+b/2 .
\tag{13}
$$

Indeed $|Y|^2=N^2/\rho^2+N^2/4+Nb$ and $\rho b=N\kappa-2\rho(1-\kappa^2)$, the latter by expanding $z^2/w=w+1/w-2$. When $N>0$, expanding $(\rho|Y|-N)^2\ge0$ gives $|Y|\le N(1/\rho+\rho/8)+\rho b/2$. Therefore

$$
|Y|-N\kappa/\rho-b/2
\le N\left(\frac{1-3\kappa/2}{\rho}+\frac{\kappa}{2}+\frac{\rho}{8}\right)
 +(1-\rho)(1-\kappa^2).
$$

For $\rho\ge1$ this is at most $3N/4$, since $1-3\kappa/2\le0$ and $\rho\le2$. For $\rho\le1$ use $1-\kappa^2\le N=1-\kappa^2+(\rho-\kappa)^2$. The remaining coefficient of $\kappa$ is negative. Substituting $\kappa\ge12/17$ gives the bound

$$
N\left(1+\frac6{17}-\frac1{17\rho}-\frac{7\rho}8\right)\le 9N/10
$$

by the arithmetic-geometric mean inequality, since $2\sqrt{7/136}>1/10+6/17$. At $N=0$ both sides of (13) vanish. Upon integration the term $b/2$ disappears and $R(x)\le\int|Y|d\lambda\le h-A/10$.

For mass one apply (11) to $\alpha p$ and let $\alpha$ increase to one. At any nonzero frequency $|P(t)|<1$. Equality would require $e^{itx}$ to have constant argument almost surely, concentrating a density on a countable set. The integrands for $A,h$ and the multiplier $W$ are dominated by $4|P|^2$. Dominated convergence proves (11), with uniform convergence of the inverse corrections $R$. This passage uses no bound for $1/w$ at zero.

### 2.2. The interval of equality

Now minimize $A$ over the nonnegative $L^2(0,1)$ densities of mass one. The constant density has finite cost by (11). By (11) a minimizing sequence has a weakly convergent subsequence in $L^2$. Its limit belongs to the same closed convex set. Testing weak convergence against sines and cosines gives pointwise convergence of the transforms. Fatou's lemma applied to the nonnegative integrand in (9) gives a minimizer $p$.

For any other such density $p_1$, write $V=\widehat{p_1-p}$. Along the segment from $p$ to $p_1$ the integrand in $A$ is absolutely continuous. Its derivative at the starting point, away from $B=0$, is $\mathrm{Re}((1-\omega)\overline V)$. The same formula at intermediate points bounds the difference quotients by $2(|P|+|V|)|V|$, an integrable function. Thus $\int H p_1\ge\int H p=h$. Taking normalized indicators of positive-measure subsets gives $H\ge h$ almost everywhere on $(0,1)$. There $H=p/2+R$, so $p\ge A/5\ge1/20$ by (11) and Cauchy–Schwarz. The equality $\int(H-h)p=0$ now forces

$$
H=h\quad\text{a.e. on }(0,1),\qquad
H\le h-A/10\quad\text{a.e. outside }(0,1).
\tag{14}
$$

For the second assertion use $H=R-p(-x)/2$ off the interval. The reflected term can only lower $H$ to the left of zero. By (10) and Plancherel,

$$
h^2\le\int H^2=\int |1-\omega|^2d\lambda
=2R(0)=2(h-A).
$$

In particular $h\le2$ and $\lVert p\rVert_2^2\le4A\le 2$. The estimates below need only $\lVert p\rVert_2^2\le4$.

## 3. From the full optimum to a compact test

### 3.1. A comparison by differences of tails

Fix the minimizing $p$ of Section 2. Set

$$
d=\int_0^1 xp(x)dx,\qquad
f(x)=\frac1d\int_x^1p(y)dy\quad(0<x<1),\qquad
m=\frac1{2d}\int_0^1x^2p(x)dx.
$$

Fubini gives $\int f=1$ and $\int xf=m$. Denote this law by $\mu$. Integrating $e^{itx}$ from $0$ to $y$ before integrating against $p(y)$ gives, for $t>0$,

$$
\Phi(t)=\widehat f(t)=\frac{i(1-P(t))}{d\cdot t},\qquad
q_{\ast}(t)=-i\overline{\omega(t)},\qquad q_{\ast}(t)\Phi(t)=|\Phi(t)|.
\tag{15}
$$

In particular $J(\mu)$ is finite and $|q_{\ast}(t)-1|\le2|\Phi(t)-1|\le2mt$.

We extend the comparison in Hense [1, Lemma 6] to signed tests. Let $\beta$ be a real finite measure, possibly signed, with mass one, $\int |y|d|\beta|(y)<\infty$ and $\int_1^\infty|\widehat\beta(t)|dt/t<\infty$. Write $b_\beta=\int y d\beta(y)$ and $S_\beta(x)=\beta((x,\infty))$. Suppose

$$
S_\beta(x)\ge1\quad(x<0),\qquad
S_\beta(x)\ge0\quad(x>1).
$$

These inequalities hold for every probability on the nonnegative half-line. For $u=S_\beta-S_\mu$ and $U=\widehat u$, we have

$$
\int u=b_\beta-m,\qquad itU(t)=\widehat\beta(t)-\Phi(t).
\tag{16}
$$

Indeed $u(x)$ is the integral of $\mathbf 1_{x<y}-\mathbf 1_{x<0}$ against $\beta-\mu$ in $y$. For fixed $y$ the difference of indicators has absolute integral $|y|$, integral $y$ and transform $(e^{ity}-1)/(it)$ for $t\ne0$. Fubini proves (16). The function $u$ is bounded and integrable, hence in $L^2$. The transform $U$ is bounded near zero and integrable at infinity by (16) and the two tail estimates. Fourier inversion therefore gives a continuous representative of $u$. Its values off $(0,1)$ are nonnegative by the tail conditions and continuity, in particular at zero.

For $t>0$ the difference $q_{\ast}(t)\widehat\beta(t)-|\Phi(t)|$ is $t\overline{\omega(t)}U(t)$. Write $\overline\omega U=U-\overline{(1-\omega)}U$. By conjugate symmetry we can integrate the real parts over the whole line and divide by two. Inversion at zero and Plancherel give

$$
\begin{aligned}
\int_0^\infty\mathrm{Re}(\overline\omega U)dt
&=\pi u(0)-\pi\int H u\\
&=\pi u(0)-\pi h(b_\beta-m)+\pi\int(h-H)u\\
&\ge-\pi h(b_\beta-m).
\end{aligned}
$$

The last integral is nonnegative by (14). Thus

$$
\int_0^\infty
\frac{\mathrm{Re}(q_{\ast}(t)\widehat\beta(t))-\mathbf 1_{t\le1}}t dt
\ge J(\mu)-\pi h(b_\beta-m).
\tag{17}
$$

For probabilities the left side is at most $J(\beta)$. Infinite-cost probabilities satisfy the resulting lower bound automatically.

Let $\mathcal D_s\nu$ denote the law of $sX$ for $X$ of law $\nu$ and $s>0$. Changing variables in the full integral gives $J(\mathcal D_s\nu)=J(\nu)-\log s$, since the indicator now ends at $s$. Apply (17) to $\mathcal D_s\mu$. The function $\pi hm(s-1)-\log s$ is nonnegative and vanishes at one. Its derivative there gives the first identity below, and $h\le2$ gives the bound on $m$.

$$
\pi hm=1,\qquad m\ge1/8.
\tag{18}
$$

At mean $m$, (17) proves optimality of $\mu$. Dilation by $a/m$ is a bijection of feasible classes, so the infimum at every $a>0$ is finite and attained, with $J(\mu)=J_{\ast}-\log m$ and $M_a=J_{\ast}-\log a$.

For later use put $\mu_{\ast}=\mathcal D_{1/m}\mu$ and $P_1(t)=P(t/m)$. Equations (15) and (18) and the bounds of Section 2 give

$$
\frac{d\cdot t}{m}\phi_{\mu_{\ast}}(t)=i(1-P_1(t)),\qquad
\int_{\mathbb R}|P_1(t)|^2dt=2\pi m\lVert p\rVert_2^2\le32.
\tag{19}
$$

We used $d,m\le1$ and $\lVert p\rVert_2^2\le4$.

### 3.2. A signed kernel of bandwidth one

To restrict (17) to a band we need a density whose transform has bounded support and modulus at most one. Take $u(x)=\sin(\pi x)$ and $v(x)=\cos(\pi x)$ on $(0,1)$, zero elsewhere. The functions $\sqrt2u,\sqrt2v$ are orthonormal. The endpoint values of the sine give $\pi\widehat v(y)=-iy\widehat u(y)$ by integration by parts. Put

$$
b_0(y)=|\widehat u(y)|^2/\pi,\qquad
k_1(y)=\frac{y}{\pi}b_0(y-\pi).
$$

The even function $b_0$ has mass $2\int u^2=1$ and second moment $2\pi^2\int v^2=\pi^2$. Expanding $y=(y-\pi)+\pi$ shows that $k_1$ has mass one and first moment $2\pi$. Since $yk_1(y)\ge0$, also $\int |y||k_1(y)|dy=2\pi$.

For real $L^2$ functions, Plancherel expresses the overlap with a translate as

$$
C_{fg}(t)=2\int f(x)g(x+t)dx
=\frac{1}{\pi}\int e^{ity}\widehat f(y)\overline{\widehat g(y)}dy.
$$

Replacing $y$ by $y+\pi$ in the integral for $\widehat k_1$ leaves the factor $1+y/\pi$ multiplying $b_0(y)$. The constant part gives $C_{uu}$, and $y\widehat u(y)/\pi=i\widehat v(y)$ gives the other term. Hence

$$
\widehat k_1(t)=e^{i\pi t}\bigl(C_{uu}(t)+i C_{vu}(t)\bigr).
\tag{20}
$$

Both overlaps vanish for $|t|\ge1$. They are the two coordinates of $\sqrt2u(\cdot+t)$ along our orthonormal pair. Bessel's inequality gives $|\widehat k_1|\le1$, despite the negative part of $k_1$.

Direct integration gives $\widehat u(y)=\pi(1+e^{iy})/(\pi^2-y^2)$, with the limiting values at $y=\pm\pi$. In (20), integration over $0<x<1-t$ for $0\le t\le1$ gives $C_{uu}=(1-t)\cos(\pi t)+\sin(\pi t)/\pi$ and $C_{vu}=(1-t)\sin(\pi t)$. Consequently

$$
\begin{aligned}
k_1(y)&=\frac{4\sin^2(y/2)}{y(2\pi-y)^2},\\
\widehat k_1(t)&=e^{i\pi t}\left((1-t)e^{i\pi t}+\frac{\sin(\pi t)}{\pi}\right)
\quad(0\le t\le1).
\end{aligned}
\tag{21}
$$

Use the limits $k_1(0)=0$ and $k_1(2\pi)=1/(2\pi)$. In the notation of Carneiro and Littmann [3, equation (1.2)], the derivative of their majorant is $M'(s)=-2\sin^2(\pi s)/(\pi^2s(s+1)^2)$. Substitution gives $k_1(y)=M'(-y/(2\pi))/(4\pi)$. The projection in (20) explains why the sign change visible in Figure 1 is compatible with contractivity.

![Signed spatial kernel and its Fourier multiplier](figures/signed-cutoff.png)

*Figure 1. The scaled kernel $`2\pi k_1(2\pi s)`$ on $`-2\le s\le3`$ has a negative part for $`s<0`$. The right panel shows the modulus and real part of $`\widehat k_1(t)`$ for $`0\le t\le1.25`$. The curves evaluate (21) with steps $`0.002`$ in $`s`$ and $`0.001`$ in $`t`$. The Lean proof of contractivity and the cutoff uses (20).*

### 3.3. An affine lower bound

For $U>0$ take $k_U(y)=U k_1(Uy)$. It has mass one and its signed and absolute first moments both equal $2\pi/U$. Its Fourier transform is supported on $[-U,U]$ and bounded in modulus by one. In particular $|\widehat k_U(t)-1|\le2\pi|t|/U$. The tail of $k_U$ is at least one to the left of zero, because the omitted part there is nonpositive. To the right it is nonnegative. Every translate by a nonnegative amount therefore meets both exterior conditions of (17).

Given $b,T>0$, set $\sigma=b/m$ and

$$
Q_{b,T}(t)=q_{\ast}(\sigma t)\widehat k_{\sigma T}(\sigma t),\qquad t>0 .
$$

This function vanishes for $t\ge T$, has modulus at most one and satisfies $|Q_{b,T}(t)-1|\le(2b+2\pi/T)t$. Apply (17) to the density $k_{\sigma T}(\cdot-x/\sigma)$, where $x\ge0$. Its mean is $(x+2\pi/T)/\sigma$ and its transform vanishes above $\sigma T$. Under the change of frequency $s=\sigma t$, the indicator in (17) becomes $\mathbf 1_{t\le1/\sigma}$. Replacing it by $\mathbf 1_{t\le1}$ subtracts $\log\sigma$. By (18) the resulting bound is

$$
\begin{aligned}
\int_0^\infty\frac{\mathrm{Re}(Q_{b,T}(t)e^{itx})-\mathbf 1_{t\le1}}t dt
&\ge J(\mu)+1-\frac{x+2\pi/T}{\sigma m}-\log\sigma\\
&=J_{\ast}-\log b+1-\frac{x+2\pi/T}{b}.
\end{aligned}
\tag{22}
$$

When $T\ge1$ the integral ends at $T$. Averaging in $x$ against any $\nu\in\mathcal P_a$ is justified by the preceding bound near zero and the finite mean. Since $\mathrm{Re}(Q_{b,T}\phi_\nu)\le|\phi_\nu|$, the choice $b=a+2\pi/T$ gives

$$
J_T(\nu)\ge J_{\ast}-\log(a+2\pi/T)\qquad(T\ge1,\quad a\ge0).
\tag{23}
$$

For $a>0$ the full minimizer gives $V_a(T)\le J_{\ast}-\log a$ on the same range. We will apply (23) at bandwidth one to handle all positive cutoffs.

## 4. The price of the first moment

### 4.1. Attainment and scaling

We first relax equality in the mean constraint. Consider the family of laws on $[0,\infty)$ with mean at most one. It is tight since the mass above $R>0$ is at most $1/R$. It is weakly closed by testing against $\min(x,R)$ and then letting $R$ tend to infinity. Thus it is weakly compact by Prokhorov's theorem. For weakly convergent laws the characteristic functions converge pointwise. On this set the absolute value of the integrand in (1) is bounded by one, using the first moment up to frequency one and $1/t$ thereafter. Dominated convergence gives a minimum on the compact set. If the resulting law has mean $b\le1$, translating it to the right by $1-b$ restores mean one and preserves the modulus.

Subtract the cost of the atom at zero and put

$$
\ell(T)=J_T(\delta_0)=\log\max(1,T),\qquad
A_\nu(T)=J_T(\nu)-\ell(T)=\int_0^T\frac{|\phi_\nu(t)|-1}{t}dt.
$$

The change of variables $u=st$ gives $A_{\mathcal D_s\nu}(T)=A_\nu(sT)$. Thus $\mathcal D_{1/a}$ reduces the minimization over $\mathcal P_a$ to mean one at bandwidth $aT$. It also preserves differences of costs. In particular every $V_a(T)$ is attained. Define $F(T)=V_1(T)-\ell(T)$ and $F(0)=0$. Then

$$
V_a(T)=\ell(T)+F(aT),\qquad
-T\le F(T)\le0,\qquad
J_{\ast}-\log(T+2\pi)\le F(T)\le J_{\ast}-\log T.
\tag{24}
$$

The bound $|\phi_\nu(t)-1|\le t$ at mean one gives the middle pair. For the last pair, apply (23) and the upper bound following it to $F(T)=V_T(1)$.

### 4.2. A supporting line

Fix $T>0$, set $V=V_1(T)$ and $c=\min(1,T)$. We call $L$ a price for the mean constraint if the line of slope $-L$ through $(1,V)$ lies below all attainable costs, that is, if

$$
V\le J_T(\eta)+L(b-1)
\quad\text{for all } b\ge0,\quad \eta\in\mathcal P_b.
\tag{25}
$$

For $b>1$ and $0\le b'<1$ mix $\eta\in\mathcal P_b$ with $\eta'\in\mathcal P_{b'}$, using weight $(1-b')/(b-b')$ on $\eta$. The mixture has mean one. Convexity of the modulus implies

$$
\frac{V-J_T(\eta)}{b-1}
\le\frac{J_T(\eta')-V}{1-b'}.
$$

Taking $\eta'=\delta_0$ bounds the left side uniformly. Its supremum over $b,\eta$ therefore gives a finite $L$ satisfying (25).

Choose $b=3(T+2\pi)/T$ and use a minimizer of the full cost at mean $b$. After dilation by $T$ its cost at bandwidth one is at most $J_{\ast}-\log(Tb)$. The corresponding optimum for mean $T$ is at least $J_{\ast}-\log(T+2\pi)$. Subtracting these costs cancels the scale correction. Consequently $L(b-1)\ge\log 3>1$, so

$$
L\ge\frac{T}{2T+6\pi}\ge\frac{c}{21},\qquad
L\ge\frac17\quad(T\ge4).
\tag{26}
$$

Indeed $2T+6\pi\le21\max(1,T)$, and for $T\ge4$ we have $2+6\pi/T<7$, using $\pi<22/7$.

If $\nu$ is any minimizer at mean one, test (25) on $\mathcal D_s\nu$. The function $A_\nu(sT)+L(s-1)$ has its minimum at $s=1$. The integrand defining $A_\nu$ is continuous at $T$. Differentiation at $s=1$ gives

$$
L=1-|\phi_\nu(T)|,\qquad c/21\le L\le c .
\tag{27}
$$

The upper bound uses $0\le|\phi_\nu(T)|\le1$ and $|\phi_\nu(T)-1|\le T$. Thus the price and the terminal modulus are each determined by $T$. Scaling proves the assertion $r_a(t)=r(at)$ in Theorem 2.

### 4.3. A preliminary radius and a zero estimate

To take the phase of a minimizing law $\nu$, we first rule out a set of zeros of positive measure. A preliminary bound on the support suffices. Take $\delta=c/160$, $B_0=2T/\delta^2$ and move all mass above $B_0$ to zero. Write $b_0=\int_{x>B_0}x d\nu(x)$ for the mean saved. Up to frequency $\delta$, the change in the modulus divided by $t$ is at most $b_0$ by the chord inequality. From $\delta$ to $T$ it is at most $2b_0/(B_0\delta)$ since the moved mass is at most $b_0/B_0$. The cost increase is therefore at most $2\delta b_0$. By (25) it is at least $Lb_0$. Since $2\delta<L$, we get $b_0=0$.

We record the elementary zero estimate used twice below. If a smooth real function $g$ on $[0,X]$ has $j\ge1$ distinct zeros there and $g^{(j)}\le K$ with $K\ge0$, then for each $y$ from the last listed zero to $X$,

$$
g(y)\le K y^j/j!.
\tag{28}
$$

For $j=1$ integrate from the zero. Otherwise choose a zero of $g'$ in each open gap by Rolle's theorem. The induction hypothesis bounds $g'(s)$ by $Ks^{j-1}/(j-1)!$ for all $s$ beyond the last listed zero of $g$. Integrating from that zero proves (28).

For $g(x)=\mathrm{Re}\phi_\nu(T-x)$ on $[0,T]$ we have $g(T)=1$ and $|g^{(j)}|\le B_0^j$ by differentiation under the integral. Infinitely many zeros would give $1\le(B_0T)^j/j!$ for every $j$, which is impossible. In particular $\phi_\nu$ has only finitely many zeros in the band.

### 4.4. One contact set for all minimizers

Fix one minimizer $\nu$. For $0<t\le T$ let $q(t)=\overline{\phi_\nu(t)}/|\phi_\nu(t)|$ where the denominator is positive and let $q(t)=1$ at zeros. For a measurable test $q$ of modulus one on the band with $|q(t)-1|=O(t)$ at zero, define

$$
H_q(x)=\int_0^T\frac{\mathrm{Re}(q(t)e^{itx})-\mathbf 1_{t\le1}}t dt,\qquad
G(x)=H_q(x)+L(x-1)-V.
\tag{29}
$$

Our chosen $q$ satisfies $|q(t)-1|\le2t$. We claim $G(x)\ge0$ for every $x\ge0$. Fix $x$ and let $q_w$ be the corresponding phase of $\nu_w=(1-w)\nu+w\delta_x$ for $0<w<1$. Then $|q_w(t)-1|\le2(1+x)t$. Fubini and (25) give

$$
\begin{aligned}
V&\le J_T(\nu_w)+wL(x-1)\\
 &=(1-w)\int H_{q_w}d\nu+wH_{q_w}(x)+wL(x-1)\\
 &\le(1-w)V+wH_{q_w}(x)+wL(x-1).
\end{aligned}
$$

The integral against $\nu$ is at most $V$ because $\mathrm{Re}(q_w\phi_\nu)\le|\phi_\nu|$. Divide by $w$ after cancellation. As $w$ decreases to zero the phases converge except possibly at the finitely many zeros of $\phi_\nu$. For fixed $x$ the integrand below one is bounded by $2(1+x)+x$. Dominated convergence proves the claim.

For every $\eta\in\mathcal P_b$ we now have the identity

$$
J_T(\eta)+L(b-1)-V
=\int G d\eta+
\int_0^T\frac{|\phi_\eta(t)|-\mathrm{Re}(q(t)\phi_\eta(t))}{t}dt.
\tag{30}
$$

Fubini is justified since the integrand of $H_q$ is bounded near zero by $2+|x|$. Both terms on the right are nonnegative. Call a nonnegative zero of $G$ a contact. Since $G$ is continuous, the contacts contain the support of every mean-one minimizer. For every such minimizer $\eta$, the number $q(t)\phi_\eta(t)$ is real and nonnegative almost everywhere on the band.

Differentiating (29) gives $H_q'(x)=\int_0^T\mathrm{Re}(iq(t)e^{itx})dt$ and $|H_q'|\le T$. Since $\mathrm{Re}(iq\phi_\eta)=0$ almost everywhere, Fubini gives $\int H_q'd\eta=0$. Each positive zero of $G$ is stationary. Thus only the atom at zero can contribute to $\int G'd\eta=L$, giving

$$
\eta(\lbrace0\rbrace)\bigl(H_q'(0)+L\bigr)=L,\qquad
\eta(\lbrace0\rbrace)\ge\frac{L}{T+L}\ge\frac1{1+21\max(1,T)}.
\tag{31}
$$

Since $L>0$, all minimizers have the same positive mass at zero. Thus $G(0)=0$.

## 5. Locating and counting the contacts

At large $T$ the preliminary radius $B_0$ of Section 4 grows proportionally to $T$. Counting zeros on that whole interval would cost a second factor of $T$. We obtain a fixed radius for $T\ge1$ by comparing $q$ with the constant $-i$ and integrating the resulting sine term with its sign.

### 5.1. Distance to a constant phase

By (29) and $G(0)=0$,

$$
G(x)=Lx-\int_0^T f_x(t)dt,\qquad
f_x(t)=\frac{\mathrm{Re}(q(t)(1-e^{itx}))}{t}.
\tag{32}
$$

For $x\ge0$ we have $f_x(t)\le\min(x,2/t)$. Take $U=\min(T,4)$, so $c\le U\le4c$. Splitting at $c/128$ gives

$$
\int_0^U f_x(t)dt
\le\frac{cx}{128}+2\log(128U/c)
\le\frac{cx}{128}+18 .
\tag{33}
$$

Suppose now that $T\ge4$. For $z(t)=\phi_{\mu_{\ast}}(t)$ put $e(t)=(|z(t)|-\mathrm{Re}(q(t)z(t)))/t$. From (30), (23) and $J_T(\mu_{\ast})\le J_{\ast}$ we obtain

$$
0\le\int_0^T e(t)dt\le J_T(\mu_{\ast})-V
\le\log(1+2\pi/T)\le8/T.
$$

Rescale $z$ as in (19). Then $w=(d\cdot t/m)z(t)$ satisfies $|w-i|=|P_1(t)|$. Suppressing the argument $t$, we have

$$
\begin{aligned}
|qw-1|^2
&=(|w|-1)^2+2(|w|-\mathrm{Re}(qw))\\
&\le |P_1|^2+2(d\cdot t/m)t e
\le |P_1|^2+t^2(4/T+Te)^2.
\end{aligned}
$$

Indeed $d/m\le8$ and $(4/T+Te)^2\ge16e$. Since $|q+i|=|qi-1|\le|w-i|+|qw-1|$, we can estimate the phase without dividing by the transform. For $4\le t\le T$,

$$
\frac{|q+i|}{t}
\le\frac{2|P_1|}{t}+\frac4T+Te
\le\frac{|P_1|^2}{4}+\frac4{t^2}+\frac4T+Te .
$$

By (19) the integral of the first term is at most $8$. The next two contribute at most $1$ and $4$, and $T\int_4^T e\le8$. Hence

$$
\int_4^T\frac{|q(t)+i|}{t}dt\le21.
\tag{34}
$$

The contribution of $-i$ to $f_x(t)$ is $-\sin(tx)/t$. For $x\ge1$,

$$
\frac{d}{dt}\frac{1-\cos(tx)}{tx}
=\frac{\sin(tx)}t-\frac{1-\cos(tx)}{t^2x}
\le\frac{\sin(tx)}t.
$$

The quotient $(1-\cos(tx))/(tx)$ is nonnegative and at most $2/(4x)\le2$ at $t=4$. Thus $\int_4^T\sin(tx)dt/t\ge-2$. Since $|1-e^{itx}|\le2$, (34) now gives $\int_4^T f_x(t)dt\le44$.

For $T\le4$ use (26) and (33). For $T\ge4$ use also the last estimate and $L\ge1/7$. At $x\ge X=512/c$ the two lower bounds for $G(x)$ are, respectively,

$$
512(1/21-1/128)-18>1,\qquad
512(1/7-1/128)-62>1 .
\tag{35}
$$

All nonnegative contacts therefore lie in $[0,X)$.

### 5.2. The stationary zeros

Differentiating the exponential in (29) gives the bound $|G^{(j)}(x)|\le\int_0^T t^{j-1}dt=T^j/j\le T^j$ for $j\ge2$. Choose any $n\ge2$ distinct contacts including zero. The $n-1$ positive contacts are zeros of $G'$. Rolle's theorem gives another $n-1$ zeros of $G'$ in disjoint gaps between consecutive listed contacts. These are distinct from the first group. Apply (28) to $G'$ with $j=2n-2$ and $K=T^{2n-1}$. Integrate the resulting bound from the last contact to $X$. By (35),

$$
1\le G(X)\le \frac{(TX)^{2n-1}}{(2n-1)!}.
\tag{36}
$$

For $k=2n-1$, the exponential series gives $k^k/k!\le e^k$. Hence $1\le(eTX/k)^k$, or $k\le eTX$. Since $TX=512\max(1,T)$ and $256e<696$, we get $n\le1+696\max(1,T)$. The numerical inequality follows, for example, from $e\le\sum_{j=0}^6 1/j!+8/(7\cdot7!)<87/32$, bounding the remaining terms by a geometric series. The count also holds for a singleton. The bound applies to every finite selection containing zero, so the entire nonnegative zero set of $G$ is finite.

Return to mean $a$ by applying this construction at bandwidth $aT$ and multiplying every contact by $a$. The resulting set $E_{a,T}$ has the upper bound in (2), and its points are strictly below $512a/\min(1,aT)$. Equation (31) transfers unchanged at the origin. Positive mean rules out a law supported on the origin alone.

## 6. Concentration near the minimum

To obtain a lower bound on the number of atoms, we bound the mass of each atom by a triangular Fourier average. Using $|\phi_{\mu_{\ast}}|$ in this average would lose a logarithm. Indeed (19) and the Riemann–Lebesgue lemma give $t|\phi_{\mu_{\ast}}(t)|\to m/d$. The leading term of $\phi_{\mu_{\ast}}$ is purely imaginary. We exploit this fact by averaging the absolute value of the real part, and show that the estimate persists for near minimizers.

### 6.1. A test and its translate

Work at mean one with $T\ge1$. Write $z(t)=\phi_\eta(t)$ for $\eta\in\mathcal P_1$ satisfying $J_T(\eta)\le V_1(T)+\epsilon/T\le J_{\ast}+\epsilon/T$. Take $Q=Q_{1,T}$ of Section 3 and $\xi=e^{i\pi t/T}$. Define

$$
d_j(t)=\frac{|z(t)|-\mathrm{Re}(\xi^jQ(t)z(t))}{t}\quad(j=0,1),
\qquad H_T(t)=T(d_0(t)+d_1(t)).
$$

Both losses are nonnegative. For $j=0$ average (22) against $\eta$, and for $j=1$ against its translate by $\pi/T$. The means are $1+j\pi/T$, so the affine bounds are $J_{\ast}-(2+j)\pi/T$. Consequently

$$
\int_0^T H_T(t)dt\le5\pi+2\epsilon .
\tag{37}
$$

Fix $0<t\le T$ and abbreviate $u=t/T$ and $H=H_T(t)$. Concavity of sine on $[0,\pi/2]$ gives $|\xi-1|=2\sin(\pi u/2)\ge2u$. Since $|\xi-1|^2+|\xi+1|^2=4$ and $|Q|\le1$,

$$
uH=2|z|-\mathrm{Re}((1+\xi)Qz)
\ge(2-|1+\xi|)|z|\ge u^2|z|.
$$

In particular $u|z|\le H$. Also

$$
|\mathrm{Im}(Qz)|^2
\le (|z|-\mathrm{Re}(Qz))(|z|+\mathrm{Re}(Qz))
\le 2uH|z|\le2H^2.
$$

The first moment of the signed kernel yields
$|\widehat k_{T/m}(t/m)-1|\le2\pi u$. By the phase bound following (9) and the definition in (15), $|q_{\ast}(t/m)+i|\le2|P_1(t)|$. Combining these gives $|Q+i|\le2\pi u+2|P_1|$. It follows that

$$
\begin{aligned}
|\mathrm{Re}z|
&\le|\mathrm{Im}(Qz)|+|Q+i||z|\\
&\le(3/2+2\pi)H+2|P_1||z|\\
&\le8H+4|P_1|^2+|z|^2/4 .
\end{aligned}
$$

Multiply by four. The identity $|z|^2=2(\mathrm{Re}z)^2-\mathrm{Re}(z^2)$ and $|\mathrm{Re}z|\le1$ give

$$
2|\mathrm{Re}z|+\mathrm{Re}(z^2)\le32H_T(t)+16|P_1(t)|^2 .
\tag{38}
$$

The term $\mathrm{Re}(z^2)$ can be negative at a single frequency. We choose a weight for which its integral is nonnegative.

### 6.2. A positive cosine transform

Let $w(t)=1-t/T$ on $[0,T]$. Integrating once by parts gives

$$
K(y)=\int_0^T w(t)\cos(ty)dt
=\frac{1-\cos(Ty)}{Ty^2}\quad(y\ne0),\qquad K(0)=T/2.
$$

In particular $K\ge0$. If $|y|\le1/T$, the inequality $1-\cos s\ge s^2/2-s^4/24$ for $|s|\le1$ gives $K(y)\ge T/4$. The sum of two independent variables with law $\eta$ has characteristic function $z^2$. Hence

$$
\int_0^T w(t)\mathrm{Re}(z(t)^2)dt
=\iint K(x+y)d\eta(x)d\eta(y)\ge0 .
$$

Multiply (38) by $w$ and integrate. Since $0\le w\le1$, (19) and (37) yield

$$
2\int_0^T w(t)|\mathrm{Re}z(t)|dt
\le32(5\pi+2\epsilon)+16\cdot32\le1024+64\epsilon .
\tag{39}
$$

For every real $x$ the product formula for cosine yields

$$
\int\bigl(K(y-x)+K(y+x)\bigr)d\eta(y)
=2\int_0^T w(t)\cos(tx)\mathrm{Re}z(t)dt .
$$

The right side is bounded above by (39). On the left retain only $K(y-x)$, first at $y=x$ and then on $|y-x|\le1/T$. The lower bounds $T/2$ and $T/4$, respectively, now give (3) at mean one when $T\ge1$.

For $aT\ge1$ divide all locations by $a$. Costs relative to their minima are preserved at the new cutoff $aT$, and the interval radius becomes $1/(aT)$. For $aT\le1$ both bounds in (3) follow from total mass one. An optimal law has finite support by Section 5. Summing the atom bound at $\epsilon=0$ over its support gives at least $D/2048$ points. This completes the proof of Theorem 1.

## 7. The derivative of the minimum

### 7.1. A fixed trial and a moving optimum

At mean one, let $\nu_T$ minimize the cost at $T$. Test (25) on $\mathcal D_{U/T}\nu_U$ with $U>0$. Its relative cost at $T$ equals $F(U)$. Using $\nu_T$ as a trial at $U$ supplies the upper bound, so

$$
F(T)+(U-T)\frac{r(T)-1}{T}
\le F(U)\le A_{\nu_T}(U).
\tag{40}
$$

The line on the left and the trial on the right agree at $U=T$. Both have derivative $(r(T)-1)/T$ there. Thus $F$ is differentiable. Its supporting lines give convexity, and

$$
F'(T)=\frac{r(T)-1}{T},\qquad (F(T)+\log T)'=\frac{r(T)}{T}.
\tag{41}
$$

For $0<T<U$ the two supporting lines imply

$$
\frac{1-r(U)}{U}\le\frac{1-r(T)}{T}\le1.
$$

The last inequality uses (27). Subtracting $1-r(T)$ after multiplication by $U$ bounds $r(T)-r(U)$ by $U-T$.

To bound $r(U)-r(T)$, consider $A_{\nu_U}-A_{\nu_T}$ as a function of its upper limit. It is nonnegative at $T$ and nonpositive at $U$. The mean value theorem gives some $t\in(T,U)$ at which $|\phi_{\nu_U}(t)|\le|\phi_{\nu_T}(t)|$. For a fixed mean-one law $\eta$,

$$
\bigl||\phi_\eta(s)|-|\phi_\eta(t)|\bigr|
\le\int|e^{i(s-t)x}-1|d\eta(x)\le|s-t|.
$$

Apply this once to each trial between its endpoint and $t$. We get $r(U)-r(T)\le(U-t)+(t-T)$. This proves the claimed Lipschitz bounds for $r$ and $r_a(t)=r(at)$.

### 7.2. The two endpoints of integration

By (24) we have $F(T)\to0$ at zero, and $|F'(T)|\le1$ by (27). Integrating the first identity in (41) and substituting $u=at$ gives

$$
F(aT)=\int_0^{aT}\frac{r(u)-1}{u}du=\int_0^T\frac{r_a(t)-1}{t}dt.
$$

Adding $\ell(T)$ proves the first equality in (4).

At infinity (24) gives

$$
0\le J_{\ast}-F(U)-\log U\le\log(1+2\pi/U).
$$

Thus $F(U)+\log U$ increases to $J_{\ast}$. The second identity in (41) gives

$$
\int_T^\infty\frac{r_a(t)}t dt=J_{\ast}-F(aT)-\log(aT).
\tag{42}
$$

The integrand is nonnegative. At zero the corrected integrand in (4) is bounded in absolute value by $a$. Hence the full integral converges absolutely. Letting $T$ tend to infinity in the finite formula, using $\ell(T)=\log T$ for $T\ge1$, gives $J_{\ast}-\log a=M_a$ by Section 3.

For the lower bound in (5), take $x=aT$, $v=r(x)<1$ and $U=x/(1-v)$. The line in (40) based at $x$ gives $F(U)\ge F(x)-v$. Combining this with $F(U)\le J_{\ast}-\log U$ gives

$$
J_{\ast}-F(x)-\log x\ge-\log(1-v)-v
=\int_0^v\frac{s}{1-s}ds\ge v^2/2 .
$$

Together with (42) and $\log(1+y)\le y$ for $y\ge0$, this proves (5) and Theorem 2. In particular $r_a(T)\le\sqrt{4\pi/(aT)}$.

## 8. Recovering the value from finitely many moduli

### 8.1. A shift of the two endpoint sums

For the grid of Section 1 take exact observations $v_k=r(x_k)$. Let $s_k=(v_k-1)/x_k$ for $k\ge1$, $s_0=-1$ and $S=\sum_{k=1}^n\Delta_k s_k$. The line of slope $s_0$ at zero supports $F$ by (24). The other lines come from (40), which extends to $U=0$ by continuity. They bound each increment of $F$ between $\Delta_k s_{k-1}$ and $\Delta_k s_k$.

Suppose $\Delta_{k+1}=q\Delta_k$ for a fixed $q>0$ and let $\Delta_{n+1}=q\Delta_n$. Shifting the lower sum by one index yields

$$
qS-x_1-\Delta_{n+1}s_n
=\sum_{k=1}^n\Delta_k s_{k-1}\le F(x_n)\le S.
\tag{43}
$$

The correction at the last node uses only $s_n$. By (42) and (43), truncation and the use of right endpoints contribute to the error with opposite signs,

$$
M_a-B_n=
\bigl(J_{\ast}-F(x_n)-\log x_n\bigr)-\bigl(S-F(x_n)\bigr).
\tag{44}
$$

Each parenthesis is nonnegative. It suffices to bound the larger one.

On a uniform grid $x_k=kd$ we have $S=\sum_{k=1}^n(v_k-1)/k$ and $q=1$. Combining (43) with (5) yields the interval

$$
\begin{aligned}
B_n-d+(1-v_n)/n-\log(1-v_n)-v_n
&\le M_a\\
&\le B_n+\log(1+2\pi/(nd)).
\end{aligned}
\tag{45}
$$

Since $(1-v_n)/n$ and $-\log(1-v_n)-v_n$ are nonnegative, the absolute error is at most $\max(d,2\pi/(nd))$. Balancing these terms gives the first line of (7).

On the second grid take $q=\exp(\log(n+1)/n)$ and $x_k=q^k-1$. Then $\Delta_k=(q-1)q^{k-1}$, $x_n=n$ and $1<q\le2$ because $n+1\le2^n$. Since $s_n\le0$, (43) gives $qS-(q-1)\le F(n)\le S$. The monotonicity of $F(t)+\log t$ and $F(1)\ge-1$ yield $S\ge-1-\log n$. Therefore

$$
0\le S-F(n)\le(q-1)(1-S)
\le\frac{2\log(n+1)}{n}(2+\log n),
$$

where $q-1\le q\log q$. Equation (44) and the upper tail bound $2\pi/n$ give the second line of (7). The calculation includes $n=1$. Figure 2 shows how the geometric grid concentrates nodes near zero relative to its last bandwidth.

![Relative nodes and absolute error bounds for the two sampling rules](figures/terminal-sampling.png)

*Figure 2. Relative node positions for $`n=32`$ and the Lean-verified error bounds in (7) for exact observations. The origin supplies a known supporting line. The right panel evaluates the bounds at the distinct integers obtained by rounding $`10^{j/50}`$ for $`0\le j\le400`$.*

### 8.2. Stability of one observation

Let $\eta\in\mathcal P_1$ be any trial, write $z(t)=|\phi_\eta(t)|$ and put $A=A_\eta$. We have $A(t)\ge F(t)$ and $|A'(t)|=|(z(t)-1)/t|\le1$. For any $t,T>0$,

$$
|TA'(t)-(z(T)-1)|
\le|T-t||A'(t)|+|z(t)-z(T)|\le2|t-T|.
$$

Integration from $T$ to $U$ bounds the error from the tangent by $(U-T)^2$, on either side of $T$. Combining the upper estimate with (40) gives

$$
\begin{aligned}
TF(T)+(U-T)(r(T)-1)
&\le TF(U)\le TA(U)\\
&\le TA(T)+(U-T)(z(T)-1)+(U-T)^2.
\end{aligned}
$$

Write $b=z(T)-r(T)$. Both moduli lie in $[1-T,1]$, so $|b|\le T$. We may take $U=T-b/2>0$. At this point the quadratic inequality gives $b^2\le4T(A(T)-F(T))$. Dividing locations by $a$ replaces $T$ by $aT$ and preserves the cost gap, proving (8).

At bandwidth $x_k/a$ the modulus error is at most $\sqrt{4x_ke_k}$. The weights $\Delta_k/x_k$ in (6) are positive. The triangle inequality gives the stated correction and completes the proof of Theorem 3.

## 9. Formal verification

The Lean 4 package `FiniteBandFourierOptimization` proves the results we use from Hense [1]. It constructs a minimizing auxiliary density and proves the full minimum without assuming a value or a series for $J_{\ast}$. No proof depends on a hypothesis about zeta zeros.

Under `MathPapers.FiniteBandFourierOptimization`, the predicate `LawAt` requires probability, almost sure nonnegativity, integrability of the identity and the specified mean. In the subnamespace `Cutoff`, `Solves` compares the cost on $(0,T]$ with every law of that mean.

**Theorem 1.** `exists_solution` gives attainment. The radius and the count in (2) are in `common_support` and `support_bounds`. The declaration `exact_sizes` retains an earlier formulation with weaker constants for finite sets of full measure. The endpoint assertions are `shared_data` and `Solves.initial_bound`. The bound `concentration` uses comparison with every competitor up to $\epsilon/(aT)$, equivalent by attainment to the gap in (3).

**Theorem 2.** `selection_lipschitz` and `finite_reconstruction` apply at every positive mean. The unit-mean identity is `terminal_formula`. The declaration `reconstruct_minimum` proves absolute integrability and identifies the integral with the infimum in the extended reals, assigning cost $+\infty$ to divergent laws. The full bounds in (5) are in `tail_bounds`. Only pointwise optimality at positive arguments is required of the family.

**Theorem 3.** `GridData.balanced` and `GeometricData.error` give (7). The declarations `endpoint_stability`, `approximate_grid` and `approximate_geometric` cover (8) and the two perturbation bounds. The approximate-data theorems require feasible observations with the stated errors against every competitor at the corresponding bandwidth. The sampling proof uses (43).

A clean build under Lean 4.36.0 compiled 91 local modules with zero `sorry` placeholders. The audit in `checks/Axioms.lean` prints the types and axiom lists of 42 theorems. Each returned exactly `[propext, Classical.choice, Quot.sound]`. The following lines reproduce the `#print axioms` output for the original three statements and selected strengthened results.

```text
'MathPapers.FiniteBandFourierOptimization.Cutoff.exact_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.shared_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.terminal_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.common_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.support_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.concentration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.reconstruct_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.GeometricData.error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.endpoint_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathPapers.FiniteBandFourierOptimization.Cutoff.approximate_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The separate check in `checks/Replay.lean` reconstructed the 59,103 declarations used by the 42 theorems in an empty Lean kernel at trust level zero and compared the resulting types with the originals. Lean treats the probability and translated-kernel cases of (17) separately. The general signed-measure calculation following (15) combines these two arguments. The closed form in (21), its identification with the earlier majorant and the numerical evaluations in the figures are outside the formal claims.

**AI assistance.** Peter Hense is the sole human author and takes responsibility for the mathematics and exposition. AI coding agents assisted with the proofs, Lean formalization, figures and drafting. The Lean 4.36.0 kernel independently checked the formal proofs, with the `#print axioms` audit reported above.

**License.** © 2026 Peter Hense. [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## References

[1] Peter Hense. *Optimal one-sided smoothing in the prime number theorem*. Version 1.0.0, 2026-12-15. [Zenodo](https://doi.org/10.5281/zenodo.25232919). [aiXiv 2612.10755v1](https://aixiv.online/abs/2612.10755).

[2] H. A. Helfgott. [Fourier optimization problem related to the Prime Number Theorem](https://mathoverflow.net/questions/433612). MathOverflow, question 433612, 2022-10-31.

[3] Emanuel Carneiro and Friedrich Littmann. [Monotone extremal functions and the weighted Hilbert’s inequality](https://doi.org/10.4171/PM/2109). *Portugaliae Mathematica* **81** (2024), no. 1, 127–134. [arXiv 2302.14658v2](https://arxiv.org/abs/2302.14658v2).

[4] Alex Dytso, Semih Yagli, H. Vincent Poor and Shlomo Shamai (Shitz). [The Capacity Achieving Distribution for the Amplitude Constrained Additive Gaussian Channel: An Upper Bound on the Number of Mass Points](https://doi.org/10.1109/TIT.2019.2948636). *IEEE Transactions on Information Theory* **66** (2020), no. 4, 2006–2022. [arXiv 1901.03264v4](https://arxiv.org/abs/1901.03264v4).

[5] Longguang Li. *Support asymptotics of the capacity-achieving input distribution for the amplitude-constrained Gaussian channel via heat flow*. 2026-12-16. [arXiv 2612.10235v3](https://arxiv.org/abs/2612.10235v3).

[6] Luca Barletta and Alex Dytso. *Support size of $`\epsilon`$-capacity-achieving inputs for the amplitude-constrained AWGN channel*. 2026-08-30. [arXiv 2604.14915v2](https://arxiv.org/abs/2604.14915v2).
