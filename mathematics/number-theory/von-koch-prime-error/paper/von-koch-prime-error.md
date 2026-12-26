# The prime number theorem via averaged prime sums

Peter Hense

2026-12-14

## Abstract

Fix real numbers $q>1$ and $a>0$. We characterize the von Koch bound for the prime counting function by an eventual upper bound for one finite sum over the primes up to $n^a$. Each improvement in the zero-free region sharpens the derivative bound used to interpolate between samples. This permits arbitrarily large fixed $a$. We deduce a strict inequality at every positive real argument from the arithmetic and geometric comparisons of OpenAI over the rationals. Three consecutive square samples recover the order of the pointwise prime error, even with errors of order $n^{-3}$ in the data. A second use of the same samples recovers the multiplicity at any fixed ordinate. Prime cubes decide the endpoint of the allowed perturbation in the sign test. From a common large-value estimate for three prime errors we obtain a bound at every dilation. We formalize the results in Lean 4.

## 1. One sign and three values

For a prime $p$ put $w(p)=(p-1)(\log p)/p^2$. Write $v_+=\max(v,0)$. We study the difference of two quadratic averages
$$
S_q(x)=\sum_{p\le x}w(p)\left((1-p/x)^2-(1-qp/x)_+^2\right)
\qquad (x>0,\quad q>1).
\tag{1}
$$
The values at the endpoints $p=x$ and $qp=x$ need no half weights. Throughout, $\pi(x)$ counts primes up to and including $x$, $\theta(x)=\sum_{p\le x}\log p$, $\psi(x)=\sum_{p^j\le x,j\ge1}\log p$ and $\mathrm{Li}(x)=\int_2^x du/\log u$ for $x\ge2$.

**Theorem 1 (one sign).** Fix $q>1$ and $a>0$. The following three assertions are equivalent.
$$
\begin{aligned}
\pi(x)-\mathrm{Li}(x)&=O(\sqrt x\log x) &&(x\to\infty),\\
S_q(n^a)&\le\log q &&(\text{all sufficiently large integers }n),\\
S_q(x)&<\log q &&(\text{all real }x>0).
\end{aligned}
\tag{2}
$$
All three hold. Moreover
$$
\sqrt x(\log q-S_q(x))\ge \frac25(\sqrt q-1)\qquad(x\ge q).
\tag{3}
$$

The first line of (2) is the classical error bound of von Koch [1]. OpenAI's preprint [2, Theorem 1.1] already gives the requisite zero location on specializing the Dedekind zeta function to the rationals. Our question is how much information about the primes suffices to characterize this bound. For example, taking $q=2$ and $a=100$ requires just one inequality at each hundredth power. In the other direction, the weak inequality on this sequence forces the strict inequality between the sample points, even at the start of the range.

Johnston [3, Theorem 1.2] characterizes the Riemann hypothesis by the sign of the first integral of $\theta(x)-x$ from 2. We give a quantitative version of the forward implication and use it to settle the sign of (1). Suzuki [4, Theorems 1.7 and 1.8] treats positivity and a discrete test involving moments of a function built from the von Mangoldt sum. Here the sampled quantities are values of (1) itself. Theorem 5 below gives the corresponding criterion for any vertical line in the right half of the critical strip.

**Theorem 2 (three values).** Fix $q>1$, $M\ge0$ and real data $U_n$ with $|U_n-S_q(n^2)|\le M/n^3$ for every integer $n\ge1$. Given $x\ge9$, put
$$
n=\lfloor\sqrt x\rfloor+1,\qquad l=(n+2)^{-2},\qquad m=(n+1)^{-2},\qquad r=n^{-2}.
$$
Form the divided difference
$$
H_U(x)=\frac{1}{x^2(r-l)}
\left(\frac{U_n-U_{n+1}}{r-m}-\frac{U_{n+1}-U_{n+2}}{m-l}\right).
\tag{4}
$$
For $1/2\le\beta<1$, real $k\ge0$ and fixed $c\in\mathbb R$, the following four estimates are equivalent as $x\to\infty$ through real values.
$$
\begin{aligned}
H_U(x)&=O(x^{\beta-1}\log^k x),\\
\psi(x)-x&=O(x^\beta\log^k x),\\
\theta(x)-x&=O(x^\beta\log^k x),\\
\pi(x)-\mathrm{Li}(x)-c&=O(x^\beta\log^{k-1}x).
\end{aligned}
\tag{5}
$$
For $k>0$ the equivalence holds also with $o$ throughout. For $k=2$ either one of the two one-sided upper bounds on $H_U$ and $-H_U$ suffices for all four big $O$ estimates.

We prove the equivalences first, without the arithmetic comparison. Sections 5 and 6 give the input that establishes the assertions in (2). We use the prime comparison from the earlier Lindelöf paper [5, Lemma 6 and Proposition 7], based on the proofs in [2, 6]. We do not infer zero location from a growth bound on the critical line. Sections 7 and 8 determine the exact tolerance in the sign test, recover the orders of the zeros and give explicit prime bounds. Section 9 bounds the average at every dilation. Section 10 identifies the additional cancellation that would improve the order in (2).

## 2. The prime series and the first integral

Write $Z(\beta)$ for the assertion that every zero $\rho$ of $\zeta$ in $0<\mathrm{Re}(\rho)<1$ satisfies $\mathrm{Re}(\rho)\le\beta$. The functional equation identifies $Z(1/2)$ with the Riemann hypothesis (RH). Sums over $\rho$ include both signs of the ordinate and count multiplicities. We use the classical explicit formula and zero count [7, 8], in the forms formalized in [9]. Put
$$
\begin{aligned}
I(x)&=\int_0^x(\psi(u)-u)du\\
&=-\sum_\rho\frac{x^{\rho+1}}{\rho(\rho+1)}
-x\log(2\pi)+\frac{\zeta'}{\zeta}(-1)
-\sum_{j\ge1}\frac{x^{1-2j}}{2j(2j-1)}\qquad(x\ge2).
\end{aligned}
\tag{6}
$$
These are the residues of $-(\zeta'/\zeta)(s)x^{s+1}/(s(s+1))$ after removing the pole contribution $x^2/2$. The count $N(T)=O(T\log T)$ for positive ordinates up to $T\ge2$ gives absolute convergence. Under RH, logarithmic differentiation of the completed zeta product at 0 and 1 gives
$$
\sum_\rho|\rho|^{-2}=\sum_\rho\frac{1}{\rho(1-\rho)}
=2+\gamma_{\mathrm E}-\log(4\pi)=:\tau,\qquad 0<\tau<0.047,
\tag{7}
$$
where $\gamma_{\mathrm E}$ is Euler's constant. Indeed the middle sum equals twice the logarithmic derivative at 1 of $s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$.

The series that occurs in both tests is
$$
\begin{aligned}
D(s)&=\sum_p w(p)p^{1-s}\\
&=-\frac{\zeta'}{\zeta}(s)-\sum_p\frac{\log p}{p^{s+1}}
-\sum_p\sum_{j\ge2}\frac{\log p}{p^{js}}\qquad(\mathrm{Re}(s)>1).
\end{aligned}
\tag{8}
$$
Both corrections converge locally uniformly in $\mathrm{Re}(s)>1/2$, by comparison on $\mathrm{Re}(s)\ge\sigma>1/2$ with $\sum_{n\ge2}(\log n)n^{-2\sigma}$. Thus $D$ has residue 1 at 1 and residue minus the order at each zero in that half-plane. The alternating series for $(1-2^{1-s})\zeta(s)$ excludes real zeros in $(0,1)$. We use the classical nonvanishing on $\mathrm{Re}(s)=1$ away from the pole [7].

**Lemma 3 (pointwise bounds).** For $1/2\le\beta<1$, $Z(\beta)$ is equivalent to each of the last three bounds in (5) with $k=2$.

**Proof.** Assume $Z(\beta)$. Then $I(x)=O(x^{1+\beta})$. To pass to a point, take the slopes of the first integral of $\psi$ on $[x-h,x]$ and $[x,x+h]$, with $h=x^\beta$. They bracket $\psi(x)$ by monotonicity. The quadratic main term has slopes $x\pm h/2$. For $|\mathrm{Im}(\rho)|\le x$, each zero term in (6) contributes at most $O(x^\beta/|\rho|)$ by integration of its derivative. Above that height use the endpoints. Partial summation of the zero count gives
$$
\sum_{|\mathrm{Im}(\rho)|\le x}|\rho|^{-1}\ll\log^2 x,\qquad
\sum_{|\mathrm{Im}(\rho)|>x}|\rho|^{-2}\ll x^{-1}\log x.
$$
The upper tail therefore costs $O(x^{1+\beta}x^{-1}\log x/h)$. This proves the bound for $\psi$.

The elementary Chebyshev bound $\theta(y)\ll y$ gives $\psi(x)-\theta(x)=O(\sqrt x)$ by separating the squares from the $O(\log x)$ remaining exponents. To pass between $\theta$ and $\pi$, set
$$
E(x)=(\pi(x)-\mathrm{Li}(x)-c)\log x,\qquad J(x)=E(x)-(\theta(x)-x).
$$
The jumps cancel in $J$. Between jumps,
$$
(J/\log x)'=\frac{\theta(x)-x}{x\log^2 x},\qquad J'=\frac{E(x)}{x\log x}.
\tag{9}
$$
Integrating either identity transfers the corresponding estimate in (5), since $\int_2^x u^{\beta-1}\log^v u du\sim x^\beta\log^v x/\beta$ for every real $v$. Splitting off an initial compact interval proves the little $o$ transfer as well.

Conversely, the bound on $\theta$ continues $\sum_p(\log p)p^{-s}$ to $\mathrm{Re}(s)>\beta$ as $s/(s-1)+s\int_1^\infty(\theta(u)-u)u^{-s-1}du$. Subtracting the holomorphic series $\sum_p(\log p)p^{-s-1}$ gives $D(s)$ with its only pole at 1. By (8), any zero of $\zeta$ to the right of $\beta$ would give another pole.

**Lemma 4 (one-sided continuation).** Suppose $f$ is real, locally bounded and measurable on $[0,\infty)$, with an absolutely convergent Laplace transform for $\mathrm{Re}(z)>0$. Assume the transform extends meromorphically to $\mathrm{Re}(z)>-1/2$ and is regular on the real interval $(-1/2,\infty)$. If $f(t)\le C e^{-\alpha t}$ eventually, where $0<\alpha<1/2$, its continuation has no pole in $\mathrm{Re}(z)>-\alpha$.

**Proof.** Increase $C$ to make $g(t)=C e^{-\alpha t}-f(t)$ nonnegative everywhere. If its abscissa of convergence $\sigma$ exceeds $-\alpha$, the transform of $g$ is analytic on a disc about $\sigma$. Choose a real point $s>\sigma$ close enough that its Taylor disc extends to a real $r<\sigma$. At $r$ the series has nonnegative terms
$$
\int_0^\infty g(t)e^{-st}\frac{((s-r)t)^j}{j!}dt.
$$
By monotone convergence their sum is the transform at $r$, a contradiction. Subtract the transform of $g$ from $C/(z+\alpha)$. This is the Laplace form of Landau's argument [9, Landau].

## 3. Why powers suffice

**Theorem 5 (a fixed sequence of powers).** For fixed $q>1$, $a>0$ and $1/2\le\beta<1$, $Z(\beta)$ is equivalent to the existence of $B>0$ such that
$$
S_q(n^a)\le\log q+B n^{a(\beta-1)}
\quad\text{for all sufficiently large integers }n.
\tag{10}
$$
At $\beta=1/2$ one may take $B=0$.

**The transform.** Put $P=\log q$, $H(t)=(1-e^{-t})_+^2$ and
$$
A(t)=\sum_p w(p)H(t-\log p),\qquad s_P(t)=S_q(e^t)=A(t)-A(t-P).
$$
The window $H(-v)-H(-v-P)$ is nonnegative. Its periodization with period $P$ telescopes to 1. Its Lipschitz constant is at most $1/2$ since $0\le H'\le1/2$. Integrating the three exponentials in $H$ and translating gives
$$
\int_0^\infty s_P(t)e^{-zt}dt=K_P(z)D(1+z),\qquad
K_P(z)=\frac{2(1-e^{-Pz})}{z(z+1)(z+2)}
\quad(\mathrm{Re}(z)>0).
\tag{11}
$$
Absolute convergence follows from (8) and $0\le H\le1$. The pole at zero cancels in the transform of $s_P-P$ since $K_P(0)=P$. For $-1/2<\mathrm{Re}(z)<0$ the numerator cannot vanish.

Suppose first that $s_P(t)-P\le C e^{(\lambda-1)t}$ for every sufficiently large real $t$, where $1/2\le\lambda<1$. A zero $\rho$ to the right of $\lambda$ would give a pole at $\rho-1$. Choose $1-\mathrm{Re}(\rho)<\alpha<1-\lambda$. Formula (8) excludes real poles of the centered transform, so Lemma 4 gives a contradiction. Thus $Z(\lambda)$ holds.

**An improving derivative estimate.** At $x=e^t$ differentiation of the locally finite sum gives
$$
A'(t)=2R(x)/x^2,\qquad
R(x)=\sum_{p\le x}(1-1/p)(x-p)\log p.
\tag{12}
$$
Dropping $1-1/p$ gives $\int_0^x\theta(u)du$ and costs $O(x\log x)$ by partial summation of $\theta(y)\ll y$. Higher powers cost $O(x^{3/2})$ after integration. If $Z(\gamma)$ holds for $1/2\le\gamma\le1$, (6) therefore gives
$$
1-A'(t)=O(e^{(\gamma-1)t}),\qquad s_P'(t)=O_P(e^{(\gamma-1)t}).
\tag{13}
$$
Integrating the first estimate over $[t-P,t]$ proves (10) from $Z(\beta)$.

Conversely, take $n=\lfloor e^{t/a}\rfloor$. For $e^{t/a}\ge2$,
$$
0\le t-a\log n\le2a e^{-t/a}.
$$
Assume (10) and $Z(\gamma)$. Applying the second estimate of (13) on this short interval gives
$$
s_P(t)-P\le C'\left(e^{(\beta-1)t}+e^{(\gamma-1-1/a)t}\right).
$$
The transform argument now gives $Z(\max(\beta,\gamma-1/a))$. Starting at $\gamma=1$, after $j$ steps the line is $\max(\beta,1-j/a)$. The number of steps is finite for every fixed $a$. The argument uses only one observation within $O(e^{-t/a})$ of each large $t$.

**The sign at the critical line.** Assume RH. We prove
$$
\int_2^x(\theta(u)-u)du\le -x^{3/2}/10\quad(x\ge4).
\tag{14}
$$
Subtract (6) at 2 from (6) at $x$. This removes the constant involving $\zeta'(-1)$. The last series in (6) has absolute value at most $2/x$. Using (7), $|\rho+1|\ge|\rho|$ and $\log(2\pi)>9/5$ gives
$$
\int_2^x(\psi(u)-u)du
\le x^{3/2}/20-\frac95(x-2)+\frac{33}{20}\qquad(x\ge4).
$$
Indeed the two series of trivial zero terms cost at most $1+1/2$, and the nontrivial zero terms at 2 cost less than $3/20$. For $4\le x\le8$ the right side is at most $-x^{3/2}/10$, by checking the endpoints of the convex difference. For $x\ge8$ use
$$
\psi(u)-\theta(u)\ge\psi(\sqrt u)
\ge(\sqrt u-1)\log 2-\log(\sqrt u+2)\ge\sqrt u/2-2.
$$
The middle estimate follows by bounding the largest binomial coefficient of order $\lfloor\sqrt u\rfloor$ below by the average. It divides the least common multiple of the integers up to that order, by the prime valuation formula. The tangent line to the logarithm at 6 gives the last inequality. Integrating over $[x/2,x]$ saves at least $7x^{3/2}/40-x$, proving (14).

For $2<x<4$ we have $\theta(x)\le\log6<2$, so the integral from 2 is negative there too. Since $\int_0^2(\theta(u)-u)du=-2$, (12) gives
$$
1-A'(t)\ge e^{-t/2}/5\qquad(t\ge0).
$$
For $1\le x<4$ this follows directly from $A'=0$ below 2 and $1-A'\ge4/x^2$ on $[2,4)$. For negative $t$ the derivative vanishes. Hence $t-A(t)$ is strictly increasing on the whole line. Its increment from $t-P$ to $t$ is $P-s_P(t)$, and for $t\ge P$ integration gives (3). This proves Theorem 5 and, by Lemma 3, the equivalences in Theorem 1.

For integers $q\ge2$ and $N\ge1$ the strict sign has a formulation with integers alone. Multiply by $(N!N)^2$ and exponentiate to get
$$
\prod_{p\le N}p^{(p-1)(N!/p)^2((N-p)^2-(N-qp)_+^2)}
<q^{(N!N)^2}.
$$
At $N=n^k$ for fixed integer $k\ge1$, even eventual validity of the weak inequality implies RH.

## 4. Recovering a pointwise error

Let
$$
B(y)=\sum_{p\le y}(p-1)\log p,\qquad b(y)=B(y)/y^2-1/2,\qquad D_q(y)=b(y)-b(y/q).
$$
The reason for the reciprocal coordinates in (4) is that each summand of (1) becomes piecewise quadratic.

**Lemma 6.** Under the data assumption of Theorem 2,
$$
H_U(x)=D_q(x)+O_{q,M}(x^{-1/2}).
\tag{15}
$$

**Proof.** The second divided difference at $l,m,r$ of $(1-pv)_+^2$ lies between 0 and $p^2$. Both this function and $(pv-1)_+^2$ are convex and their sum is quadratic. For $p\le n^2$ the difference is exactly $p^2$, and for $p\ge(n+2)^2$ it vanishes. Thus before division by $x^2$ the first sum contributes between $B(n^2)$ and $B((n+2)^2)$. The second contributes between the corresponding values at the endpoints divided by $q$, multiplied by $q^2$.

All three squares lie in $[x,x+15\sqrt x]$. The uniform sieve bound for primes in an interval of length $h\ge2$ is $O(h/\log h)$ [9, GonekSieve]. Consequently $B(x+15\sqrt x)-B(x)=O(x^{3/2})$. The same estimate applies at $x/q$ since the scaled length is at most $15\sqrt{x/q}$. This proves (15) for exact values.

The successive spacings are comparable to $n^{-3}$, and $x$ is comparable to $n^2$. Each coefficient in (4) is therefore $O(n^2)$, proving (15) for the stated errors. The middle coefficient has modulus $1/(x^2(r-m)(m-l))\asymp n^2$. A perturbation confined to this entry shows why the precision $n^{-3}$ is needed for worst-case error $O(1/n)$ in this formula.

**Proof of Theorem 2.** Suppose first that for one fixed $\epsilon\in\lbrace-1,1\rbrace$ we have $\epsilon H_U(x)\le C x^{\beta-1}\log^k x$ for all large $x$ with some $C>0$. By (15) the same upper bound holds for $\epsilon D_q$. In the logarithmic variable the single-prime response of $B(e^t)e^{-2t}$ is $e^{-2t}$ on $t\ge0$, translated by $\log p$ and multiplied by $w(p)$. Hence
$$
\int_0^\infty D_q(e^t)e^{-zt}dt
=\frac{1-e^{-Pz}}{z+2}D(1+z)\qquad(\mathrm{Re}(z)>0).
$$
The factor cancels the real pole at zero and is nonzero for $-1/2<\mathrm{Re}(z)<0$. For a putative zero to the right of $\beta$ choose $1-\mathrm{Re}(\rho)<\alpha<1-\beta$. The exponential slack absorbs $t^k$. Lemma 4 gives $Z(\beta)$ and Lemma 3 proves the one-sided assertion for $k=2$.

Under $Z(\beta)$ the exact identity
$$
x^2\left(\frac{\psi(x)-x}{x}-b(x)\right)
=x(\psi(x)-\theta(x))+\theta(x)+\int_0^x(\theta(u)-u)du
\tag{16}
$$
has right side $O(x^{1+\beta})$ by (6) and the higher-power bound. To verify the identity, integrate the step function $\theta$ prime by prime. By Lemma 3 we also have $b(x)\to0$. For $g(x)=x^{\beta-1}\log^k x$, choose $q^{\beta-1}<r_0<1$. Eventually $g(qx)\le r_0g(x)$, and
$$
b(x)=-\sum_{j\ge1}D_q(q^j x).
$$
The geometric series transfers either a big $O$ or a little $o$ estimate from $D_q$ to $b$. Now use (15) and (16). When $k>0$ both error terms are $o(g(x))$ after normalization.

Conversely, a bound on $\psi-x$ in (5) transfers to $\theta-x$ by the higher-power estimate, and then to $b$ by direct integration in (16). Differencing and (15) give the bound on $H_U$. For little $o$ the same argument works because $k>0$. Finally (9) gives the assertions about $\pi$. At $k=0$ and $\beta=1/2$ the error in (15) is already of the size being tested, which explains the restriction in the little $o$ statement.

## 5. The exponent in the averaged prime test

To establish the equivalent statements of Theorem 1 we now allow the window to vary. This section relates the margin in the prime comparison to a vertical line for the zeros. We use $Q$ for the integer that sets the period of the comparison. It is independent of the real $q$ in (1).

Fix integers $Q\ge2$ and $J\ge1$. For an integer base $b\ge2$ put
$$
P=\log Q,\qquad L=\log b,\qquad m=b^J,\qquad X=m^2 b^{100},\qquad E=2J+197/2.
$$
A window $W$ is admissible if it is nonnegative, is $1$-Lipschitz and satisfies $\sum_{j\in F}W(v+jP)\le1$ for every real $v$ and every finite $F\subset\mathbb Z$. Fix a finite probability distribution $\mu$ with masses $\lambda_j$ at real shifts $d_j$. Write
$$
W_\mu(v)=\sum_j\lambda_j W(v+d_j),\qquad
M_\mu(z)=\sum_j\lambda_j e^{(1-z)d_j}.
$$
The average $W_\mu$ is admissible. For $\kappa>0$ a regular band is a family of closed intervals in $[1/b,b]$ with disjoint interiors, numbering between $\kappa\log m$ and $\kappa^{-1}\log m$. Each interval $[v,w]$ has logarithmic length $\log(w/v)\ge\kappa$. We write $H$ for the union of the intervals.

Write
$$
S(W,T,u,R)=\sum_{|\log p-T+u|\le R}w(p)W(\log p-T+u).
$$
A base passes at $\kappa$ if for each regular band $H$ and each admissible $W$ there exists $s\in H$ such that
$$
S(W_\mu,\log X,\log s,L/2)<P+2b^{(\beta-1)E}.
\tag{17}
$$
In particular the cutoff is applied before the shifts. Its smallest possible prime argument is $X b^{-3/2}=b^E$.

**Theorem 7 (fixed exponent).** Let $1/2\le\beta<1$. Suppose $M_\mu(z)\ne0$ whenever $\beta<\mathrm{Re}(z)<1$. Then $Z(\beta)$ holds if and only if for every $\kappa>0$ arbitrarily large integer bases pass. Equivalently, for each $\kappa>0$ all sufficiently large bases pass.

**From zero location to (17).** Fix $\kappa$ and a regular band. Its logarithmic length is at least $\kappa^2 JL$, so its left endpoint $s$ satisfies $\log s\le(1-\kappa^2J)L$. The sampled primes are at least $Y=b^{E+\kappa^2J}$. Lemma 3 allows us to take $\eta\ll Y^{\beta-1}\log^2 Y$ with
$$
|\theta(p)-p|+\log p\le\eta p
$$
at every such prime. For large $b$ we have $\eta\le1/2$.

Assign to $p$ the interval $[\theta(p)-\log p,\theta(p)]$. These intervals have disjoint interiors. In logarithmic coordinates each point is within $2\eta$ of $\log p$ and the length is at least $(\log p)/\theta(p)$. Thus $w(p)$ is at most $1+\eta$ times this length. Integrate the translated $W_\mu$ plus $2\eta$ over the cells. Their union fits in an interval of length $L+2$. The integral of an admissible window over the line is at most $P$ by integrating its periodization over $[0,P]$. Hence
$$
S(W_\mu,\log X,\log s,L/2)\le(1+\eta)(P+2\eta(L+2)).
$$
The excess above $P$ is $o(b^{(\beta-1)E})$ because $(1-\beta)\kappa^2J>0$. This choice of $s$ works for all windows at once.

**From a zero to a violating band.** Suppose $\mathrm{Re}(\rho)>\beta$ and $M_\mu(\rho)\ne0$. We adapt the Gaussian argument of [5, Section 3] and [6, Primes] to a fixed $J$. Choose
$$
\beta-1<B<\mathrm{Re}(\rho)-1,\qquad 0<a<1/2,\qquad
B(E+2a)>(\beta-1)E.
$$
Take $T=(E+2a)L$. Choose $\delta>0$ so small that $\delta<10^{-3}$, $-1/2+5\delta<B$, $\mathrm{Re}(\rho)>1/2+10\delta$ and $\delta(E+2a)<a$. Finally choose $0<c\le\delta^2/10^{12}$ small enough that
$$
\mathrm{Re}\left(\rho-1+c(\rho-1)^2/2\right)>B.
$$
Convolve the indicator of $[0,P]$ with $G_V(v)=e^{-v^2/(2V)}/\sqrt{2\pi V}$, $V=cT$, to obtain $W$. Its periodization is one, and $W'(v)=G_V(v)-G_V(v-P)$ has modulus at most one for $V\ge1$.

Choose $1/2<\sigma_0<1/2+\delta$ and $Y>|\mathrm{Im}(\rho)|$ with $cY^2\ge32$ so that no pole lies on the boundary of $[\sigma_0,2]+i[-Y,Y]$. Let $\mathcal Z$ consist of the distinct zeros inside and $\nu_z$ denote their orders. For $0\le u\le\delta T/50$ we claim
$$
\begin{aligned}
S(W_\mu,T,u,\delta T/100)
&\ge P+\mathrm{Re}\sum_{z\in\mathcal Z} C_z e^{\Phi_z(u)}
     -e^{(-1/2+5\delta)T},\\
\Phi_z(u)&=(z-1)(T-u)+cT(z-1)^2/2,\\
C_z&=-\nu_z M_\mu(z)\frac{Q^{z-1}-1}{z-1}.
\end{aligned}
\tag{18}
$$

To see this, first use a single shift $d$ and $0\le y\le P$. With $\xi=T-u-d+y$, Gaussian inversion gives
$$
\sum_p w(p)G_V(\log p-\xi)
=\frac{1}{2\pi i}\int_{2-i\infty}^{2+i\infty}
D(z)e^{(z-1)\xi+V(z-1)^2/2}dz.
$$
On this line $\sum_p w(p)/p$ converges and the Gaussian is integrable. Shift the segment of height $Y$ to $\sigma_0$. On the left edge the logarithm of the kernel modulus is at most $(-1/2+\delta)(1-\delta)T+cT/2$. On the horizontal edges and omitted tails it is at most $(-1/2+3\delta)T-(\mathrm{Im}(z))^2/2$ for large $T$, since $\xi\le3T/2$, $cY^2\ge32$ and $cT\ge2$. The continuation of $D$ is bounded on the fixed edges. Thus the contour error is $O(e^{(-1/2+3\delta)T})$.

For an omitted prime with $v=\log p$ and $|v-T+u|>\delta T/100$, we have $|v-\xi|\ge\delta T/200$ for large $T$. Completing the square gives
$$
v-(v-\xi)^2/(2cT)\le \xi+cT-(v-\xi)^2/(4cT)\le-T.
$$
The omitted mass is $O(e^{-T}\sum_p w(p)/p)$. Integrate the residues over $y$ and average in $d$. The pole at 1 gives $P$, and (8) gives the coefficients in (18). The slack in the exponent absorbs all fixed constants.

Discard terms with $C_z=0$ and take one representative of each conjugate pair. The pair containing $\rho$ remains, since $|Q^{\rho-1}|<1$. At $u=vT$ the exponential rates are the affine functions
$$
g_z(v)=(\mathrm{Re}(z)-1)(1-v)+c \mathrm{Re}((z-1)^2)/2.
$$
Equal slopes force equal real parts, and equal intercepts then force equal absolute ordinates. Distinct representatives therefore tie at only finitely many $v$. On a closed interval of positive length inside $(0,\delta/50)$ one pair leads by a fixed positive gap and its rate exceeds $B$ by a fixed positive amount. This follows by choosing a point near zero away from the crossings.

For this pair the phase is affine in $u$ with nonzero slope $-\mathrm{Im}(z)$. In each sufficiently long block of fixed length there is an interval of fixed positive length on which its cosine is at least $1/2$. On these intervals the other terms and the error in (18) are negligible compared with the leading term. Thus the sum exceeds $P+2e^{BT}$ for all sufficiently large $T$.

Translate $u$ to $u'=u+(1-a)L$ and replace $W(v)$ by $W(v+(1/2-a)L)$. Indeed
$$
\log p-\log X+u'=\log p-T+u-(1/2-a)L.
$$
The old cutoff fits in $[-L/2,L/2]$ in the new coordinate, the summands agree there and all extra terms are nonnegative. Also $0<u'<L$. The chosen interval in $v$ supplies a number of disjoint blocks proportional to $T$, hence to $\log m$ for fixed $J$. Exponentiating one translated interval in each block gives a regular band for some fixed $\kappa>0$, independent of $b$. Since $BT>(\beta-1)EL$, (17) fails throughout this band for the same window at every sufficiently large base. This proves Theorem 7.

**Prescribed shifts.** Rescaling removes the nonvanishing hypothesis. Let $\mu_k$ place the $r$ masses $\lambda_j$ at $kd_j$. For each $z$ set $u_j=e^{(1-z)d_j}$ and $p_k=M_{\mu_k}(z)$. The polynomial
$$
\prod_{j=1}^r(1-t/u_j)=1+\sum_{k=1}^r c_k t^k
$$
vanishes at each $u_j$. Average these identities with weights $\lambda_j$. Since $p_0=1$, for $A=\max_j|1/u_j|$ we obtain
$$
1=\left|\sum_{k=1}^r c_k p_k\right|
\le ((1+A)^r-1)\max_{1\le k\le r}|p_k|.
$$
Thus the $r$ tests together are equivalent to $Z(\beta)$, even with repeated shifts. A putative zero survives at least one test, and the violating band argument applies to that test alone. Their successful bases need not coincide.

One real rescaling also suffices outside a countable exceptional set. Indeed $M_{\mu_a}(z)=M_\mu(1+a(z-1))$ is entire in $a$ and equals 1 at zero. Take the union of its real zero sets over the countably many zeros $z$ of $\zeta$ in the strip. This argument allows the scale to be chosen in any open interval but does not specify a rational choice.

**Changes of margin.** The recovery argument saves a fixed positive power of $b$ for each $\kappa$. In the other direction $B(E+2a)>(\beta-1)E$ gives a strict power gain in the violating band. Consequently both criteria in Theorem 7 are unchanged if the margin in (17) is multiplied by $(\log b)^v$ for any fixed real $v$. Such a change alone cannot distinguish the logarithmic orders in (5).

## 6. The comparison over the rationals

**Proposition 8 (comparison input).** Fix a prime $Q\ge10^6$, an integer $J\ge10^5$ and $\kappa>0$. For all sufficiently large integers $n$, at $b=Q^n$, every regular band and every admissible averaged window admit $s\in H$ with
$$
S(W_\mu,\log X,\log s,L/2)<\log Q+2b/m.
\tag{19}
$$

This is [5, Proposition 7]. We describe the dependence on the two external estimates, since the uniformity in $H$ is essential. If (19) fails, the rounding lemma [5, Lemma 6] supplies bands $K\subseteq L_0\subseteq[1/b,b]$ with
$$
\sum_{p:sp/X\in K}w(p)\ge \log Q+b/m\qquad(s\in H).
$$
Here $L_0$ meets every orbit $xQ^{\mathbb Z}$, has logarithmic length $\log Q$ and has at most $m^{100}$ components in its partition. Trimming to $K$ costs at most $m^{-3}$ in logarithmic length and leaves an interior margin of $m^{-100}$ in the original coordinate. These are the bands required by the rational comparison at $m=Q^{nJ}$.

OpenAI [2, Theorems 5.5 and 5.6] proves the arithmetic upper bound under prime excess and the geometric lower bound without that assumption. In the finite version [6, Activation and Comparison] used in [5, Section 5], both estimates concern the same gain
$$
G=\big(h_1(V^+)-h_0(V)-B_{\mathrm{low}}\big)/r.
$$
Here $h_0,h_1$ are the tensor prices over $\mathbb Q$ and $\mathbb F_Q$, $V$ records the initial partitions of the labels, $V^+$ adds the residues and $r$ outputs, and $B_{\mathrm{low}}$ charges for copying the residues. For the pair of prices supplied by the arithmetic bound, every fixed complexity exponent $C$ gives a uniform upper bound $G\le B_C$ on admissible configurations. The geometric construction for that pair fixes $C$ before a target $R$ is chosen and supplies $G\ge R$ for all sufficiently large scales. Choose $R=B_C+1$. The thresholds are uniform in the allowed bands, giving a contradiction. We use the rounding, tensor and circuit results of [5, 6] as cited theorems.

**Completion of Theorem 1.** Put equal mass at $0$ and $\log 2$. The multiplier $(1+2^{1-z})/2$ cannot vanish for $\mathrm{Re}(z)<1$, since the two terms have different moduli. For $J>1$ put
$$
\beta_J=1-\frac{J-1}{2J+197/2}=\frac12+\frac{201/4}{2J+197/2}.
$$
The margin in (19) is exactly $2b^{(\beta_J-1)E}$. Proposition 8 gives arbitrarily large successful bases at each $\kappa$. Theorem 7 gives $Z(\beta_J)$ for every $J\ge10^5$. Letting $J$ tend to infinity proves RH. Lemma 3 and Section 3 now prove (2) and (3) for every fixed $q>1$ and $a>0$. At a single $J$ the margin in (19) corresponds to a line strictly to the right of $1/2$.

## 7. The deficit and the orders of the zeros

Return to $q>1$, $P=\log q$ and set $G_P(t)=e^{t/2}(P-S_q(e^t))$. By Section 6 we may write $\rho=1/2+i\gamma$. Define, for real $w$ and $\rho_w=1/2+iw$,
$$
\begin{aligned}
B_P&=\frac83(e^{P/2}-1),\qquad K_P^*=\frac94(e^{2P/3}-1),\\
A_P(w)&=\frac{2}{\rho_w(\rho_w+1)}
             \frac{e^{(1/2-iw)P}-1}{1/2-iw},\\
H_P(t)&=B_P+\sum_\rho A_P(\gamma)e^{i\gamma t},\qquad
C_q=\inf_{t\in\mathbb R} H_P(t).
\end{aligned}
\tag{20}
$$
The series converges absolutely and uniformly by (7). Conjugate zeros make its sum real. The difference of moduli in the numerator ensures $A_P(w)\ne0$ for every real $w$.

**Lemma 9 (the contribution of cubes).** Uniformly for $x=e^t\ge2q$,
$$
G_P(t)=H_P(t)+K_P^* x^{-1/6}\left(1+O((x/q)^{-1/30})\right).
\tag{21}
$$

**Proof.** By Lemma 3, $\psi(y)=y+O(y^{3/5})$. The contributions of prime squares and cubes to $\psi(y)-\theta(y)$ are $\theta(y^{1/2})$ and $\theta(y^{1/3})$. Using the same estimate for $\theta$ at these roots and bounding the higher powers by $O(y^{1/4}\log y)$ gives
$$
\psi(y)-\theta(y)=y^{1/2}+y^{1/3}+O(y^{3/10}).
$$
Hence $\int_0^x\psi(u)du-R(x)=2x^{3/2}/3+3x^{4/3}/4+O(x^{13/10})$, including the $O(x\log x)$ cost in (12). By (6),
$$
1-A'(t)=e^{-t/2}\left(\frac43+2\sum_\rho\frac{e^{i\gamma t}}{\rho(\rho+1)}\right)
+\frac32e^{-2t/3}+O(e^{-7t/10}).
$$
Integrate from $t-P$ to $t$ and multiply by $e^{t/2}$. The error at each integration point $u$ is bounded by an absolute constant times $e^{-(t-P)/30}e^{-2u/3}$. Integrating this bound relative to the cube term proves (21), including for $q$ close to 1.

**Theorem 10 (exact tolerance).** Fix $a>0$ and $C\ge0$. Consider the assertion that every real sequence with
$$
\sqrt{n^a}|U_n-S_q(n^a)|\le C
$$
for all sufficiently large $n$ must satisfy $U_n<\log q$ for all sufficiently large $n$. This assertion holds if and only if $C\le C_q$. The threshold is independent of $a$ and satisfies
$$
0<\left(\frac83-4\tau\right)(\sqrt q-1)\le C_q<\frac83(\sqrt q-1).
$$

**Proof.** By (21), $G_P(t)>H_P(t)\ge C_q$ for all large $t$. This proves sufficiency even at equality. A remainder $o(1)$ in the leading term alone would leave equality undecided.

For necessity take $t_0$ with $H_P(t_0)<C$. There are positive integers $r_j\to\infty$ such that $e^{i\gamma r_j}\to1$ for every ordinate at once. Indeed, take a convergent subsequence of the integer orbit in the countable product of unit circles and subtract pairs of indices whose differences tend to infinity. Put $n_j=\lfloor\exp((t_0+r_j)/a)\rfloor$. The rounding bound of Section 3 and absolute convergence give $G_P(a\log n_j)\to H_P(t_0)$. Thus $U_n=S_q(n^a)+C/\sqrt{n^a}$ violates the sign arbitrarily late.

For the lower bound on $C_q$, the integral of $e^{(1/2-i\gamma)v}$ over $[0,P]$ has modulus at most $2(\sqrt q-1)$. Apply (7). For the strict upper bound, take the mean of $(H_P(t)-C_q)e^{-iwt}$ on $[0,T]$ and let $T\to\infty$. Termwise integration is valid by absolute convergence. For $w\ne0$ the modulus of this mean in the limit is $m(w)|A_P(w)|$, where $m(w)$ is the order of $\zeta$ at $\rho_w$, zero at a regular nonzero value. By nonnegativity it is at most the constant mean $B_P-C_q$. There is at least one zero by (7) and none is real. Choosing its ordinate proves strictness.

**Theorem 11 (a fixed frequency).** Fix $w\in\mathbb R$, $a>0$ and real data $U_k$. For $n\ge1$ and $0\le j<n^2$ put $t_j=n+j/n$, $k_j=\lfloor e^{t_j/a}\rfloor$. Form
$$
\begin{aligned}
M_n(w)&=\frac1{n^2}\sum_{j=0}^{n^2-1}
\left(\sqrt{k_j^a}(\log q-U_{k_j})-B_P\right)e^{-iwt_j},\\
E_n&=\frac1{n^2}\sum_{j=0}^{n^2-1}\sqrt{k_j^a}|U_{k_j}-S_q(k_j^a)|.
\end{aligned}
$$
If $E_n\to0$, then $M_n(w)\to m(w)A_P(w)$. If $E_n\le E<|A_P(w)|/2$ eventually, then for all sufficiently large $n$,
$$
m(w)=\max\left(0,\left\lfloor\mathrm{Re}\left(\frac{M_n(w)}{A_P(w)}\right)+\frac12\right\rfloor\right).
$$

**Proof.** For exact data, (21) reduces the measurement to the mean of $(H_P(t_j)-B_P)e^{-iwt_j}$ up to $o(1)$. Indeed $|a\log k_j-t_j|\le 2a e^{-n/a}$ for large $n$, and $H_P$ is uniformly continuous as a uniform limit of trigonometric polynomials. For one fixed frequency difference $v=\gamma-w$ the mean of $e^{ivt_j}$ is 1 if $v=0$. Otherwise its modulus is at most $2/(n^2|1-e^{iv/n}|)$ for all sufficiently large $n$, and tends to zero. Absolute convergence permits this limit term by term. The measurement changes by at most $E_n$ under perturbation. Divide by $A_P(w)$ and use the strict half-unit margin.

With $a=2$ the error assumption in Theorem 2 gives $E_n\to0$. Thus the same data determine both (5) and the multiplicity at each prescribed ordinate. The starting index depends on the frequency. This argument gives no stopping rule for a search over a growing range of heights.

## 8. Explicit bounds for the three prime errors

The coefficient $1/(8\pi)$ occurs in Schoenfeld's estimates [10]. Lee and Nosal [11, Theorem 1.2] give sharper bounds under RH with explicit starting points. We give a common bound for three errors using the same averaging length. We use Section 6 to discharge the RH premise of the following calculation. Throughout this section put
$$
\begin{aligned}
u&=\log x,\qquad R=\sqrt x,\qquad S(x)=R/u^2,\qquad P(x)=I(x),\\
E_c(x)&=\pi(x)-\mathrm{Li}(x)-c,\qquad
D(x)=E_0(x)-(\theta(x)-x)/u.
\end{aligned}
$$

**Theorem 12 (a common bound).** Suppose $|c|\le2$. Put

$$
\begin{aligned}
M_c(x)&=\max(|\psi(x)-x|,|\theta(x)-x|,u|E_c(x)|),\\
v&=u-2\log u+8,\qquad Q(v)=\frac{v^2}{16\pi}-\frac{18}{125}v+7,\\
H(u)&=2Q(v)+0.13u+3.
\end{aligned}
$$

For every $x\ge e^{80}$,

$$
-\frac{25}4 S(x)<D(x)-c<-S(x),\qquad M_c(x)<R\cdot H(u).
$$

For $x\ge e^{120}$ this implies

$$
M_c(x)<R\left(\frac{u^2}{8\pi}-\frac u8\right),\qquad
|E_c(x)|<R\left(\frac u{8\pi}-\frac18\right).
$$

For $x\ge e^{400}$ the coefficient $1/8$ in both savings can be replaced by $17/40$. More generally every $C\in\mathbb R$ satisfies

$$
M_c(x)<R\left(\frac{u^2}{8\pi}-Cu\right)
\qquad\left(x\ge\exp\left(\exp(13(|C|+1)+4)\right)\right).
$$

The choices $c=0$ and $c=\mathrm{li}(2)$ cover the two usual normalizations, since $0<\mathrm{li}(2)<2$.

### A signed comparison

The integrated formula gives, for $x\ge2$,

$$
|P(x)|\le0.047x^{3/2}+1.84x+18.
$$

Indeed $|\rho+1|\ge|\rho|$, the linear term is $-x\log(2\pi)$, the constant has modulus $|(\zeta'/\zeta)(-1)|\le17$ by the functional equation and the absolutely convergent series at 2, and the trivial zero terms have total modulus at most $\sum_{n\ge1}x^{1-2n}/(2n(2n-1))<1$. Set $F=D-P/(xu^2)$. The right derivatives satisfy

$$
xu^2 F'_+(x)=\theta(x)-\psi(x)+\frac{P(x)}x(1+2/u),\qquad
xu^2 S'(x)=R(1/2-2/u).
$$

For $x\ge10^8$ we have $|P(x)|/x\le R/20$ and

$$
0.65R\le\psi(x)-\theta(x)\le2.2R.
$$

For the lower bound retain $\psi(R)$ and use $\psi(y)\ge(y-1)\log2-\log(y+2)$. The upper bound is the elementary estimate in [9, ZetaZeroSums] valid from $750000$. Since $u\ge16$, we obtain $-6.1S'\le F'_+\le-1.1S'$. At $10^8$ the bounds $\pi(x)\le x$, $\theta(x)\le x\log x$ and $\mathrm{Li}(x)\le x/\log2$ give $|F|\le9\cdot10^8$ and $S\le10^4$. Integrating the inequalities gives

$$
-6.1S-10^9\le F\le-1.1S+10^9.
$$

The functions are continuous and piecewise differentiable on each compact interval. As $S\ge3\cdot10^{10}$ for $u\ge80$, adding back the primitive and the offset gives the signed assertion.

### An adaptive Hann window

Set $z=e^v$, $d=\sqrt z=e^4 R/u$ and $L=4\pi/d$. For $u\ge80$ we have $750000\le z\le x$, $0<L\le u/(4R)\le0.01$ and $0\le Q(v)\le u^2$. The density on $[0,L]$ is $(1-\cos(2\pi t/L))/L$. Write $\Phi(s)$ for its Laplace transform, with exponent $-st$. At $y=x$ and $y=xe^L$ the averages of $\psi(ye^{-t})$ bound $\psi(x)$ from below and above. Their pole terms are $y\Phi(1)$. The mean is $L/2$, so $\Phi(1)\ge1-L/2$ and $e^L\Phi(1)\le1+0.51L$ by $e^t\le1+1.02t$ on this interval.

For positive ordinates use $|\Phi(\rho)/\rho|\le1/\gamma$ up to $d$ and $d^3/(6\pi\gamma^4)$ above $d$. The first bound follows from the unit mass of the density. For the second, put $\omega=2\pi/L=d/2$ and integrate to get

$$
\frac{\Phi(s)}s=\frac{\omega^2(1-e^{-Ls})}{L s^2(s^2+\omega^2)}.
$$

Use $|1-e^{-L\rho}|\le2$ and $|\rho^2+\omega^2|\ge\gamma^2-\omega^2\ge3\gamma^2/4$. The explicit zero-count estimates of [9, ZetaZeroSums] give, uniformly in the truncation $T\ge d$,

$$
\begin{aligned}
\sum_{13<\gamma\le d}\frac1\gamma
&\le\frac{v^2}{16\pi}-\frac{\log(2\pi)}{4\pi}v+6,\\
\sum_{d<\gamma\le T}\frac1{\gamma^4}
&\le\frac{3\log(d/(2\pi))+1}{18\pi d^3}+\frac{8\log d+43}{d^4}.
\end{aligned}
$$

For the first estimate, drop the negative endpoint terms in the reciprocal sum bound. The remaining constant is at most $(\log(2\pi))^2/(4\pi)+(8\log13+46)/13<6$. Since $d\ge866$, the second estimate after multiplication by $d^3/(6\pi)$ is at most $v/(72\pi^2)+1$. Adding the two bounds gives $Q(v)$ since $\log(2\pi)/(4\pi)-1/(72\pi^2)>18/125$. Here we use the low-height exclusion $0<\gamma\le13$ proved in [9]. No table of ordinates is needed. For truncations below $d$ enlarge the sum of absolute values to height $d$.

The two signs of the ordinates cost at most $2\sqrt y Q(v)$. To justify averaging, write the integral against $\psi(r)$ with density $(1-\cos(2\pi\log(y/r)/L))/(Lr)$ on $[ye^{-L},y]$. Integrate by parts using (6). The density vanishes at both ends, so absolute convergence in (6) permits termwise integration. Integrating each term back gives the zero terms $-y^\rho\Phi(\rho)/\rho$. The constant in (6) disappears. The derivative of the linear term and the derivatives of the trivial zero terms together cost less than 3 since $ye^{-L}\ge2$. Since $\sqrt y\le R+u/4$,

$$
3+(u/2)Q(v)\le Ru/400.
$$

Adding the pole cost $0.51xL$ proves $|\psi(x)-x|\le R(2Q(v)+0.13u)$. The other two errors cost at most another $(2.2+6.25/u)R<3R$. Finally $u\ge120$ gives $\log u\ge19/4$ and $0\le v\le u-3/2$. More generally, for $0\le q\le 2\log u-8$, the quadratic $Q$ increases between $v$ and $u-q$. Since $8\pi<25.2$,

$$
\frac{u^2}{8\pi}-H(u)\ge
\frac{q(2u-q)}{25.2}+\frac{36}{125}(u-q)-0.13u-17.
$$

For $u\ge120$ take $q=3/2$. For $u\ge400$ use $\log400\ge5.98$ and take $q=3.96$. In each case the right side is affine in $u$ and exceeds the asserted saving at the endpoint with a larger slope. At the general threshold take $q=26(|C|+1)$. Then $q\le 2\log u-8<u$, so the first term alone exceeds $(|C|+1)u$. This proves Theorem 12.

## 9. A bound at every dilation

In Section 5 we selected a dilation from a band. We now bound the sum for any prescribed dilation, with a constant independent of the window and its period. The key input is an integral estimate for the prime error. We give its distributional form first.

**Theorem 13 (large values).** For $x\ge2$ put
$$
F(x)=\frac{\psi(x)-x}{\sqrt x},\qquad
J_*(x)=\frac{\max\left(|\psi(x)-x|,|\theta(x)-x|,
(|\pi(x)-\mathrm{Li}(x)|+2)\log x\right)}{\sqrt x}.
$$
There is an absolute $C$ such that for every $X\ge2$, $V\ge0$ and integer $k\ge1$,
$$
\begin{aligned}
\mathrm{meas}\lbrace x\in[X,2X]:J_*(x)\ge V\rbrace
 &\le CX\exp(-\sqrt{2\pi V}),\\
\int_X^{2X}J_*(x)^k dx&\le CX\frac{(2k)!}{(2\pi)^k}.
\end{aligned}
\tag{22}
$$

**Proof.** By the signed comparison in Section 8, $J_*(x)\le|F(x)|+3$ for $x\ge e^{80}$. Write
$$
S_T(t)=\sum_{|\gamma|\le T}\frac{e^{i\gamma t}}{\rho},\qquad
M_T=\sum_{|\gamma|\le T}\frac1{|\rho|}.
$$
Use the zero count $N(T)=(T/(2\pi))(\log(T/(2\pi))-1)+O(\log T)$ [8]. Partial summation over the positive ordinates and conjugation give
$$
M_T=\frac{\log^2 T}{2\pi}-\frac{\log(2\pi)}{\pi}\log T+O(1).
$$
Indeed, replacing $1/|\rho|$ by $1/|\gamma|$ costs a bounded sum, and integrating the error in the count against $T^{-2}$ costs another bounded amount.

For real $A$ and $U\ge T\ge32$,
$$
\int_A^{A+1}|S_U(t)-S_T(t)|^2dt\ll\frac{\log^2 T}{T}.
\tag{23}
$$
To prove this, integrate the same square at $t+v$ over $[A-1,A+1]\times[0,1]$. The induced weight is 1 on $[A,A+1]$. The two integrations bound the kernel for a pair of frequencies by $O((1+(\gamma-\gamma')^2)^{-1})$. Use $2|a b|\le|a|^2+|b|^2$ for the coefficients. For fixed $\gamma$, the sum of the kernel bounds over $\gamma'$ is $O(\log(2+|\gamma|))$. This follows by splitting the distance into unit intervals and using the zero count on each. Summing $\log(2+|\gamma|)/|\rho|^2$ on the dyadic intervals above $T$ proves (23).

The Lean proof uses the truncated explicit formula [9, PsiExplicitFormula] at height $X$. For the estimate in measure we can work directly with (6). Inequality (23) gives a local $L^2$ limit $S_\infty$. Integrate the derivatives of the finite zero sums in (6) on a compact interval with left endpoint at least 2. Their integrals converge by absolute convergence at the endpoints. By (23) with $t=\log x$, the derivatives with respect to $x$ converge in $L^2$ on that interval to $-\sqrt x S_\infty(\log x)$. Thus $F(x)=-S_\infty(\log x)+O(x^{-1/2})$ almost everywhere, including the other terms of (6).

Put $T=\exp(\sqrt{2\pi V})$. For large $T$ the negative linear term in $M_T$ leaves at least $c\log T$ between $M_T+4$ and $V$ for some absolute $c>0$. Hence $J_*(x)\ge V$ forces $|S_\infty(\log x)-S_T(\log x)|\ge c\log T$ almost everywhere on the exceptional set for large $X$. By (23) and $dx=e^t dt\le2X dt$ on the logarithmic interval, its measure is $O(X/T)$. The square of the required excess cancels both logarithms in (23). Bounded $X$ and bounded $T$ are absorbed by increasing $C$. Integrating the first estimate in (22) against $kV^{k-1}dV$ and substituting $v=\sqrt{2\pi V}$ gives the second with the same $C$.

**Theorem 14 (the lower endpoint).** For every period $P>0$, every admissible window $W$, all real $T,u$ and $R\ge0$ with $Y=e^{T-u-R}\ge e^2$,
$$
S(W,T,u,R)\le P+C/\sqrt Y
\tag{24}
$$
with an absolute constant $C$. For $L\ge2$ the series $\sum_{\log p\ge L} w(p)W(\log p)$ converges and is at most $P+C e^{-L/2}$. Conversely, the latter estimate for all $L\ge2$ and all admissible windows at even one fixed $P=\log Q$, $Q\ge2$ an integer, implies the von Koch bound.

**Proof.** The first moment in (22), summed over the dyadic intervals starting at $a$, gives
$$
\int_a^\infty\frac{|\theta(y)-y|}{y^2}dy\ll a^{-1/2}\qquad(a\ge2).
$$
A sharp cutoff in partial summation would leave a boundary term. Instead take $a=Y/e$, $b=e^{T-u+R+1}$ and
$$
V(s)=\min(W(s-T+u),(R+1-|s-T+u|)_+),\qquad f(y)=V(\log y)/y.
$$
Since $W\le1$, $V$ agrees with the translated window on the sample and vanishes at both enlarged endpoints. It is $1$-Lipschitz. Thus $f$ is absolutely continuous on $[a,b]$ and $|f'(y)|\le2/y^2$ almost everywhere. Partial summation gives
$$
\sum_{a<p\le b}(\log p)f(p)=\int_{\log a}^{\log b}V(s)ds
-\int_a^b(\theta(y)-y)f'(y)dy.
$$
The sum dominates the original sample by nonnegativity and $w(p)\le(\log p)/p$. Periodization bounds the first integral by $P$, proving (24). Translating $W$ and taking the supremum over finite upper endpoints gives the assertion about the series.

Conversely, translate the series estimate back to bound any finite sample. Take equal masses at 0 and $\log 2$ and choose $s$ as in the first half of the proof of Theorem 7. Then $Y\ge b^{E+\kappa^2J}$, so $C/\sqrt Y<2b^{-E/2}$ at all sufficiently large bases. Theorem 7 at $\beta=1/2$ and Lemma 3 give the conclusion.

## 10. The remaining pointwise question

Take $\beta=1/2$ and $k=2$ in Theorem 2. For every fixed $q>1$, even with exact samples, the estimate
$$
H_U(x)=o(\log^2 x/\sqrt x)
$$
would be equivalent to $\psi(x)-x=o(\sqrt x\log^2 x)$. Neither the strict sign in (2) nor the linear saving in Theorem 12 supplies this conclusion. Formula (4) subtracts two slopes. Bounding the three values by their individual deficits loses the cancellation between those slopes. The fixed-frequency limit in Theorem 11 also gives no uniform control over nearby ordinates at increasing heights. Goldston and Suriajaya [12, Corollary 2] study such improvements with additional pair-correlation hypotheses. The uniform little $o$ estimate remains open in this work.

## 11. Formal verification

The Lean 4.36.0 package [`VonKochPrimeError`](../lean/VonKochPrimeError.lean) uses Mathlib [13], PaperLib [9] and the logarithmic integral in Tau Ceti [14]. The pinned dependency [5] contains the port of the OpenAI proofs [6], including the Gaussian formula, rounding and both comparisons. Its source notice records the changes for this Lean version. The code uses Mathlib's `RiemannHypothesis`. It quantifies over zeros other than the trivial zeros and excludes the point 1.

**The equivalences.** The modules `SingleFinite` and `SingleCriterion` give Theorems 1 and 5 before applying a proof of RH. The check `Single.lean` excludes the arithmetic comparison from these imports. The modules `SquarePrecision`, `PrimeRates` and `SquareCriteria` prove the reconstruction and rate statements of Theorem 2. The check `Squares.lean` expands the three arguments and the data hypothesis. Lean uses the conditional von Koch estimates in [9] for the forward implication of Lemma 3.

**The comparison.** The modules `Detection` and `Recovery` give the two directions of Theorem 7. The modules `PowerMoments`, `ScaledTests`, `GenericTests` and `Margins` cover the variations in Section 5. The module `PrimeTests` applies Proposition 8 at two dilations. Its proof term uses both comparisons and the rounding theorem. The check `PackageProofs.lean` verifies those dependencies and excludes the upstream final zero-location theorems, the Lindelöf conclusion and the PaperLib RH axiom.

**The applications.** The modules `GapExpansion`, `GapThreshold` and `MeasuredOrder` cover Section 7. The module `Adaptive` proves Theorem 12 with RH explicit, using the Hann formula of [9]. The integrated argument in Section 8 gives the same estimate directly from (6). The modules `Unconditional` and `FromPrimes` supply the local proof of RH in 20 and 34 applications respectively. The modules `LargeValues`, `Moments` and `Endpoint` prove Theorems 13 and 14. Lean uses the finite cutoff at height $X$ in Theorem 13. The calculations with samples and the bounds on the three prime errors require no hypothesis about pair correlation or independence of the ordinates.

Run `lake build` in the [Lean package](../lean), followed by `lake env lean checks/Audit.lean`. Replay from an empty Lean kernel checked 124,580 declarations for the 73 local modules and their dependencies. Nanoda independently checked the full export of 1,291 local logical declarations with their dependencies, 126,100 declarations in total. The following lines are verbatim output from `#print axioms`.

```
'MathPapers.VonKochPrimeError.Single.primeSum_iff_von_koch' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.Single.square_iff_von_koch' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.rate_iff_quasi' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.rh_from_prime_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.FromPrimes.primeSum_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.FromPrimes.stable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.FromPrimes.order_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.common_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.Unconditional.common_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.Unconditional.strong_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.FromPrimes.large_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.FromPrimes.uniform_samples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For comparison, [`checks/PaperLibCorollaries.lean`](../lean/checks/PaperLibCorollaries.lean) imports the separate PaperLib RH assertion. The package does not import this file. For the bound from $e^{120}$ this route gives the following output.

```
'MathPapers.VonKochPrimeError.ViaPaperLib.common_saving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.PaperLib.NumberTheory.LSeries.RiemannHypothesis.0.PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx]
```

**AI-assistance disclosure.** Peter Hense is the sole author and is responsible for the mathematics, formalization and text. AI coding agents, including OpenAI Codex, assisted with the arguments, Lean code and drafting. The Lean 4.36.0 kernel independently checked the formal proofs. The `#print axioms` audit reports their logical dependencies.

## References

1. Helge von Koch. [Sur la distribution des nombres premiers](https://doi.org/10.1007/BF02403071). Acta Mathematica 24 (1901), 159–182.

2. OpenAI. [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf). Preprint, 2026. Sections 1, 3 and 5.

3. Daniel R. Johnston. [On the average value of π(t) − li(t)](https://arxiv.org/abs/2201.06184v2). 2022.

4. Masatoshi Suzuki. [Aspects of the screw function corresponding to the Riemann zeta function](https://arxiv.org/abs/2206.03682v4). 2023.

5. Peter Hense. [The Lindelöf hypothesis via averaged prime sums](https://github.com/phense/math-papers/tree/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis). Preprint and Lean sources, revision 30e956de5b79, 2026. Sections 3–5.

6. OpenAI. [The extended Riemann hypothesis for Dedekind zeta functions, Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). Revision 0a7d702ba75d, 2026. Primes, Price, Activation, Comparison and DigitSum.

7. Hugh L. Montgomery and Robert C. Vaughan. Multiplicative Number Theory I. Classical Theory. Cambridge University Press, 2007.

8. E. C. Titchmarsh. The Theory of the Riemann Zeta-Function. Second edition, revised by D. R. Heath-Brown. Oxford University Press, 1986.

9. Google DeepMind. [Formal Papers, PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib). Revision 5db6070952ae, 2026. VonKoch, ZetaZeroSums, GonekSieve, PsiExplicitFormula and Landau.

10. Lowell Schoenfeld. [Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II](https://doi.org/10.1090/S0025-5718-1976-0457374-X). Mathematics of Computation 30 (1976), 337–360.

11. E. S. Lee and P. Nosal. [Sharper bounds for the error in the prime number theorem assuming the Riemann Hypothesis](https://arxiv.org/abs/2312.05628v4). 2025.

12. D. A. Goldston and A. I. Suriajaya. [The prime number theorem and pair correlation of zeros of the Riemann zeta-function](https://arxiv.org/abs/2205.06503v2). 2022.

13. The Mathlib Community. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib). Version 4.36.0, revision fc4f59e577fe, 2026.

14. Tau Ceti Project. [Tau Ceti, LogIntegral](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/SpecialFunctions/LogIntegral.lean). Revision d91980bdc255, 2026.
