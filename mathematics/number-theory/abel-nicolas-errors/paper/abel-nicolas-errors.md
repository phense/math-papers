# Recovering the Nicolas Error from the Abel Remainder

Peter Hense

2026-12-28

## Abstract

Assume the Riemann hypothesis and put $u=\log x$. The normalized errors in prime counting and in Chebyshev's theta function differ by $O(1/u)$. Multiplying their difference by $u$ reveals the oscillation of the Abel remainder. We recover the centered error in Nicolas's primorial product from future values of the centered remainder, and the remainder from past values of the product error. The two weighted integrals have errors $O(u^4 e^{-u/2})$ and $O(u^5 e^{-u/2})$, respectively. On the limiting profiles a single exponential kernel gives exact recovery in opposite time directions. In either direction, truncation of this kernel at $r\log u$ gives arithmetic error $O(1/u)$ exactly when $r\ge 2$. We identify the joint logarithmic law without assuming simple zeros or linearly independent ordinates. The variances agree, the correlation lies strictly between $3953/4000$ and one, and a small positive shift of the product observation increases it.

**MSC 2020** 11N05, 11M26, 11N37

**Keywords** prime counting, primorials, Mertens product, limiting logarithmic distribution, Riemann hypothesis

## 1. Two recovery formulas

Write $\pi(x)$ for the number of primes at most $x$ and $\theta(x)=\sum_{p\le x}\log p$. All logarithms are natural. We take $\mathrm{Li}(x)=\int_2^x dt/\log t$ and write $\gamma_E$ for Euler's constant. The primorial $n_x=\prod_{p\le x}p$ satisfies $n_x/\varphi(n_x)=\prod_{p\le x}(1-1/p)^{-1}$ and $\log n_x=\theta(x)$. We compare the errors in counting these primes and in estimating the product.

$$
\begin{aligned}
D(x)&=\pi(x)-\mathrm{Li}(x)-\frac{\theta(x)-x}{\log x},\\
Q(x)&=\log\prod_{p\le x}(1-1/p)^{-1}-\gamma_E-\log\log\theta(x).
\end{aligned}
\tag{1}
$$

The jumps of the two prime sums in $D$ cancel. The jumps in $Q$ remain. We use $D$ for $x\ge 2$ and $Q$ for $x\ge 3$, where $\theta(x)>1$. Put $x=e^u$ and set

$$
X(u)=u^2 e^{-u/2}D(e^u)+2,\qquad
Y(u)=u e^{u/2}Q(e^u)-2.
\tag{2}
$$

Prime squares account for the two centering constants. We state the analytic results under the Riemann hypothesis (RH). Section 8 records two ways to supply this hypothesis in Lean.

### 1.1. Recovery on the arithmetic domain

For $u\ge s\ge\log 3$ define

$$
\begin{aligned}
\mathcal F X(u)
  &=-2+\left(1+\frac1u\right)(X(u)-2)
      -\int_0^\infty e^{-t/2}\frac{u}{u+t}(X(u+t)-2)dt,\\
\mathcal P_s Y(u)
  &=2+\frac{u}{u+1}(Y(u)+2)
      -u^2 e^{-u/2}\int_s^u\frac{e^{v/2}}{(v+1)^2}(Y(v)+2)dv.
\end{aligned}
\tag{3}
$$

**Theorem 1 (Weighted arithmetic recovery).** Assume RH. Both integrals in (3) converge absolutely for every $u\ge s\ge\log 3$. For fixed $s$ and all sufficiently large $u$,

$$
\begin{aligned}
|Y(u)-\mathcal F X(u)|&\le 8u^4 e^{-u/2},\\
|X(u)-\mathcal P_s Y(u)|&\le 25u^5 e^{-u/2}.
\end{aligned}
\tag{4}
$$

The first estimate is independent of $s$. The threshold in the second may depend on $s$.

The future of $X$ and the past of $Y$ thus give accuracy to every fixed inverse power of $u$. Both estimates follow from one continuous primitive. Its derivative determines $D$. After a change of weight its derivative gives a tail integral for $Q$.

### 1.2. A fixed kernel

Let $\varepsilon=1$ or $-1$. For a bounded measurable function on the whole line put

$$
T_\varepsilon F(u)=F(u)-\int_0^\infty e^{-t/2}F(u+\varepsilon t)dt.
\tag{5}
$$

Write $T_+$ and $T_-$ for the two directions. Each operator has norm at most 3 in the supremum norm. The future integral defining $T_+$ needs only a right half-line. The full past required by $T_-$ extends beyond the domain of $Y$.

Under RH let $\Gamma$ be the set of distinct signed ordinates of the nontrivial zeros of the Riemann zeta function. For $\gamma\in\Gamma$ write $\rho=\rho_\gamma=1/2+i\gamma$, $r_\gamma=|\rho|$ and $m_\gamma$ for the multiplicity. Define

$$
\begin{aligned}
a_\gamma&=-\frac{m_\gamma}{\rho^2},&
A(u)&=\sum_{\gamma\in\Gamma}a_\gamma e^{i\gamma u},\\
c_\gamma&=\frac{m_\gamma}{r_\gamma^2},&
B(u)&=\sum_{\gamma\in\Gamma}c_\gamma e^{i\gamma u}.
\end{aligned}
\tag{6}
$$

Here and below a sum over $\gamma$ includes both signs. The two series converge absolutely and uniformly on the real line by (11).

**Theorem 2 (Recovery of the profiles).** Assume RH. We have

$$
X(u)=A(u)+O(1/u),\qquad Y(u)=B(u)+O(1/u)
\quad (u\to\infty).
\tag{7}
$$

At every real $u$ the identities $T_+A=B$ and $T_-B=A$ hold. The multiplier of $T_+$ at $\gamma$ is $-\rho/(1-\rho)$ and has modulus one. On the arithmetic domain,

$$
Y(u)=X(u)-\int_0^\infty e^{-t/2}X(u+t)dt+O(1/u).
\tag{8}
$$

One can also use finite intervals in both directions. Cutting (5) at $2\log u$ gives (8) with the same order of error and gives the reverse estimate using only $Y$ on $[u-2\log u,u]$. Theorem 5 proves that no smaller constant multiple of $\log u$ works for either truncation. The obstruction comes from the positive mean square of $X-Y$, computed in Section 6.

## 2. Earlier expansions and limiting laws

Hense [1, Theorem 1, (2)] gives the first estimate in (7). His $R_2$ equals $X$ and his zero series has the opposite sign to our $A$. For the second estimate, Nicolas [2, (1.9), (1.18) and Proposition 2.1, (2.16)] uses

$$
f(x)=e^{\gamma_E}\log\theta(x)\prod_{p\le x}(1-1/p),
\qquad W_N(x)=\sum_\gamma\frac{m_\gamma x^{i\gamma}}{\rho(1-\rho)}.
$$

Here $W_N$ denotes his $W$ under RH. We have $Q=-\log f$ and $W_N(e^u)=B(u)$ since $1-\rho=\overline\rho$. Multiplying his bounds for $\log f$ by $-\sqrt{x}u$ reverses them. Subtracting $2+B(u)$ gives

$$
-\frac{2.062}{u}\le Y(u)-B(u)\le-\frac{0.055}{u}
\qquad (x\ge 10^9).
\tag{9}
$$

Termwise integration of the two published expansions suffices for (8). But (9) rules out $Y(u)-B(u)=o(1/u)$. The extra precision in (4) comes from keeping the arithmetic remainder inside the integral.

Robin [3, pp. 258, 261–262, (4) and (8)] writes $\mathrm{Li}$ for the principal value, denoted here by $\mathrm{li}(x)=\mathrm{Li}(x)+\mathrm{li}(2)$. For modulus one, subtracting $\mathrm{li}(2)$ gives his expansion in our normalization. The leading term of $\mathrm{Li}(\theta(x))-\pi(x)$ is $\sqrt{x}(2-A(u))/u^2$. To check the sign, put $S(x)=\theta(x)-x$. Under RH, $S(x)=O(\sqrt{x}u^2)$ by Section 3. Since $\mathrm{Li}''(t)=-1/(t\log^2t)$, Taylor expansion between $x$ and $\theta(x)$ gives

$$
\mathrm{Li}(\theta(x))-\pi(x)=-D(x)+O(S(x)^2/(xu^2))
                             =-D(x)+O(u^2).
$$

Robin's $O(\sqrt{x}/u^3)$ remainder absorbs the constant and the Taylor error. Mehdi-Nezhad and Rahimi [4, proof of Lemma 3.2] also evaluate the integral of $S(t)/(t\log^2t)$ that occurs in $D$. For the product, Kalyabin [5, (1.4)–(1.8) and (2.3)–(2.10)] integrates by parts with $\int_0^x S(t)dt$. The weight $1/(x\log^2x)$ in the primitive of $S$ brings the counting error into both formulas in (3).

Akbary, Ng and Shahabi [6, Theorems 1.4, 1.14 and 2.9] establish limiting laws for vectors of almost periodic errors and a scalar Parseval formula under their respective hypotheses. Uniform convergence in (6) and the vanishing errors in (7) suffice for their existence argument. We will describe the particular law, including its support, by retaining every relation among the ordinates.

To compare scales, let $E_\pi,E_\theta,E_{\pi_\ell}$ be the errors of Bhattacharya, Martin and Simpson [7, Definitions 1.2–1.3 and Theorems 1.4 and 1.17]. They use $\mathrm{li}$ and center the logarithm of the product at $\gamma_E+\log\log x$. Substitution gives

$$
\begin{aligned}
E_\pi-E_\theta
 &=\frac{u}{\sqrt{x}}\bigl(D(x)-\mathrm{li}(2)\bigr)
  =\frac{X(u)-2}{u}-\frac{u}{\sqrt{x}}\mathrm{li}(2),\\
E_{\pi_\ell}-E_\theta
 &=Y(u)+2+\sqrt{x}u\left(\log\log\theta(x)-\log\log x-\frac{S(x)}{xu}\right).
\end{aligned}
\tag{10}
$$

The last term in (10) is $O(u^4 e^{-u/2})$ by Section 4. The same product profile is visible in the explicit formulas of Bhattacharya, Martin and Simpson [7, Propositions 2.1(b) and 2.4(b), proof of Theorem 1.4, (2.5)]. Set their height equal to $x$ and pair positive ordinates with their negatives. Their two formulas become

$$
\begin{aligned}
E_\theta&=-1-\sum_{|\gamma|\le x}\frac{m_\gamma x^{i\gamma}}{\rho}
             +O(u^2/\sqrt{x}+x^{-1/6}),\\
E_{\pi_\ell}&=1-\sum_{|\gamma|\le x}\frac{m_\gamma x^{i\gamma}}{\rho-1}
             +O(u^2/\sqrt{x}+1/u).
\end{aligned}
$$

Subtracting gives $2+B(u)+O(1/u)$ since $1/\rho-1/(\rho-1)=1/r_\gamma^2$. The omitted tail is at most $x^{-1/2}\sum_\gamma m_\gamma/r_\gamma^{3/2}$ by Section 3. Thus the product difference is already on the right scale. The counting difference needs an extra factor of $u$, which magnifies an $O(1/u)$ error to $O(1)$. Bhattacharya, Martin and Simpson [7, Theorem 1.17] assume linear independence for the laws they describe. The law below retains the actual relations among the phases.

## 3. The counting profile

### 3.1. Absolute convergence and the size of the ordinates

For the completed zeta function

$$
\xi(z)=\tfrac12 z(z-1)\pi^{-z/2}\Gamma(z/2)\zeta(z)
$$

the order-one Hadamard product gives $\sum_\gamma m_\gamma/r_\gamma^p<\infty$ for every $p>1$. Under RH the difference of the logarithmic derivatives at 1 and 0 is

$$
\begin{aligned}
\tau=\sum_\gamma\frac{m_\gamma}{r_\gamma^2}
 &=\sum_\gamma m_\gamma\left(\frac1{1-\rho}+\frac1\rho\right)\\
 &=\frac{\xi'}{\xi}(1)-\frac{\xi'}{\xi}(0)
  =2+\gamma_E-\log(4\pi).
\end{aligned}
\tag{11}
$$

Indeed the exponential factors in the product cancel upon subtraction, and $\xi(z)=\xi(1-z)$ doubles the derivative at 1 in the last difference. The factor $(z-1)\zeta(z)$ has logarithmic derivative $\gamma_E$ there. Using $\Gamma'(1/2)/\Gamma(1/2)=-\gamma_E-2\log 2$ gives the last expression. See Nicolas [2, (1.3)] and Google DeepMind [8, HadamardZeta and ZetaZeroOrdinates] for the zero sums and, in the latter source, rational bounds on $\tau$.

For completeness, $0<\tau<47/1000$ follows from elementary estimates. Put $H_n=\sum_{j=1}^n1/j$. The difference $H_n-\log n-\gamma_E$ is the sum over $j\ge n$ of

$$
\log(1+1/j)-\frac1{j+1}
  =\int_0^1\frac{1-t}{(j+t)(j+1)}dt.
$$

It lies between $1/(2(n+1))$ and $1/(2n)$ by comparison with the integral of $t^{-2}$ and a telescoping sum, respectively. Using $5.18737<H_{100}<5.18738$, $4.60517<\log 100<4.60518$ and $2.531<\log(4\pi)<2.532$ gives the claim. To check the decimal bounds one can sum the 100 fractions and use $3.14159<\pi<3.14160$. For the logarithms use $\log 100=6\log 2+2\log(5/4)$ and $\log(4\pi)=3\log 2+\log(\pi/2)$. In each $\log y$ retain the first ten terms of $2\sum_{j\ge0}z^{2j+1}/(2j+1)$, $z=(y-1)/(y+1)$. The tail is at most $2z^{21}/(21(1-z^2))$.

It follows that $1/r_\gamma^2\le\tau<1/16$, so $r_\gamma>4$ and $|\gamma|>7/2$. In particular the conjugate of each zero is different from it. Both series in (6) have absolute coefficient sum $\tau$. The contributions at opposite ordinates are conjugate, so $A$ and $B$ are real.

### 3.2. The contribution of squares

Put $b=\log 2$ and $w(t)=1/(t\log^2t)$. Partial summation gives $\pi(x)=\theta(x)/\log x+\int_2^x\theta(t)w(t)dt$. Integrating the derivative of $t/\log t$ gives $\mathrm{Li}(x)=x/\log x-2/b+\int_2^x t w(t)dt$. Thus

$$
D(x)=\frac{2}{b}+\int_2^x S(t)w(t)dt.
\tag{12}
$$

The endpoint contributes $D(2)=2/b$. We use the RH estimate of Lee and Nosal [9, arXiv v4, Theorem 1.2, (3)],

$$
|S(t)|\le \frac{\sqrt t\log t}{8\pi}(\log t-\log\log t)
\qquad (t\ge2657).
\tag{13}
$$

In particular $|S(t)|\le\sqrt t\log^2t$ eventually. Let $\psi(t)=\sum_{p^k\le t}\log p$, with $k\ge1$. The terms with $k=2$ give $\theta(\sqrt t)=\sqrt t+O(t^{1/4}\log^2 t)$. At most $\log t/b$ higher exponents contribute, each by $O(t^{1/3})$ since $\theta(y)=O(y)$. Consequently

$$
S(t)=\psi(t)-t-\sqrt t+O(t^{1/3}\log^2t).
\tag{14}
$$

The error in (14) costs $O(x^{1/3})$ in (12). For $j=2,3$ set $I_j(x)=\int_2^x t^{-1/2}(\log t)^{-j}dt$. Splitting at $\sqrt{x}$ bounds $I_3$ by $O(x^{1/4})+O(\sqrt{x}/u^3)$. Integration by parts gives $I_2=2\sqrt{x}/u^2-2\sqrt 2/b^2+4I_3$. Thus the square term in (12) contributes $-2\sqrt{x}/u^2+O(\sqrt{x}/u^3)$.

### 3.3. Integrating the zero sum

For $y\ge2$ the integrated explicit formula of Dudek, Grenié and Molteni [10, p. 2] reads

$$
P(y)=\int_0^y(\psi(t)-t)dt
 =-\sum_\gamma\frac{m_\gamma y^{\rho+1}}{\rho(\rho+1)}+E_0(y).
\tag{15}
$$

In the normalization of Google DeepMind [8, ChebyshevPsi1, explicit formula for the first integral],

$$
E_0(y)=-y\log(2\pi)+\mathrm{Re}\frac{\zeta'}{\zeta}(-1)
       -\tfrac12\log\frac{y+1}{y-1}-\frac y2\log(1-y^{-2}).
$$

The last two terms are $O(1/y)$, so $E_0(y)=O(y)$. The zero series is locally uniformly absolutely convergent by (11) and $|\rho+1|\ge|\rho|$. We first integrate by parts with $P$,

$$
\int_2^x(\psi(t)-t)w(t)dt
   =[P(t)w(t)]_2^x-\int_2^x P(t)w'(t)dt.
\tag{16}
$$

The contribution of $E_0$ is bounded independently of $x$ because $t|w'(t)|=w(t)(1+2/\log t)$ is integrable at infinity. Substitute the series into both terms on the right of (16) and integrate each single summand back by parts. This gives

$$
-\sum_\gamma\frac{m_\gamma}{\rho}
      \int_2^x\frac{t^{\rho-1}}{\log^2 t}dt+O(1).
$$

There is no termwise differentiation of the infinite series. For one zero,

$$
\frac1\rho\int_2^x\frac{t^{\rho-1}}{\log^2t}dt
 =\frac{x^\rho}{\rho^2u^2}-\frac{2^\rho}{\rho^2 b^2}
     +\frac{2}{\rho^2}\int_2^x\frac{t^{\rho-1}}{\log^3t}dt.
\tag{17}
$$

The lower endpoints have total absolute value at most $\sqrt 2\tau/b^2$ and the remaining integrals at most $2\tau I_3(x)$, including multiplicities. Combining (12), (14) and (17) and using $x^{1/3}=O(\sqrt{x}/u^3)$ yields

$$
D(x)=\frac{\sqrt{x}}{u^2}\bigl(A(u)-2\bigr)
                  +O(\sqrt{x}/u^3).
\tag{18}
$$

This proves the assertion for $X$ in (7). In particular $Z(u)=X(u)-2$ satisfies $|Z(u)|\le4$ eventually.

## 4. Proof of weighted arithmetic recovery

### 4.1. The error in the logarithm of the product

For $x\ge3$ define

$$
\begin{aligned}
H(x)&=\int_x^\infty S(t)\frac{\log t+1}{t^2\log^2t}dt,\\
P_2(x)&=\sum_{p>x}\left(\log\frac{p}{p-1}-\frac1p\right),\\
R(x)&=\frac{S(x)}{x\log x}-\log\log\theta(x)+\log\log x.
\end{aligned}
\tag{19}
$$

The first integral, denoted by $K$ in Nicolas [2, (1.15)], converges absolutely by (13). Our starting point is

$$
Q(x)=-H(x)-P_2(x)+R(x).
\tag{20}
$$

Google DeepMind [8, MertensThetaTail, decomposition of the modified remainder] gives a formal proof. We include the calculation of the constant and the conventions at the primes.

Put $U(x)=\sum_{p\le x}1/p$ and $g(t)=1/(t\log t)$. For $y>x\ge 3$, partial summation over $(x,y]$ gives

$$
U(y)-U(x)-\log\log y+\log\log x
 =S(y)g(y)-S(x)g(x)-\int_x^y S(t)g'(t)dt.
$$

Here $-g'(t)=(\log t+1)/(t^2\log^2t)$. By (13), $S(y)g(y)\to0$. Thus $U(y)-\log\log y$ has a limit $c_0$ and

$$
U(x)-\log\log x=c_0+S(x)g(x)-H(x).
\tag{21}
$$

For $a>0$, summation by parts gives

$$
\sum_p p^{-1-a}=a\int_1^\infty U(t)t^{-1-a}dt
               =-\log a-\gamma_E+c_0+o(1)
\quad (a\downarrow0).
$$

Indeed $v=a\log t$ changes the main integral into $\int_0^\infty e^{-v}(\log v-\log a+c_0)dv$, where $\int_0^\infty e^{-v}\log v dv=\Gamma'(1)=-\gamma_E$. The difference $U(t)-\log\log t-c_0$ is integrable near 1 and tends to zero at infinity. Its contribution on each fixed initial interval is $O(a)$ and on the rest is bounded by the supremum of its absolute value there. The higher powers in $\log\zeta(1+a)$ tend to

$$
\sum_p d_p,\qquad d_p=\sum_{k\ge2}\frac{1}{kp^k}
                    =\log\frac p{p-1}-\frac1p
                    \le\frac1{p(p-1)}
$$

by dominated convergence. Since $\log\zeta(1+a)=-\log a+o(1)$, comparison yields $c_0+\sum_p d_p=\gamma_E$. Adding $\sum_{p\le x}d_p$ to (21) proves (20).

Both $P_2$ and $R$ are nonnegative. For the first, summing over all integers beyond $x$ gives $P_2(x)\le 1/\lfloor x\rfloor\le 2/x$. For the second put $l=\min(x,\theta(x))$ and $q=\max(x,\theta(x))$. Then

$$
R(x)=\int_x^{\theta(x)}(g(x)-g(t))dt,\qquad
0\le R(x)\le\frac{S(x)^2(1+\log q)}{x\log x\cdot l\log l}.
\tag{22}
$$

In fact $g$ decreases on $(1,\infty)$ and the mean value theorem bounds $|t\log t-x\log x|$ by $|S(x)|(1+\log q)$ throughout the interval. For large $x$, (13) gives $l\ge x/2$, $\log l\ge u/2$, $1+\log q\le 2u$ and $S(x)^2\le xu^4$. Hence $R(x)\le8u^3/x$. The opposite signs in (20) give

$$
|Q(x)+H(x)|\le\max(P_2(x),R(x))\le 8u^3/x.
\tag{23}
$$

### 4.2. Integrating towards infinity

Dividing the weight in $H$ by the weight in (12) gives $(1+\log t)/t$. This quotient cancels the terms involving $S$ when we differentiate

$$
J(x)=H(x)+\frac{1+\log x}{x}D(x).
\tag{24}
$$

Both summands are locally absolutely continuous. At every nonprime we have $H'(x)=-(1+\log x)D'(x)/x$ by (12) and (19). The terms containing $S$ cancel, leaving

$$
J'(x)=-\frac{\log x}{x^2}D(x).
\tag{25}
$$

The formula also holds with right derivatives at primes. The right side is continuous, so (25) integrates across the prime endpoints without a jump term. Now $H(x)\to0$ and (18) gives $(1+\log x)D(x)/x=O(1/(\sqrt{x}u))$. Integrating (25) from $x$ to infinity and setting $t=e^{u+v}$ gives

$$
\begin{aligned}
J(x)&=\int_x^\infty\frac{\log t}{t^2}D(t)dt,\\
u e^{u/2}J(e^u)&=\int_0^\infty e^{-v/2}\frac{u}{u+v}Z(u+v)dv.
\end{aligned}
\tag{26}
$$

By (18), $|Z|\le4$ eventually. Continuity from (12) bounds $Z$ on the remaining compact interval, so $|Z|\le C$ on $[b,\infty)$ for some $C$. Since $0<u/(u+v)\le1$ for $v\ge0$, the integrand in the second line of (26) is bounded in modulus by $C e^{-v/2}$. The integrand in (8) is bounded by $(C+2)e^{-t/2}$. Both integrals converge absolutely for every $u\ge\log 3$. Multiplying the second term of (24) by $u e^{u/2}$ gives $(1+1/u)Z(u)$. Solving for $-H$ yields

$$
Y(u)-\mathcal F X(u)=u e^{u/2}(Q(e^u)+H(e^u)).
\tag{27}
$$

The first bound in (4) follows from (23).

### 4.3. Integrating from a fixed starting point

To eliminate $D$ from the derivative, multiply (24) by $x/(1+\log x)$. In logarithmic time put

$$
L(v)=\frac{e^v}{v+1}J(e^v),\qquad
M(v)=\frac{e^{v/2}}{(v+1)^2}(Y(v)+2).
$$

Differentiating $L$ with (25) gives

$$
L'(v)=\frac{e^v v}{(v+1)^2}J(e^v)-\frac{v}{v+1}D(e^v)
     =\frac{e^v v}{(v+1)^2}H(e^v).
$$

It follows from (2) that the discrepancy

$$
E(v)=L'(v)+M(v)=\frac{e^v v}{(v+1)^2}(H(e^v)+Q(e^v))
\tag{28}
$$

satisfies $|E(v)|\le8v^2$ eventually. At the endpoint, $D(e^u)=L(u)-e^u H(e^u)/(u+1)$. Expressing $H$ through (28) gives the exact equality

$$
X(u)=2+\frac{u}{u+1}(Y(u)+2)
       +u^2 e^{-u/2}\left(L(u)-\frac{u+1}{u}E(u)\right).
$$

The product at $e^v$ includes $p$ at $v=\log p$. Only finitely many primes lie in $[e^s,e^u]$, so $M$ and $E$ are bounded and piecewise continuous on $[s,u]$. The past integral in (3) converges absolutely and vanishes if $s=u$. Only $L$ has been differentiated. Integrating $L'=E-M$ now yields

$$
X(u)-\mathcal P_s Y(u)
  =u^2 e^{-u/2}\left(L(s)+\int_s^u E(v)dv-\frac{u+1}{u}E(u)\right).
\tag{29}
$$

Choose a fixed $v_0\ge s$ such that $|E(v)|\le 8v^2$ for $v\ge v_0$. Then $|L(s)|+\int_s^{v_0}|E(v)|dv$ is a finite constant, hence at most $u^3$ for all sufficiently large $u$. The remaining integral costs at most $8u^3$ and the endpoint costs at most $16u^2\le16u^3$. Substitution in (29) proves the second bound in (4) and completes the proof of Theorem 1.

## 5. Proof of the fixed-kernel formulas

### 5.1. From the weighted estimate to the fixed kernel

The kernel $k(t)=e^{-t/2}$ on $t\ge0$ has integral 2 and first moment 4. In particular $T_+$ takes the constant 2 to $-2$. Since $X=Z+2$, subtraction in (3) and (5) gives

$$
\mathcal F X(u)-T_+X(u)
  =\frac{Z(u)}{u}+\int_0^\infty k(t)\frac{t}{u+t}Z(u+t)dt.
\tag{30}
$$

For $|Z(v)|\le M$ on $v\ge u>0$, the absolute value of (30) is at most $(M+4M)/u$. We may take $M=4$ for large $u$ by (18). Theorem 1 now proves (8).

### 5.2. The phase at each zero

Acting on $e^{i\gamma u}$, the integral in (5) multiplies by $1/(1/2-i\varepsilon\gamma)$. The two multipliers of the difference operators are therefore

$$
\begin{aligned}
1-\frac1{1-\rho}&=-\frac{\rho}{1-\rho}=\frac{c_\gamma}{a_\gamma},\\
1-\frac1\rho&=-\frac{1-\rho}{\rho}=\frac{a_\gamma}{c_\gamma}.
\end{aligned}
\tag{31}
$$

They are complex conjugates of modulus one. In either direction the integral of the sum of absolute values is $2\tau$, so (31) proves $T_+A=B$ and $T_-B=A$ by termwise integration. The same proof works after multiplying the two coefficients at each ordinate by the same phase.

To bound the integrated remainder, suppose $u\ge\log 3$ and $|X(v)-A(v)|\le C/v$ for $v\ge u$. Then

$$
|T_+X(u)-B(u)|\le\frac C u+\int_0^\infty k(t)\frac{C}{u+t}dt
                 \le\frac{3C}{u}.
\tag{32}
$$

Now (8), (18) and (32) give the second assertion of (7), independently of (9). Conversely, using the two published profile estimates in (32) gives (8) directly. This proves Theorem 2.

### 5.3. Why the two directions invert each other

The inversion itself holds for every bounded measurable function on the line. Let $K_\pm=I-T_\pm$. Fubini's theorem applies to $K_-K_+F$ because the double integral of the absolute value is at most $4\lVert F\rVert_\infty$. The argument of $F$ is $u+s-t$, where $s,t\ge0$. On $s\ge t$ put $v=s-t$. Integrating the weight $e^{-t-v/2}$ over $t\ge0$ leaves $k(v)$. The region $s<t$ gives the other translation, and the diagonal has measure zero. Hence

$$
K_-K_+=K_+K_-=K_++K_-,\qquad T_-T_+=T_+T_-=I.
$$

For a weight $e^{-\alpha t}$ with $\alpha>0$, the inner integral would leave $e^{-\alpha v}/(2\alpha)$. Thus the decay rate $1/2$ is forced when the coefficient of each integral is one. On the arithmetic domain the past stops at $\log 3$. Section 7 shows how much of that past is needed.

## 6. The joint law and the direction of a shift

### 6.1. The group of phases

Let $\mathbb T$ be the complex unit circle with multiplication. In the product topology define

$$
z(u)=(e^{i\gamma u})_{\gamma\in\Gamma},\qquad
G=\overline{\lbrace z(u):u\in\mathbb R\rbrace}
       \subseteq\mathbb T^\Gamma.
$$

This compact group records the relations among the ordinates. Let $\mu$ be its Haar probability. For $z\in G$ put

$$
\mathcal A(z)=\sum_\gamma a_\gamma z_\gamma,\qquad
\mathcal B(z)=\sum_\gamma c_\gamma z_\gamma,\qquad
F_h(z)=(\mathcal A(z),\mathcal B(z(h)z)).
\tag{33}
$$

The coordinate relation $z_{-\gamma}=\overline{z_\gamma}$ holds on the orbit and therefore on its closure. By (11) the sums define continuous real functions. In particular $F_h(z(u))=(A(u),B(u+h))$.

**Theorem 3 (Joint logarithmic law).** Assume RH and fix $h\in\mathbb R$. For $s\ge\log 3$ with $s+h\ge\log 3$ and every continuous $g:\mathbb R^2\to\mathbb R$,

$$
\lim_{U\to\infty}\frac1{U-s}\int_s^U g(X(u),Y(u+h))du
     =\int_G g(F_h(z))d\mu(z).
\tag{34}
$$

The unique limiting probability $\nu_h$ is the image of $\mu$ by $F_h$. Its support is $F_h(G)$.

**Proof.** For a finitely supported integer family $n=(n_\gamma)$, the character $\prod z_\gamma^{n_\gamma}$ restricts to $e^{i\lambda u}$ with $\lambda=\sum n_\gamma\gamma$. If $\lambda=0$ it equals 1 on $G$. Otherwise translation by $z(\pi/\lambda)$ changes its sign, so its Haar integral is zero. Its time average for $\lambda\ne0$ has modulus at most $2/(|\lambda|(U-s))$. Finite linear combinations of these characters contain the constants, separate points and are closed under conjugation. Stone–Weierstrass and the unit mass of both averages prove (34) for the profile pair by uniform approximation of $g\circ F_h$.

On every compact arithmetic interval $X$ is continuous by (12) and $Y$ is bounded and measurable, with only finitely many possible jumps. By (7) the distance between $(X(u),Y(u+h))$ and $F_h(z(u))$ tends to zero, since $h$ is fixed. Both pairs lie in a fixed compact rectangle. Uniform continuity of $g$ there makes the difference of the integrands tend to zero. The integral over a fixed initial interval divided by $U-s$ tends to zero as well. This proves (34), including polynomial tests of every degree. The measure is determined by the bounded continuous tests. Every nonempty open subset of $G$ has positive Haar measure, as finitely many translates cover $G$. The preimage of a neighborhood of any point of $F_h(G)$ is such a set. Outside the compact image there is an open neighborhood of measure zero. $\square$

Since $du=dx/x$, (34) gives logarithmic averaging in $x$. At $h=0$ it answers the question for the simultaneous pair. It also gives the characteristic function at $(v,w)$ as the integral of $\exp(i v\mathcal A(z)+i w\mathcal B(z(h)z))$ against $\mu$. No independent choice of the coordinates is required.

### 6.2. The variance and the gap

Let $C(h)$ and $\mathrm{Corr}_{\nu_h}$ denote the covariance and the Pearson correlation of the two coordinates under $\nu_h$. Set

$$
V=\sum_\gamma\frac{m_\gamma^2}{r_\gamma^4},
\qquad W=\sum_\gamma\frac{m_\gamma^2}{r_\gamma^6}.
\tag{35}
$$

**Theorem 4 (Moments and lag).** Assume RH. Both means vanish and both variances equal $V>0$ for every $h$. At zero lag,

$$
\begin{aligned}
C(0)&=V-W/2,\\
\lim_{U\to\infty}\frac1{U-s}\int_s^U(X(u)-Y(u))^2du&=W>0
\qquad(s\ge\log 3),\\
\frac{31}{32}<\frac{3953}{4000}
   &<\mathrm{Corr}_{\nu_0}=1-\frac{W}{2V}<1 .
\end{aligned}
\tag{36}
$$

For all real $h$,

$$
C(h)=\sum_\gamma c_\gamma^2
  \left[\left(1-\frac1{2r_\gamma^2}\right)\cos(\gamma h)
             +\frac{\gamma}{r_\gamma^2}\sin(\gamma h)\right].
\tag{37}
$$

The two profiles have the same autocovariance at every lag. The cross-covariance satisfies

$$
C'(0)=V-\frac W4=\frac{V+C(0)}{2}>0.
\tag{38}
$$

In particular the correlation with $Y(u+h)$ is larger than at zero for every sufficiently small positive $h$ and smaller for every sufficiently small negative $h$.

**Proof.** Each coordinate character has integral zero since $\gamma\ne0$. For a product of the real sums in (33) conjugate the second sum. Absolute convergence bounds the sum of absolute products by $\tau^2$. The orthogonality calculation in Theorem 3 gives

$$
\int_G z_\gamma\overline{z_\delta}d\mu(z)
   =\begin{cases}
     1&\gamma=\delta,\\
     0&\gamma\ne\delta.
   \end{cases}
$$

All copies with ordinate $\gamma$ have the same character. Their coefficients add before multiplication, giving $m_\gamma^2$ in (35). Because $|a_\gamma|=c_\gamma$, the diagonal for either variance is $\sum_\gamma c_\gamma^2=V$. These sums converge by (11). The positive value of $\tau$ implies that some coefficient is nonzero, so $V,W>0$.

For the mixed product the diagonal is $\sum_\gamma a_\gamma c_\gamma e^{-i\gamma h}$. Taking the real part and using

$$
\frac{a_\gamma}{c_\gamma}=1-\frac1\rho
      =1-\frac1{2r_\gamma^2}+i\frac{\gamma}{r_\gamma^2}
$$

gives (37). In particular $C(0)=V-W/2$. Apply (34) to $(v,w)\mapsto(v-w)^2$ to obtain $2V-2C(0)=W$. Division by $V$ gives the correlation in (36). Already $r_\gamma>4$ implies $W<V/16$ and gives the lower bound $31/32$. Pairing just one copy of each zero with one copy of its distinct conjugate gives the uniform inequality

$$
\frac2{r_\gamma^2}\le\tau,\qquad
\frac{W}{2V}\le\frac{\tau}{4}<\frac{47}{4000}.
\tag{39}
$$

This proves the stronger bound without numerical data on individual zeros.

**Differentiating the covariance.** For $\mathcal H=\mathcal A$ and for $\mathcal H=\mathcal B$, the diagonal calculation gives

$$
\int_G\mathcal H(z)\mathcal H(z(h)z)d\mu(z)
      =\sum_\gamma c_\gamma^2\cos(\gamma h).
\tag{40}
$$

Both autocovariances are even and maximal at zero. Shifting the first observation in place of the second reverses the sign of the sine term in (37). The derivative of the individual complex mixed term has modulus $|\gamma|c_\gamma^2$. By Section 3,

$$
|\gamma|c_\gamma^2\le\frac{m_\gamma^2}{r_\gamma^3},
\qquad
\sum_\gamma\frac{m_\gamma^2}{r_\gamma^3}
 \le\left(\sum_\gamma\frac{m_\gamma}{r_\gamma^{3/2}}\right)^2<\infty .
$$

Uniform convergence of the derivative series justifies differentiation. The sine term contributes $c_\gamma^2\gamma^2/r_\gamma^2$ at zero. Since $\gamma^2=r_\gamma^2-1/4$, its sum is $V-W/4$. Formula (36) gives (38), and the difference quotient of $C(h)/V$ is positive for all sufficiently small nonzero $h$. $\square$

Figure 1 illustrates the sign in (38) with a finite sum. Lean verifies the derivative of the full covariance series independently of the ordinates used for the plot.

![The two correlation curves and a magnified view of their different slopes at zero.](figures/lag.png)

*Figure 1. Finite sums in (37) and (40) divided by the corresponding finite variance. The calculation pairs the first 100 positive ordinates from mpmath 1.3.0 with their negatives, with unit multiplicities. Each panel uses 601 equally spaced lags, on* $[-0.2,0.2]$ *and* $[-0.002,0.006]$ *respectively. The right panel magnifies the lag and the deviation from one by 1000. These numerical curves carry no certified tail bound.*

## 7. Sharp lengths for the truncated kernels

Write $T_{\varepsilon,L}$ for (5) with the upper limit replaced by $L\ge0$. In particular $T_{\varepsilon,0}$ is the identity. Both intervals lie in the arithmetic domain when $0\le L\le u/2$ and $u\ge2\log 3$.

**Theorem 5 (Length of observation).** Assume RH and fix $r\ge0$. With $L(u)=r\log u$, each of the following equivalences holds as $u\to\infty$.

$$
\begin{aligned}
T_{+,L(u)}X(u)-Y(u)=O(1/u)&\quad\Longleftrightarrow\quad r\ge2,\\
T_{-,L(u)}Y(u)-X(u)=O(1/u)&\quad\Longleftrightarrow\quad r\ge2.
\end{aligned}
\tag{41}
$$

More generally, both estimates fail for every $L$ continuous on a ray with $0\le L(u)\le u/2$ eventually and $2\log u-L(u)\to+\infty$.

**Proof.** Use $(f,g)=(X,Y)$ for $\varepsilon=1$ and $(f,g)=(Y,X)$ for $\varepsilon=-1$. Write $P_f$ and $P_g$ for their respective profiles, so $P_g=T_\varepsilon P_f$. Suppose $|P_f|\le M$ and $|f(v)-P_f(v)|\le C/v$ for $v\ge u/2$. For $0\le L\le u/2$ the error in replacing $f$ by $P_f$ at the endpoint $u$ is at most $C/u$. In the truncated integral it is at most $4C/u$, since $u+\varepsilon t\ge u/2$ and the kernel has mass 2. The omitted integral is bounded by $2M e^{-L/2}$. Consequently

$$
|T_{\varepsilon,L}f(u)-P_g(u)|\le 5C/u+2M e^{-L/2}.
\tag{42}
$$

The constants are independent of $L$. Now $r\log u\le u/2$ eventually for each fixed $r$. If $r\ge2$, (42) and $g(u)-P_g(u)=O(1/u)$ give the two estimates.

The constant function 1 has truncation error $2e^{-L/2}$. To test necessity for $X$ and $Y$, we compute their omitted profile integrals. Translation gives

$$
\begin{aligned}
\int_L^\infty k(t)P_f(u+\varepsilon t)dt
 &=e^{-L/2}\int_0^\infty k(t)P_f(u+\varepsilon L+\varepsilon t)dt\\
 &=e^{-L/2}(P_f-P_g)(u+\varepsilon L).
\end{aligned}
$$

Keeping this term in the estimate that led to (42) gives

$$
T_{\varepsilon,L}f(u)-g(u)
   =e^{-L/2}(P_f-P_g)(u+\varepsilon L)+O(1/u).
\tag{43}
$$

If the left side were $O(1/u)$ and $2\log u-L(u)\to+\infty$, the translated difference would be $O(e^{L(u)/2}/u)=o(1)$. The map $u\mapsto u+\varepsilon L(u)$ is continuous on a ray and tends to infinity since it is at least $u/2$. The image of each sufficiently late ray therefore contains a ray, by the intermediate value theorem. It follows that $(P_f-P_g)(v)\to0$ as $v\to\infty$. Its square would have mean zero. By (7) the square differs from $(X-Y)^2$ by $O(1/v)$, contradicting (36). This rules out every $0\le r<2$ and proves the general assertion. $\square$

At the threshold the observed intervals in the original variable are $[x,x(\log x)^2]$ and $[x/(\log x)^2,x]$. The threshold applies specifically to the two truncated kernels in (41).

## 8. Formal verification

### 8.1. Statements with an explicit hypothesis

The Lean 4.36.0 package `AbelNicolasErrors` uses `RiemannHypothesis` as defined by The Mathlib Community [11, NumberTheory, LSeries, RiemannZeta]. It asserts that every zero of $\zeta$ apart from the trivial zeros at the negative even integers, with the pole at 1 excluded, has real part $1/2$. In the namespace `MathPapers.AbelNicolas` this is the sole hypothesis of `results_of_rh`. Its conclusion `Results` has 27 fields.

The counting estimate specializes Hense [1, Theorem 1 and Section 3] at logarithmic exponent 2 with initial value $2/b$. The proof of (20) uses the tail decomposition of Google DeepMind [8, MertensThetaTail]. The fields `future_integrable` and `past_integrable` certify both integrals in (3) for $u\ge s\ge\log 3$, and `forward_integrable` covers (8) for $u\ge\log 3$. The estimates `weighted_bound` and `past_bound` in (4) hold for sufficiently large $u$. Lean proves the profile identities in `profile_recovery` and deduces the product estimate in (7) via (30)–(32). The comparison (9) and the general Fubini argument in Section 5.3 are independent checks.

The compact group used by Hense [1, Theorems 4 and 5] also has coordinates for other dilations and for repeated zeros. Lean selects one coordinate of speed one per distinct zero. The projection onto these coordinates has compact image containing $z(\mathbb R)$ and contained in its closure. It maps onto $G$ and takes Haar probability to $\mu$ by translation invariance. Both observables factor through this projection. The theorems `joint_mean`, `joint_distribution` and `support_eq` give Theorem 3, including integrability through the jumps of $Y$ in (34).

For the covariance, `lag` sums the real parts of complex products and `lag_formula` gives the sine and cosine expansion (37). The fields `equal_autocovariance` and `derivative` give the equality of the two Haar integrals in (40) and the slope in (38). For Theorem 5, `windows` gives (41). More generally, `short_windows_fail` rules out both estimates for $L$ continuous on a ray with $0\le L(u)\le u/2$ eventually and $2\log u-L(u)\to+\infty$. The checks for integrability, (37), equality in (40) and the general cutoff use only projections from `Results`.

### 8.2. Two applications

**Corollary 6 (Prime-sum application).** The prime-sum theorem of Hense [12, Theorem 1, end of Section 6 and PrimeTests] yields `Results` with no remaining hypothesis.

**Proof.** The cited result `rh_from_prime_sums` has type `RiemannHypothesis`. It uses two dilations, 1 and 2, at powers of a prime at least $10^6$. Substituting it into `results_of_rh` proves `FromPrimes.results`. $\square$

The second application `Canonical.results` substitutes the registered theorem of Google DeepMind [8, RiemannHypothesis] in the same implication. It depends on an additional axiom of type `RiemannHypothesis`.

With private names displayed, `#print axioms` reports the dependencies of the conditional theorem, the prime-sum theorem and the two applications in that order.

```text
'MathPapers.AbelNicolas.results_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.rh_from_prime_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.AbelNicolas.FromPrimes.results' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.AbelNicolas.Canonical.results' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.PaperLib.NumberTheory.LSeries.RiemannHypothesis.0.PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx]
```

After a clean build, `lake env python3 -B checks/verify.py --jobs 12 --replay` re-elaborated all 17 local modules in an empty directory and found no proof placeholders. Of 56 audited theorems, 55 use exactly the three standard axioms above. Only `Canonical.results` adds the RH axiom. Starting with an empty environment at trust level zero, Lean replayed 128,583 declarations across these proofs.

**AI-assistance disclosure.** Peter Hense is the sole human author and takes responsibility for the mathematics, formal proofs and text. OpenAI Codex assisted with the research, proofs, Lean code, figure and manuscript. The Lean 4.36.0 kernel independently checked the formal derivations. The `#print axioms` audit distinguishes the two sources of the zero-location input.

**License.** The author's original work is licensed under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0). Third-party works retain their own licenses.

## References

1. Peter Hense. [Prime powers and the oscillatory structure of the Abel remainder](https://github.com/phense/published-papers/tree/340817bb8517f64de4d47efda6e3130957d5ad5a/mathematics/number-theory/signed-abel-remainder). Zenodo, version 1.0.0, preprint and Lean sources, 2026. [DOI 10.5281/zenodo.25241774](https://doi.org/10.5281/zenodo.25241774). [aiXiv:2612.05852](https://aixiv.online/abs/2612.05852).
2. Jean-Louis Nicolas. [Small values of the Euler function and the Riemann hypothesis](https://doi.org/10.4064/aa155-3-7). *Acta Arithmetica* 155 (3), 311–321, 2012. [arXiv:1202.0729v2](https://arxiv.org/abs/1202.0729v2).
3. Guy Robin. [Sur la différence Li(θ(x)) − π(x)](https://www.numdam.org/item/AFST_1984_5_6_3-4_257_0/). *Annales de la Faculté des Sciences de Toulouse, Mathématiques* (5) 6 (3–4), 257–268, 1984.
4. Elham Mehdi-Nezhad and Amir M. Rahimi. [The centre of mass of the primes and a reflection of Chebyshev's bias](https://arxiv.org/abs/2611.32537v1). arXiv:2611.32537v1, 2026.
5. Gennadiy Kalyabin. [RH-dependent estimates of remainder in modified Mertens formula](https://arxiv.org/abs/2205.05931v1). arXiv:2205.05931v1, 2022.
6. Amir Akbary, Nathan Ng and Majid Shahabi. [Limiting distributions of the classical error terms of prime number theory](https://doi.org/10.1093/qmath/hat059). *The Quarterly Journal of Mathematics* 65 (3), 743–780, 2014. [arXiv:1306.1657v1](https://arxiv.org/abs/1306.1657v1).
7. Shubhrajit Bhattacharya, Greg Martin and Reginald M. Simpson. [Correlations of error terms for weighted prime counting functions](https://arxiv.org/abs/2507.13504v2). arXiv:2507.13504v2, 2026.
8. Google DeepMind. [Formal Papers, PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib). Lean sources, revision 5db6070952ae, 2026.
9. Ethan Simpson Lee and Paweł Nosal. [Sharper bounds for the error in the prime number theorem assuming the Riemann Hypothesis](https://doi.org/10.1016/j.jnt.2025.12.003). *Journal of Number Theory* 283, 241–258, 2026. [arXiv:2312.05628v4](https://arxiv.org/abs/2312.05628v4).
10. Adrian W. Dudek, Loïc Grenié and Giuseppe Molteni. [Primes in explicit short intervals on RH](https://arxiv.org/abs/1503.05403v2). arXiv:1503.05403v2, 2015.
11. The Mathlib Community. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib). Version 4.36.0, revision fc4f59e577fe, 2026.
12. Peter Hense. [The prime number theorem via averaged prime sums](https://github.com/phense/published-papers/tree/36276967fa29b4339d96ed1c6cc76cd13a48bd5f/02-von-koch-prime-error). Zenodo, version 1.0.0, preprint and Lean sources, 2026. [DOI 10.5281/zenodo.25211110](https://doi.org/10.5281/zenodo.25211110). [aiXiv:2612.05067](https://aixiv.online/abs/2612.05067).
