# Small Prime Factors of Mersenne Numbers and the Order of Two

Peter Hense · 2026-12-25 · [PDF](mersenne-factors-and-orders.pdf) · [Lean sources](../lean/)

MSC 2020 11N25, 11N36, 11R45 · Mersenne numbers, multiplicative order, splitting primes, Selberg sieve

## Abstract

We bound the number of primes $p\le x$ for which $2^p-1$ has a prime divisor at most $p^{1+\epsilon}$ by $O(\epsilon\pi(x))$. The constant is uniform for $x\ge2$ and $\epsilon\ge0$. At most $O(x/\log^2 x)$ odd primes $q\le x$ give two an order that is a prime power. Both estimates follow from a sieve on $q-1$ in which a fixed divisor of the residual index selects the splitting field. We also count all small prime divisors with logarithmic weights. The resulting error in a truncated Möbius sum is quadratic in the length parameter. A short-order criterion distinguishes a Mersenne prime from a proper prime factor.

## Two ways of counting the same pairs

Write $M_p=2^p-1$ for prime $p$. For an odd prime $q$ set

$$
d(q)=\mathrm{ord}_q(2),\qquad i(q)=\frac{q-1}{d(q)}.
$$

The order exceeds one. Thus $q\mid M_p$ if and only if $d(q)=p$. In this case $q=mp+1$ with $m=i(q)$. The number $M_{11}=2047=23\cdot89$ contributes the pairs $(11,23)$ and $(11,89)$ with indices 2 and 8. A bound on the least factor counts 11 at most once. A sum over prime divisors can count both pairs.

All variables $p,q,\ell$ in prime sums or prime counts denote primes. We write $P^-(n)$ for the least prime divisor of $n>1$, $\omega(n)$ for the number of distinct prime divisors and $\pi(x)$ for the prime counting function. Logarithms are natural unless a base is indicated.

**Theorem 1.** With absolute implied constants, for all real $x\ge2$ and $\epsilon\ge0$,

$$
\begin{aligned}
\#\lbrace p\le x:P^-(M_p)\le p^{1+\epsilon}\rbrace
   &\ll \epsilon\pi(x),\\
\#\lbrace 2<q\le x:\omega(d(q))\le1\rbrace
   &\ll x/(\log x)^2.
\end{aligned}
$$

Murata and Pomerance [1, Theorems 3 and 4] obtain under GRH the prime-exponent bound and the bound for prime orders. We include all prime powers in the second count. We make no assertion about their estimate for exponents running through all integers. The analytic input here is the uniform zero-free strip from the work on primitive roots [2] and [3]. We explain below why the fields needed for the sieve inherit this strip and why their main terms have compatible coefficients.

For $h>0$ put $Q_p(h)=\lbrace q:q\mid M_p, q\le p^{1+h}\rbrace$, and let $v_+=\max(v,0)$. Write $\mu$ for the Möbius function.

**Theorem 2.** For each fixed $0<h\le1/64000000$ and all sufficiently large integers $N$ depending on $h$,

$$
\begin{aligned}
\sum_{p\le N}\frac{\log p}{p}|Q_p(h)|&\ll h\log N,\\
\sum_{p\le N}\frac1p\sum_{a\mid M_p}\mu(a)((1+h)\log p-\log a)_+
&=(1+h)\log N+O(h^2\log N).
\end{aligned}
$$

The constants are absolute. Keeping the separate factors in the first estimate permits the second saving of $h$. The unrestricted sum over divisors can have further cancellation. Neither estimate implies infinitude of Mersenne primes.

## A splitting estimate with a fixed radical

Set $\delta=10^{-6}$ and $\sigma=\delta/32$. Choose once and for all a smooth nonnegative function $f$ supported in a compact subinterval of $(0,3)$, at least one on $[1,2]$. Put $F(s)=\int_0^\infty f(v)v^{s-1}dv$. Given a positive integer $m$, choose $t,j$ as follows.

$$
(t,j)=
\begin{cases}
(m/2,2)&8\mid m,\\
(m/2^{v_2(m)},1)&8\nmid m.
\end{cases}
\qquad r=tj,\quad r\mid m,\quad m/4\le t\le m.
$$

For $n$ a multiple of $m$ define

$$
\Theta(n,r;X)=
\sum_{\substack{q>2, n\mid q-1\\r\mid i(q)}}(\log q)f(q/X).
$$

**Lemma 3.** Uniformly for $X\ge2$, $n\le\sqrt{3X}$ and $m\mid n$,

$$
\Theta(n,r;X)=\frac{XF(1)}{D}+O(X^{1-\delta}D),
\qquad D=\varphi(n)t.
$$

The essential restriction is that $r$ depends only on $m$. During sieving $n$ will change from $m$ to $me$. A change in the radical degree at that step would also change the sieve density.

### Degree and discriminant

Let $\mu_n$ denote the group of $n$th roots of unity and put $B=\mathbb Q(\mu_n)$, $\alpha=2^{1/r}>0$, $K=B(\alpha)$. Since $r\mid n$, the field $K$ is Galois over $\mathbb Q$. If $y\in B$ satisfies $y^r=2^a$, then $y\overline y$ is rational. Indeed the conjugates of $y$ have the same absolute value and complex conjugation commutes with every automorphism of $B$. Taking the rational 2-adic valuation of $(y\overline y)^r=2^{2a}$ gives $r\mid2a$. Apply this to $y=N_{K/B}(\alpha)$ and $a=[K:B]$.

When $j=1$, $r=t$ is odd, so $t\mid a$ and $a\le t$. When $j=2$ we have $8\mid n$ and $\sqrt2=\zeta_8+\zeta_8^{-1}\in B$ for $\zeta_8=\exp(2\pi i/8)$. Then $t\mid a$ and $\alpha^t=\sqrt2$. Thus $a=t$ in both cases. In particular $[K:\mathbb Q]=D$.

Write $b=\alpha^t$. The relative discriminant divides the discriminant of the power basis, generated up to sign by $t^t b^{t-1}$. The cyclotomic formula and the tower formula give

$$
|\Delta_B|=\frac{n^{\varphi(n)}}{\prod_{\ell\mid n}\ell^{\varphi(n)/(\ell-1)}},
\qquad |\Delta_K|\le|\Delta_B|^t(t^t2^{t-1})^{\varphi(n)}.
$$

Consequently $\log|\Delta_K|\ll D\log(2n)$, and all ramified primes divide $2n$. For $q\nmid2n$ complete splitting is equivalent to $n\mid q-1$ and the solubility of $u^r=2$ modulo $q$. In the cyclic group of order $q-1$, writing $2=g^a$ for a generator $g$ gives $i(q)=\gcd(a,q-1)$. Since $r\mid n$, the second test is precisely $r\mid i(q)$ once the first holds.

### Why the strip applies

Let $E=\mathbb Q(\mu_{12n})$ and $L=KE$. The extension $L/E$ is abelian since an automorphism sends $\alpha$ to a root-of-unity multiple of $\alpha$ and fixes $\mu_r$. Also $L/K$ is abelian by restriction to $E$. The input from [2] in the form of [3, `Hecke/Boundary.lean`, `thm_hecke_zero_free`] is the following. For $12\mid v$ and any finite ray class character $\chi$ over $\mathbb Q(\mu_v)$ of modulus $\mathfrak f$, the continuation of

$$
L(s,\chi)=\prod_{\mathfrak p\nmid\mathfrak f}
(1-\chi(\mathfrak p)(N\mathfrak p)^{-s})^{-1}
$$

has no zeros for $\mathrm{Re}(s)>1-\delta$. This applies also to the trivial character, allowing its pole at one. Use $v=12n$. Abelian reciprocity identifies the characters of $\mathrm{Gal}(L/E)$ with such characters. At an unramified prime whose Frobenius has order $b_0$ in a group of order $g_0$, the local product is

$$
\prod_{\chi}(1-\chi(\mathrm{Frob}_{\mathfrak p})u)^{-1}
=(1-u^{b_0})^{-g_0/b_0},\qquad u=(N\mathfrak p)^{-s}.
$$

This is exactly the Euler factor of $\zeta_L$ over $\mathfrak p$. Omitting the finitely many primes in a common modulus changes the product only by factors without zeros or poles for $\mathrm{Re}(s)>0$. Continuation gives the strip for $\zeta_L$. For $L/K$ the same product has trivial factor $\zeta_K$ and nontrivial Hecke factors holomorphic away from one. Hence a zero of $\zeta_K$ in the strip away from one would be a zero of $\zeta_L$. At one $\zeta_K$ has a pole.

### Passing from ideals to rational primes

For the signature $(r_1,r_2)$ of $K$ put $W=\log|\Delta_K|+D$. The smoothed explicit formula and zero sum in [3, `Splitting/Analytic.lean`, `spl_explicit_formula` and `spl_zero_sum`] give, with nontrivial zeros counted with multiplicity,

$$
\begin{aligned}
\sum_{\mathfrak p}\sum_{a\ge1}(\log N\mathfrak p) f((N\mathfrak p)^a/X)
&=XF(1)-\sum_\rho X^\rho F(\rho)\\
&\quad -(r_1+r_2-1)F(0)+O_f(X^{-1/2}W),\\
\sum_\rho |X^\rho F(\rho)|&\ll_f X^{1-\delta}W.
\end{aligned}
$$

The power saving comes from $\mathrm{Re}(\rho)\le1-\delta$. The decay of $F$ follows by integrating by parts in $\log v$. The zero count in a unit interval at height $T$ is $O(\log|\Delta_K|+D\log(3+|T|))$, so even decay of order three suffices. The term at zero is $O_f(D)$.

A rational prime $q>\sqrt{3X}$ contributes only at residue degree and exponent one. In a Galois field it then gives exactly $D$ ideals if it splits completely and none otherwise, since $q\nmid2n$ for $q>2$ in this range. Smaller primes contribute $O_f(D\sqrt X\log(3X))$ in total. Each has at most $D$ ideals above it and the sum of the weights at powers of a single ideal is at most $\lVert f\rVert_\infty\log(3X)$. The corresponding small rational terms satisfy the same bound after multiplication by $D$. Divide by $D$ and use $\log(2n)\ll\varphi(n)$, which follows from $\varphi(n)^2\ge n/2$ by multiplication over prime powers. This proves Lemma 3. For $n=1,2$ the field is just $\mathbb Q$ and the same proof applies.

## Sieving the residual index

Put $z=X^\sigma$, $R(m)=2m/\varphi(2m)$. For $m\le z$ let $S_m(X)$ count primes $X<q\le2X$ satisfying

$$
m\mid i(q),\qquad \ell\nmid q-1\quad
(2<\ell\le z, \ell\nmid m).
$$

For $m\le z^2$ let $U_m(X)$ impose just $m\mid i(q)$ on the same interval. We claim

$$
S_m(X)\ll\frac{X}{\log^2 X}\frac{R(m)^2}{m^2},
\qquad
U_m(X)\ll\frac{X}{\log X}\frac{R(m)^2}{m^2}.
\tag{1}
$$

For either count enlarge $m\mid i(q)$ to $m\mid q-1$ and $r\mid i(q)$ with the radical chosen in Lemma 3. Use weights $(\log q)f(q/X)$, which dominate $\log X$ on the interval. For squarefree $e$ composed of sieving primes, $e\mid q-1$ changes the weight sum to $\Theta(me,r;X)$. Since $(m,e)=1$, Lemma 3 gives

$$
A_e=\frac{Z}{\varphi(e)}+E_e,\qquad
Z=\frac{XF(1)}{t\varphi(m)},\qquad
|E_e|\ll X^{1-\delta}m^2 e .
$$

Indeed $me\le z^3\le\sqrt{3X}$ for $m\le z$, $e\le z^2$. The upper-bound sieve of Selberg [4, Theorem 30] applied to the nonnegative weights has local densities $g(\ell)=1/(\ell-1)$ and gives

$$
(\log X)S_m(X)\le \frac{Z}{G}+
O\left(\sum_{e\le z^2}3^{\omega(e)}|E_e|\right),\qquad
G=\sum_{\substack{a\le z\\(a,2m)=1}}\mu^2(a)
\prod_{\ell\mid a}\frac{1}{\ell-2}.
$$

The error sum uses only the allowed squarefree divisors. Replacing $\ell-2$ by $\ell-1$ in the denominator shows

$$
G\ge\sum_{\substack{a\le z\\(a,2m)=1}}\frac{\mu^2(a)}{\varphi(a)}
\ge\sum_{\substack{b\le z\\(b,2m)=1}}\frac1b\ge\frac{\log z}{R(m)}.
$$

For the middle inequality group integers by the product $a$ of their distinct prime factors. Their unrestricted reciprocal sum is $\prod_{\ell\mid a}(\ell-1)^{-1}$. In the last inequality, removing the multiples of each successive prime divisor $\ell$ of $2m$ costs at most $1/\ell$ of the remaining sum.

Since $3^{\omega(e)}$ is bounded by the ternary divisor function, the error is $O(X^{1-\delta}m^2 z^4(1+\log z)^2)$. This is $O(X/(m^2\log X))$ because $m^4z^4\le X^{8\sigma}$ and $8\sigma<\delta$. Now $Z\ll XR(m)/m^2$ and $\log z=\sigma\log X$. This proves the first estimate in (1). For $m\le z^2$ use $e=1$ alone. The bound $m^4\le X^{8\sigma}$ again absorbs the error and proves the second estimate.

The cost of summing over $m$ is controlled by

$$
\sum_{m\le u}R(m)^2
\le4u\prod_{\ell>2}\left(1+\frac{(\ell/(\ell-1))^2-1}{\ell}\right)\ll u.
$$

Indeed expand the finite product for each $m$ over squarefree odd divisors and bound the count of multiples of $a$ by $u/a$. The infinite product converges since its factors are $1+O(\ell^{-2})$. Partial summation gives

$$
\sum_{m\le u}\frac{R(m)^2}m\ll\log(2u),\qquad
\sum_{m>u}\frac{R(m)^2}{m^2}\ll 1/u\qquad(u\ge1).
\tag{2}
$$

## Prime powers as orders

Consider $q$ in $(X,2X]$ for which $d(q)$ has no odd prime divisor up to $z$. Choose the largest divisor $m$ of $i(q)$ at most $z^2$. If $m\le z$, an odd $\ell\le z$ prime to $m$ dividing $q-1$ would divide $i(q)$, whence $m\ell\mid i(q)$ and $m<m\ell\le z^2$. Thus $q$ is counted by $S_m(X)$. If $m>z$, use $U_m(X)$. Summing (1) by (2) bounds the total by

$$
O\left(\frac{X}{\log^2 X}+\frac{X}{z\log X}\right)
=O(X/\log^2 X).
$$

It remains to consider $d(q)=\ell^a$ with an odd prime $\ell\le z$. Orders at most $z^2$ account for at most $\sum_{b\le z^2}\omega(2^b-1)\le\sum_{b\le z^2}b\ll z^4$ primes. For a larger order take the least power $\ell^j>z$. It satisfies $\ell^j\le z^2$ and divides $q-1$. There are at most $2X/\ell^j$ such $q$ per base. For $\ell\le\sqrt z$ the reciprocal sum is at most $\sqrt z/z$. Above $\sqrt z$ we have $j=2$ and the reciprocal sum is at most $\sum_{b>\sqrt z}b^{-2}\ll z^{-1/2}$. The additional cost $O(z^4+X/\sqrt z)$ is admissible. Summing dyadically above $\sqrt x$ and bounding the remaining count by $\sqrt x$ proves the second part of Theorem 1.

## Counting exponents and individual factors

Fix $Y<p\le2Y$ and $m\le Y^\sigma$. For each pair with $q=mp+1$, $d(q)=p$ we have $X<q\le2X$ for $X=mY+1$. The prime $p$ exceeds $X^\sigma$ for sufficiently large $Y$ since $\sigma(1+\sigma)<1$. Every other prime divisor of $q-1$ divides $m$. Therefore $q$ is counted by $S_m(X)$. As $m\le X^\sigma$, (1) and (2) yield for $1\le T\le Y^\sigma$

$$
\#\lbrace (p,q):Y<p\le2Y, d(q)=p, i(q)\le T\rbrace
\ll \frac{Y}{\log^2 Y}\sum_{m\le T}\frac{R(m)^2}{m}
\ll\frac{Y\log(2T)}{\log^2 Y}.
\tag{3}
$$

For the first part of Theorem 1 put $T=x^\epsilon$. The cutoff gives $m<p^\epsilon\le T$. For odd $p$ the index is even and at least two. The only pair at $p=2$ is $(2,3)$, possible under the cutoff only if $\epsilon\ge\log(3/2)/\log2$. We can absorb this entire range by the trivial estimate $\pi(x)$, as we can the range $\epsilon\ge\sigma/4$. For smaller $\epsilon$, if $T<2$ the count vanishes. Otherwise $\log(2T)\le2\epsilon\log x$. For $x$ sufficiently large and $Y\ge\sqrt x/2$ we have $T\le Y^\sigma$. Sum (3) over dyadic intervals from $x$ down to $\sqrt x$, including the last interval crossing this point. The result is $O(\epsilon x/\log x)$. The discarded $\sqrt x$ terms are admissible since $\epsilon\ge\log2/\log x$. The prime number theorem gives the claim. On any remaining bounded range of $x$ the same lower bound on nonzero admissible $\epsilon$ allows enlarging the constant.

For Theorem 2 take $T=(2Y)^h$ in (3). Since $h\le\sigma/2$, $T\le Y^\sigma$ for $Y\ge2$. Each term in the first sum of the theorem has weight at most $\log(2Y)/Y$ per pair. Its dyadic contribution is therefore

$$
\ll\frac{\log(2T)}{\log Y}\ll h+\frac1{\log Y}.
$$

Summation gives $O(h\log N+\log\log(3N))$, which is $O(h\log N)$ for $N$ sufficiently large depending on $h$.

Every prime divisor of $M_p$ exceeds $p$, including at $p=2$. A nonunit divisor at most $p^{1+h}<p^2$ must itself be prime. Thus for $H_p=(1+h)\log p$ the exact identity is

$$
H_p-\sum_{a\mid M_p}\mu(a)(H_p-\log a)_+
=\sum_{q\in Q_p(h)}(H_p-\log q)
\le h\log p |Q_p(h)|.
$$

The left side is nonnegative. Divide by $p$ and sum. The first estimate of Theorem 2 bounds the loss by $O(h^2\log N)$. For the remaining sum we need only Mertens' estimate with an absolute constant $C_M$,

$$
\left|\sum_{p\le N}\frac{\log p}{p}-\log N\right|\le C_M
\qquad(N\ge2).
$$

Multiplying by $1+h$ costs at most $(1+h)C_M$. For fixed $h>0$ this is at most $h^2\log N$ once $\log N\ge(1+h)C_M/h^2$. This completes the proof. The two formal sources for $C_M$ are identified in the verification section.

## When the prime factor is the entire number

**Theorem 4.** For an odd prime $q$ write $d=d(q)$ and $L=\log_2 q$. If $d\le L+\sqrt L$, then $d$ is prime. For even $d$ one has $d<2L$ if and only if $q=2^{d/2}+1$. For every prime $q>73$,

$$
d\le L+\log_2(2L)\quad\Longleftrightarrow\quad
q=2^p-1\text{ for some prime }p .
$$

Suppose first that $d$ is composite and $b$ is its largest proper divisor. Then $b\ge\sqrt d$ and $q\nmid2^b-1$. Hence

$$
q\le\frac{2^d-1}{2^b-1}<\frac{2^{d-b}}{1-2^{-b}}.
$$

With $c=\log_2(4/3)<0.42$ this gives $d-L>b-c$ and $L<b^2-b+c<(b-c)^2$. The last step follows from $(1-2c)b>c-c^2$ for $b\ge2$. This proves the first assertion. For even $d$, $2^{d/2}$ has order two modulo $q$, so $q\mid2^{d/2}+1$. The inequality $d<2L$ says $q>2^{d/2}$, giving the second assertion in both directions.

For the last assertion $L<d$ and the assumed upper bound on $d$ gives $2^d\le2Lq<2dq$. In the composite case the preceding quotient bound forces $2^b-1<2d\le2b^2$, hence $b\le6$ by induction from $b=7$. Since $d/b$ is prime and at most the smallest prime factor of $b$, testing $2\le b\le6$ leaves $d=4,6,8,9,25$ after the inequality. The corresponding numbers are

$$
15=3\cdot5,\quad 63=3^2\cdot7,\quad 255=3\cdot5\cdot17,\quad
511=7\cdot73,\quad 33554431=31\cdot601\cdot1801.
$$

The first four have no prime divisor above 73. In the last case every prime divisor is at most 1801, violating $2^{25}<50q$. Thus $d$ is prime and, as $q>73$, odd. Every prime divisor of $2^d-1$ is at least $2d+1$. A cofactor greater than one contradicts $2^d<2dq$. Conversely if $q=2^p-1$ then $d=p$ and $2^p/q=1+1/q<2L$. The threshold matters. At $q=73$ the order is nine and the logarithmic inequality holds.

## How many distinct factors can occur?

**Theorem 5.** Let $w=\omega(M_p)$ and $a=(\log2)/2$. For prime $p\ge3$ one has $(2p)^w w!<2^p$. For prime $p\ge5$ one has

$$
(2p)^w\prod_{j=0}^{w-1}(3j+1)<2^p.
$$

For every $C>a(1-\log a)/2$ and all sufficiently large prime $p$,

$$
w<a\frac p{\log p}+C\frac p{(\log p)^2}.
$$

Order the factors as $q=2pk+1$ by increasing positive $k$. Their product divides $M_p$. Distinct positive integers give the factorial estimate. Since $p$ is odd, $2^{(q-1)/2}\equiv1\pmod q$, so $q\equiv\pm1\pmod8$. For $p\ge5$ also $q\ne3$. For $p$ congruent to $1,5,7,11$ modulo 12 respectively, the allowed $k$ in the first block from 1 to 12 are

$$
(3,8,11,12),\quad (3,4,7,12),\quad (5,8,9,12),\quad (1,4,9,12).
$$

These lists follow by deleting $2pk+1$ divisible by three or congruent to three or five modulo eight. Each list dominates $(1,4,7,10)$ coordinatewise, and subsequent blocks add twelve. This proves the product bound.

For the asymptotic estimate let $A(t)$ count the distinct factors up to $t$. They occupy two reduced classes modulo $8p$, given by 1 modulo $p$ and $\pm1$ modulo eight. For $t>8p$ the Brun–Titchmarsh inequality [5] gives

$$
A(t)\le\frac{4t}{\varphi(8p)\log(t/(8p))}
=\frac{t}{(p-1)\log(t/(8p))}.
$$

Fix $c>0$ and take $U=cp^2$. Since $\sum_{q\mid M_p}\log q<p\log2$, discarding negative terms gives

$$
w\log U-p\log2<\sum_{\substack{q\mid M_p\\q\le U}}\log(U/q)
=\int_1^U A(t)\frac{dt}t.
$$

Up to $V=U/(\log p)^2$ use $A(t)\le t/(2p)$, at cost $O_c(p/\log^2 p)$. On $[V,U]$ the denominator $\log(t/(8p))$ equals $\log p+O_c(\log\log p)$ uniformly. The integral is at most $(c+o(1))p/\log p$. Divide by $2\log p+\log c$ and expand to get the second coefficient $(c-a\log c)/2+o(1)$. Differentiation gives the minimum at $c=a$. This proves Theorem 5.

## Formal verification

Run `lake build` in `lean`. In `lean/splitting` run `lake env true`, `python3 prepare.py` and `lake build` in that order. The preparation step applies the Lean 4.34.1 compatibility patches supplied by the pinned OAI library.

Both packages restrict `JointEnvelope` to $n>2$. This ensures that $K$ contains a nonreal root of unity and is totally complex, as required in `JointField`. For $m=1,2$ both packages use `jointScreened_small`. Dropping $m\mid i(q)$ leaves the upper sieve for $q-1$. Its bound is $O(XR(m)/\log^2 X)$, which gives the first bound of (1) since $R(m)\le4R(m)^2/m^2$ for these two indices. For the second bound, $U_m(X)\le\pi(2X)\ll X/\log X$ suffices here.

The first four declarations in Lean 4.36.0 take `JointDensity` as an explicit premise. It supplies the weight and estimate of Lemma 3 for $n>2$. Theorems 4 and 5 have no analytic premise. In Lean 4.34.1, `JointMain` proves `jointDensity_full` from the Hecke theorem of [3]. This package proves both parts of Theorems 1 and 2 without a density hypothesis. No compiled Lean module crosses versions.

For Theorem 2 the Lean 4.36.0 proof takes $C_M=7$ from [6, `EulerProduct.MeisselMertens`]. The Lean 4.34.1 proof uses `tidalInput_full` in `TidalFull`. It obtains an absolute $C_M>0$ from `Erdos970.Mertens.E₁p.bounded` in the patched `PrimeNumberTheoremAnd` library [7], imported through `ArtinPrimitiveRoots`. At integer $N$, the primes in $(0,N]$ in this estimate are exactly the primes in `N.primesLE`.

The formal order count also includes $q=2$, using the convention that zero has order zero. Here are the axiom lists with line wrapping adjusted.

Lean 4.36.0 in `MersenneFactorsAndOrders.lean`

```text
'MersennePrimes.jointBad_all_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.jointOrder_all_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.weightedFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.weightedLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.primeFactors_second_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.TwoSamplesBridge.inverse_artin_spectral_gap_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.Round16Struct.narrow_strip_prime_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.Round16Struct.inverse_artin_fermat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.Round16Struct.mersenne_omega_factorial_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.Round18B.mersenne_omega_mod24_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean 4.34.1 in `OrderEstimates.lean`

```text
'MersennePrimes.jointBad_all_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.jointOrder_all_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.silverGlobal_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.silverLaw_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### AI assistance

Peter Hense is the sole author and takes responsibility for the statements, proofs and references. AI coding agents assisted with the research, formalization and drafting. The Lean 4.36.0 kernel independently checked the main package. The separate Lean 4.34.1 kernel checked the unconditional order estimates against the pinned dependencies. The `#print axioms` results above record the logical dependencies of the named declarations.

## References

1. Leo Murata and Carl Pomerance. [On the largest prime factor of a Mersenne number](https://math.dartmouth.edu/~carlp/PDF/murata4.pdf). CRM Proceedings and Lecture Notes 36, 209–218, Theorems 3 and 4, 2004.

2. OpenAI. [Primitive roots for every admissible integer base](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026). Preprint, 4 October, and companion Lean library OAI, 2026.

3. Yao Xu. [Artin's primitive roots in Lean 4](https://github.com/cadamcat/artin-primitive-roots-lean4/tree/0006d5f8a117b80ccf1e78d56a53e11e61dcb9b3). ArtinPrimitiveRoots, Hecke/Boundary and Splitting/Analytic, Lean 4.34.1, 2026.

4. Terence Tao. [254A, Notes 4. Some sieve theory](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/). 21 January, Theorem 30, 2015.

5. Hugh L. Montgomery and Robert C. Vaughan. [The large sieve](https://doi.org/10.1112/S0025579300004708). Mathematika 20, 119–134, 1973.

6. Google DeepMind. [Formal Papers. PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory). Lean sources, NumberTheory, EulerProduct and Sieve, 2026.

7. OpenAI. [Lean 4.34.1 patch for PrimeNumberTheoremAnd](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/patches/PrimeNumberTheoremAnd-lean4341.patch#L13972). OAI, patch line 13972, adding Erdos970/MertensClassical.lean, line 652, 2026.
