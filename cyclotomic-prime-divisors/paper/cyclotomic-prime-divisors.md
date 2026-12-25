# Distinct Prime Divisors of Normalized Cyclotomic Values at Two

Peter Hense · 2026-12-25 · [PDF](cyclotomic-prime-divisors.pdf) · [Lean sources](../lean/)

MSC 2020 11N36, 11N25, 11A41 · cyclotomic polynomials, multiplicative order, linear sieve

## Abstract

For every sufficiently large $X$ we exhibit more than $X^{61/100}$ distinct normalized values of $\Phi_m(2)$ with $m<X$ in each of two classes. We require two distinct prime divisors when $m$ is not congruent to four modulo eight and three when it is. This gives a quantitative unconditional form of the two infinitude assertions in Pomerance's Theorem 2. A second count restricts the odd part of the index to at most two prime factors. Its lower bound exceeds the square root of $X$ by a power. The algebraic step uses congruences modulo a large power of two to rule out prime powers on either side of an Aurifeuillean factorization.

## The two counts

A prime divisor of $2^m-1$ can already have occurred at a smaller index. For example, $\Phi_{18}(2)=57=3\cdot19$, and the order of two modulo three is only two. After removal of the old factor only one prime remains. This distinction matters even when one can prove compositeness.

For an odd prime $q$ write $d(q)=\mathrm{ord}_q(2)$. Put $\delta_m=\ell$ if $m=\ell^j d(\ell)$ for some odd prime $\ell$ and some $j\ge1$, and put $\delta_m=1$ otherwise. Write

$$
\psi_m=\Phi_m(2)/\delta_m,\qquad
\omega(N)=\sum_{q\mid N, q\text{ prime}}1.
$$

All indices are positive integers. Primes in a sum or a count are rational primes, logarithms are natural unless a base is displayed, and $X$ is real. Define

$$
\begin{aligned}
C_1(X)&=\lbrace\psi_m:m<X, m\not\equiv4\pmod8, \omega(\psi_m)\ge2\rbrace,\\
C_2(X)&=\lbrace\psi_m:m<X, m\equiv4\pmod8, \omega(\psi_m)\ge3\rbrace.
\end{aligned}
$$

**Theorem 1.** For all sufficiently large $X$, both $|C_1(X)|$ and $|C_2(X)|$ exceed $X^{61/100}$.

**Theorem 2.** Let $\beta=5001/10000$. Impose $X^\beta<m<X$ in both counts. In the first count require in addition that $m$ be odd and squarefree with $\omega(m)\le2$. In the second require $\omega(m)\le3$. Each restricted set has cardinality at least $cX^\beta/(\log X)^2$ for some absolute $c>0$ and all sufficiently large $X$.

Pomerance [1, Theorem 1] obtains an exponent $3/5$ for composite values in the first class and values other than products of two primes in the second. He observes that the exponent admits improvement. The distinction in Theorem 1 concerns multiplicity. For the distinct-prime conditions Pomerance [1, Theorem 2] proves infinitude under the abc conjecture. Theorem 2 above asks how far the indices can be restricted toward primes. An odd squarefree index with two prime factors is still admissible, so no infinitude assertion for prime indices alone follows.

## Orders and repeated values

For an odd prime $\ell$ let $d=d(\ell)$. In the factorization $2^m-1=\prod_{e\mid m}\Phi_e(2)$ the valuation is zero unless $d\mid m$. For $m=du$ the binomial expansion, first for a prime multiplier and then by iteration, gives

$$
v_\ell(2^{du}-1)=v_\ell(2^d-1)+v_\ell(u).
$$

Indeed a multiplier prime to $\ell$ leaves the valuation unchanged, while raising $1+\ell^a b$ with $\ell\nmid b$ to the $\ell$th power raises it by one. Divisor inversion now assigns the first term to $d$ and one unit to each $d\ell^j$ with $j\ge1$. Since $d\mid\ell-1$, such an $\ell$ is the largest prime divisor of $m$ and is unique. This proves integrality and the equivalence

$$
q\mid\psi_m\quad\Longleftrightarrow\quad d(q)=m.
$$

In particular equal values greater than one have equal indices. We use only indices with $\delta_m=1$. At an order $m>X^\rho$ there are at most $X^{1-\rho}$ possible witnesses $q\le X$, since $q\equiv1\pmod m$.

Here is a useful estimate for the discarded witnesses. Suppose $P>X^\rho$ is a prime dividing $q-1$, with $1/2<\rho<1$. If $P\nmid d(q)$ then $d(q)\le X^{1-\rho}$. For any $U\ge1$ the number of primes of order at most $U$ is at most

$$
\sum_{u\le U}\omega(2^u-1)\le\sum_{u\le U}u\ll U^2.
$$

If $P\mid d(q)$ but $\delta_{d(q)}>1$, write $\ell=\delta_{d(q)}\ge P$ and $u=d(\ell)$. Then $\ell u\mid q-1$, so $u\le X^{1-\rho}$. The number of such $q$ is at most

$$
\sum_{u\le X^{1-\rho}} \sum_{\substack{\ell>X^\rho,\ell\mid2^u-1}}\frac{X}{\ell u}
\le X^{1-\rho}\sum_{u\le X^{1-\rho}}\frac{\omega(2^u-1)}u
\le X^{2-2\rho}.
$$

The division by $u$ is essential here. Both losses are smaller than $X/(\log X)^A$ for every fixed $A$.

## Congruences at rough indices

Let $b=\lfloor(\log X)^2\rfloor$ and $h=\lfloor b/2\rfloor$. Throughout this section $n>1$ is odd, squarefree, at most $X$, and all its prime factors exceed $b$. Thus $2^h>8(X+2)$ for large $X$.

For an odd order $n$, divisor inversion gives

$$
\Phi_n(2)=\prod_{e\mid n}(2^e-1)^{\mu(n/e)}
\equiv(-1)^{-\mu(n)}=-1\pmod{2^h}.
$$

All factors are units and the factor at $e=1$ is one. If $\Phi_n(2)=q^j$ with $q\le X$, reduction modulo four makes $j$ odd. Raising to an odd power permutes the units modulo $2^h$, a finite group of power-of-two order. Hence $q\equiv-1\pmod{2^h}$, which is impossible. A single known prime divisor $q\le X$ therefore ensures a second distinct prime.

### Separating the two signs

For odd $r$ put $\chi(r)=\left(\frac{2}{r}\right)$, the quadratic character modulo eight. For $\sigma=\pm1$ set

$$
F_\sigma(r)=2^r+1+\sigma\chi(r)2^{(r+1)/2},\qquad
A_\sigma(r)=\gcd(F_\sigma(r),\Phi_{4r}(2)).
$$

The two $F$'s are coprime since their difference is a power of two and both are odd. Their product is $4^r+1=\prod_{e\mid r}\Phi_{4e}(2)$. Thus $A_+(r)A_-(r)=\Phi_{4r}(2)$. For instance at $r=3$ the two $F$'s are $5$ and $13$, whereas $\Phi_{12}(2)=13$.

For odd $k=2j+1$, reduce modulo $F_\sigma(r)$ and put $u=2^r$. Then $u^2=-1$ and checking $j$ modulo four gives $u^k+1=\chi(k)u^j(u+1)$. Consequently $F_\sigma(rk)\equiv\chi(k)u^j F_\sigma(r)\equiv0$. Each prime power in a given sign at a divisor stays on that side. Coprimality at $r$ and the product over both signs therefore give

$$
F_\sigma(r)=\prod_{e\mid r}A_\sigma(e),\qquad
A_\sigma(n)=\prod_{e\mid n}F_\sigma(e)^{\mu(n/e)}.
$$

Both $A$'s exceed one for our indices. Indeed $\varphi(n)/n\ge1-\omega(n)/b=1-o(1)$ uniformly, since $\omega(n)\le\log X/\log 2$. Factoring the powers of two out of the cyclotomic product gives

$$
\Phi_{4n}(2)\ge 2^{2\varphi(n)}\prod_{j\ge1}(1-2^{-j})>2^{2\varphi(n)-2}.
$$

The first two factors in the product give $3/8$ and the remaining product is at least $1-\sum_{j\ge3}2^{-j}=3/4$. For large $X$, $2\varphi(n)\ge n+4$, while $A_\sigma(n)\le F_\sigma(n)\le2^{n+2}$.

### Why the divisor on one side forces a third prime

Suppose $q\le X$ divides $\Phi_{4n}(2)$ with $q\equiv5\pmod8$ and $q\equiv2\pmod3$. For $e>1$ dividing $n$, $F_\sigma(e)\equiv1\pmod{2^h}$. Since $F_-(1)=1$ and $F_+(1)=5$,

$$
A_-(n)\equiv1,\qquad A_+(n)\equiv5^{\mu(n)}\pmod{2^h}.
$$

If $A_-(n)=q^j$, then $j\le n+2$. Successive squaring of $q\equiv5\pmod8$ gives $v_2(q^j-1)=2+v_2(j)$, contrary to $2^h>8(n+2)$. If $A_+(n)=q^j$, reduction modulo eight forces $j$ odd. Modulo three we have $F_+(e)\equiv-\chi'(e)$, where $\chi'$ takes values $1,1,-1,-1$ at $1,3,5,7$ modulo eight. This follows by substituting $2=-1$ and $\chi'(e)=\chi(e)(-1)^{(e-1)/2}$. Divisor inversion gives $A_+(n)\equiv1\pmod3$ for composite squarefree $n$, and $\chi'(n)$ for prime $n$. Indeed the exponent of each character value at a prime $r\mid n$ is $\sum_{e\mid n/r}\mu(n/(re))$.

It follows that $n$ must be prime and $n\not\equiv1\pmod8$. We will always have $n\mid(q-1)/4$ and $(q-1)/4\equiv1\pmod8$ with all its prime factors exceeding $b$. Thus $n$ is a proper divisor and $n\le X/b$. For fixed odd $j\le X/b+2$, the congruence $5q^j\equiv1\pmod{2^h}$ allows at most one $q\le X$. Discard these $O(X/b)$ primes. In the restricted count below the stronger roughness bound permits replacing $b$ in this last loss by a constant times $X^{1/8}$. For every remaining witness its side has a second prime and the coprime opposite side supplies a third.

## A large prime in the predecessor

We prove the estimate used for Theorem 1. Take $(M,a)=(8,7)$ or $(96,5)$ and write $L=\log X$. Let $\mathcal Q$ consist of primes $q\le X$ congruent to $a$ modulo $M$ with $(q-1,W)=1$, where

$$
W=\prod_{\ell\le b, \ell\nmid M}\ell,\qquad
V=\prod_{\ell\mid W}\left(1-\frac1{\ell-1}\right)\asymp\frac1{\log b}.
$$

The last comparison follows from Mertens' product since the ratio of the odd local factor to $1-1/\ell$ is $1-1/(\ell-1)^2$. In either progression the primes dividing $M$ contribute a bounded amount to $\log(q-1)$.

We use the prime Bombieri–Vinogradov theorem [2, Theorem 17] in its partial-summation form. For fixed $\eta>0$ and every $A>0$,

$$
\sum_{d\le X^{1/2-\eta}}\max_{(c,d)=1}
\left|\pi(X;d,c)-\frac{\mathrm{li}(X)}{\varphi(d)}\right|
\ll_{\eta,A} X L^{-A}.
$$

At each squarefree $e\mid W$ the congruence $e\mid q-1$ selects one reduced class modulo $Me$, of relative density $1/\varphi(e)$. The fundamental lemma [3, Lemma 17] at level $X^{\eta/2}$ bounds the sifted main term above and below by $V(1+o(1))$ times the unsifted one, since $\log(X^{\eta/2})/\log b\to\infty$. The remainder is bounded by the displayed discrepancy sum. Thus $|\mathcal Q|\sim VX/(\varphi(M)L)$. Discarding $q<X/L^3$ for a lower bound shows

$$
\sum_{q\in\mathcal Q}\log(q-1)\sim VX/\varphi(M).
$$

For primes $b<r\le X^{1/2-2\eta}$ insert $r\mid q-1$ before the same sieve. The modulus becomes $Mre$ and the main term acquires the factor $1/(r-1)$. The pair $(r,e)$ is recoverable from $re$ as $r$ is its only prime above $b$. The discrepancy cost increases by at most $L$. Since $\sum_{r\le t}\log r/(r-1)=\log t+O(1)$ over primes, this range contributes at most $(1/2-2\eta+o(1))VX/\varphi(M)$. Higher powers of primes above $b$ contribute at most $XL\sum_{r>b}r^{-2}\ll X/L$ by counting multiples.

### Keeping the small-prime product in the upper bound

Fix $1/2<\alpha<1$. For $X^{1/2-2\eta}<r\le X^\alpha$ prime, put $Y=X/(Mr)$ and $R=Y^{1/2}L^{-10}$. In the progression $q\equiv a\pmod M$, $q\equiv1\pmod r$ remove the classes $0,1$ modulo primes $\ell\mid W$, and class zero alone at the other primes up to $R$ outside $Mr$. Write $\nu_\ell$ for the number removed and set it to zero on $Mr$. The Selberg upper bound [3, Theorem 30] gives, allowing $R$ small primes separately,

$$
\frac{Y}{G(R)}+O\left(R+\sum_{d\le R^2}6^{\omega(d)}\right),\qquad
G(R)=\sum_{d\le R}\mu^2(d)\prod_{\ell\mid d}\frac{\nu_\ell}{\ell-\nu_\ell}.
$$

The remainder uses at most $2^{\omega(d)}$ classes and the sieve weight $3^{\omega(d)}$. It is $O(R^2(1+\log R)^5+R)$ by comparison with the sixfold divisor function. Choose $\eta<1/20$, so $r>R$. To see the leading constant separate $d=uv$ with $u\mid W$ and $(v,MW)=1$. For $Z\ge1$,

$$
\sum_{v\le Z, (v,MW)=1}\frac{\mu^2(v)}{\varphi(v)}
\ge \frac{\varphi(MW)}{MW}\log Z .
$$

Indeed grouping the harmonic sum over integers coprime to $MW$ by their radical bounds it above by the left side. Removing the primes of $MW$ one at a time reduces the harmonic sum by at most their respective fractions $1/\ell$. For $u$ the total weight is $\prod_{\ell\mid W}\ell/(\ell-2)$ and the mean of $\log u$ is $\sum_{\ell\mid W}2\log\ell/\ell=O(\log b)$. Using $\log(R/u)$ even when negative gives

$$
G(R)\ge\frac{\varphi(M)}{M V}\big(\log R-O(\log b)\big).
$$

Here $\log R\sim\frac12\log(X/r)$ uniformly. The number of sifted primes with $r\mid q-1$ is at most $(2+o(1))VX/(\varphi(M)r\log(X/r))$. Weight by $\log r$ and sum. Partial summation with $\sum_{r\le t}\log r/r=\log t+O(1)$ gives an upper coefficient

$$
2\int_{1/2-2\eta}^{\alpha}\frac{dt}{1-t}+o(1)
=2\log\frac{1/2+2\eta}{1-\alpha}+o(1)
$$

in units of $VX/\varphi(M)$. Take $\alpha=6103/10000$. Since $\alpha<1-e^{-1/4}/2$, the limit of the two range coefficients as $\eta\downarrow0$ is less than one. Fix $\eta$ small enough to preserve this strict inequality. The missing mass comes from primes $P>X^\alpha$ dividing $q-1$. Each $q$ contributes at most $L$, giving $\gg X/(L\log L)$ witnesses.

### Proof of Theorem 1

Put $k=2$ or $4$ in the two progressions and $u=(q-1)/k$. Every prime factor of $u$ exceeds $b$. Remove nonsquarefree $u$ at cost at most $X\sum_{r>b}r^{-2}=O(X/b)$. Apply the order losses with $\rho=\alpha$. Euler's criterion gives $d(q)\mid u$ for $q\equiv7\pmod8$, and $d(q)=4n$ with $n\mid u$ for $q\equiv5\pmod8$, since two is then a nonsquare. In the first case set $n=d(q)$. The large prime divides $n$. In the second progression $u\equiv1\pmod8$ and $q\equiv2\pmod3$. The congruence argument now applies in both cases. After the additional $O(X/b)$ exclusions on the positive side, division by the maximum number of witnesses per order gives

$$
|C_i(X)|\gg \frac{X^\alpha}{L\log L}>X^{61/100}
$$

for all sufficiently large $X$, absorbing the constant by the strict gap between the exponents.

## Restricting the odd part of the index

We give the sieve calculation for both progressions. Take $(k,H,a)=(2,8,7)$ or $(4,32,5)$, $q\equiv a\pmod H$, $u=(q-1)/k$ and $Y=1+2(X-1)/k$. Put $z=Y^{1/8}$ and $y=Y^{1/3}$. Now $u\le(Y-1)/2$ is odd. Normalize counts by

$$
B=\frac{c_0 X}{\varphi(H)L^2},\qquad
c_0=2e^{-\gamma}\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right).
$$

The product runs over primes. For odd squarefree $d$ the condition $d\mid u$ gives one reduced residue modulo $Hd$. Hence the odd sieve has $g(\ell)=1/(\ell-1)$ and $V(t)=\prod_{2<\ell\le t}(1-g(\ell))\sim c_0/\log t$.

Write $S$ for the count with $P^-(u)>z$, with the convention $P^-(1)=\infty$. Let $S_r$ impose in addition $r\mid u$. Let $T$ count the same primes with $u=rst$ for primes $z<r\le y<s<t$. On squarefree $u$ with at least three prime factors, either two lie at most $y$ or exactly one does and $u$ is a triple, since $y^3=Y$. Squares in the sifted set cost $O(X/z)$. Thus the number of squarefree survivors with at most two factors is at least

$$
S-\frac12\sum_{z<r\le y} S_r-\frac12 T-O(X/z).
$$

### The direct terms

The linear sieve [4, Theorem 2] for a sequence with divisibility counts $g(d)Z+R_d$ bounds the sifted count above and below by $Z V(t)$ times $F(s)+o(1)$ and $f(s)+o(1)$ respectively, with additive errors bounded by $\sum_{d\le D}|R_d|$ on squarefree sieve divisors. Here $s=\log D/\log t$. The formulas needed are

$$
F(s)=2e^\gamma/s\quad(1\le s\le3),\qquad
f(s)=2e^\gamma\log(s-1)/s\quad(2\le s\le4).
$$

Use $D=Y^{1/2-\eta}$, first with fixed small $\eta>0$, then let $\eta$ decrease to zero in the limiting inequalities. The prime discrepancy estimate applies. We use the relaxed constants $A=3.602>2e^\gamma$ and $f(4)>0.974$ to match the rational bounds in the formal proof. Thus $\liminf S/B\ge8(0.974)$. For $S_r$ the level is $D/r$, the main term has the additional factor $1/(r-1)$, and the sieve parameter tends to $4-8t$ at $r=Y^t$. Again the marked prime is recoverable, since all other sieve factors are at most $z$. Consequently

$$
\limsup\frac1B\sum_{z<r\le y}S_r
\le A\int_{1/8}^{1/3}\frac{dt}{t(1/2-t)}
=2A\log 6 .
$$

The use of an integral follows by partial summation from the reciprocal-prime formula $\sum_{r\le v}1/r=\log\log v+c+O(1/\log v)$. The integrand stays away from its poles throughout the interval.

### Distribution after switching

To bound $T$ we start with products $u$ and sieve $ku+1$ for primality. We also use this step for a set of balanced products of two primes. For clarity write $\mathcal B_3$ for the triples above with $rst\le(Y-1)/2$ and $\mathcal B_2$ for products $rs\le(Y-1)/2$ with

$$
Y^{4999/10000}/(8\log^3Y)\le r<s .
$$

Each product occurs once. For either set $\mathcal B$, every fixed $\eta>0$ and every $A_0>0$ we use

$$
\sum_{d\le Y^{1/2-\eta}}\max_{(a,d)=1}
\left|\#\lbrace u\in\mathcal B:u\equiv a\pmod d\rbrace
-\frac{|\mathcal B|}{\varphi(d)}\right|\ll_{\eta,A_0} Y(\log Y)^{-A_0}.
$$

Here are details of the reduction to the convolution theorem [2, Theorem 16]. For coefficients on $[1,M]$ and $[1,N]$ of squared norms $O(M)$ and $O(N)$, with $MN\ll Y$ and both lengths exceeding every fixed power of $\log Y$, that theorem gives the displayed discrepancy for their convolution with the coprime total in the numerator, provided one factor has Siegel–Walfisz discrepancy $O_C(N/\log^C Y)$ in reduced classes even after imposing coprimality to any integer at most $Y$. The modulus range there is $\sqrt Y/(\log Y)^{B(C)}$, which contains ours eventually.

For triples take the factors $r$ and $st$ with $y<s<t$. For pairs take the factors $r,s$. Divide the smaller factor into multiplicative intervals of ratio $1+(\log Y)^{-J}$. At their endpoints freeze the upper product cutoff and, for pairs, the lower bound $s>r$. The resulting inner and outer rectangles have lengths bounded by constant multiples of $M$ and $Y/M$ with $M$ the left endpoint. Empty rectangles are omitted. Use the single prime variable as the Siegel–Walfisz factor. For bounded powers of $\log Y$ as moduli this follows from the prime theorem in progressions with error $O_C(M/\log^C Y)$, losing at most $O(\log Y)$ primes to the coprimality condition. For larger moduli the trivial progression bound $M/d+1$ and $\varphi(d)\gg d/\log\log(3d)$ suffice. Unique factorization bounds both coefficients by one.

There are $O((\log Y)^{J+1})$ rectangles, absorbed by choosing $C$ large after $J$. Their boundary products lie in an interval of length $O(Y/(\log Y)^J)$ near the upper cutoff or have two prime factors within ratio $1+O((\log Y)^{-J})$. The latter products number $O(Y/(\log Y)^J+\sqrt Y)$ by summing over $r\le\sqrt Y$. Inner and outer bounds sandwich the count in each class, so only the difference of the expected totals needs to be summed, at cost $O(\log Y)$ times that cardinality since $\sum_{d\le Y}1/\varphi(d)\ll\log Y$. To remove the coprimality restriction in the main term, sum first over prime divisors $\ell>z$ of $d$. At most $Y/\ell$ products are divisible by $\ell$, and $\sum_{\ell\mid d, d\le Y}1/\varphi(d)\ll(\log Y)/(\ell-1)$ for fixed $\ell$. This costs $O(Y\log Y/z)$. Taking $J>A_0+3$ proves the assertion.

The progression on $q$ fixes $u$ to a reduced class modulo $H/k$. For each odd sieve divisor $d$, the additional condition $d\mid ku+1$ fixes one reduced class modulo $dH/k$. Thus the input mass is $|\mathcal B|/\varphi(H/k)$ and the same $g$ applies. A fixed multiplier in the modulus is absorbed by reducing $\eta$ in the distribution estimate. Sieve at $Y^{1/4}$, allowing $O(Y^{1/4})$ small primes. If $|\mathcal B|\le (I+o(1))Y/(2\log Y)$, the resulting upper coefficient in units of $B$ is at most

$$
I\frac{\varphi(H)}{k\varphi(H/k)}4F(2)\le2AI.
$$

### The two product volumes

For triples, first count the possible largest primes $t$ for each fixed pair $r,s$. The prime number theorem gives the upper bound $Y/(2rs\log(Y/(2rs)))$ times $1+o(1)$, uniformly since $t>s>y$. With $a=\log r/\log Y$ and $v=\log s/\log Y$, the two reciprocal-prime sums give

$$
I_3=\int_{1/8}^{1/3}\frac{da}a
\int_{1/3}^{(1-a)/2}\frac{dv}{v(1-a-v)}
=\int_{1/8}^{1/3}\frac{\log(2-3a)}{a(1-a)}da.
$$

The integrand decreases on this interval. Use the left endpoints $a_j=1/8+j/480$ for $0\le j<100$ and put $v_j=1-3a_j$. For $v\ge0$,

$$
\log(1+v)\le\frac{v(6+v)}{6+4v}.
$$

The difference vanishes at zero and has derivative $4v^3/((1+v)(6+4v)^2)$. Substituting $v_j$ in the rational bound gives the following certificate for the upper sum.

$$
\begin{aligned}
b_j&=\frac{v_j(6+v_j)}{480(6+4v_j)a_j(1-a_j)}
=\frac{3(100-j)(1060-j)}{4(340-j)(60+j)(420-j)},\\
I_3&\le\sum_{j=0}^{99}b_j
\le10^{-6}\sum_{j=0}^{99}(\lfloor10^6 b_j\rfloor+1)
=\frac{368375}{10^6}<0.3684.
\end{aligned}
$$

For pairs, $r\le\sqrt Y$ and the same calculation with one free prime gives

$$
I_2\le\int_{0.4999}^{1/2}\frac{da}{a(1-a)}
=\log(5001/4999)<2/4999.
$$

The logarithmic factor in the lower cutoff changes the integration endpoint by $o(1)$. Since $\log6<1.792$, even after deleting these pairs the lower coefficient is at least

$$
8(0.974)-3.602(1.792+0.3684)-2(3.602)(2/4999)>0.007.
$$

The fixed positive margin allows the sieve levels to stay strictly below the square root throughout.

## From large factors to orders

Discard $q<X/L^3$. For the remaining $u$, its largest prime factor $P$ exceeds $X^\beta$. Indeed a prime $u$ exceeds this threshold, and if $u=rs$ with $r<s\le X^\beta$, then

$$
r\ge\frac{X/L^3-1}{kX^\beta}\ge\frac{Y^{1-\beta}}{8\log^3Y}
$$

eventually, a deleted pair. The two order losses at $\rho=\beta$ cost $O(X^{0.9998})=o(B)$. For the second progression the roughness of $u$ implies $3\nmid u$, hence $q\equiv2\pmod3$. The same implication holds for the first progression. Apply the congruence arguments with the strengthened positive-side exclusion $O(X/z)$. We obtain $\gg X/L^2$ witnesses in each progression, all with $X^\beta<d(q)<X$. Dividing by $X^{1-\beta}$ proves Theorem 2, since the odd part of the order divides $u$.

### Three alternatives

The same witnesses give the following assertions, each for every sufficiently large $X$. In each line the first count is $\gg X/L^2$ or the second is $\gg X^\beta/L^2$. The alternative may depend on $X$.

**Index two.** Count primes $q\le X$ with $q\equiv7\pmod8$ and $d(q)=(q-1)/2$, or primes $p$ with $X^\beta<p\le X$ and $\omega(2^p-1)\ge2$.

**Full order.** Count primes $q\le X$ with $q\equiv5\pmod{32}$, $d(q)=q-1$ and $\omega(\Phi_{q-1}(2))\ge3$, or primes $p$ with $X^\beta/4<p\le X$ and $\omega(\Phi_{4p}(2))\ge3$.

**Two bases.** Count primes $q\le X$ with $q\equiv23\pmod{24}$ for which one of $2,3,6$ has order $(q-1)/2$ modulo $q$, or primes $p$ with $X^\beta<p\le X$ and $\omega(2^p-1)\ge2$ and $\gcd(2^p-1,3^p-1)>1$.

For the first two alternatives take the witnesses with maximal permitted order if these form at least half the set. Otherwise the odd part of the order is a nontrivial proper divisor of $u$ and hence prime. The bound on witnesses per order proves the other side. For the third, primes of the first progression in our sifted set are $23$ modulo $24$. Quadratic reciprocity puts both two and three in the subgroup of order $u$. If neither generates it, their orders are primes. Different orders would make the order of six their product $u$. Thus when all three fail, the common order $p$ gives $q\mid\gcd(2^p-1,3^p-1)$. The same multiplicity argument finishes the proof.

There is also a global consequence. If only finitely many prime exponents give composite Mersenne numbers, then eventually every witness in the first progression has order $u$ with $u$ an odd squarefree semiprime. A prime order would be a large exceptional exponent. Since $q=2u+1$, the indices are distinct, giving $\gg X/L^2$ such semiprimes $u\le X$ with both factors above $X^{1/8}$ and $\omega(\Phi_u(2))\ge2$.

The primitive-root theorem [5] supplies many primes of full order for any admissible fixed base. The progression and the condition on $\Phi_{q-1}(2)$ are part of our first count in the full-order alternative. The alternative alone says nothing about which side persists.

## Formal verification

Run `lake build` from the Lean directory. The root `CyclotomicPrimeDivisors.lean` imports the proofs and checks the named results. The normalization is `primitiveValue` and the sets are `primitiveClass false X` and `primitiveClass true X`. The formal proof uses the sieve library [6]. In place of the optimal linear-sieve formulas it proves upper and lower bounds with the relaxed constants used above in `LinearSieveBarrier` and `LinearSieveElementary`. The modules `ChenSwitchingBV` and `ChenArtinDichotomy5001` prove the required distribution estimates directly by character sums. Here is the axiom output with line wrapping adjusted.

Lean 4.36.0 in `CyclotomicPrimeDivisors.lean`

```text
'MersennePrimes.CyclotomicUpgrade61.primitive_classes_count_sixtyOneHundredths' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenCyclotomicP2.chen_primes_mod_eight_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenCyclotomicP2.chen_mersenne_semiprime_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenAurifeuilleanP2.chen_primes_mod_32_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenArtinDichotomy5001.chen_cyclotomic_p2_gt_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenArtinDichotomy5001.chen_aurifeuillean_p2_gt_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenArtinDichotomy5001.chen_index2_artin_or_mersenne_composite_5001' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.ChenArtinDichotomy5001.chen_full_artin_or_auri_composite_5001' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.Rank2Artin.rank2_artin_or_gcd_two_three_5001' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### AI assistance

Peter Hense is the sole author and takes responsibility for the statements, proofs and references. AI coding agents assisted with the research, formalization and drafting. The Lean 4.36.0 kernel independently checked the proofs. The `#print axioms` results above record the logical dependencies of the named declarations.

## References

1. Carl Pomerance. [Cyclotomic primes](https://arxiv.org/abs/2411.04213). Journal of Number Theory 276, 198–208, Theorems 1 and 2, 2025.

2. Terence Tao. [254A, Notes 3. The large sieve and the Bombieri–Vinogradov theorem](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/). 10 January, Theorems 16 and 17, 2015.

3. Terence Tao. [254A, Notes 4. Some sieve theory](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/). 21 January, Lemma 17 and Theorem 30, 2015.

4. Terence Tao. [254A, Supplement 5. The linear sieve and Chen's theorem](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/). 29 January, Theorem 2, 2015.

5. OpenAI. [Primitive roots for every admissible integer base](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026). Preprint, 4 October, Theorem 1.1, 2026.

6. Google DeepMind. [Formal Papers. PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/Sieve). Lean source distribution, NumberTheory.Sieve, 2026.
