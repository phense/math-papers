# Ramified Ideals, Quadratic Central Values and Euler's Idoneal Numbers

Peter Hense · 2026-12-12

## Abstract

Any idoneal number outside Euler's list would force $L(s,\chi_{-4m})=0$ for some real $11/12<s<1$ and fundamental discriminant $-4m$ with $m\ge34^4$.
A binomial sum and a sieve below $34^4$ give this implication.
Combining this implication with OpenAI's separately formalized zero-free region $\mathrm{Re}(s)>7/8$ proves that Euler's list of 65 numbers is complete.
For fundamental $D<-4$ we bound the size of the principal genus using ramified ideals and $L(1/2,\chi_D)$.
With one class per genus, nonnegativity at $1/2$ or $0.53$ gives $|D|\le3315$ for odd $D$ and $|D|\le5460$ for even $D$.
For $|D|\ge10^{20}$ one class per genus forces a real zero $\beta$ with $(1-\beta)\log|D|<1/800$.

## Euler's list

Write $E$ for Euler's list.

$$
\begin{gathered}
1,2,3,4,5,6,7,8,9,10,12,13,15,16,18,21,22,24,25,28,30,33,\\
37,40,42,45,48,57,58,60,70,72,78,85,88,93,102,105,112,120,\\
130,133,165,168,177,190,210,232,240,253,273,280,312,330,345,\\
357,385,408,462,520,760,840,1320,1365,1848.
\end{gathered}
$$

For $n>0$ put $\mathcal O_n=\mathbb Z[\sqrt{-n}]$.
Its discriminant is $-4n$ even when $\mathcal O_n$ is a proper suborder of the ring of integers.
Write $\mathrm{Pic}(\mathcal O_n)$ for the group of invertible fractional ideals modulo principal ideals and $\chi_D$ for the Kronecker character of discriminant $D$.

**Theorem 1.** Suppose $L(s,\chi_{-4m})\ne0$ for real $11/12<s<1$ whenever $m\ge34^4$ and $-4m$ is a fundamental discriminant.
For every positive integer $n$ the following conditions are equivalent.

1. $n$ belongs to $E$.
2. Every $x\in\mathrm{Pic}(\mathcal O_n)$ satisfies $x^2=1$.
3. No positive integers $a<b<c$ satisfy $n=ab+bc+ca$.

Weinberger studied imaginary quadratic fields in which every ideal class has square one [1].
Kani deduced the classification of idoneal numbers, including those for which $-4n$ is nonfundamental [2].
For example, the entry $n=16$ corresponds to $\mathbb Z[4i]$, of discriminant $-64$, inside $\mathbb Z[i]$.

Enamakel proved the equivalence of conditions 1 and 3 under GRH in Lean [3].
His proof finds a small split prime for every $n\ge10^8$.
Section 4 proves Theorem 1 by averaging over the ramified primes. Corollary 4 applies the $7/8$ bound to conclude that $E$ is complete.
Under Dirichlet GRH we also give two proofs with different cutoffs.
The central value argument of Section 3 rules out every $n>1848$.
Pairing successive powers of each prime in Section 5 lowers the split-prime cutoff to $34^4$.

For fundamental discriminants, every class has square one precisely when the principal genus contains just one class.
Kani records the odd endpoint $-3315$ in his account of the computations of Townes and Dickson [2].
Elsenhans, Klüners and Nicolae computed the fields of class group exponent dividing eight under a hypothesis excluding Siegel zeros [4].
The sharp bounds in Theorem 3 use twenty rational inequalities and require a sign at one of two points.

Hopkins and Stopple obtained lower bounds for the size of the principal genus from Tatuzawa's class number estimate, with at most one exceptional discriminant [5].
Theorem 3 applies to every fundamental discriminant $D<-4$.
The ramified primes and the power of two dividing $D$ determine the first term. The second is a positive multiple of $L(1/2,\chi_D)$.

## Primitive reduced forms

Write a positive definite integral binary quadratic form as $[A,B,C]$, with discriminant $B^2-4AC$.
We use proper equivalence under $\mathrm{SL}_2(\mathbb Z)$.
A reduced form satisfies $|B|\le A\le C$, with $B\ge0$ if $|B|=A$ or $A=C$.
For discriminant $-4n$, the middle coefficient is even.
A primitive reduced form represents a class of square one precisely when

$$
B=0 \quad\text{or}\quad A=B \quad\text{or}\quad A=C.
$$

PaperLib proves this criterion using Tau Ceti's reduced forms [6, 7].

**Proposition 2.** For $n>0$ the group $\mathrm{Pic}(\mathcal O_n)$ contains an element $x$ with $x^2\ne1$ if and only if there are integers $A,b,C$ satisfying

$$
0<2b<A<C,\quad AC=n+b^2,\quad \gcd(A,2b,C)=1.
\tag{1}
$$

*Proof.* If a reduced representative fails all three equalities, the sign convention excludes $B=-A$ as well.
Setting $2b=|B|$ gives (1).
Conversely, $[A,2b,C]$ is primitive and reduced and fails all three equalities.

We define `Idoneal` by positivity and the absence of a witness (1).
The equivalence with the Picard condition is `idoneal_iff_pic`.
For the ternary condition put $u=A-b$ and $v=C-b$.
Equation (1) gives

$$
0<b<u<v,\quad n=bu+uv+bv.
$$

In the reverse direction, a triple gives $A=b+u$ and $C=b+v$, but the coefficients can have a common factor.
For instance, $(b,u,v)=(2,4,6)$ gives $n=44$ and the form $[6,4,8]$.
We check the absence of triples directly for the members of $E$.

## The principal genus and the idoneal bounds

Let $D=-q<-4$ be fundamental, $K=\mathbb Q(\sqrt D)$, $h=h(K)$ and $\chi_D$ the Kronecker character.
Put $R=\prod_{p\mid q}p$, $r=\omega(q)$ and $g=2^{r-1}$.
By genus theory the subgroup of squares in the class group has index $g$ [2, 5].
Thus the principal genus has $h/g$ classes and every class has square one precisely when $h=g$.
Write $v_+=\max(v,0)$, $F(v)=1+(v-1)e^v$ and

$$
 Z_D=(q/4)^{1/4}\zeta(1/2)L(1/2,\chi_D).
$$

**Theorem 3.** The number of classes in the principal genus satisfies

$$
 \frac hg\ge F\left(\frac14
 \left(\sqrt{\sum_{p\mid q}(\log p)^2}-\log(4R/q)\right)_+\right)-\frac{Z_D}{2^r}.
$$

When $L(1/2,\chi_D)\ge0$, the term $-Z_D/2^r$ is nonnegative and may be dropped.

If $h=g$ and $L(s,\chi_D)\ge0$ at either $s=1/2$ or $s=53/100$, then

$$
 q\le3315\quad(q\text{ odd}),\quad
 q\le5460\quad(4\mid q),\quad q\le1848\quad(8\mid q).
$$

If $h=g$ and any of these bounds fails, $L(s,\chi_D)$ has a real zero in $(53/100,1)$.

For Euler's problem it suffices to assume that for each fundamental $D=-4m$ with $m>462$ at least one of the two values is nonnegative.
Then every idoneal $n$ satisfies $n\le1848$, with $n\le1365$ if $n$ is odd and $n\le462$ if $n\equiv2\pmod{4}$.

The quadratic character is real and nonprincipal. Its $L$-function is positive at $1$ by the class number formula.
Hence a negative value at $53/100$ forces the stated zero.
Dirichlet GRH excludes such zeros and implies nonnegativity at the center by continuity.
Section 3.7 bounds the distance of a real zero from $1$ when the class number is small.

### The contribution of ramified ideals

For $u>0$ we sum over nonzero integral ideals of $K$ with Gaussian weight,

$$
 A(u)=\sum_{\mathfrak a}\exp(-\pi u^2 N\mathfrak a/Q),\quad Q=\sqrt q/2.
$$

We group the ideals by class [8].
Choose an integral representative $I$ of each class.
The ideals in its inverse class are $(\alpha)I^{-1}$ for $0\ne\alpha\in I$, with exactly two generators $\pm\alpha$ for each principal ideal since $q>4$.
The lattice $I\subset\mathbb C$ has covolume $Q N(I)$, since the ring of integers has covolume $Q$ and $I$ has index $N(I)$ in it.
Dividing by the square root of that covolume gives a lattice $L_I$ of covolume one, with squared lengths $N((\alpha)I^{-1})/Q$.
Thus $2A(u)+h$ is the sum of the theta series of the $L_I$, including their origins.
The dual of a planar lattice of covolume one is its rotation by a right angle, as one sees from an oriented basis and its dual.
Poisson summation therefore gives

$$
 A(u)=u^{-2}A(1/u)+\frac{h}{2}(u^{-2}-1).
$$

Termwise integration for $\mathrm{Re}(s)>1$ and the Euler product for $\zeta_K$ give

$$
 2\int_0^\infty A(u)u^{2s-1}du
 =(Q/\pi)^s\Gamma(s)\zeta(s)L(s,\chi_D)=Z(s).
$$

Splitting the integral at one and substituting the formula for $A(u)$ on $(0,1)$ gives

$$
 Z(s)=2\int_1^\infty A(u)(u^{2s-1}+u^{1-2s})du
       +\frac{h}{2}\left(\frac1{s-1}-\frac1s\right).
$$

The integral converges locally uniformly by Gaussian decay.
In particular $Z_D=Z(1/2)=4\int_1^\infty A(u)du-2h$.
For real $0<s<1$ the alternating series for the eta function gives $\zeta(s)<0$.
Thus $L(s,\chi_D)\ge0$ implies $Z(s)\le0$.
Since $u^{2s-1}+u^{1-2s}\ge2$, we have

$$
 Z(1/2)\le Z(s)+2h\left(\frac{1}{4s(1-s)}-1\right).
$$

At $s=53/100$ the expression in parentheses is $9/2491<3/800$.
Under either sign condition we therefore have $Z(1/2)\le 2h\delta$ with $\delta=3/800$.

For each $d\mid R$, multiply the ramified prime ideals above $p\mid d$ and then multiply by $(j)$ for each positive integer $j$.
The resulting ideals have distinct norms $dj^2$ by uniqueness of the squarefree part.
Put $z_d=\frac12\log(Q/d)$ and $\theta(v)=\sum_{j\in\mathbb Z}e^{-\pi j^2v}$.
Retain these ideals and integrate each family up to $\max(1,e^{z_d})$.
Since $dj^2/Q=j^2 e^{-2z_d}$, the sum over $j\ge1$ is half the theta series with its constant term removed.
Subtracting one per divisor gives

$$
 T(z)=2\int_1^{\max(1,e^z)}\left(\theta(u^2e^{-2z})-1\right)du-1,
 \quad \sum_{d\mid R}T(z_d)\le Z(1/2)+2h-2^r.
$$

For $z\ge0$, Jacobi's identity gives $\theta(u^2e^{-2z})=(e^z/u)\theta(e^{2z}/u^2)\ge e^z/u$.
Integration yields $T(z)\ge 1+2e^z(z-1)$.
For $z\le0$ we have $T(z)=-1$, so $T(z)\ge2F(z_+)-1$ for every $z$.

### A bound from the second moment

Write $a(b)=\frac14\log b$ and $c=\frac14\log(4R/q)$.
The possible values of $c$ are $0,a(2),2a(2)$ according as $8\mid q$, $q\equiv4\pmod{8}$ or $q$ is odd.
Choose independent uniform signs $\epsilon_p=\pm1$ for $p\mid R$ and put $X=\sum_{p\mid R}\epsilon_p a(p)$.
Assigning the negative signs to the primes dividing $d$ gives $z_d=X-c$.

Dividing the inequality for the sum of $T(z_d)$ by $2^r$ gives

$$
 \frac hg+\frac{Z_D}{2^r}\ge 2\mathbb E F((X-c)_+)=\mathbb E F((|X|-c)_+).
$$

The equality pairs opposite signs and uses $F(0)=0$.
The function $y\mapsto F((\sqrt y-c)_+)$ is convex on $[0,\infty)$.
It vanishes up to $c^2$ and has increasing derivative
$\frac12(1-c/\sqrt y)e^{\sqrt y-c}$ for $y>c^2$.
Jensen's inequality and $\mathbb E X^2=\sum_{p\mid q}a(p)^2$ prove the first assertion.
If $L(1/2,\chi_D)\ge0$, then $h=g$ requires $\sum_{p\mid q}(\log p)^2\le(4+\log(4R/q))^2$, since $F(1)=1$ and $F$ increases strictly on the positive axis.

### A polynomial estimate for one class per genus

Now assume $h=g$, so that $2h=2^r$.
To obtain the sharp cutoffs we retain all the signed sums.
Replacing $e^v$ in $2F'(v)=2ve^v$ by its Taylor polynomial of degree four and integrating from zero gives $T(z)\ge P(z)$, where

$$
 P(z)=-1+v^2+\frac23v^3+\frac14v^4+\frac{1}{15}v^5+\frac{1}{72}v^6,
 \quad v=z_+.
$$

The powers of $z_+$ in this polynomial are convex and nondecreasing.
With $t=-c$ and $x=(a(p))_{p\mid R}$, either sign condition gives

$$
 U(t,x)=\sum_{\epsilon\in\lbrace-1,1\rbrace^r}
 P\left(t+\sum_{i=1}^r\epsilon_i x_i\right)
 \le\sum_{d\mid R}T(z_d)\le Z(1/2)\le 2^r\delta.
$$

The average $U/2^r$ is symmetric and convex in $x$, even in each coordinate and nondecreasing in $t$.
It increases weakly with each nonnegative coordinate.
Averaging coordinates cannot increase it, by convexity applied to their permutations.
Appending a zero leaves the average unchanged, so appending any coordinate can only increase it.

The tables give strict lower bounds for the sum $U$.
Replace $a(b)$ by $\ell(b)/4000$ and take $t=0,-694/4000,-1388/4000$ for $8\mid q$, $q\equiv4\pmod{8}$ and odd $q$, respectively.

$$
\begin{array}{c|rrrrrrrrrrrr}
 b&2&3&5&7&11&13&14&17&19&23&29&41\\
\hline
 \ell(b)&693&1098&1609&1945&2397&2564&2639&2833&2944&3135&3367&3713
\end{array}
$$

To verify the logarithms, write $b=2^j(1+y)/(1-y)$ with $0\le y<1/3$ and use
$\log b\ge j\log 2+2\sum_{i=0}^3 y^{2i+1}/(2i+1)$.
The same series at $y=1/3$ through $i=6$, with the tail bounded by a geometric series, gives $0.693147<\log 2<0.694$.
Starting with $P$, replace $f(u)$ by $f(u+x_i)+f(u-x_i)$ for each rounded coordinate and evaluate at the rounded $t$.
All twenty rows give $U/2^r>3/800$.
The row $(3,5,7,17)$ for odd $m=q/4$ gives the smallest ratio, $0.124/32$.

### Even discriminants

Write $q=4m$. Then $m$ is squarefree, $m\equiv1$ or $2\pmod{4}$ and $m$ is idoneal.
Let $p_1<\cdots<p_k$ be its odd prime factors.
Each row includes $a(2)$ in addition to the coordinates $a(b)$ for the displayed tuple.
For even $m$ we have $t=0$ and for odd $m$ we have $t=-a(2)$.

$$
\begin{array}{c|l|rc|l|r}
 m & b & U> & m & b & U> \\
\hline
 \text{even}&(14,14)&1.315 & \text{odd}&(11,11,11)&3.087\\
 &(3,5,23)&1.502 &&(3,5,7,17)&0.124\\
 &(3,7,17)&1.076 &&(3,5,11,13)&2.517\\
 &(3,11,13)&2.431 &&(3,5,7,11,13)&40.029\\
 &(5,7,11)&0.078 \\
 &(3,5,7,11)&5.818
\end{array}
$$

Suppose first that $m$ is even and $m>462$.
If $k\le2$, pad the odd coordinates with zeros to length two.
Their mean is $\log(m/2)/8>a(14)$ since $m/2>231>14^2$.
If $k\ge4$, the first four odd primes are at least $3,5,7,11$ respectively.

For $k=3$ write $m=2p_1p_2p_3$ with $p_1<p_2<p_3$.
If $p_1\ge5$, use $(5,7,11)$. If $p_1=3$ and $p_2\ge11$, use $(3,11,13)$.
For $m=30p_3$, the size bound gives $p_3>15$.
The classes $p_3\equiv3,5\pmod{7}$ give $7\mid m+1$ and $7\mid m+4$, respectively.
Both yield a witness (1) for $m$ with $A=7$ and $b=1$ or $2$, contradicting idoneality.
The primes 17 and 19 lie in these classes, so $p_3\ge23$.
For $m=42p_3$ we have $p_3>11$, and $p_3\equiv3\pmod{5}$ gives $5\mid m+4$, a witness with $A=5$ and $b=2$.
Since $13\equiv3\pmod{5}$, we get $p_3\ge17$.

Now suppose $m$ is odd and $m>1365$.
For $k\le3$, pad to length three and average. The mean is $\log(m)/12>a(11)$ since $1365>11^3$.
For $k\ge5$, use $(3,5,7,11,13)$.
For $k=4$, either $p_3\ge11$, giving $(3,5,11,13)$, or the first three primes are $3,5,7$.
In the latter case $p_4>1365/105=13$, so $p_4\ge17$.

Each case contradicts $U/2^r\le\delta$.
This proves $q\le4\cdot1365=5460$ for even $q$ and $q\le4\cdot462=1848$ when $8\mid q$.

### Odd discriminants

Suppose $q>3315$ is odd. Then $q$ is squarefree and $q\equiv3\pmod{4}$.
Here $t=-2a(2)$ and the tuples contain all coordinates.

$$
\begin{array}{l|rl|r}
 b & U> & b & U> \\
\hline
 (14,14,14)&0.735 &(3,7,11,23)&1.019\\
 (3,5,7,41)&0.600 &(3,7,13,19)&0.706\\
 (3,5,11,29)&0.920 &(3,11,13,17)&3.183\\
 (3,5,13,23)&0.220 &(5,7,11,17)&1.122\\
 (3,5,17,19)&0.815 &(3,5,7,11,13)&2.590
\end{array}
$$

For $r\le3$, pad to length three and average, using $3315>14^3$.
For $r\ge5$, use the five smallest odd primes.
For $r=4$ write $q=p_1p_2p_3p_4$ in increasing order.
If $p_1\ge5$ then $p_4\ge17$, since $5\cdot7\cdot11\cdot13\equiv1\pmod{4}$.
If $p_1=3$ and $p_2\ge11$, use $(3,11,13,17)$.

For the initial pair $(3,5)$ the choices $p_3=7,11,13$ give $p_4\ge41,29,23$, respectively, with one exception $3\cdot5\cdot11\cdot23=3795$.
Indeed $105\cdot31<3315$, $165\cdot19<3315$ and $195\cdot17=3315$, while $105\cdot37$ and $195\cdot19$ are $1$ modulo $4$.
For $p_3\ge17$ use $(3,5,17,19)$.
For the pair $(3,7)$ and $p_3=11$, the only possibility below $p_4=23$ is $3\cdot7\cdot11\cdot17=3927$, since $231\cdot13<3315$ and $231\cdot19\equiv1\pmod{4}$.
For $p_3\ge13$ we have $p_4\ge19$, since $3\cdot7\cdot13\cdot17\equiv1\pmod{4}$.
The two exceptions have the primitive reduced forms $[13,1,73]$ and $[2,1,491]$, respectively.
Neither class has square one. The table excludes all other cases.

At $q=3315$ the reduced forms are

$$
\begin{gathered}
 [1,1,829], [3,3,277], [5,5,167], [13,13,67],\\
 [15,15,59], [17,17,53], [29,7,29], [31,23,31].
\end{gathered}
$$

Indeed $A\le\sqrt{3315/3}<34$ and $4AC=3315+B^2$ with $B$ odd and $|B|\le A$.
Each form has $A=B$ or $A=C$.

### From fields to orders

Suppose an idoneal $n$ violates one of the three bounds in Theorem 3.
If $4\mid n$ then $n>1848$ and we put $m=n/4$. Otherwise put $m=n$.
Section 7 proves the required case of Kani's Corollary 14 [2].
It gives a squarefree idoneal $m$ with either $m\equiv1\pmod{4}$ and $m>1365$, or $m\equiv2\pmod{4}$ and $m>462$.
Thus $D=-4m$ is fundamental and violates the corresponding field bound.
This proves Theorem 3. In particular, a violation of the idoneal bounds would force a real zero in $(53/100,1)$ for $\chi_{-4m}$ with $m=n$ or $n/4$.
The entries $1365$ and $462$ attain the even discriminant bounds, and $4\cdot462=1848$ attains the bound for all orders.

### The distance of a real zero from one

Let $Y=\sqrt q$. We now drop the assumption $h=g$.
For $q\ge10^4$ we prove

$$
 32h\log q\le Y
 \quad\Longrightarrow\quad
 L(\beta,\chi_D)=0\quad\text{for some }1-4h/Y<\beta<1.
$$

We use Hecke's class number argument. Jaswal's Proposition 2.2 [9] retains all ideals $(j)$ in both halves of the integral.
The unit ideal in the first half suffices for the constant here.

Suppose $19/20\le s<1$, $(1-s)\log q\le1/8$ and $L(s,\chi_D)\ge0$.
Then $Z(s)\le0$ by Section 3.1.
Retaining the term of norm one and putting $x=u^2$ gives

$$
 \frac{h}{s(1-s)}\ge 2\int_1^\infty x^{s-1}e^{-2\pi x/Y}dx.
$$

Since $\log(x/Y)\le x/Y-1$ and $2\pi+1-s<13/2$, the integrand is at least $\exp(-1/16-13x/(2Y))$.
Integration gives

$$
 h\ge s(1-s)\frac{4Y}{13}\exp\left(-\frac1{16}-\frac{13}{2Y}\right)
   >\frac{(1-s)Y}{4}.
$$

Indeed $Y\ge100$ and $e^v\ge1+v$ give an exponential factor greater than $0.87$.
Under $32h\log q\le Y$ the choice $s=1-4h/Y$ satisfies both restrictions on $s$ and contradicts this strict inequality.
Thus $L(s,\chi_D)<0$, proving the implication.

If $h=g$ and $q\ge10^{20}$, we obtain a zero satisfying

$$
 0<(1-\beta)\log q<1/800.
$$

Since $2h=2^r$, dropping the factors $32/p<1$ and including the missing primes below $32$ gives

$$
 \frac{(2h)^5}{q}\le\prod_{p\mid q}\frac{32}{p}
 \le\prod_{p<32}\frac{32}{p}
 =\frac{32^{11}}{200560490130}<12^5.
$$

Hence $Y/h>q^{3/10}/6$. For $w=\log(q/10^{20})\ge0$,

$$
 \frac{\log q}{50}\le1+\frac{w}{50}\le e^{3w/10}
 =\frac{q^{3/10}}{10^6}.
$$

Hence $Y/h>(10^6/300)\log q>3200\log q$, so $4h/Y<1/(800\log q)$.

Banks's preprint [10] gives $(1-\beta)\log q\ge 3/1000$ for primitive real characters of conductor $q\ge10^{10}$.
Since $\chi_D$ is primitive, that estimate excludes $h=g$ for $q\ge10^{20}$.
The computation of Elsenhans, Klüners and Nicolae in their Theorem 1 [4] extends to $3.1\cdot10^{20}$ and gives $5460$ as the largest $q$ in that range for which the class group has exponent two.
Our Lean proof ends with the bound $1/800$ and uses neither external result.

## Classification from the real interval

### The two searches through 1848

The inequalities $b<A/2$ and $A<C$ give

$$
3A^2 < 4AC-4b^2=4n.
$$

It suffices to enumerate $A\le\lfloor\sqrt{4n/3}\rfloor$ and $1\le b<A/2$.
For each pair the only possible $C$ is $(n+b^2)/A$.
The test takes the integer quotient and checks the product, the strict inequality $A<C$ and the gcd.

The integers $1\le n\le1848$ for which the search finds no witness form exactly the list $E$.
The kernel also verifies that $E$ has length 65 and no repetitions.
For every entry the second search omits the gcd test and uses $A<50$, since $4\cdot1848<3\cdot50^2$.
It finds no triple. Every omitted integer in this range has a primitive witness and hence a triple.

These checks complete the classification under the sign condition in Theorem 3.
The proof from the interval $(11/12,1)$ also needs to exclude the integers from $1849$ to $34^4-1$.

### A residue sieve for $1849\le n<34^4$

Fix a modulus $A$ and an integer $b$ with $0<2b<A$ and $\gcd(A,2b)=1$.
Every integer in the progression

$$
n\equiv-b^2\pmod{A},\quad n\ge A^2
$$

has a witness.
Indeed $C=(n+b^2)/A$ is integral and strictly greater than $A$, and the first two coefficients already have gcd one.
For example, $1849\equiv-1\pmod{5}$ gives the form $[5,2,370]$.

We take the 21 odd primes from 3 through 79 as moduli.
For each $A$ we put a bit at every admissible residue $-b^2\bmod A$ in a mask of length $A$.
If $T$ holds $2^k$ periods, its bitwise union with a copy shifted left by $A2^k$ holds twice as many.
After $21-\lfloor\log_2 A\rfloor$ doublings the mask has at least $2^{21}$ positions.

To start at $s=1849$, prepend $A^2-s$ zero bits when $s<A^2$.
Otherwise discard the first $(s-A^2)\bmod A$ bits.
Each set bit at position $i$ now supplies a witness for $n=s+i$.
The kernel verifies that the union of the masks has all $34^4-1849=1334487$ required bits set.
This proves `classification_below`.

### A real zero above $11/12$

Suppose that an idoneal $n$ lies outside $E$.
By Section 4.2, $n\ge34^4$.
Section 7 gives an idoneal $m=n$ or $n/4$ with $D=-4m$ fundamental.
If $m<34^4$, the same sieve puts $m$ in $E$, so $n\le4\cdot1848$, a contradiction.
Thus $m\ge34^4$.

We show that $L(11/12,\chi_D)<0$ whenever $m$ is idoneal, $D=-4m$ is fundamental and the odd part of $m$ is at least $9^6$.
Since $h=g$, a nonnegative value would give, by Sections 3.1 and 3.3,

$$
 \frac{U(t,x)}{2^r}\le\frac{Z(1/2)}{2h}
 \le\frac{1}{4(11/12)(1/12)}-1=\frac{25}{11}.
$$

Delete the coordinate $a(2)$ and lower $t$ to $-694/4000$.
Neither operation increases the average.
If $m$ has at most six odd prime factors, append ones until there are six entries. Their product is at least $9^6$, so their geometric mean is at least nine.
For seven or more primes the same conclusion follows from

$$
 3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19=4849845>9^7
$$

and the fact that every subsequent prime exceeds nine.

Replace all remaining coordinates by their arithmetic mean, which is at least $a(9)\ge2197/4000$ by the series in Section 3.3.
Lower each to $2197/4000$ and keep just six.
Convexity and symmetry give a single rational lower bound

$$
 \frac{U(t,x)}{2^r}\ge
 \frac1{64}\sum_{j=0}^6\binom{6}{j}
 P\left(\frac{2197(2j-6)-694}{4000}\right)
 >\frac{23}{10}>\frac{25}{11}.
$$

For our $m$ the odd part is at least $34^4/2>9^6$, so $L(11/12,\chi_D)<0$.
Continuity and positivity at $1$ now give a real zero in $(11/12,1)$.
Under the hypothesis of Theorem 1 this rules out every idoneal $n$ outside $E$.
Proposition 2 and the two checks in Section 4.1 give both equivalences.

The October 5 preprint on the quasi-Riemann hypothesis [11] states zero-freeness in $\mathrm{Re}(s)>11/12$ for all Dirichlet characters.
Its introduction derives completeness from the class group computation of Elsenhans, Klüners and Nicolae and the reduction to fundamental discriminants.
Our proof replaces that computation by the binomial sum and the sieve below $34^4$.

**Corollary 4.** The 65 entries of $E$ are precisely the idoneal numbers. The largest is $1848$.

*Proof.* Theorem 1.1 of OpenAI's September 30 preprint [12] gives $L(s,\chi)\ne0$ for every Dirichlet character $\chi$ when $\mathrm{Re}(s)>7/8$, apart from the pole at $s=1$ for the principal character.
Since $7/8<11/12$, this excludes zeros of $L(s,\chi_{-4m})$ throughout the open interval $(11/12,1)$ for every discriminant in Theorem 1.
Theorem 1 and the count in Section 4.1 finish the proof.

## A lower bound for the weight of split primes

Let $\Lambda$ denote the von Mangoldt function. For a positive integer $x$ put

$$
w_x(m)=\Lambda(m)(1-m/x),\quad S(x)=\sum_{1\le m<x} w_x(m).
$$

For $n>0$ define

$$
W_n(x)=\sum_{\substack{p<x, p\text{ prime}\\p\nmid 2n, (-n/p)=1}}w_x(p),
$$

where $(-n/p)$ is the Legendre symbol.
Any prime counted by $W_n(x)$ with $x\le\sqrt n$ gives a witness in (1).

**Theorem 5.** Assume Dirichlet GRH. For integers $t\ge34$ and $1\le n<(t+1)^4$,

$$
W_n(t^2)\ge t^2/256.
$$

### Pairing the prime powers

Fix a prime $p$ and $j\ge1$ with $a=p^j<t$. Put $y=a/t$.
The powers $p^{2j}$ and $p^{2j+1}$ are $a^2$ and $pa^2$.
Their combined weight below $t^2$, divided by $\log p$, is

$$
1-y^2+\max(0,1-py^2)\le \frac83(1-y).
$$

If $py^2\ge1$, use $1+y\le2$.
Otherwise the left side is at most $2-3y^2$, and the difference between $\frac83(1-y)$ and this upper bound is $((9y-4)^2+2)/27$.
Every proper prime power below $t^2$ occurs in exactly one pair.
Summing gives the estimate `prime_power_bound`

$$
\sum_{\substack{1\le m<t^2\\m\text{ composite}}} w_{t^2}(m)
\le \frac83 S(t).
$$

### The character sum

Let $\chi$ be the primitive character inducing the Kronecker character of discriminant $-4n$.
Its conductor $q$ divides $4n$. Write

$$
B_\chi(x)=\sum_{1\le m<x} w_x(m)\chi(m).
$$

We use the following two formalized estimates under GRH for integers $x\ge1$ [3, 13].

$$
\begin{aligned}
|S(x)-x/2|&\le\sqrt{x}/20+3,\\
|B_\chi(x)|&\le(\sqrt{x}+2+3/x)\frac23(\log q+5/3)+\log x+1.6
\quad(\chi\ne1).
\end{aligned}
$$

Both estimates assume that Dirichlet $L$-functions have no zeros for $\mathrm{Re}(s)>1/2$, with $s=1$ excluded for the principal character.
PaperLib derives this from Dirichlet GRH [6].
For $\chi=1$, the inequality $\mathrm{Re}(B_\chi(x))\ge0$ suffices.

Consider $S(x)+\mathrm{Re}(B_\chi(x))$.
At a prime $p\nmid 2n$ we have $\chi(p)=(-n/p)$.
The contribution is therefore zero for a nonsquare and $2w_x(p)$ for a square.
The primes dividing $2n$ contribute at most $2\log(2n)$, since their product divides $2n$.
For the remaining prime powers we use $1+\mathrm{Re}(\chi(m))\le2$ and the pairing estimate.
Thus

$$
S(t^2)+\mathrm{Re}(B_\chi(t^2))
\le 2W_n(t^2)+2\log(2n)+\frac{16}{3}S(t).
$$

### The explicit constant

Combining the bounds and using $q\le4n$ gives

$$
\begin{aligned}
2W_n(t^2)\ge{}&
\frac{t^2}{2}-\frac{t}{20}-3
-\left(t+2+\frac{3}{t^2}\right)\frac23\left(\log(4n)+\frac53\right)\\
&-\log(t^2)-1.6-2\log(2n)
-\frac{16}{3}\left(\frac t2+\frac{\sqrt t}{20}+3\right).
\end{aligned}
$$

For $y>0$, the tangent bound $\log(y/32)\le y/32-1$ gives $\log y\le y/32+2.47$.
Since $n<(t+1)^4$, we obtain

$$
\log(4n)\le t/8+11.4,\quad
\log(2n)\le t/8+11,\quad
\log(t^2)\le t/16+4.94.
$$

For $t\ge34$ we also have $3/t^2\le0.01$ and $\sqrt t\le t/5$.
After these substitutions and subtraction of $t^2/128$, the right side is bounded below by

$$
\frac{157}{384}(t-34)^2+\frac{22811}{1440}(t-34)+\frac{32699}{36000}>0.
$$

This proves Theorem 5.

*Classification by split primes under GRH.* For $n\ge34^4$ let $t=\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor$.
Then $t^4\le n<(t+1)^4$.
Since $W_n(t^2)>0$ by Theorem 5, there is an odd prime $p<t^2$ with $p\nmid n$ and $(-n/p)=1$.
Choose a root $b$ of $-n$ modulo $p$ with $0<2b<p$.
As $p$ is prime, $\gcd(p,2b)=1$.
Put $C=(n+b^2)/p$. Since $n>p^2$, we have $C>p$.
The primitive form $[p,2b,C]$ satisfies (1).
The integers $b,p-b,C-b$ are positive, strictly increasing and have sum of pairwise products $n$.
This excludes every $n\ge34^4$. Section 4 covers all smaller $n$.

The rounded choice of $t$ cannot give $W_n(t^2)>0$ for every $n>1848$.
For $n=2335$ we get $t=6$, and `rounding_example` proves $W_{2335}(36)=0$.
The next prime, $37$, yields $2335+12^2=37\cdot67$ and hence the triple $(12,25,55)$.

## Lean verification

The package pins Lean 4.36.0 and a common Mathlib revision for all dependencies [14].
The definitions of the ternary condition and the known list come from `Weinberger.Statement`, which reproduces the statement in Formal Conjectures [3, 15].
We prove that the set obtained from $E$ equals the imported finite set.
`Central.zero_of_extra` proves the existence of the zero in Section 4.3.
`Central.classification_of_real_nonvanishing` assumes precisely the real interval in Theorem 1.
The separate Lean 4.34.1 formalization [12] proves the $7/8$ bound.
Corollary 4 combines the two results in the manuscript. Our Lean 4.36.0 package does not import the external proof.

The package gives three conditional proofs of `Idoneal.IdonealCompletenessStatement`.
`Central.completeness` assumes the central sign, `Central.completeness_of_quasi` assumes zero-freeness in the half-plane $\mathrm{Re}(s)>11/12$, and `completeness_of_grh` uses Dirichlet GRH.

### Normalization of the Mellin transform

In place of the lattice calculation in Section 3.1, `Hecke` uses the functional equation for the trivial ray class character and uniqueness of the Mellin transform [6].
For PaperLib's pair $P$, the completed function is $P.\Lambda(s)=2Z(s)$.
The constant $P.f_0$ equals $h$ because the regulator is one and there are two units.
The Mellin transforms of $P.f(x)-P.f_0$ and $2A(\sqrt x)$ agree on $\mathrm{Re}(s)=2$ by absolute convergence of the ideal series.
Hence the functions agree almost everywhere on the positive axis.
Folding at $x=1$ and substituting $x=u^2$ gives `Central.ideal_identity`.
`Central.center_of_sign_at` compares the folded integrals for every real $0<s<1$.
`Central.zero_near_one` and `Central.exceptional_zero` prove the two implications in Section 3.7.
`Central.signs_balance` proves the averaging step of Section 4.3 for any convex function on the real line.

`Central.principal_genus_with_value` proves the first inequality of Theorem 3 by a supporting line at $\mathbb E X^2$.
`Central.field_bound` and `Central.sharp_bounds_of_sign` allow the evaluation point to depend on $D$.
`Central.zero_of_counterexample` gives the real zero for a violation of the idoneal bounds without any hypothesis on zeros.
`Central.sharp_bounds` specializes to the central sign.
`CentralList` completes the proof from central signs with the two checks through $1848$.

Theorem 5 is `splitWeight_lower` in `EulerIdonealNumbers.Riesz`.
The split-prime proof uses `classification_below`, checked by `decide +kernel`.
The separate theorem `classification` verifies the list below $10^8$ without GRH.
Neither proof imports the `native_decide` certificates in `Weinberger.Compute` [3].

### Kernel checks

Run the following commands in `07-euler-idoneal-numbers/lean`.

```sh
lake build
lake env lean checks/AnalyticImports.lean
lake env lean checks/CentralImports.lean
lake env lean checks/Audit.lean
bash checks/replay.sh
```

Both import checks exclude the GRH axiom. The first also excludes the finite searches from the analytic arguments. The second excludes the sieve from the classification by central signs.
The audit checks the twenty table bounds, the binomial sum and the endpoint $q=3315$.
The script replays each module in a separate process.

Of the 113 public theorems, the length and distinctness checks use no axioms.
The other 101 theorems outside `Unconditional` and both imported character sum estimates use only the three standard axioms.
The ten corollaries in `Unconditional` use PaperLib's Dirichlet GRH declaration.
The package contains no proof of GRH.

```text
'MathPapers.EulerIdonealNumbers.Central.zero_of_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.EulerIdonealNumbers.Central.exceptional_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.EulerIdonealNumbers.Central.completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.EulerIdonealNumbers.Unconditional.central_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.megatheoremAx✝]
```

## An elementary proof of the reduction

We prove the part of Kani's Corollary 14 needed in Sections 3 and 4.
We use the fact that a form whose class has square one is properly equivalent to its reflection [6, 7].

### A divisibility bound

Suppose $n$ is idoneal and $[A,2b,C]$ is primitive with $A>0$ and $AC=n+b^2$.
Composing a proper equivalence to its reflection with $(X,Y)\mapsto(X,-Y)$ gives an integral automorphism $M$ of determinant $-1$.
Write $(x,y)$ for its first column and $H$ for the symmetric matrix of the form.
The first diagonal entry of $M^tHM=H$ and the lower left entry of $HM=M^{-t}H$ give

$$
 A^2=(Ax+by)^2+ny^2,\quad A\mid 2bx+Cy.
$$

If $A\nmid 2b$, then $y\ne0$, since otherwise $x=\pm1$.
For any $d\mid\gcd(A,2b)$ we have $\gcd(d,C)=1$, so $d\mid y$.
Hence

$$
 A\nmid 2b\quad\Longrightarrow\quad nd^2\le A^2.
$$

If $4m$ is idoneal, then $m$ is idoneal.
Indeed, a witness $[A,2b,C]$ for $m$ has $3A^2<4m$.
For odd $A$ use $[A,4b,4C]$ at $4m$. It is primitive and $A\nmid4b$ since $0<2b<A$.
The bound with $d=1$ gives $4m\le A^2$.
For even $A$ we have odd $C$ and use $[4A,4b,C]$ with $d=4$, again giving $4m\le A^2$.
Both conclusions are impossible.

### Odd square divisors

Let $n=p^2s>462$ be idoneal, with $p$ an odd prime.
Whenever $0<2u<p$ and $p\nmid s+u^2$, the form $[p^2,2pu,s+u^2]$ is primitive.
Taking $d=p$ gives $s\le1$.
If $s=1$, then $p>5$ and we may use $u=2$.
Since $p\mid y$, put $y=pv$. The norm equation reduces to $(x+2v)^2+v^2=1$ with $v\ne0$.
Thus $v=\pm1$ and $x=-2v$. The divisibility $p^2\mid4px+5pv$ would force $p\mid3$.

For $s>1$ and $p\ge5$, one of $u=1,2$ works because $s+1$ and $s+4$ differ by three.
For $p=3$ we can use $u=1$ unless $3\mid s+1$.
In that case take $A=27$ and $b=3$ or $6$. The two possible values of $C=(n+b^2)/27$ are consecutive integers, so we can take $3\nmid C$.
The bound with $d=3$ gives $9n\le27^2$, a contradiction.

### Powers of two

An idoneal $m>64$ cannot be $3$ modulo $4$.
For $m\equiv3\pmod{8}$, take $(A,b)=(4,1)$ in (1).
For $m\equiv7\pmod{8}$, take $(8,1)$ or $(8,3)$, choosing the odd value of $C$.
These choices give primitive witnesses since $m>64$.

If $4m$ is idoneal and $m>64$, then $m$ is even.
Descent excludes $m\equiv3\pmod{4}$, and for $m\equiv1\pmod{4}$ the form $[8,4,(m+1)/2]$ is a witness at $4m$.
If $16k>1848$ were idoneal, then $4k$ would be idoneal and $k>64$ would be even.
But $[16,8,k+1]$ is then a witness at $16k$.
Thus an idoneal $n>1848$ divisible by four has $m=n/4\equiv2\pmod{4}$, and $m>462$ is squarefree by the preceding argument.

## AI-Assistance Disclosure

Peter Hense is the sole author and takes responsibility for the proofs, citations and exposition.
AI coding agents assisted with the Lean formalization, testing and writing.
The Lean 4.36.0 kernel checked the formalized results. We used `#print axioms` to audit dependencies and inspected the theorem statements for explicit hypotheses.

## References

1. P. J. Weinberger. [Exponents of the class groups of complex quadratic fields](https://doi.org/10.4064/aa-22-2-117-124). *Acta Arithmetica* 22 (2), 117–124, 1973.
2. Ernst Kani. [Idoneal numbers and some generalizations](https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/idoneal-f.pdf). *Annales des sciences mathématiques du Québec* 35 (2), 197–227, 2011. Sections 2.2, 2.3, 2.6 and 2.7, in particular Corollaries 14 and 23.
3. Steven Enamakel. [Completeness of Euler's idoneal numbers under GRH in Lean](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66). 2026. Modules Weinberger.Character, Weinberger.GRH, Weinberger.Large and Weinberger.Statement.
4. Andreas-Stephan Elsenhans, Jürgen Klüners and Florin Nicolae. [Imaginary quadratic number fields with class groups of small exponent](https://doi.org/10.4064/aa180220-20-3). *Acta Arithmetica* 193 (3), 217–233, 2020.
5. Kimberly Hopkins and Jeffrey Stopple. [Lower bounds for the principal genus of definite binary quadratic forms](https://math.colgate.edu/~integers/k21/k21.pdf). *Integers* 10, A21, 257–264, 2010. Theorem 2.
6. The PaperLib contributors. [Formal Papers. PaperLib, number theory](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib). 2026. Modules Analysis/MellinTransform/Strip and, under NumberTheory, ClassFieldHecke/HeckeAnalytic/RayClassAnalytic, BinaryQuadraticForm/Ambiguous, ModularForms/JacobiTheta/RealTheta, RiemannHypothesis/Generalized, RiemannHypothesis/DirichletQuasi and LSeries/GeneralizedRiemannHypothesis.
7. The Tau Ceti contributors. [Tau Ceti. Quadratic forms, class groups and discriminants](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory). 2026.
8. Joshua Males. [Automorphic Forms and L-functions over the Rationals](https://www.mi.uni-koeln.de/~jmales/topics-in-modular-forms.pdf). MMath thesis, Durham University, Section 8.2.1, Theorem 8.2.3, 2016.
9. Manvir Jaswal. [Imaginary quadratic fields of class number at most 3000](https://doi.org/10.5281/zenodo.23251443). Preprint, October 9, 2026. Proposition 2.2.
10. William D. Banks. [On the OpenAI proof that Landau–Siegel zeros do not exist](https://arxiv.org/abs/2610.15483). Preprint, 2026.
11. OpenAI. [The Quasi-Riemann Hypothesis](https://github.com/openai/math/blob/main/preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/build/paper2.tex). October 5, 2026. Section 1.
12. OpenAI. [The Quasi-Riemann Hypothesis. A Zero-Free Half-Plane $\mathrm{Re}(s)>7/8$](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf). September 30, 2026. Theorem 1.1, p. 4. [Lean formalization](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean#L18-L23), `openai/math`, revision `231fff3d8465`.
13. Steven Enamakel. [Erdős Problem 985 in Lean](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba). 2026. Modules Erdos985.Analytic.Principal and Erdos985.Statement.
14. The mathlib Community. [Mathlib, Lean 4 mathematical library](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). 2026.
15. The Formal Conjectures contributors. [Idoneal completeness](https://github.com/google-deepmind/formal-conjectures/blob/86a2f58a4d7a3a0637d15d5b2ce627592b54b956/FormalConjectures/Wikipedia/IdonealCompleteness.lean). 2026.
