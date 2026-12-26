# Prime powers and the oscillatory structure of the Abel remainder

Peter Hense

2026-12-15

## Abstract

The jumps of $\pi(x)$ and $\theta(x)/\log x$ cancel in the Abel remainder $D(x)=\pi(x)-\mathrm{Li}(x)-(\theta(x)-x)/\log x$. Assuming the Riemann hypothesis, we expand $D(x)$ through $x^{1/N}/\log^2 x$ for every fixed integer $N\ge2$. After subtraction of the full preceding terms, the centered oscillation at scale $x^{1/(2j)}/\log^2 x$ is a dilation of a single absolutely convergent series over zeta zeros, with coefficient $-j\mu(j)$. We determine the joint logarithmic law of any finite family of these remainders. Covariance detects exactly the coincidences of scaled ordinates among the nonconstant coordinates. The square-root and fourth-root coordinates are dependent even if their covariance vanishes. A positive mixed third moment and a strict constraint on the joint support both follow from the relation between a phase and its square. These conclusions require no independence assumption on the ordinates and persist for every weight $dt/(t\log^r t)$ with $r>0$.

**MSC 2020** 11N05, 11M26, 42A75

**Keywords** Abel summation, prime powers, zeta zeros, logarithmic distribution, almost periodic functions

## 1. Two scales of the same error

For $x\ge 2$ let $\pi(x)$ count the primes up to and including $x$, and put
$$
 \theta(x)=\sum_{p\le x}\log p,\qquad
 \mathrm{Li}(x)=\int_2^x\frac{dt}{\log t},\qquad
 D(x)=\pi(x)-\mathrm{Li}(x)-\frac{\theta(x)-x}{\log x}.
$$
At a prime $p$ the jump in $\theta(x)/\log x$ is exactly one. Between primes, differentiation gives the integrand in
$$
 D(x)=\frac{2}{\log 2}+\int_2^x\frac{\theta(t)-t}{t\log^2 t} dt. \tag{1}
$$
The constant is $D(2)$. The leading term of this integral has a fixed negative sign under the Riemann hypothesis. We ask how the oscillation around that bias is related to the oscillation that remains after the square-root and cube-root terms have been removed.

Write $b=\log 2$ and $u=\log x$. We assume the Riemann hypothesis (RH) throughout the analysis. The last section gives a separate arithmetic application. Let $\rho=1/2+i\gamma$ run through the nontrivial zeros of $\zeta$, with both signs of the ordinate and with multiplicity. For positive integers $j$ define
$$
 I_j(x)=\int_2^x\frac{t^{1/j}}{t\log^2 t} dt,\qquad
 Z_j(x)=\sum_\rho\frac1\rho\int_2^x\frac{t^{\rho/j}}{t\log^2 t} dt,\qquad
 A(s)=\sum_\rho\frac{e^{i\gamma s}}{\rho^2}.
$$
Complex powers of positive reals use the real logarithm. Conjugation makes the series real. Section 3 proves absolute convergence of $A$ and of the series of integrals defining $Z_j$.

**Theorem 1 (The first two oscillations).** Assume RH. For $x=e^u$ put
$$
 \begin{aligned}
 R_2(u)&=u^2 e^{-u/2}D(x)+2,\\
 R_4(u)&=u^2 e^{-u/4}\bigl(D(x)+I_2(x)+I_3(x)+Z_1(x)\bigr).
 \end{aligned}
$$
Then
$$
 R_2(u)=-A(u)+O(u^{-1}),\qquad
 R_4(u)=2A(u/2)+O(u^{-1}). \tag{2}
$$
Let $K_0$ be the closure of $t\mapsto(e^{i\gamma t})_\rho$, $t\in\mathbb R$, in the product of unit circles. For $u$ uniform on $[b,U]$, the pair converges in law as $U\to\infty$ to
$$
 X(z)=-\sum_\rho\frac{z_\rho^2}{\rho^2},\qquad
 Y(z)=2\sum_\rho\frac{z_\rho}{\rho^2},\qquad z\sim m_{K_0}, \tag{3}
$$
where $m_{K_0}$ denotes Haar probability on $K_0$. Write $1$ for the identity of $K_0$. Both means vanish, $\mathrm{Var}(Y)=4\mathrm{Var}(X)>0$, and
$$
 \mathbb E[XY^2]>0,\qquad X(z)+2Y(z)>2Y(1)\quad(z\in K_0). \tag{4}
$$
In particular the coordinates are dependent and their marginal minima cannot occur together, even as simultaneous limits.

The fourth root comes from the zeros in the prime-square correction. The pole for fourth powers has coefficient $\mu(4)=0$. The zero term from squares has coefficient $-\mu(2)=1$ and exponent $\rho/2$. Integrating it supplies the factor two in (2). Consequently a given zero contributes a phase to $R_4$ and the square of that phase to $R_2$. A nonzero covariance would require two ordinates in ratio two. The mixed moment in (4) uses the identity $\gamma=\gamma/2+\gamma/2$ for each individual zero.

### 1.1. Relation to earlier results

Robin [1, pp. 261–262](#references) obtained the leading bias and the reciprocal-square series in the case of modulus one. To translate conventions, let $L_0=\mathrm{Li}+C_0$ near infinity. Under RH the estimate $\theta(x)-x=O(\sqrt{x}\log^2 x)$ and Taylor's formula give
$$
 L_0(\theta(x))-\pi(x)=C_0-D(x)+O(\log^2 x).
$$
Indeed $L_0''(t)=O(1/(x\log^2 x))$ on the segment in question. This reverses the sign of Robin's main term. His error of order $\sqrt{x}/\log^3 x$ permits the first assertion of (2) but exceeds the cube-root scale. Mehdi-Nezhad and Rahimi [2, proof of Lemma 3.2](#references) also evaluate the integral in (1) at leading order by integrating a primitive of the Chebyshev error. Their higher logarithmic moments [2, Lemma 6.1](#references) change the powers of $\rho$ but keep the frequency $\gamma$.

For the standard normalized errors of Bhattacharya, Martin and Simpson [3, Definitions 1.2 and 1.3](#references), the difference is
$$
 E_\pi(x)-E_\theta(x)=\frac{\log x}{\sqrt{x}}\bigl(D(x)-\mathrm{li}(2)\bigr),
$$
where $\mathrm{li}$ uses the principal value. Under RH this tends to zero and is $O(1/\log x)$ by their Theorem 1.4(a) and Proposition 2.1(b,d). Their Theorem 1.17 places the limiting pair on the diagonal under RH and linear independence. Multiplication of the difference by a further $\log x$ gives $R_2-2+o(1)$. The second coordinate in (2) measures a smaller term inside this same difference.

Rubinstein and Sarnak [4, Theorem 1.1](#references) proved a vector logarithmic law for prime number races under the generalized Riemann hypothesis. The almost periodic approximation theorem of Akbary, Ng and Shahabi [5, Theorem 2.9](#references) gives existence directly from (8) below.

Bailleul [6, Theorem 2.7](#references) treats rational relations in continuous time. Devin [7, Theorem 2.1 in the arXiv version](#references) groups coincident ordinates before computing variances for families of analytic $L$-functions. Here coincidences occur after division by prime-power indices. We identify the resulting family of dilations and show how the arguments of the coefficients prevent cancellation in the covariance and in (4).

## 2. The expansion at every fixed depth

Fix real $r>0$ and $c$. In logarithmic coordinates define
$$
 \begin{aligned}
 D_{r,c}(u)&=c+\int_b^u\bigl(\theta(e^v)-e^v\bigr)v^{-r} dv,
 & S_{a,r}(u)&=e^{au}u^{-r},\\
 I_{j,r}(u)&=\int_b^u e^{v/j}v^{-r} dv,
 & Z_{j,r}(u)&=\sum_\rho\frac1\rho\int_b^u e^{\rho v/j}v^{-r} dv .
 \end{aligned}
$$
Thus $D_{2,2/b}(u)=D(e^u)$, $I_{j,2}(u)=I_j(e^u)$ and $Z_{j,2}(u)=Z_j(e^u)$. The change of weight concerns the integral in (1). For $n\ge2$ write
$$
 T_{n,r}=
 \begin{cases}
 \mu(n)I_{n,r} & n\text{ odd},\\
 \mu(2j)I_{2j,r}-\mu(j)Z_{j,r} & n=2j .
 \end{cases} \tag{5}
$$
At even $n$ the Möbius function $\mu$ occurs at both indices that can supply the exponent $1/n$. To examine this exponent, put
$$
 R_{n,r,c}(u)=
 \frac{D_{r,c}(u)-\sum_{2\le k<n}T_{k,r}(u)}{S_{1/n,r}(u)}-n\mu(n).
 \tag{6}
$$

**Theorem 2 (Prime powers and normalized remainders).** Assume RH. For every fixed integer $N\ge2$,
$$
 D_{r,c}(u)=\sum_{n=2}^N T_{n,r}(u)
       +O_{N,r,c}\bigl(S_{1/(N+1),r}(u)\bigr). \tag{7}
$$
For each fixed $n\ge2$,
$$
 R_{n,r,c}(u)=
 \begin{cases}
 O_{n,r,c}(u^{-1}) & n\text{ odd},\\
 -j\mu(j)A(u/j)+O_{n,r,c}(u^{-1}) & n=2j .
 \end{cases} \tag{8}
$$
In particular the limiting oscillation is unchanged by varying $r$ or $c$.

For the original count, (7) has error $O_N(x^{1/(N+1)}/\log^2 x)$. The first three terms are $-I_2-Z_1$, $-I_3$ and $Z_2$. In particular (6) agrees with both definitions in Theorem 1. The implied constant may depend on $N$.

### 2.1. Inverting the prime powers

Let $\psi(y)=\sum_{p^k\le y}\log p$, with $k\ge1$. For $v\ge b$ set $M=\lfloor v/b\rfloor$. Each power $p^k$ contributes $\log p$ to $\psi(e^{v/d})$ exactly when $p\le e^{v/(dk)}$. Thus
$$
 \sum_{d\le M}\mu(d)\psi(e^{v/d})
 =\sum_{m\le M}\theta(e^{v/m})\sum_{d\mid m}\mu(d)
 =\theta(e^v).
$$
All sums are finite and the endpoints are included. Terms with $d>M$ vanish. By Chebyshev's bound $\psi(y)\ll y$, dropping the terms with $d>N$ costs at most a constant times
$$
 e^{v/(N+1)}+(v/b)e^{v/(N+2)}\ll_N e^{v/(N+1)}.
$$
Separating $d=N+1$ saves a factor of $v$ at the first omitted exponent. For fixed $a>0$ and $q\in\mathbb R$,
$$
 \int_b^u S_{a,q}(v) dv\ll_{a,q} S_{a,q}(u), \tag{9}
$$
since $S_{a,q}'(v)=(a-q/v)S_{a,q}(v)\ge (a/2)S_{a,q}(v)$ for all sufficiently large $v$. Define
$$
 W_{j,r}(u)=\int_b^u\psi(e^{v/j})v^{-r} dv.
$$
Integrating the truncated inversion formula gives
$$
 D_{r,c}(u)=c-I_{1,r}(u)+\sum_{j=1}^N\mu(j)W_{j,r}(u)
                 +O_{N,r}\bigl(S_{1/(N+1),r}(u)\bigr). \tag{10}
$$
This step is unconditional.

## 3. From the integrated explicit formula to the profiles

The constant term in the explicit formula for $\psi$ contributes at every index $j$. Its integral changes behavior at $r=1$. Write $L=\log(2\pi)$ and
$$
 J_r(u)=\int_b^u v^{-r} dv=
 \begin{cases}
 (u^{1-r}-b^{1-r})/(1-r) & r\ne1,\\
 \log(u/b) & r=1 .
 \end{cases}
$$

**Lemma 3 (The elementary term).** Assume RH. For each fixed $j\ge1$ and $r>0$ there is a real constant $C_{j,r}$ such that
$$
 W_{j,r}=I_{j,r}-Z_{j,r}-LJ_r+C_{j,r}+O_{j,r}(e^{-u/j}u^{-r}). \tag{11}
$$
In particular $W_{j,r}-I_{j,r}+Z_{j,r}$ has a finite limit for $r>1$ and tends to $-\infty$ for $0<r\le1$.

*Proof.* We use the integrated explicit formula so that only absolutely convergent zero sums enter the argument. Under RH the classical identity for the completed zeta function gives
$$
 0<\tau=\sum_\rho\frac1{|\rho|^2}=\sum_\rho\frac1{\rho(1-\rho)}
       =2+\gamma_{\mathrm E}-\log(4\pi)<0.047, \tag{12}
$$
where $\gamma_{\mathrm E}$ is Euler's constant. See [3, Lemma 2.2](#references) for the identity and [8, ZetaZeroOrdinates](#references) for the bound. In particular $A$ converges absolutely and uniformly on $\mathbb R$. Define, for $s>0$,
$$
 \begin{aligned}
 P(y)&=\int_0^y\psi(t) dt-\tfrac12 y^2, &G(s)&=e^{-s}P(e^s),\\
 B(s)&=\sum_\rho\frac{e^{\rho s}}{\rho^2},&
 C(s)&=\sum_\rho\frac{e^{\rho s}}{\rho(\rho+1)} .
 \end{aligned}
$$
For $y=e^s>1$ the integrated formula [8, ChebyshevPsi1](#references) gives $G=-C+Q$, where
$$
 Q(s)=-L+e^{-s}\left(
 \mathrm{Re}\frac{\zeta'}{\zeta}(-1)
 -\frac12\log\frac{e^s+1}{e^s-1}
 -\frac{e^s}{2}\log(1-e^{-2s})\right). \tag{13}
$$
Both logarithmic terms inside the parentheses are $O(e^{-s})$ for $s\ge b$. Thus $Q+L=O(e^{-s})$ at infinity, and $Q$ is bounded even on $[b/j,\infty)$ for each fixed $j$.

The cancellation that permits differentiation is
$$
 \frac1{\rho^2}-\frac1{\rho(\rho+1)}=\frac1{\rho^2(\rho+1)}.
$$
Consequently $(B-C)'=C$. Indeed $|\rho+1|\ge|\rho|$, so (12) dominates both series and the differentiated difference on compact intervals up to a fixed factor. The right derivative of $G$ is $\psi(e^s)-e^s-G(s)$. It follows that
$$
 H=G-(B-C)=Q-B,\qquad H'_+(s)=\psi(e^s)-e^s-Q(s).
$$
The function $H$ is continuous and piecewise continuously differentiable on each compact interval in $(0,\infty)$. Only finitely many prime powers intervene. This argument avoids differentiating the series for $B$ term by term.

For a continuous function $f$ on $[b,u]$ write
$$
 \mathcal L_r f=[v^{-r}f(v)]_b^u+r\int_b^u f(v)v^{-r-1} dv.
$$
Integration by parts for a single exponential gives
$$
 \frac1\rho\int_b^u e^{\rho v/j}v^{-r} dv
 =\frac{j}{\rho^2}\mathcal L_r\bigl(v\mapsto e^{\rho v/j}\bigr).
$$
On $b\le u\le U$ the right side is bounded in modulus by $2jb^{-r}e^{U/(2j)}/|\rho|^2$. This proves absolute and locally uniform convergence. Inside $\mathcal L_r$ the series for $B(v/j)$ converges uniformly on $[b,U]$, so $Z_{j,r}=j\mathcal L_r(B(\cdot/j))$. Applying the same integration by parts to $H(v/j)$ on each smooth interval, with the internal endpoints cancelling, gives
$$
 W_{j,r}=I_{j,r}-Z_{j,r}
       +j\mathcal L_r(Q(\cdot/j))+\int_b^u Q(v/j)v^{-r} dv. \tag{14}
$$
Write $Q(v/j)=-L+E(v)$ in (14). Since $\mathcal L_r$ annihilates constants, $-L$ contributes only $-LJ_r$. The upper endpoint contributes $jE(u)u^{-r}$. Both remaining integrals of $E(v)v^{-q}$, for $q=r,r+1$, converge at infinity. By (13) each tail is $O_{j,r}(e^{-u/j}u^{-q})$. This proves (11). □

*Proof of Theorem 2.* Since $B(s)=e^{s/2}A(s)$ and $|A|\le\tau$, the endpoint in $\mathcal L_r$ and the estimate (9) give
$$
 \begin{aligned}
 I_{j,r}(u)&=j S_{1/j,r}(u)+O_{j,r}\bigl(S_{1/j,r+1}(u)\bigr),\\
 Z_{j,r}(u)&=j S_{1/(2j),r}(u) A(u/j)+O_{j,r}\bigl(S_{1/(2j),r+1}(u)\bigr).
 \end{aligned} \tag{15}
$$
Here the first line follows by integrating the real exponential by parts. Both lower endpoints are constant.

Insert (11) in (10). The pole with $j=1$ cancels $-I_{1,r}$. The drift $-LJ_r\sum_{j\le N}\mu(j)$ vanishes, for example, at $N=2$. In all cases it is $o(S_{a,r})$ for every fixed $a>0$. Retain each pole at $n=j\ge2$ and each zero sum at $n=2j\le N$. For $2j>N$, (15) bounds the zero sum by $O_{N,r}(S_{1/(N+1),r})$, including equality of the exponents. This gives (5) and (7).

In (7) with $N=n$, normalization by $S_{1/n,r}$ reduces the error to $O_{n,r,c}(e^{-u/(n(n+1))})$. Applying (15) at the last retained index gives (8) and hence (2). □

Call $n$ active if $n=2j$ with $\mu(j)\ne0$. At squarefree $n$ the uncentered quotient in (6) eventually has sign $\mu(n)$, since the oscillation has modulus at most $n\tau/2$. When $\mu(n)=0$, activity is equivalent to $n=4d$ with $d$ odd and squarefree. Indeed $j$ must then be even and squarefree. At every other nonsquarefree index $T_{n,r}$ vanishes identically.

## 4. The joint logarithmic law

We first prove the convergence in (3). On $K_0$ conjugate zeros have conjugate coordinates, and repeated zeros have identical coordinates. Both assertions hold on the orbit and pass to its closure. By (12) the two sums in (3) define continuous real functions there.

For a finite monomial $\chi(z)=\prod_\rho z_\rho^{k_\rho}$ with integer exponents, the restriction to the orbit at time $u/2$ is $e^{i\lambda u}$ with $\lambda=\sum_\rho k_\rho\gamma/2$. Its average on $[b,U]$ tends to zero if $\lambda\ne0$ and equals one otherwise. These are precisely its integrals against Haar probability. For $\lambda\ne0$ a translation by an orbit point multiplies the integral by a factor different from one. For $\lambda=0$ density gives $\chi=1$ everywhere. The span of the monomials contains constants, separates points and is closed under conjugation. Complex Stone–Weierstrass therefore gives convergence of averages for all continuous functions on $K_0$.

By (2), evaluating $(X,Y)$ on the orbit at time $u/2$ gives $(R_2(u),R_4(u))$ up to $O(1/u)$. The remainder path is continuous on compact initial intervals and bounded on the tail by (2). A continuous test on $\mathbb R^2$ is uniformly continuous on a compact box containing both paths. The difference of its two values tends to zero, hence so does the averaged difference. This proves (3), including convergence of all polynomial moments.

### 4.1. One group for all the indices

Let $\Gamma$ denote the set of distinct signed ordinates. Put $\rho_\gamma=1/2+i\gamma$, let $m_\gamma$ be its multiplicity and write
$$
 a_\gamma=\frac{m_\gamma}{\rho_\gamma^2},\qquad \alpha_j=-j\mu(j).
$$
The group $K$ is the closure in the product of circles of
$$
 z(t)=\bigl(e^{i\gamma t/j}\bigr)_{j\ge1,\gamma\in\Gamma},
 \qquad t\in\mathbb R.
$$
Write $m_K$ for Haar probability. For $n\ge2$ define
$$
 F_{2j}(z)=\alpha_j\sum_{\gamma\in\Gamma}a_\gamma z_{j,\gamma},
 \qquad F_n(z)=0\quad\text{for odd }n. \tag{16}
$$
Absolute uniform convergence follows from $\sum_\gamma |a_\gamma|=\tau$.

**Theorem 4 (Finite families).** Assume RH. Choose finitely many indices $n_i\ge2$, allowing repetitions, and at each index choose a weight $r_i>0$ and an additive constant $c_i\in\mathbb R$. Write
$$
 \mathbf R(u)=\bigl(R_{n_i,r_i,c_i}(u)\bigr)_i,\qquad
 F(z)=\bigl(F_{n_i}(z)\bigr)_i .
$$
For every continuous real function $g$ on the observation space,
$$
 \lim_{U\to\infty}\frac1{U-b}\int_b^U g(\mathbf R(u)) du
       =\int_K g(F(z)) dm_K(z). \tag{17}
$$
The unique limiting law is the image of $m_K$ under $F$. Its support $F(K)$ is compact, connected and equal to the set of simultaneous cluster values at infinity. Every open set meeting $F(K)$ has positive lower asymptotic time share. The cluster interval of $g(\mathbf R(u))$ has endpoints
$$
 \liminf_{u\to\infty}g(\mathbf R(u))=\min_K g\circ F,\qquad
 \limsup_{u\to\infty}g(\mathbf R(u))=\max_K g\circ F .
$$

*Proof.* For any finitely supported integer array $k$ the character computation above gives
$$
 \int_K\prod_{j,\gamma}z_{j,\gamma}^{k_{j,\gamma}} dm_K(z)
 =
 \begin{cases}
 1 & \sum_{j,\gamma} k_{j,\gamma}\gamma/j=0,\\
 0 & \text{otherwise}.
 \end{cases} \tag{18}
$$
Time is continuous, so the frequency must vanish exactly. Equation (8) gives $\mathbf R(u)-F(z(u))=O(1/u)$ coordinatewise. The same approximation and compact-box argument as for the pair proves (17). Bounded continuous tests determine a Borel probability on Euclidean space, proving uniqueness.

The orbit is connected, hence so are its closure and the continuous image $F(K)$. Each nonempty open subset of $K$ has positive Haar measure, since finitely many translates cover $K$. Thus every open set meeting $F(K)$ has positive image measure. Outside this compact image the measure is zero. For an open set meeting the image take a continuous function with values in $[0,1]$ supported in that set and positive at an image point. Equation (17) gives a positive lower bound for the fraction of time spent there for all sufficiently large $U$. Applying this to shrinking balls gives arbitrarily late visits approaching each image point. Conversely the distance of $\mathbf R(u)$ to $F(K)$ tends to zero. Compactness and connectedness now give the assertion for $g$. □

For a particular finite family one can work entirely on $K_0$. Choose a common multiple $h$ of the $j$ for the even coordinates, with $h=1$ if there are none. Replace $z_{j,\gamma}$ by $w_\gamma^{h/j}$ for $w\in K_0$, identifying equal ordinates. This homomorphism has compact image equal to the projection of $K$, since the two orbits agree there after the change of time $t\mapsto t/h$. The image of Haar probability is Haar probability on the projection. In particular $h=2$ recovers (3). Repeated indices give identical limiting coordinates even with different weights.

## 5. Resonance, covariance and dependence

**Theorem 5 (Covariance and rank).** Under RH each coordinate in (16) has mean zero. For $j,k\ge1$,
$$
 \begin{aligned}
 \mathrm{Cov}(F_{2j},F_{2k})
  &=\alpha_j\alpha_k\sum_{\gamma/j=\delta/k}
               \mathrm{Re}(a_\gamma\overline{a_\delta}),\\
 \mathrm{Var}(F_{2j})
  &=\alpha_j^2\sum_{\gamma\in\Gamma}\frac{m_\gamma^2}{|\rho_\gamma|^4}.
 \end{aligned} \tag{19}
$$
For two active indices the covariance is nonzero exactly when their scaled ordinates intersect. Its sign then equals $\mu(j)\mu(k)$. The covariance matrix on any finite set of distinct active indices is positive definite.

*Proof.* The bound (12) gives $|\rho_\gamma|>4$, so $\gamma\ne0$. Equation (18) gives zero mean for each term. More generally, for positive integers $j_1,\ldots,j_p$,
$$
 \mathbb E\prod_{\ell=1}^p F_{2j_\ell}
 =
 \left(\prod_{\ell=1}^p \alpha_{j_\ell}\right)
 \sum_{\gamma_1/j_1+\cdots+\gamma_p/j_p=0}
             \prod_{\ell=1}^p a_{\gamma_\ell}. \tag{20}
$$
The sum of absolute products before restriction is $\tau^p$. We may multiply, integrate and group by frequency in any order. Conjugating the second real observable for $p=2$ gives (19). Multiplicities enter before squaring because copies of a zero have the same phase.

All $-a_\gamma$ lie in a common sector. Their real parts are positive and, since $|\gamma|>7/2$,
$$
 \frac{|\mathrm{Im}(-a_\gamma)|}{\mathrm{Re}(-a_\gamma)}
      =\frac{|\gamma|}{\gamma^2-1/4}<\frac13. \tag{21}
$$
The bound persists under conjugation. After division by their real parts the factors have the form $1+it$ with $|t|<1/3$. A product of two has real part at least $1-1/9$, and a product of three has real part at least $1-3/9$. Thus every real part in (19) is positive. This proves the equivalence and the sign.

Consider a real linear combination $\sum_j d_j F_{2j}$ on distinct active indices, and let $J$ be the largest $j$ with $d_j\ne0$. There is a least positive ordinate $\gamma_0$ since $\tau>0$, the zeros are conjugate in pairs and only finitely many lie at bounded height. No $j<J$ supplies the frequency $\gamma_0/J$, since this would require a smaller positive ordinate. Integration against $\overline{z_{J,\gamma_0}}$ therefore gives exactly $d_J \alpha_J a_{\gamma_0}\ne0$. The combination has positive squared norm in $L^2(K,m_K)$ and mean zero. □

Each active coordinate has both signs on the support. In fact for some $\epsilon>0$ the two events $R_{n,r,c}>\epsilon$ and $R_{n,r,c}<-\epsilon$ each have positive lower time share, by Theorem 4. Inactive coordinates tend to zero. Together with the classification after Theorem 2 this identifies the indices $4d$, for odd squarefree $d$, as exactly those with oscillation and no bias in the uncentered quotient.

*Completion of the proof of Theorem 1.* Theorem 5 gives the zero means and the variance ratio. In (19) the covariance of $X$ and $Y$ has prefactor $-2$ and requires $\delta=2\gamma$. For the third moment, conjugating both factors of $Y$ gives
$$
 \mathbb E[XY^2]
   =-4\sum_{2\gamma=\delta+\eta}
          \mathrm{Re}(a_\gamma\overline{a_\delta} \overline{a_\eta})>0. \tag{22}
$$
Indeed (21) makes each real part negative. The diagonal $\delta=\eta=\gamma$ always occurs. Choosing the same zero in both factors of $Y$ is allowed even when it is simple. Independence would give $\mathbb E[X]\mathbb E[Y^2]=0$.

For the support constraint fix $a=a_\gamma$, write $d=-\mathrm{Re}(a)>0$, $q=\mathrm{Im}(a)$, and let $w=x+iy$ be any point of the unit circle. With $s=1-x\ge0$, direct expansion gives
$$
 \begin{aligned}
 -\mathrm{Re}(aw^2)+4\mathrm{Re}(aw)-4\mathrm{Re}(a)
   &=d(1+2s^2)-2qy(1+s)\\
   &>\frac{d}{18}\bigl((6s-1)^2+5\bigr)>0,
 \end{aligned}
$$
using $|q|<d/3$ and $|y|\le1$. Sum over $\Gamma$ with $w=z_\gamma$ in (3). This proves the second inequality of (4). At any minimizer of $Y$ we have $Y\le Y(1)$ and hence $X>0$. Since $\min X<0$, the support omits the pair of marginal minima. By Theorem 4 it is a proper subset of the product of the two cluster intervals. □

**Corollary 6 (Additional independence hypotheses).** If no two distinct positive ordinates are rational multiples, the covariance matrix on distinct active indices is diagonal. If the distinct positive ordinates are linearly independent over $\mathbb Q$, the marginal cluster interval at $2j$ is
$$
 [-|\alpha_j|\tau,|\alpha_j|\tau].
$$
Under this stronger assumption the only contributions to (22) are the diagonal ones.

*Proof.* An equality $\gamma/j=\delta/k$ for $j\ne k$ would give distinct ordinates of the same sign in rational ratio. Under the stronger assumption every nonconstant monomial in a finite set of distinct positive base phases on $K_0$ has zero mean. Each such projection therefore has product Haar law, and compactness gives the full product as the positive-coordinate projection. Negative phases are conjugates. One can choose each phase to make its contribution to a given marginal real with either prescribed sign, attaining both absolute bounds. Connectedness fills the interval. Finally, rational independence in $2\gamma=\delta+\eta$ forces $\delta=\eta=\gamma$, including their signs. □

## 6. Why finite logarithmic subtractions fail

Equation (15) gives the leading value at a single power. At the next power the allowed relative error is exponentially small in $u$. A large upper bound for the error in (15) alone would leave open the possibility of much better cancellation. We show that even a free choice of continuous phase-dependent coefficients cannot achieve the required precision.

For $m\ge0$ consider the functions
$$
 P_{a,r}(u)=S_{a,r}(u)\sum_{\ell=0}^{m-1}(r)_\ell u^{-\ell}g_\ell(z(u)),
 \qquad g_\ell\in C(K,\mathbb R), \tag{23}
$$
where $(r)_0=1$ and $(r)_{\ell+1}=(r+\ell)(r)_\ell$. Each factor is nonzero for $r>0$, so including it imposes no restriction.

**Proposition 7 (Finite subtraction).** Assume RH and fix $r>0$. Take $f=I_{2,r}$, $Z_{1,r}$ or $I_{2,r}+Z_{1,r}$ at $a=1/2$, or take $f=I_{3,r}$ at $a=1/3$. For every choice in (23), every $0<d<a$ and every real $q$,
$$
 \limsup_{u\to\infty}\frac{|f(u)-P_{a,r}(u)|}{S_{d,q}(u)}=+\infty.
$$

*Proof.* Suppose that for every real $r>0$ and every integer $k\ge0$ the family $V_{r,k}$ satisfies
$$
 \begin{aligned}
 V_{r,k}(u)&=S_{a,r}(u)H_k(z(u))-S_{a,r}(b)H_k(z(b))+rV_{r+1,k+1}(u),\\
 V_{r,k}(u)&=S_{a,r}(u)H_k(z(u))+O(S_{a,r+1}(u)),
 \end{aligned} \tag{24}
$$
with each $H_k$ continuous on $K$ and not identically zero. If $V_{r,k}-P_{a,r}=O(S_{d,q})$, division by $S_{a,r}$ gives $(H_k-g_0)(z(u))\to0$ for $m>0$. Any continuous function on $K$ tending to zero along this orbit vanishes identically. Indeed the time average of its squared modulus equals its Haar integral in the limit by (18) and Stone–Weierstrass, and Haar measure has full support. Thus $H_k=g_0$. Subtract the common term in (24) and divide by $r$. The constant endpoint is $O(S_{d,q})$, so the same estimate holds for $V_{r+1,k+1}$ with a polynomial shorter by one term. At $m=0$ division by the leading scale forces $H_k=0$, a contradiction.

For $I_{j,r}$ take $V_{r,k}=j^k I_{j,r}$, $a=1/j$ and $H_k=j^{k+1}$. Integration by parts and (15) give (24). For $Z_{1,r}$ set
$$
 B_k(v)=\sum_\rho\frac{e^{\rho v}}{\rho^{k+2}},\qquad
 H_k(z)=\sum_{\gamma\in\Gamma}\frac{m_\gamma z_{1,\gamma}}{\rho_\gamma^{k+2}},
 \qquad V_{r,k}=\mathcal L_r B_k.
$$
Now $V_{r,0}=Z_{1,r}$ and $B_k(v)=e^{v/2}H_k(z(v))$. Local uniform absolute convergence gives $B_{k+1}'=B_k$. Hence $\mathcal L_{r+1}B_{k+1}=\int_b^u B_k(v)v^{-r-1} dv$, proving (24) by (9). Integration against $\overline{z_{1,\gamma}}$ extracts $m_\gamma/\rho_\gamma^{k+2}\ne0$ from $H_k$ by (18). Finally the sum of the two families at $a=1/2$ has coefficient $2^{k+1}+H_k$, strictly positive since $|H_k|\le\tau$ by (12) and $|\rho|>4$. □

For example, after the first $m$ canonical terms of $I_{2,r}+Z_{1,r}$ the first omitted coefficient is $(r)_m(2^{m+1}+H_m(z(u)))$. Applying (24) once more bounds the remaining error by $O(S_{1/2,r+m+1})$. Thus even after exact cube subtraction the error relative to the fourth-root scale grows in magnitude like $e^{u/4}u^{-m}$ up to positive factors. More generally, replacing either square-root integral or their sum by (23) cannot even give error $O(S_{1/3,r})$, whatever correction of that order is added. With both square-root integrals exact, a finite replacement for $I_{3,r}$ still fails at $O(S_{1/4,r})$. The exact integrals in (2) meet the required precision at all three indices.

## 7. Formal results and arithmetic application

The companion Lean 4.36.0 package uses Mathlib [9](#references), PaperLib [8](#references) and the signed Abel identity and zero estimates of Hense [10](#references). Its analytic statements take `RiemannHypothesis` as an explicit premise wherever needed. In the namespace `MathPapers.SignedAbel`, the declarations `expansion`, `profile_rate` and `fourth_weighted` give (7), (8) and the weighted form of (2) at the fourth root. The declaration `corrected_limit` proves convergence after adding $LJ_r$ in Lemma 3. The exponential rate in (11) is a further estimate in the proof above.

The declarations `joint_law`, `joint_mean`, `joint_clusters` and `joint_extrema` cover Theorem 4. The formal proof of Theorem 5 uses the common group $K$ and groups equal zeros with multiplicity. The package proves the character rule and the specific moment formulas used for covariance and dependence. Equation (20) for general $p$ and the conditional conclusions of Corollary 6 are analytic deductions here. The declarations `finite_cut_fails` and `cube_cut_fails` apply the recurrence obstruction to the fourth-root subtraction.

**Corollary 8 (Application of the arithmetic prime test).** The arithmetic prime test of [10](#references) gives the expansion, the fourth-root formula, the joint law and the moment conclusions of Theorems 1, 2, 4 and 5 without an additional RH premise.

*Proof.* The theorem `MathPapers.VonKochPrimeError.rh_from_prime_sums` in [10](#references) has type `RiemannHypothesis`. Substitution in the analytic results gives the assertions. □

The module `FromPrimes` makes this substitution separately. The package pins the sources of [10](#references) at revision `36276967fa29b4339d96ed1c6cc76cd13a48bd5f`. The arithmetic dependency passes through the averaged prime test in [11](#references) and the ported comparison and rounding arguments from [12](#references). The analytic module `Core` has none of these arithmetic dependencies.

The verification script `checks/verify.sh` checks the declarations and traces their dependencies. Kernel replay from an empty environment and independent checking with Nanoda covered the same 122,617 names, including generated recursors. All 47 selected results use only the three standard axioms. Selected output of `#print axioms` follows.

```text
'MathPapers.SignedAbel.fourth_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.SignedAbel.joint_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.SignedAbel.pair_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.SignedAbel.positive_definite' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.VonKochPrimeError.rh_from_prime_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.SignedAbel.FromPrimes.counting' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.SignedAbel.FromPrimes.finite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For comparison we also checked `fourth_root` with the RH premise supplied by the registered theorem `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`. This gave the following report with private names displayed.

```text
'MathPapers.SignedAbel.PillarComparison.fourth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.PaperLib.NumberTheory.LSeries.RiemannHypothesis.0.PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx]
```

The extra axiom occurs only in this comparison, which lies outside the package and its verified export.

**AI-assistance disclosure.** Peter Hense is the sole author and takes responsibility for the mathematics, formal proofs and text. OpenAI Codex assisted with the mathematical arguments, Lean implementation and drafting. The Lean 4.36.0 kernel independently checked the formal proofs. The `#print axioms` reports above record the dependencies.

## References

1. Guy Robin. [Sur la différence $Li(\theta(x))-\pi(x)$](https://www.numdam.org/item/AFST_1984_5_6_3-4_257_0/). *Annales de la Faculté des Sciences de Toulouse, Mathématiques (5)*, 6(3–4): 257–268, 1984.

2. Elham Mehdi-Nezhad and Amir M. Rahimi. The centre of mass of the primes and a reflection of Chebyshev's bias. [arXiv:2611.32537v1](https://arxiv.org/abs/2611.32537v1), 2026.

3. Shubhrajit Bhattacharya, Greg Martin, and Reginald M. Simpson. Correlations of error terms for weighted prime counting functions. [arXiv:2507.13504v2](https://arxiv.org/abs/2507.13504v2), 2026.

4. Michael Rubinstein and Peter Sarnak. [Chebyshev's bias](https://www.math.uwaterloo.ca/~mrubinst/publications/Chebyshev.pdf). *Experimental Mathematics*, 3(3): 173–197, 1994.

5. Amir Akbary, Nathan Ng, and Majid Shahabi. Limiting distributions of the classical error terms of prime number theory. *The Quarterly Journal of Mathematics*, 65: 743–780, 2014. [arXiv:1306.1657v1](https://arxiv.org/abs/1306.1657v1).

6. Alexandre Bailleul. Explicit Kronecker–Weyl theorems and applications to prime number races. [arXiv:2007.05763v3](https://arxiv.org/abs/2007.05763v3), 2022.

7. Lucile Devin. Chebyshev's bias for analytic $L$-functions. *Mathematical Proceedings of the Cambridge Philosophical Society*, 169(1): 103–140, 2020. [DOI 10.1017/S0305004119000100](https://doi.org/10.1017/S0305004119000100). [arXiv:1706.06394v4](https://arxiv.org/abs/1706.06394v4) (2018).

8. Google DeepMind. [Formal Papers, PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib), 2026. Revision 5db6070952ae. ChebyshevPsi1, HadamardZeta and ZetaZeroOrdinates.

9. The Mathlib Community. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib), 2026. Version 4.36.0, revision fc4f59e577fe.

10. Peter Hense. [The prime number theorem via averaged prime sums](https://github.com/phense/math-papers/tree/36276967fa29b4339d96ed1c6cc76cd13a48bd5f/02-von-koch-prime-error), 2026a. Zenodo, preprint and Lean sources, version 1.0.0. [DOI 10.5281/zenodo.25211110](https://doi.org/10.5281/zenodo.25211110).

11. Peter Hense. [The Lindelöf hypothesis via averaged prime sums](https://github.com/phense/math-papers/tree/30e956de5b79f0dc84ad4dcfb60275b1e37c311b/01-lindelof-hypothesis), 2026b. Preprint and sources, revision 30e956de5b79, Sections 3–5. Zenodo archive of the Lean 4 proof, version 1.0.0. [DOI 10.5281/zenodo.25193490](https://doi.org/10.5281/zenodo.25193490).

12. OpenAI. [The extended Riemann hypothesis for Dedekind zeta functions, Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis), 2026. Revision 0a7d702ba75d. Primes, Price, Activation, Comparison and DigitSum.
