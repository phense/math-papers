# Dirichlet GRH and the Extended Riemann Hypothesis for Abelian Number Fields in Lean 4

**Peter Hense** · 2026-12-11 · [PDF](abelian-erh.pdf) · [Lean sources](../lean/AbelianERH) · [Axiom audit](../lean/checks/Audit.lean)

## Abstract

We formalize the equivalence between Dirichlet GRH and the Riemann hypothesis for the Dedekind zeta function of every finite abelian extension of the rationals. For a fixed modulus $q$, RH for all Dirichlet characters modulo $q$ is equivalent to Dedekind RH for every finite abelian extension of $\mathbb Q$ whose finite conductor divides $q$. Let $E$ be a subfield of $\mathbb Q(\zeta_q)$. For $\mathrm{Re}(s)>0$ and $s\ne 1$, we prove that $\zeta_E(s)=0$ if and only if $L(s,\chi)=0$ for some character $\chi$ modulo $q$ trivial on the subgroup fixing $E$. For any finite abelian extension of number fields, we construct an entire cofactor and deduce that the order of vanishing cannot decrease in the extension. Lean 4 checks these results with standard axioms. A separate module derives four corollaries using PaperLib's Dirichlet GRH axiom.

## 1. Dirichlet characters and abelian number fields

Write $\sigma=\mathrm{Re}(s)$. For a number field $K$, let $\mathrm{RH}(K)$ mean that each zero of the continued Dedekind zeta function $\zeta_K(s)$ in $0<\sigma<1$ has $\sigma=1/2$. Define $\mathrm{RH}(\chi)$ in the same way for the Dirichlet function $L(s,\chi)$. For a positive integer $q$, put $F_q=\mathbb Q(\zeta_q)$, where $\zeta_q$ is a primitive $q$-th root of unity, and write $X_q$ for the complex Dirichlet characters modulo $q$, including the principal character. Set

$$
D(q) = \bigl(\forall \chi \in X_q,\quad \mathrm{RH}(\chi)\bigr).
$$

Dirichlet GRH means that $D(q)$ holds for every $q\ge 1$. For a finite abelian extension $K/\mathbb Q$, let $f_K$ be the absolute norm of the finite part of its class field theoretic conductor.

**Theorem 1 (fixed level).** For every $q\ge 1$, the following statements are equivalent.

1. $D(q)$ holds.
2. $\mathrm{RH}(F_q)$ holds.
3. $\mathrm{RH}(K)$ holds for every finite abelian extension $K/\mathbb Q$ with $f_K\mid q$.

**Theorem 2 (global equivalence).** Dirichlet GRH is equivalent both to RH for all cyclotomic fields and to RH for all finite abelian extensions of $\mathbb Q$. We call the last statement *abelian ERH*.

Theorems 1 and 2 are classical [1, 2]. PaperLib proves that $\mathrm{RH}(F_q)$ implies $D(q)$ and gives the Takagi–Artin factorization of $\zeta_{F_q}$ [3]. We identify the factors with primitive Dirichlet $L$-functions to prove the converse. Kronecker–Weber [4] then gives the embedding $K\hookrightarrow F_q$ needed for descent. This argument covers precisely the finite abelian extensions of $\mathbb Q$, since every subfield of a cyclotomic field is abelian over $\mathbb Q$.

## 2. Primitive factors and zeros at the original level

Fix a cyclotomic field $F$ of level $q$ and an intermediate field $E$ between $\mathbb Q$ and $F$. Put $G=\mathrm{Gal}(F/\mathbb Q)$ and $H=\mathrm{Gal}(F/E)$. Pulling the restriction of $\chi$ to the units back along the cyclotomic isomorphism $G\simeq(\mathbb Z/q\mathbb Z)^\times$ gives a character $\eta_\chi$ of $G$. Set

$$
X_q(E)=\lbrace \chi\in X_q \mid H\subseteq\ker\eta_\chi\rbrace.
$$

These are precisely the characters that factor through $G/H$. Write $\chi^\ast$ for the primitive character inducing $\chi$ and put $P_\chi(s)=L(s,\chi^\ast)$.

**Proposition 3 (factorization and zero criterion).** For $s\ne 1$,

$$
\zeta_E(s)=\prod_{\chi\in X_q(E)} P_\chi(s).
$$

If also $\sigma>0$, then

$$
\zeta_E(s)=0 \quad\Longleftrightarrow\quad
\exists \chi\in X_q(E) \quad L(s,\chi)=0.
$$

**Proof.** The assignment $\chi\mapsto\eta_\chi$ is bijective. Given a character of $G$, compose it with the inverse cyclotomic isomorphism and extend the resulting character of the units by zero on nonunits. These operations are inverse by the equivalence for multiplicative characters in Mathlib [5]. Restricting the bijection to the characters whose kernel contains $H$ gives the index set in the intermediate-field Takagi–Artin product [3].

For a nonprincipal character, PaperLib identifies the corresponding primitive Artin factor with $P_\chi$. For the principal character, the Artin factor is $\zeta_{\mathbb Q}(s)=\zeta(s)$ away from the pole. Its inducing character has conductor one, so $P_1(s)=\zeta(s)$ as well. This proves the product formula. Taking $E=F$ gives the product over all of $X_q$.

The change of modulus formula [5] gives

$$
L(s,\chi)=P_\chi(s)
\prod_{p\mid q, p\nmid\mathrm{cond}(\chi)} (1-\chi^\ast(p)p^{-s}).
$$

For $\sigma>0$, each prime in this product satisfies $\lvert\chi^\ast(p)p^{-s}\rvert=p^{-\sigma}<1$. Hence none of the Euler factors vanishes, and $L(s,\chi)$ has the same zeros as $P_\chi(s)$ away from the pole. $\square$

The zero criterion in Proposition 3 fails at $s=0$. If $q>1$, each prime dividing $q$ contributes a vanishing Euler factor to the $L$-function of the principal character $1_q$ (`principal_zero_at_origin`).

$$
L(0,1_q)=\zeta(0)\prod_{p\mid q}(1-p^0)=0,
\qquad P_{1_q}(0)=-\frac12.
$$

For $q=2$ this gives $L(0,1_2)=0$, whereas $F_2=\mathbb Q$ and $\zeta_{F_2}(0)=-1/2$.

We exclude $s=1$ because $\zeta_E$ has a pole there. Lean's meromorphic normal form `dedekindZetaC` assigns the value zero at that pole.

**Corollary 4.** $\mathrm{RH}(E)$ holds if and only if all characters $\chi\in X_q(E)$ satisfy $\mathrm{RH}(\chi)$.

**Proof.** In the open critical strip, Proposition 3 identifies the zero set of $\zeta_E$ with the union of the zero sets of $L(s,\chi)$ for $\chi\in X_q(E)$. The union lies on the critical line if and only if each set does. Taking $E=F$ gives the equivalence of statements 1 and 2 in Theorem 1. $\square$

**Example.** In $F_5$ take the fixed field of complex conjugation. Conjugation sends $\zeta_5$ to $\zeta_5^{-1}$, so the condition on a character is $\chi(-1)=1$. The group of units modulo five is cyclic of order four, generated by $2$, and $2^2\equiv -1\pmod 5$. Thus $\chi(2)$ can be $1$ or $-1$. Only the principal and quadratic characters occur in this subfield's product.

## 3. Descent with multiplicities

**Proposition 5.** Let $L/K$ be a finite abelian extension of number fields. There is an entire function $g$ such that, for $s\ne1$,

$$
\zeta_L(s)=\zeta_K(s)g(s),
\qquad
\mathrm{ord}_s\zeta_K\le\mathrm{ord}_s\zeta_L.
$$

In particular, $\mathrm{RH}(L)$ implies $\mathrm{RH}(K)$.

**Proof.** In the relative Takagi–Artin product for $L/K$, separate the trivial character. It contributes $\zeta_K$. Take $g$ to be the finite product of the remaining primitive Hecke functions. Injectivity of the primitive Artin character map and its value at the identity show that all remaining characters are nontrivial. Their Hecke functions are entire by the continuation theorem in [3]. This constructs $g$ even at zeros of $\zeta_K$.

For $s\ne1$ the identity holds in a neighborhood of $s$. Additivity of analytic order gives $\mathrm{ord}_s\zeta_L=\mathrm{ord}_s\zeta_K+\mathrm{ord}_s g$, and the last summand is nonnegative. Hence every zero of $\zeta_K$ in the strip is a zero of $\zeta_L$ of at least the same order. $\square$

**Proof of Theorem 1.** Suppose $D(q)$ holds and $f_K\mid q$. The conductor form of Kronecker–Weber [4] gives an embedding $K\hookrightarrow F_q$ over $\mathbb Q$. Use this embedding to regard $F_q$ as a $K$-algebra. The extension $F_q/K$ is abelian since its Galois group is a subgroup of the abelian group over $\mathbb Q$. Corollary 4 gives $\mathrm{RH}(F_q)$ and Proposition 5 gives $\mathrm{RH}(K)$.

Conversely, the identity embedding of $F_q$ shows by the same conductor criterion that $f_{F_q}\mid q$. Hence statement 3 implies statement 2. This argument uses divisibility and does not require the conductor of $F_q$ to equal $q$. For example, $F_2=\mathbb Q$ has conductor one. $\square$

**Proof of Theorem 2.** For any finite abelian $K/\mathbb Q$, Kronecker–Weber provides a positive $q$ and an embedding into $F_q$. Dirichlet GRH supplies $D(q)$, so cyclotomic RH and descent give $\mathrm{RH}(K)$. Conversely every $F_q$ is abelian over $\mathbb Q$, and Theorem 1 recovers $D(q)$ for every positive $q$. $\square$

**Nonvanishing.** Assume Dirichlet GRH and let $K/\mathbb Q$ be a finite abelian extension. By Theorem 2 and PaperLib's equivalent formulations of $\mathrm{RH}(K)$ [3], $\zeta_K(s)\ne0$ for $\sigma>1/2$ and $s\ne1$, while the entire function $\xi_K(s)$ is nonzero for all $\sigma\ne1/2$.

## 4. Formalization and verification

The package uses Lean `v4.36.0` and the revisions in [the Lake manifest](../lean/lake-manifest.json). The declarations below live in `MathPapers.AbelianERH`. As in PaperLib's factorization theorem, the number fields in the global statements have carriers in Lean's `Type`.

| Module | Public declarations | Selected results |
| --- | ---: | --- |
| [Factorization](../lean/AbelianERH/Factorization.lean) | 11 | `intermediate_factorization`, `intermediate_zero_iff`, `intermediate_rh_iff` |
| [Descent](../lean/AbelianERH/Descent.lean) | 4 | `exists_entire_cofactor`, `analyticOrderAt_dedekindZetaC_le`, `rh_of_embedding` |
| [Core](../lean/AbelianERH/Core.lean) | 10 | `level_rh_iff_conductor_dvd`, `abelian_rh_of_grh`, `grh_iff_abelian_rh` |
| [Unconditional](../lean/AbelianERH/Unconditional.lean) | 4 | `cyclotomic_rh`, `abelian_rh`, `dedekindZetaC_ne_zero`, `dedekindXi_ne_zero` |

The equivalences and conditional results in `AbelianERH.Core` use only standard Lean axioms. The four corollaries in `AbelianERH.Unconditional` have no GRH hypothesis in their statements. Their proofs invoke `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`, which depends on PaperLib's Dirichlet GRH axiom [3]. The build does not include the external proof announced by Alpöge [6].

From `06-abelian-erh/lean` run

```sh
lake build
lake env lean checks/Audit.lean
```

The build completed without warnings or proof placeholders. Lean's `leanchecker` replayed each module against its imports. In a separate file, the audit specializes the global equivalence, checks levels one and two against RH over $\mathbb Q$ and compares $\zeta_K$ and $\xi_K$ at $s=1$.

The `#print axioms` audit covers all 29 public declarations and the imported GRH declaration. The first output below lists the axioms common to all 25 declarations in the first three modules. The second shows the additional GRH axiom used by the four corollaries and the imported declaration.

```text
'MathPapers.AbelianERH.grh_iff_abelian_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.AbelianERH.Unconditional.abelian_rh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.megatheoremAx✝]
```

## AI-Assistance Disclosure

Peter Hense is the sole author and takes responsibility for the mathematics, formalization, citations and exposition. AI coding agents assisted with proof development, testing and manuscript preparation. The Lean 4 kernel (`v4.36.0`) independently checked the proofs, and `#print axioms` identified their assumptions.

## References

1. Lawrence C. Washington. [*Introduction to Cyclotomic Fields*](https://doi.org/10.1007/978-1-4612-1934-7). Second edition, Graduate Texts in Mathematics 83, Springer, New York, 1997, Chapters 3–4.
2. J. S. Milne. [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf). Course notes, version 4.03, 2020.
3. The PaperLib contributors. [*Formal Papers*, PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory). Revision `5db6070952aefa02768874818dcfe51087ffacb2`. See `ClassFieldHecke/CyclotomicRiemannHypothesis`, `ClassFieldHecke/HeckeZeroExplicit`, `RiemannHypothesis/Dedekind` and `LSeries/GeneralizedRiemannHypothesis`.
4. The Tau Ceti contributors. [*Tau Ceti*, Kronecker–Weber theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/ClassFieldTheory/ClassFields/KroneckerWeber.lean). Revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.
5. The mathlib Community. [*Mathlib*, Lean 4 mathematical library](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
6. Levent Alpöge. [*Remark*](https://alpo.ge/remark.pdf). Announcement, November 2026.
