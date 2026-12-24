---
title: "Two Gromov–Witten invariants from polyfolds, in Lean"
subtitle: "What is proved, and what is not"
---

## The question

Hofer, Wysocki and Zehnder built polyfold theory to define invariants such as the Gromov–Witten invariants, where
the space of solutions is usually not a manifold of the right dimension. The general theory is in their book
*Polyfold and Fredholm Theory* (Springer, 2021); the application is in the memoir *Applications of Polyfold Theory I:
The Polyfolds of Gromov–Witten Theory* (Memoirs AMS 1179, 2017). Its main result, Theorem 1.12, says that the
invariants exist as integrals over perturbed solution sets.

We formalized the book in the proof assistant Lean 4, and then asked: with the definitions as we read them, does
Theorem 1.12 go through in actual cases, and does it give the known numbers? This was done for two cases.

|  | Case 1 | Case 2 |
|---|---|---|
| Curves | genus 0, three marked points | genus 1, one marked point |
| Target | the sphere $\mathbb{P}^1$ | a flat torus $T^2$ |
| Class | degree 1 | degree 0 (null-homotopic maps) |
| Is a perturbation needed? | no | yes, and it has to be multivalued |
| Symmetries of the solutions | none | order 2, 4 or 6 |
| **Value** | $\int\alpha_1\cdot\int\alpha_2\cdot\int\alpha_3$ | $-(1/24)\int_{T^2}\alpha$ |

Both values are the classical ones. In case 2 the classical computation is
$-\int_{\overline{M}_{1,1}}\lambda_1=-1/24$.

## Case 1: spheres of degree 1 in $\mathbb{P}^1$

$Z$ is the space of all stable maps of genus 0 with three marked points and degree 1, with every nodal map
included. The following is proved, with no unproved hypothesis and for every increasing sequence of weights between
$0$ and $2\pi$.

- $Z$ is a polyfold, the $(0,1)$-forms are a strong bundle over it, and $\bar\partial$ is a Fredholm section of index 6
  with compact solution set.
- $\bar\partial$ has exactly one orientation which is the complex one at the smooth maps on the sphere.
- For every admissible perturbation, the integral of
  $\mathrm{ev}_1^*\alpha_1\wedge\mathrm{ev}_2^*\alpha_2\wedge\mathrm{ev}_3^*\alpha_3$ is
  $\int\alpha_1\cdot\int\alpha_2\cdot\int\alpha_3$.
- The result does not depend on the choice of the charts, and the memoir's charts at smooth centres are compatible
  with the ones used (the exact statement and its limits are in the README).

## Case 2: constant maps of genus 1

This case tests what case 1 does not. Every solution is a constant map, every solution has symmetries, and
$\bar\partial$ is not transversal at any of them: its cokernel has real dimension 2. A single-valued perturbation cannot
be used, so the theory has to work with multisections, rational weights and signs.

$Z$ is the space of null-homotopic stable maps from the tori $\mathbb{C}/(i\mathbb{Z}+\tau\mathbb{Z})$ and from the
sphere with one self-node into $T^2$. The following is proved, again with no unproved hypothesis.

- $Z$ is a polyfold with symmetries, and $\bar\partial$ is a Fredholm section of index 2 with compact solution set.
- $\bar\partial$ has exactly one orientation which is the complex one at the constant maps on smooth tori.
- Admissible perturbations exist, and for **every** one of them, with this orientation, and every smooth 2-form
  $\alpha$ on $T^2$,
$$\int \mathrm{ev}^*\alpha=-\frac{1}{24}\int_{T^2}\alpha .$$

**Where the number comes from.** We use one explicit perturbation with 24 branches, built from the twelfth roots of
the discriminant $\Delta(\tau)$. Exactly two branches vanish, over one torus. What is left of the solution set is one
copy of $T^2$, and the value is a product of three factors:

| Factor | Reason |
|-----|------------------------------|
| $2/24$ | two of the 24 branches vanish there |
| $1/2$ | the symmetry $z\mapsto -z$ of the torus |
| $-1$ | the perturbation depends on $\tau$ in a complex antilinear way, which reverses the orientation |

The sign is not a choice: it is derived from the book's definition of the orientation. That every other admissible
perturbation gives the same number is the book's Theorem 16.6.6.

## What this shows

In these two cases the theory, with the definitions as we read them, does what it was built for. It produces the
spaces, the orientation, the perturbations and the known values, including a fraction and a sign that come only from
symmetries and multivalued perturbations.

## What is not proved

- **Other cases.** Theorem 1.12 in general is not proved. Apart from the two cases above and a simpler one (constant
  spheres with three or four marked points in a flat torus), nothing is proved here: not for a general symplectic
  manifold, not for genus 2 or more, not for other classes.
- **The space in case 2.** $Z$ is defined by the domains listed above and by null-homotopic maps. It is not proved that
  every stable map of genus 1 and class 0 with a smooth or once-noded domain has such a domain. Maps of degree 0
  that are not null-homotopic are not in $Z$.
- **The complex structure.** In case 2 it is constant. In case 1 every smooth compatible one is allowed, but the
  structures for a general one are carried over from the standard one.
- **The space of curves.** The memoir's invariant also takes classes from the space of stable curves. In case 1 that
  space is a point. In case 2 the factor $\overline{M}_{1,1}$ is left out.
- **Comparison with the memoir in case 2.** The memoir's construction is followed, but independence of the polyfold
  structure from the auxiliary choices is proved only in case 1. In case 2 the value is the same for all choices.
- **Relations between invariants**, such as the splitting axiom, are not treated.

## How far it can be trusted

Lean checks every step. Nothing is assumed beyond Lean's three standard axioms, and there are no gaps in the proofs. What
Lean cannot check is whether the definitions and statements say what the authors meant. That needs a human reader,
and such a review has not been done. The Lean code and this text were written by Claude models under the direction of
the project lead.

## Where to look

| Statement | Name in Lean | File in `GWMemoir/` |
|---|---|---|
| Case 1, standard $J$ | `p1kr_theorem_1_12_weights` | `P1Kr1.lean` |
| Case 1, any $J$ | `p1ks_theorem_1_12_J_Z_weights` | `P1Ks14.lean` |
| Case 2, Theorem 1.12 | `g2f_main` | `G2G2.lean` |
| Case 2, the value | `g3g_main`, `g3g_main_std` | `G3E6.lean` |
| Case 2, the sign | `g3d_orKer_conj`, `g3Br_frWt` | `G3D3.lean`, `G3D7.lean` |

The full list of statements and limits is in `GWMemoir/README.md`.
