---
title: "Gromov–Witten invariants from polyfolds, in Lean"
subtitle: "What is proved, and what is not"
---

## The question

Hofer, Wysocki and Zehnder built polyfold theory to define invariants such as the Gromov–Witten invariants, where
the space of solutions is usually not a manifold of the right dimension. The general theory is in their book
*Polyfold and Fredholm Theory* (Springer, 2021); the application is in the memoir *Applications of Polyfold Theory I:
The Polyfolds of Gromov–Witten Theory* (Memoirs AMS 1179, 2017). Its main result, Theorem 1.12, says that the
invariants exist as integrals over perturbed solution sets.

We formalized the book in the proof assistant Lean 4, and then asked: with the definitions as we read them, does
Theorem 1.12 go through, and does it give the known numbers? In short:

- Theorem 1.12 is proved in general, for every closed symplectic manifold of positive dimension.
- For spheres of degree 1 in $\mathbb{P}^1$ with three marked points the general invariant is computed: it is 1, the classical number.
- For constant spheres with three marked points it is computed in every such manifold. It is not zero.
- In two further cases the number is computed with separate, more explicit constructions.

## The general theorem

Let $(Q,\omega)$ be a closed symplectic manifold of positive dimension, $A$ a class, and $2g+m\ge 3$. There is
exactly one multilinear map $\Psi$ with
$$\Psi([\alpha_1],\dots,[\alpha_m])([\beta])=\int \gamma^*\beta\wedge\mathrm{ev}_1^*\alpha_1\wedge\dots\wedge\mathrm{ev}_m^*\alpha_m$$
for all compatible almost complex structures $J$, all admissible coverings by charts and all small perturbations in
general position. Here $\beta$ is a closed form on the space $\overline{M}_{g,m}$ of stable curves, and $\gamma$
forgets the map and stabilizes the domain. The integral is over the oriented solution set of the perturbed equation.

- Compatible $J$, coverings and perturbations as required exist.
- Every integer value of the index is included. For index 0 the integral is a weighted signed count. For negative index
  the perturbed solution sets are empty and $\Psi=0$.
- $\Psi$ is 0 if the degrees do not add up to the index.
- $\Psi$ is super-symmetric: permuting the classes together with the marked points on $\overline{M}_{g,m}$ gives
  the usual sign for forms of even and odd degree.

There is no unproved hypothesis. The points where this statement differs from the memoir's wording are listed below,
under "What is not proved".

## Two values of the general invariant

**Spheres of degree 1 in $\mathbb{P}^1$.** Take $Q=\mathbb{P}^1=S^2$, the class $A$ of the identity, $g=0$ and $m=3$. The index is 6.
The map $\Psi$ of the general theorem satisfies
$$\Psi([\alpha_1],[\alpha_2],[\alpha_3])([1])=\int\alpha_1\cdot\int\alpha_2\cdot\int\alpha_3$$
for all closed 2-forms. For forms of integral 1 the value is 1: there is exactly one map of degree 1 which takes three given
points to three given points.

The solutions include maps with nodes, which appear when marked points come together. The equation is proved to be transversal at every
solution, so no perturbation is needed. The orientation of the solution set is proved to be the complex one; it is not a choice.

**Constant spheres.** Take $A=0$, $g=0$, $m=3$, and forms with $\deg\alpha_1+\deg\alpha_2+\deg\alpha_3=\dim Q$. For every closed symplectic
manifold $(Q,\omega)$ of positive dimension, the map $\Psi$ of the general theorem satisfies
$$\Psi([\alpha_1],[\alpha_2],[\alpha_3])([1])=\int_Q\alpha_1\wedge\alpha_2\wedge\alpha_3 ,$$
where $Q$ is oriented by $\omega$. This is the classical value. In particular
$\Psi([1],[1],[\omega^d])([1])=\int_Q\omega^d>0$ for $2d=\dim Q$, so $\Psi$ is not zero if $Q$ is not empty.

The solutions are the constant maps, and evaluation at a marked point identifies them with $Q$. The equation is
transversal there, so no perturbation is needed. The sign is not a choice: it is proved that the orientation
of the solution set is the orientation of $Q$ by $\omega$.

## Two computed cases with their own constructions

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

With the definitions as we read them, the theory does what it was built for. In general it produces the spaces, the
orientation, the perturbations and invariants which do not depend on the choices, and these are not always zero. In the
computed cases it gives the known values, including a fraction and a sign that come only from symmetries and
multivalued perturbations.

## What is not proved, and how the memoir is read

- **Poincaré duality on $\overline{M}_{g,m}$.** The memoir pairs $\Psi$ with homology classes $\tau$ through their Poincaré
  duals. Here a cohomology class $[\beta]$ takes the place of the dual of $\tau$, and $\Psi$ has values in the dual space of
  $H^*(\overline{M}_{g,m})$. For any linear map from homology classes to $H^*(\overline{M}_{g,m})$ in the place of the
  duality, the memoir's form of the statement is proved. The duality itself is not proved.
- **Reading of the general theorem.** $A$ is a real class, so classes which
  differ by torsion are not separated. The weights of the function spaces are fixed, and the maps
  $\Psi$ for different weights are not compared. For general $\beta$, super-symmetry includes the permutation of the marked
  points on $\overline{M}_{g,m}$.
- **Charts.** The memoir writes the maps near $u$ with the exponential map of a metric and carries forms along by parallel
  transport. The construction here uses a local addition and the complex linear part of its derivative. It is proved that the
  families of Definition 3.6, centred at maps $u$ which are smooth also at the nodes, are charts of the construction here after
  they are made smaller (`MemoirCharts`), and that the bundles for two transports are isomorphic, with the same
  Cauchy–Riemann section (`MemoirTransportIso`). That the exponential map and the parallel transport exist and are smooth is
  a classical fact, which is not proved in Lean; nor is it proved that the families of the memoir alone cover the space.
- **Orientation.** The orientation used here is proved to be the one of the memoir's appendix (Theorem 5.34): it is the only
  continuous and invariant one with the memoir's values at the smooth maps without nodes (`MemoirOrientationTheorem`). The
  constraints in Proposition 5.45 (2) are taken with $H_z \oplus T_zS \to TQ$ orientation preserving, as in Proposition 5.53.
- **Other values.** The general invariant is computed only for genus 0 and three marked points, for class 0 and for
  degree 1 in $\mathbb{P}^1$, and there only with the class $[1]$ on $\overline{M}_{0,3}$, which is a point. It is not
  proved in Lean that cases 1 and 2 are special cases of the general theorem.
- **The space in case 2.** $Z$ is defined by the domains listed above and by null-homotopic maps. It is not proved that
  every stable map of genus 1 and class 0 with a smooth or once-noded domain has such a domain. Maps of degree 0
  that are not null-homotopic are not in $Z$.
- **The complex structure in the two cases.** In case 2 it is constant. In case 1 every smooth compatible one is allowed, but the
  structures for a general one are carried over from the standard one.
- **The space of curves in the two cases.** In case 1 that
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

The full list of statements and limits is in `GWMemoir/README.md`.

| Statement | Name in Lean | File in `GWMemoir/` |
|----------------------|--------------------------------------|---------------------------------------|
| **Theorem 1.12 in general** | `gromovWitten_theorem_1_12` | `General/GromovWittenTheorem.lean` |
| With homology classes | `gromovWitten_theorem_1_12_homology` | `General/GromovWittenHomology.lean` |
| Super-symmetry | `IsGromovWittenMap.perm` | `General/GromovWittenPermutation.lean` |
| **Constant spheres** | `IsGromovWittenMap.constant_eq_integral` | `General/GromovWittenConstant.lean` |
| **Degree 1 in $\mathbb{P}^1$** | `existsUnique_gromovWittenMap_sphereClass` | `General/SphereDegreeOneValue.lean` |
| $\Psi$ is not zero | `IsGromovWittenMap.constant_ne_zero` | `General/GromovWittenConstant.lean` |
| Case 1, standard $J$ | `p1kr_theorem_1_12_weights` | `P1Kr1.lean` |
| Case 1, any $J$ | `p1ks_theorem_1_12_J_Z_weights` | `P1Ks14.lean` |
| Case 2, Theorem 1.12 | `g2f_main` | `G2G2.lean` |
| Case 2, the value | `g3g_main`, `g3g_main_std` | `G3E6.lean` |
| Case 2, the sign | `g3d_orKer_conj`, `g3Br_frWt` | `G3D3.lean`, `G3D7.lean` |
