# The Polyfolds of Gromov–Witten Theory beside Lean

*The main statements of the memoir beside the statements the machine checked. The left column is Hofer, Wysocki and Zehnder, in our words, with their numbers and pages. The right column is what is proved in Lean, with every hypothesis written out. Click a declaration to see the Lean it names.*

Left: the statement of the memoir, in our words. Right: the statement proved in Lean, with the hypotheses written out. Each declaration is given with its file and line.

## Chapter 1

*Stable maps, the space Z, and the main results, Theorems 1.6–1.12*

### V1.1. Definition 1.1: maps of class $(m,\delta)$ at a nodal point

*restated* · weighted Sobolev space of the cylinder

**HWZ (§1.1, Definition 1.1, p. 2).** Let $m\ge 2$, $\delta\ge 0$, let $u$ be a continuous map from a neighbourhood of $x$ in $S$ to $Q$. Take a chart of $Q$ centred at $u(x)$ and positive holomorphic polar coordinates $\sigma(s,t)$ at $x$. The map is of class $(m,\delta)$ near $x$ if the weak derivatives up to order $m$ of $u\circ\sigma$, read in the chart and multiplied by $e^{\delta s}$, belong to $L^2([s_0,\infty)\times S^1)$ for large $s_0$. It is of class $m$ near a point if it is of class $H^m_{loc}$ there. The notions do not depend on the choices.

**Proved in Lean.** `IsClassNear k δ u x`: for some holomorphic chart of $S$ at $x$ and some $s_0$, the function $u(\sigma(s,t))-u(x)$, read in the preferred chart of $Q$ at $u(x)$ and multiplied by a cut-off function in $s$, has all its components in the weighted space $H^{k,\delta}(\mathbb R\times S^1)$. `IsHlocNear k u x` is the local condition, also with a cut-off function. `mapClass_iff`: for $k\ge 3$, $\delta\ge 0$, a map is continuous with these two conditions at all nodal and at all other points if and only if the conditions hold for all charts (`MapClass`).

- `GWMemoir.NodalSurface.IsClassNear` — GWMemoir/Skeleton.lean, line 196
- `GWMemoir.NodalSurface.IsHlocNear` — GWMemoir/Skeleton.lean, line 209
- `GWMemoir.General.mapClass_iff` — GWMemoir/General/MapRegularity.lean, line 159
- `GWMemoir.General.MapClass.mono` — GWMemoir/General/SectionClass.lean, line 246

*What differs.*
- The chart of $Q$ is centred by subtraction of $u(x)$, and the half-cylinder is replaced by the whole cylinder with a cut-off function.
- The independence of the choices is proved for $k\ge 3$, which is the range used for stable maps.

### V1.2. Definition 1.2: noded Riemann surfaces, isomorphisms, arithmetic genus

*hypotheses explicit* · connected quotient is part of the data

**HWZ (§1.1, Definition 1.2 and p. 3).** A noded Riemann surface with marked points is $(S,j,M,D)$: a closed oriented Riemann surface, not necessarily connected, a finite set $M$ of marked points, ordered or un-ordered, and a finite set $D$ of un-ordered nodal pairs $\{x,y\}$, $x\ne y$, which are mutually disjoint and disjoint from $M$. It is connected if the space with $x$ and $y$ identified for $\{x,y\}\in D$ is connected; then $g_a=1+\#D+\sum_C(g(C)-1)$. An isomorphism is a biholomorphic map which preserves $M$ (with its order, if there is one) and $D$.

**Proved in Lean.** `NodalSurface m`: a compact Hausdorff smooth surface with a smooth almost complex structure $j$, an injective list of $m$ marked points, and a finite set of un-ordered pairs of different points, two of which are equal or disjoint, disjoint from the marked points; the quotient space is connected. `NodalSurface.Iso`: a diffeomorphism with $T\varphi\circ j=j'\circ T\varphi$ which preserves the list and the set of pairs. `arithGenus` is $1+\#D+\sum_C(g(C)-1)$, with the genus of a component defined by its first homology.

- `GWMemoir.NodalSurface` — GWMemoir/Skeleton.lean, line 76
- `GWMemoir.NodalSurface.Iso` — GWMemoir/Skeleton.lean, line 101
- `GWMemoir.NodalSurface.arithGenus` — GWMemoir/Skeleton.lean, line 130
- `GWMemoir.NodalSurface.genusOf` — GWMemoir/Skeleton.lean, line 117

*What differs.*
- The structure has ordered marked points and a connected quotient. Un-ordered sets of points, as they occur in the stabilizations of Chapter 3, are treated by a second structure, `MarkedSurface`.
- The complex structure is an almost complex structure, integrable in dimension two; holomorphic charts are obtained from it.

### V1.3. Definition 1.3: stable noded surfaces

*restated* · components described by $\pi_1$

**HWZ (§1.1, Definition 1.3, p. 3).** A connected noded Riemann surface with marked points is stable if its group of automorphisms is finite. This is so if and only if $2g(C)+\#\Sigma_C\ge 3$ for every component $C$ of $S$, where $\Sigma_C$ is the set of marked and nodal points on $C$.

**Proved in Lean.** `IsStable`: the group of automorphisms is finite. `isStable_iff_hasStableComponents`: for a noded surface with finite sets of marked points off the nodal points, labelled or un-ordered, the group of automorphisms is finite if and only if no component is unstable. A component is called unstable if it is simply connected with at most two special points, or if its fundamental group is abelian and it has no special points.

- `GWMemoir.NodalSurface.IsStable` — GWMemoir/Skeleton.lean, line 109
- `GWMemoir.General.isStable_iff_hasStableComponents` — GWMemoir/General/DomainFamilyStableComponents.lean, line 279
- `GWMemoir.NodalSurface.IsUnstableComponent` — GWMemoir/Skeleton.lean, line 123

*What differs.*
- The numerical condition is replaced by a topological one: spheres with at most two special points and tori without special points.

### V1.4. Definition 1.4: stable maps and their equivalence

*restated* · ordered marked points · unstable components described by $\pi_1$

**HWZ (§1.1, Definition 1.4, pp. 3–4).** Let $m\ge 3$ and $\delta\ge 0$. A stable map of class $(m,\delta)$ is $(S,j,M,D,u)$ with a connected noded Riemann surface and a continuous $u:S\to Q$ which is of class $(m,\delta)$ near the nodal points and of class $m$ near all other points, with $u(x)=u(y)$ for $\{x,y\}\in D$, with $\int_C u^*\omega\ge 0$ for every component $C$, and $\int_C u^*\omega>0$ if $2g(C)+\#\Sigma_C<3$. Two of them are equivalent if there is an isomorphism $\varphi$ of the noded surfaces with $u'\circ\varphi=u$.

**Proved in Lean.** `StableMap om m k δ` has exactly these fields, for $m$ ordered marked points, and `StableMap.Iso` is an isomorphism $\varphi$ of the domains with $u'\circ\varphi=u$. The components with $2g(C)+\#\Sigma_C<3$ are described as in V1.3. The structure is defined for all $k$ and $\delta$; the theorems use $k\ge 3$ and $0<\delta<2\pi$. `finite_stableMap_automorphisms`: for $k\ge 3$ the group of automorphisms is finite.

- `GWMemoir.StableMap` — GWMemoir/Skeleton.lean, line 242
- `GWMemoir.StableMap.Iso` — GWMemoir/Skeleton.lean, line 255
- `GWMemoir.NodalSurface.area` — GWMemoir/Skeleton.lean, line 232
- `GWMemoir.NodalSurface.IsUnstableComponent` — GWMemoir/Skeleton.lean, line 123
- `GWMemoir.General.finite_stableMap_automorphisms` — GWMemoir/General/FiniteAutStableMap.lean, line 38

*What differs.*
- The marked points of stable maps are ordered; the memoir allows this and uses it for the evaluation maps.

### V1.5. Definition 1.5: the space $Z$

*hypotheses explicit* · one space for each $m$

**HWZ (§1.1, Definition 1.5, p. 4).** For $\delta_0\in(0,2\pi)$ the space $Z=Z^{3,\delta_0}(Q,\omega)$ is the set of equivalence classes $[\alpha]$ of stable maps $\alpha=(S,j,M,D,u)$ of class $(3,\delta_0)$ into $(Q,\omega)$.

**Proved in Lean.** `SpaceZ om m δ₀` is the quotient of the stable maps of class $(3,\delta_0)$ with $m$ ordered marked points by isomorphism. The same set occurs as the orbit space of the category `stableMaps om m δ`, whose objects are the stable maps of class $(3,\delta_0)$ and whose morphisms are the isomorphisms.

- `GWMemoir.General.SpaceZ` — GWMemoir/General/BundleOverStableMaps.lean, line 211
- `GWMemoir.General.stableMaps` — GWMemoir/General/GoodUniformizer.lean, line 53
- `GWMemoir.StableMap` — GWMemoir/Skeleton.lean, line 242

*What differs.*
- The number $m$ of marked points is fixed; the space of the memoir is the disjoint union over $m$.
- The objects of the category carry an additional name, so that the category has the form which the book on polyfolds asks for. This does not change the isomorphism classes.

### V1.6. Theorem 1.6: the topology of $Z$

*hypotheses explicit* · metrizable · $\dim Q>0$

**HWZ (§1.1, Theorem 1.6, p. 4).** Let $(Q,\omega)$ be a closed symplectic manifold and $\delta_0\in(0,2\pi)$. The space $Z^{3,\delta_0}(Q,\omega)$ has a natural topology, which is second countable, paracompact and Hausdorff.

**Proved in Lean.** Let $Q$ be a closed manifold of positive dimension with a symplectic form, $m\ge 0$, and $0<\delta_0<\delta_1<\dots<2\pi$. The natural topology on the set of isomorphism classes of stable maps of class $(3,\delta_0)$, defined by the good uniformizing families (V3.17), is metrizable and second countable.

- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53
- `GWMemoir.General.PolyfoldData.metrizable` — GWMemoir/General/TopologyPolyfold.lean, line 114
- `GWMemoir.General.PolyfoldData.secondCountable` — GWMemoir/General/TopologyPolyfold.lean, line 107
- `GWMemoir.General.natTop_eq_orbitTop` — GWMemoir/General/TopologyFromTransitions.lean, line 93

*What differs.*
- Metrizable spaces are paracompact and Hausdorff, so the statement contains the one of the memoir.
- The topology is defined with a sequence of weights $\delta_0<\delta_1<\dots$ given; topologies for different sequences are not compared.

### V1.7. Theorem 1.7: the polyfold structure of $Z$

*narrower* · levels: one inclusion · $\dim Q>0$

**HWZ (§1.1, Theorem 1.7, p. 5).** Let $(\delta_m)$ be a strictly increasing sequence starting at $\delta_0$ with $0<\delta_m<2\pi$, and let $\varphi(r)=e^{1/r}-e$ be the gluing profile. Then $Z$ has a natural polyfold structure whose $m$-th level consists of the classes of the stable maps of class $(m+3,\delta_m)$.

**Proved in Lean.** Under the hypotheses of V1.6 the good uniformizing families, with the exponential gluing profile, define a polyfold class on $Z$ which is canonical for the construction. It is effective, and the isotropy group of a model at a point is the automorphism group of the stable map. About the levels: if a parameter $(a,v,\eta)$ has level $n$, then the stable map which it represents is of class $(n+3,\delta_n)$.

- `GWMemoir.General.PolyfoldData.polyfold` — GWMemoir/General/TopologyPolyfold.lean, line 155
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53
- `GWMemoir.General.stableMaps_polyfold_of_families` — GWMemoir/General/TopologyAssemblyFamilies.lean, line 76
- `GWMemoir.General.GoodData.mapClass_fam` — GWMemoir/General/LiftedFamily.lean, line 319
- `GWMemoir.General.gwBase_eq` — GWMemoir/General/IndependenceForms.lean, line 176

*What differs.*
- For the levels one inclusion is stated: points of level $n$ are represented by maps of class $(n+3,\delta_n)$. The converse is not stated in the general construction.
- That the group acts effectively and that the isotropy groups are the automorphism groups is stated in addition.

### V1.8. The subsets $Z_{g,m}$ and $Z_{A,g,m}$ and the class $A$

*narrower* · $A$ is a real class

**HWZ (§1.1, p. 5).** For $g,m\ge 0$ let $Z_{g,m}$ be the set of classes of stable maps with arithmetic genus $g$ and $m$ marked points, and for $A\in H_2(Q;\mathbb Z)$ let $Z_{A,g,m}$ be the subset of the maps which represent $A$. These subsets are open in $Z$, so they have an induced polyfold structure.

**Proved in Lean.** The class of a stable map is the functional $[u](\theta)=\int_S u^*\theta$ on $H^2(Q;\mathbb R)$, for $k\ge 3$ and $0<\delta\le 2\pi$. For an integer $g$ and a functional $A$ on $H^2(Q;\mathbb R)$ let $Z_{A,g,m}$ be the set of classes of stable maps with arithmetic genus $g$ and class $A$. These sets are open and closed in $Z$, mutually disjoint, and their union is $Z$. The polyfold $Z_{A,g,m}$ is `gwBase`.

- `GWMemoir.General.StableMap.homologyClass` — GWMemoir/General/HomologyClass.lean, line 674
- `GWMemoir.General.HasInvariants` — GWMemoir/General/GoodFamilyClass.lean, line 40
- `GWMemoir.General.isClopen_typeClasses_of_families` — GWMemoir/General/TopologyAssemblyFamilies.lean, line 102
- `GWMemoir.General.iUnion_typeClasses` — GWMemoir/General/TopologyStableMaps.lean, line 86
- `GWMemoir.General.gwBase` — GWMemoir/General/Theorem112Stabilization.lean, line 76

*What differs.*
- Integral homology is not used. Classes which differ by torsion are not separated: the set $Z_{A,g,m}$ here is the union of the sets of the memoir for all integral classes with the same real image.
- Open and closed is proved, not only open.

### V1.9. Forgetting the map and weeding out unstable components

*hypotheses explicit* · existence and uniqueness are theorems

**HWZ (§1.1, pp. 5–6).** Let $2g+m\ge 3$. For $[S,j,M,D,u]\in Z_{g,m}$ forget $u$. If the noded surface is not stable, remove an unstable sphere: with one node and at most one marked point, the point at the other end of the node becomes marked if there was a marked point; with two nodes, the two points at their other ends form a new nodal pair. After finitely many steps the surface is stable, and its class in $\overline{\mathcal M}_{g,m}$ does not depend on the order of the steps.

**Proved in Lean.** `IsContraction` is one step: a component is removed which is unstable, the nodal pairs and the marked points change as in the memoir. `StabilizesTo` is a finite sequence of steps up to isomorphism. `exists_stabilizesTo`: if $2g_a+\#M\ge 3$, then finitely many steps lead to a stable surface. `StabilizesTo.existsUnique_iso`: two stable surfaces obtained from isomorphic surfaces are isomorphic, by exactly one isomorphism which is compatible with the inclusions into the given surfaces.

- `GWMemoir.General.IsContraction` — GWMemoir/General/ForgetfulMap.lean, line 64
- `GWMemoir.General.MarkedSurface.StabilizesTo` — GWMemoir/General/StabilizationMap.lean, line 52
- `GWMemoir.General.exists_stabilizesTo` — GWMemoir/General/StabilizationMapExists.lean, line 571
- `GWMemoir.General.MarkedSurface.StabilizesTo.existsUnique_iso` — GWMemoir/General/StabilizationMap.lean, line 636

*What differs.*
- The three cases of the memoir are one definition by formulas for the new nodal pairs and marked points.
- The marked points carry labels from an arbitrary set of labels, so the statement also holds for un-ordered points.

### V1.10. Theorem 1.8: $ev_i$ and $\gamma$ are sc-smooth

*hypotheses explicit* · logarithmic profile on the target · on each $Z_{A,g,m}$

**HWZ (§1.1, Theorem 1.8, p. 6).** Let $2g+m\ge 3$. The evaluation maps $ev_i:Z_{g,m}\to Q$, $[S,j,M,D,u]\mapsto u(m_i)$, $1\le i\le m$, and the forgetful map $\gamma:Z_{g,m}\to\overline{\mathcal M}_{g,m}$ are sc-smooth.

**Proved in Lean.** On the polyfold $Z_{A,g,m}$ there is an sc-smooth map $ev$ to $Q^m$ with the value $(u(m_1),\dots,u(m_m))$ at the class of $(S,j,M,D,u)$, for all $g$ and $m$. If $2g+m\ge 3$ there is an sc-smooth map $\gamma$ from $Z_{A,g,m}$ to $\overline{\mathcal M}_{g,m}$, with the orbifold structure for the logarithmic gluing profile; its value is the class of every stable surface to which $(S,j,M,D)$ stabilizes.

- `GWMemoir.General.typeEv` — GWMemoir/General/Theorem112Section.lean, line 334
- `GWMemoir.General.toFun_typeEv` — GWMemoir/General/Theorem112Section.lean, line 343
- `GWMemoir.General.gwGamma` — GWMemoir/General/Theorem112Stabilization.lean, line 81
- `GWMemoir.General.toFun_gwGamma` — GWMemoir/General/Theorem112Stabilization.lean, line 93

*What differs.*
- The smooth structure on the target is named: $\overline{\mathcal M}_{g,m}$ carries the structure for the logarithmic gluing profile.
- The maps are given on every $Z_{A,g,m}$, which are open and closed in $Z_{g,m}$. For the evaluation maps no condition on $2g+m$ is needed.

### V1.11. The space $W$ of complex anti-linear forms and its bi-levels

*narrower* · local comparison with the bundle

**HWZ (§1.2, pp. 6–7).** The elements of $W$ are the classes $[S,j,M,D,u,\xi]$, where $[S,j,M,D,u]\in Z$ and $\xi(z):T_zS\to T_{u(z)}Q$ is complex anti-linear, of class $H^2_{loc}$ off the nodal points and of class $(2,\delta_0)$ at them. An isomorphism also carries $\xi$ to $\xi'$. The element has bi-regularity $((m+3,\delta_m),(k+2,\delta_k))$, $0\le k\le m+1$, if $u$ and $\xi$ have these classes.

**Proved in Lean.** `FormedMap` is a stable map of class $(3,\delta_0)$ with a complex anti-linear form along it of class $(2,\delta_0)$, and `BundleW` is the set of classes; `proj` is the map to $Z$. `liftOrbitEquiv`: over the classes represented by a good uniformizing family, the quotient of the local model $\hat K$ by the group $G$ is mapped bijectively onto the part of $W$. `liftFibreEquiv`: over a parameter of level $n$, the vectors of level $i\le n+1$ correspond bijectively to the forms of class $(i+2,\delta_i)$.

- `GWMemoir.General.BundleW` — GWMemoir/General/BundleOverStableMaps.lean, line 236
- `GWMemoir.General.FormedMap` — GWMemoir/General/BundleOverStableMaps.lean, line 215
- `GWMemoir.General.BundleW.proj` — GWMemoir/General/BundleOverStableMaps.lean, line 244
- `GWMemoir.General.GoodData.UniformizingDomain.liftOrbitEquiv` — GWMemoir/General/LiftedUniformizer.lean, line 114
- `GWMemoir.General.GoodData.liftFibreEquiv` — GWMemoir/General/LiftedFamily.lean, line 338

*What differs.*
- The polyfold bundle of V1.13 is built from the local models $\hat K$. The bijection of its total space with the set `BundleW` is stated over each good uniformizing family, not for all of $W$ at once.
- For the second index $k$ the description is an equivalence; for the level of the base point only the inclusion of V1.7 is stated.
- The value of a form at a nodal point is put equal to $0$ by convention; the forms have no condition there.

### V1.12. Theorem 1.9: the topology of $W$

*narrower* · second countability not stated

**HWZ (§1.2, Theorem 1.9, p. 7).** The space $W$ has a natural topology which is second countable, paracompact and Hausdorff, and the projection $p:W\to Z$ is continuous.

**Proved in Lean.** The total space of the bundle over $Z$, whose fibre over $\alpha_q$ is the fibre of $\hat K$ over $q$, has the finest topology for which all maps $\hat K\to W$ of a covering by lifted families are continuous. This topology is metrizable. The projection to $Z$ is continuous, open and surjective; this is part of the definition of a vector bundle over such a category.

- `GWMemoir.General.lifted_metrizable` — GWMemoir/General/LiftedProposition339.lean, line 332
- `GWMemoir.General.liftedBundle` — GWMemoir/General/LiftedProposition339.lean, line 311
- `GWMemoir.General.PolyfoldData.liftedTransitionsSmooth` — GWMemoir/General/LiftedGermTheorem.lean, line 117
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53

*What differs.*
- Metrizability gives paracompact and Hausdorff. That the topology of $W$ is second countable is not stated.
- The total space is the one made of the local models, see V1.11.
- `lifted_metrizable` has hypotheses on transitions and on the covering; they are theorems, by the other declarations named here.

### V1.13. Theorem 1.10: the strong polyfold bundle

*narrower* · bi-levels in charts

**HWZ (§1.2, Theorem 1.10, p. 8).** Let the sequence $(\delta_m)$ and the exponential gluing profile be given. The bundle $p:W\to Z$ has the structure of a strong polyfold bundle, in a natural way, with the bi-levels $(m,k)$, $0\le k\le m+1$, given by the bi-regularity $((m+3,\delta_m),(k+2,\delta_k))$.

**Proved in Lean.** For every covering of the space of stable maps by lifted good uniformizing families, $W\to Z$ has a strong polyfold bundle structure over the polyfold class of V1.7. The structure is the same for every covering family of strong bundle uniformizers of the construction. The same holds over each $Z_{A,g,m}$. The covering is assumed to meet every isomorphism class; coverings exist and may be chosen countable.

- `GWMemoir.General.PolyfoldData.lifted_theorem_1_10` — GWMemoir/General/TopologyLiftedCharts.lean, line 129
- `GWMemoir.General.lifted_theorem_1_10` — GWMemoir/General/LiftedProposition339.lean, line 339
- `GWMemoir.General.typePolyfoldBundle` — GWMemoir/General/Theorem112Section.lean, line 235
- `GWMemoir.General.exists_gwCovering` — GWMemoir/General/Theorem112Unconditional.lean, line 58
- `GWMemoir.General.GoodData.liftFibreEquiv` — GWMemoir/General/LiftedFamily.lean, line 338

*What differs.*
- The bi-levels are described in the charts, by V1.11, and not by a statement on the subsets $W_{m,k}$ of $W$.
- The bundle is constructed from a covering by lifted families. The base polyfold does not depend on the covering (`gwBase_eq`).

### V1.14. Theorem 1.11: the Cauchy–Riemann section

*hypotheses explicit* · compact on all of $Z_{A,g,m}$

**HWZ (§1.3, Theorem 1.11, p. 8).** Let $J$ be an almost complex structure compatible with $\omega$. The section $\bar\partial_J([S,j,M,D,u])=[S,j,M,D,u,\tfrac12(Tu+J(u)\circ Tu\circ j)]$ of $p:W\to Z$ is sc-smooth, component-proper and an sc-Fredholm section for which sc-smooth means regularizing, and it is naturally oriented.

**Proved in Lean.** Let $J$ be compatible with $\omega$, and let a covering by lifted good uniformizing families with the estimates of Chapter 4 be given (it exists). `gwSection` is an sc-Fredholm section of $W\to Z_{A,g,m}$. In each family its value at a parameter $q$ is the vector which represents the form $\tfrac12(Tw+J\circ Tw\circ j)$ of the stable map at $q$. The solution set consists of the classes of the stable maps for which this form vanishes off the nodal points, and it is compact. If the covering is adapted to the maps on surfaces without nodes, `gwOrientation` is an orientation given by complex structures.

- `GWMemoir.General.gwSection` — GWMemoir/General/Theorem112Final.lean, line 226
- `GWMemoir.General.LiftedChart.liftForm_crVal` — GWMemoir/General/FredholmCRSection.lean, line 168
- `GWMemoir.General.solutionSet_typeCRSection` — GWMemoir/General/Theorem112Section.lean, line 263
- `GWMemoir.General.gwSection_hasCompactSolutionSet` — GWMemoir/General/Theorem112Unconditional.lean, line 72
- `GWMemoir.General.gwOrientation` — GWMemoir/General/Theorem112Final.lean, line 253

*What differs.*
- Compactness is proved for the whole solution set in $Z_{A,g,m}$, not only on each component.
- The formula for the section is stated in the lifted families; on the orbit space the set of its zeros is stated.
- The orientation is compared with the one of the memoir's appendix in `isMemoirOrientation_iff_eq_gwOrientation`.

### V1.15. Theorem 1.11: the index

*hypotheses explicit* · the index is assumed to be an integer

**HWZ (§1.3, Theorem 1.11, p. 8).** On the component $Z_{A,g,m}$ the Fredholm index of $\bar\partial_J$ is $2c_1(A)+(2n-6)(1-g)+2m$, where $\dim Q=2n$ and $c_1$ is the first Chern class of $(TQ,J)$.

**Proved in Lean.** Let $d$ be an integer with $d=2c_1(A)+(\dim_{\mathbb R}Q-6)(1-g)+2m$ as real numbers, where $A$ is a real class and $c_1(A)$ the value of the first Chern class of $(TQ,J)$ on it. Then at every smooth point of $Z_{A,g,m}$ the Fredholm index of $\bar\partial_J$ is $d$.

- `GWMemoir.General.gwSection_isIndexAt` — GWMemoir/General/Theorem112Unconditional.lean, line 77
- `GWMemoir.General.IsExpectedIndex` — GWMemoir/General/FilledIndexCentre.lean, line 205

*What differs.*
- That the number is an integer is a hypothesis on $A$. It is not proved that $c_1(A)$ is an integer for the classes of stable maps.
- The index is stated at smooth points, as in the general theory of sc-Fredholm sections.

### V1.16. Theorem 1.12: the Gromov–Witten invariants

*narrower* · $[\beta]$ in place of $PD(\tau)$ · $A$ is a real class · weights fixed

**HWZ (§1.4, Theorem 1.12, p. 9).** Let $(Q,\omega)$ be a closed symplectic manifold of dimension $2n$, $A\in H_2(Q;\mathbb Z)$ and $2g+m\ge 3$. For a small generic $sc^+$-multisection $\lambda$ the solution set $S(\bar\partial_J,\lambda)$ with its weight $\vartheta$ is a compact oriented branched suborbifold. There is a multilinear super-symmetric map $\Psi:H^*(Q;\mathbb R)^{\otimes m}\to H^*(\overline{\mathcal M}_{g,m};\mathbb R)$, uniquely characterized by $\langle\Psi([\alpha_1],\dots,[\alpha_m]),[\tau]\rangle=\int_{(S(\bar\partial_J,\lambda),\vartheta)}\gamma^*(PD(\tau))\wedge ev_1^*\alpha_1\wedge\dots\wedge ev_m^*\alpha_m$. The integral over the empty set is $0$.

**Proved in Lean.** Let $Q$ be a closed symplectic manifold of positive dimension, $0<\delta_0<\delta_1<\dots<2\pi$, $2g+m\ge 3$, and $A$ a real class for which the index $d$ is an integer. Compatible $J$ and admissible coverings exist. There is exactly one multilinear map $\Psi$ from $H^*(Q;\mathbb R)^m$ to the dual of $H^*(\overline{\mathcal M}_{g,m};\mathbb R)$ such that $\Psi([\alpha_1],\dots,[\alpha_m])([\beta])$ is the integral of $\gamma^*\beta\wedge ev_1^*\alpha_1\wedge\dots\wedge ev_m^*\alpha_m$ over $(S(\bar\partial_J,\lambda),\vartheta)$, for all compatible $J$, all admissible coverings and all small $\lambda$ in general position. For $d=0$ the integral is a weighted signed count; for $d<0$ such perturbations exist, all their solution sets are empty, and $\Psi=0$. The map is super-symmetric.

- `GWMemoir.General.gromovWitten_theorem_1_12` — GWMemoir/General/GromovWittenTheorem.lean, line 130
- `GWMemoir.General.IsGromovWittenMap` — GWMemoir/General/GromovWittenMap.lean, line 51
- `GWMemoir.General.existsUnique_isGromovWittenMap` — GWMemoir/General/GromovWittenMap.lean, line 106
- `GWMemoir.General.gromovWitten_theorem_1_12_homology` — GWMemoir/General/GromovWittenHomology.lean, line 347
- `GWMemoir.General.IsGromovWittenMap.perm` — GWMemoir/General/GromovWittenPermutation.lean, line 46

*What differs.*
- The class $[\beta]$ takes the place of $PD(\tau)$. For every linear map $PD$ from a space of homology classes to $H^*(\overline{\mathcal M}_{g,m};\mathbb R)$ the form with $\tau$ is also proved; that the duality map is an isomorphism is not proved.
- The cohomology of $\overline{\mathcal M}_{g,m}$ is the one of sc-differential forms; it is not compared with the ordinary one.
- Super-symmetry is read with the marked points on $\overline{\mathcal M}_{g,m}$ exchanged together with the classes. The theorem has the exchange of two neighbours; `IsGromovWittenMap.perm` has all permutations.
- The value does not depend on $J$, the covering or $\lambda$. Different sequences of weights are not compared.

### V1.17. After Theorem 1.12: the invariant vanishes off the index

*as in the memoir*

**HWZ (§1.4, p. 10).** The integral is zero if the degrees of the forms do not add up to the Fredholm index of the section on $Z_{A,g,m}$.

**Proved in Lean.** Let $\Psi$ be the map of V1.16 and $d$ the index. If $\deg\beta+\sum_i\deg\alpha_i\ne d$, then $\Psi([\alpha_1],\dots,[\alpha_m])([\beta])=0$. The same holds with $\deg PD(\tau)$ for the form with homology classes.

- `GWMemoir.General.IsGromovWittenMap.eq_zero` — GWMemoir/General/GromovWittenMap.lean, line 87
- `GWMemoir.General.gromovWitten_theorem_1_12` — GWMemoir/General/GromovWittenTheorem.lean, line 130
- `GWMemoir.General.gromovWitten_theorem_1_12_homology` — GWMemoir/General/GromovWittenHomology.lean, line 347

*What differs.*
- Here it is part of the theorem.

## Chapter 2

*Noded Riemann surfaces, gluing, Deligne–Mumford theory, sc-smoothness*

### V2.1. Noded Riemann surfaces, isomorphisms, stability

*restated* · marked points with labels · stable: finite automorphism group

**HWZ (§2.1, p. 12).** A noded Riemann surface $(S,j,M,D)$ is a closed Riemann surface with a finite set $M$ of marked points and a finite set $D$ of unordered nodal pairs $\{x,y\}$, $x\neq y$, which are pairwise disjoint and disjoint from $M$. It is connected if the space obtained by identifying the points of each pair is. An isomorphism is a biholomorphic map which respects $M$ and $D$. It is stable if every component $C$ satisfies $2g(C)+\#(C\cap(M\cup|D|))\geq 3$; this holds exactly if the group $G$ of automorphisms is finite.

**Proved in Lean.** A marked surface consists of a closed smooth surface with an almost complex structure, a finite set of nodal pairs with connected quotient, and for each label $\ell$ in a set $L$ a set $P(\ell)$ of marked points; *admissible* means that the marked points are finitely many, and disjoint for different labels and from the nodal points. One label gives unordered points, labels $1,\dots,m$ with one point each give ordered points. Stable is defined as: the group of automorphisms is finite. For admissible surfaces this is equivalent to: no component is a sphere with at most two special points or a torus without special points.

- `GWMemoir.General.MarkedSurface` — GWMemoir/General/DeformationFamily.lean, line 49
- `GWMemoir.General.MarkedSurface.Admissible` — GWMemoir/General/DeformationFamily.lean, line 65
- `GWMemoir.General.MarkedSurface.IsStable` — GWMemoir/General/DeformationFamily.lean, line 166
- `GWMemoir.General.isStable_iff_hasStableComponents` — GWMemoir/General/DomainFamilyStableComponents.lean, line 279
- `GWMemoir.NodalSurface` — GWMemoir/Skeleton.lean, line 76
- `GWMemoir.NodalSurface.Iso` — GWMemoir/Skeleton.lean, line 101

*What differs.*
- Ordered and unordered marked points are the two cases of one definition with labels.
- Finiteness of $G$ is the definition and the condition on the components is the theorem. The condition is written with the topology of the component (simply connected, abelian fundamental group), not with the number $2g(C)+\#$.

### V2.2. Arithmetic genus

*stronger* · invariance under gluing proved

**HWZ (§2.1, p. 12).** For a connected noded surface the arithmetic genus is $g_a=1+\#D+\sum_C\,(g(C)-1)$, the sum over the components $C$ of $S$.

**Proved in Lean.** The arithmetic genus is defined by this formula, where $g(C)$ is half the rank of the abelianized fundamental group of $C$. It is invariant under isomorphisms. For every small disk structure, all gluing constants $|c_x|<1$ and every complex structure which agrees with $j$ on the discs, the glued surface has the arithmetic genus of $S$.

- `GWMemoir.NodalSurface.arithGenus` — GWMemoir/Skeleton.lean, line 130
- `GWMemoir.NodalSurface.genusOf` — GWMemoir/Skeleton.lean, line 117
- `GWMemoir.General.arithGenus_iso` — GWMemoir/General/ArithmeticGenus.lean, line 82
- `GWMemoir.General.SmallDiskStructure.arithGenus_gluedC` — GWMemoir/General/GenusInvariance.lean, line 472

*What differs.*
- The memoir uses without comment that gluing does not change $g_a$; here it is a theorem.

### V2.3. Definition 2.1: gluing profiles

*narrower* · the two profiles used in the memoir

**HWZ (§2.1, Definition 2.1, p. 11).** A gluing profile is a diffeomorphism $\varphi:(0,1]\to[0,\infty)$. The memoir uses the exponential profile $\varphi(r)=e^{1/r}-e$ and the logarithmic profile $\varphi(r)=-\frac{1}{2\pi}\ln r$.

**Proved in Lean.** There are two gluing profiles, the exponential and the logarithmic one. Each is given by its gluing constant $c(a)=e^{-2\pi(\varphi(|a|)+i\vartheta)}$ for $a=|a|e^{-2\pi i\vartheta}$, with $c(0)=0$; for the logarithmic profile $c(a)=a$. Both are smooth functions of $a\in\mathbb C$.

- `GWMemoir.General.GluingProfile` — GWMemoir/General/MarkedGluing.lean, line 106
- `GWMemoir.General.gluingConstOf` — GWMemoir/General/DiskStructure.lean, line 416
- `GWMemoir.Neck.expProfile` — GWMemoir/Gluing.lean, line 43

*What differs.*
- There is no notion of a general gluing profile. All other statements of the memoir use one of these two.

### V2.4. Definition 2.3: small disk structures

*restated* · discs with coordinates · existence proved

**HWZ (§2.1, Definition 2.3, pp. 12–13).** A small disk structure of a stable noded surface assigns to every nodal point $x$ a disc $D_x$ around $x$ with smooth boundary, such that the discs are pairwise disjoint, do not meet $M$, and their union is invariant under the automorphism group. One may take them in any given neighbourhood of the nodal points.

**Proved in Lean.** A small disk structure is a holomorphic coordinate $z_x$ at every nodal point, with $z_x(x)=0$ and image containing the closed unit disc, such that the discs $D_x=\{|z_x|\leq 1\}$ are pairwise disjoint and contain no marked point. Every stable surface has one in every open neighbourhood of the nodal points whose union of discs is mapped to itself by all automorphisms; the same holds for an arbitrary finite group of automorphisms.

- `GWMemoir.General.SmallDiskStructure` — GWMemoir/General/DiskStructure.lean, line 143
- `GWMemoir.General.exists_smallDiskStructure_of_isStable` — GWMemoir/General/DiskStructureExists.lean, line 405
- `GWMemoir.General.exists_smallDiskStructure_invariant` — GWMemoir/General/DiskStructureExists.lean, line 375

*What differs.*
- The coordinates (equivalently, the decorations of the discs which the gluing needs) are part of the data.

### V2.5. The glued surface $S_a$

*restated* · the relation z·w = c

**HWZ (§2.1, pp. 13–15).** For a gluing parameter $a_{\{x,y\}}$ with $|a|<\frac12$ remove from $D_x$ and $D_y$ the points beyond $s=\varphi(|a|)$ in holomorphic polar coordinates and identify $(s,t)\sim(s',t')$ if $s=s'+\varphi(|a|)$, $t=t'+\vartheta$. Doing this at all nodal pairs with $a\neq 0$ gives a noded surface $(S_a,j_a,M_a,D_a)$, where $D_a$ consists of the pairs with $a=0$.

**Proved in Lean.** For constants $|c_x|<1$ the glued surface is the quotient of an open part of $S$ by the relation $z_x\cdot z_y=c_x$. It is proved to be a closed smooth surface with a complex structure for which the projection is holomorphic, with connected nodal quotient, with the marked points of $S$ and the pairs with $c_x=0$ as nodal pairs. For $c_x=c(a_x)$ with the exponential profile the relation is the one in polar coordinates, $s=s'+\varphi(|a|)$, $t=t'+\vartheta$. For $a=0$ it is isomorphic to $S$.

- `GWMemoir.General.SmallDiskStructure.glue` — GWMemoir/General/GluedSurface.lean, line 584
- `GWMemoir.General.SmallDiskStructure.glueC` — GWMemoir/General/GluedSurface.lean, line 556
- `GWMemoir.General.SmallDiskStructure.proj_pos_eq_proj_neg` — GWMemoir/General/GluedNecks.lean, line 680
- `GWMemoir.General.SmallDiskStructure.glueZeroIso` — GWMemoir/General/GluedSurface.lean, line 603
- `GWMemoir.General.GluingPar` — GWMemoir/General/DiskStructure.lean, line 550

*What differs.*
- The construction is by the plumbing relation $z_xz_y=c$; that it is the memoir's identification is a theorem.

### V2.6. Proposition 2.4: the DM-topology

*hypotheses explicit* · basis for the exponential profile · hypotheses proved elsewhere

**HWZ (§2.1, Proposition 2.4, p. 15).** Let $V(\alpha,U,\mathcal D,\varepsilon)$ be the set of the classes of $(S_a,k_a,M_a,D_a)$ with $|a|<\varepsilon$ and $k\in U$, $U$ a $C^\infty$-neighbourhood of $j$, $k=j$ on the discs. These sets, for all stable $\alpha$, are a basis of the topology of $\mathcal N$. The topology does not depend on the gluing profile.

**Proved in Lean.** The topology of $\mathcal N$ is defined as the one generated by the sets $V(\alpha,U,\mathcal D,\varepsilon)$ of the exponential profile, $0<\varepsilon<\frac12$. The statement that they are a basis has three hypotheses, the statements of Proposition 2.7 and of Theorems 2.13 and 2.19 for the exponential profile; all three are proved for every label set (rows V2.11, V2.15, V2.20). For each $\alpha,U,\mathcal D$ the set of the exponential profile for $\varepsilon\leq\frac12$ equals the set of the logarithmic profile for $e^{-2\pi\varphi(\varepsilon)}$.

- `GWMemoir.General.isTopologicalBasis_dmBasis` — GWMemoir/General/DeligneMumfordTopology.lean, line 392
- `GWMemoir.General.basicSet_exponential` — GWMemoir/General/DeligneMumfordTopology.lean, line 356
- `GWMemoir.General.basicSet` — GWMemoir/General/DeligneMumford.lean, line 85
- `GWMemoir.General.dmTopology` — GWMemoir/General/DeligneMumford.lean, line 112
- `GWMemoir.General.Moduli` — GWMemoir/General/DeligneMumford.lean, line 67

*What differs.*
- The combination of the statement with the proofs of its three hypotheses is not written down as a separate theorem.
- Independence of the profile is stated for the sets, for the two profiles of the memoir; that the sets of the logarithmic profile are a basis is not a separate statement.

### V2.7. Theorem 2.2: the space of stable noded surfaces

*narrower* · connectedness not proved · proved, not cited

**HWZ (§2.1, Theorem 2.2, p. 12).** The space $\mathcal N$ of classes of connected stable noded surfaces has a natural second countable paracompact Hausdorff topology with compact components. For $2g+m\geq 3$ the set $\mathcal N_{g,m}$ of the classes with arithmetic genus $g$ and $m$ marked points is compact and is a connected component.

**Proved in Lean.** For the topology of the preceding row: $\mathcal N$ is a Hausdorff space; for finitely many labels it is second countable. For $g\in\mathbb Z$ and numbers $m(\ell)$ of marked points with label $\ell$ the set $\mathcal N_{g,m}$ is open and closed, and compact for finitely many labels. It is not empty if $g\geq 0$ and $2g+\sum m(\ell)\geq 3$.

- `GWMemoir.General.t2Space_moduli` — GWMemoir/General/StableCurvesTopology.lean, line 172
- `GWMemoir.General.secondCountable_moduli` — GWMemoir/General/StableCurvesTopology.lean, line 215
- `GWMemoir.General.isOpen_typeSet_moduli` — GWMemoir/General/StableCurvesTopology.lean, line 219
- `GWMemoir.General.isClosed_typeSet_moduli` — GWMemoir/General/StableCurvesTopology.lean, line 232
- `GWMemoir.General.isCompact_typeSet_moduli` — GWMemoir/General/StableCurvesCompact.lean, line 316
- `GWMemoir.General.nonempty_typeSet` — GWMemoir/General/GromovWittenHomology.lean, line 125

*What differs.*
- That $\mathcal N_{g,m}$ is connected is not proved. The clause occurs only in the structure `Theorem_2_2`, a statement which is not proved as a whole.
- So $\mathcal N_{g,m}$ is a union of components, with the same $g$ and $m$. The connectedness is not used for Theorem 1.12.
- Paracompactness is not stated separately; it follows, since $\mathcal N$ is the disjoint union of the compact open sets $\mathcal N_{g,m}$.
- The memoir cites the theorem from the literature; the parts named here are proved.

### V2.8. Necks, core, and finite distance to the core

*restated* · radii of discs in place of lengths

**HWZ (§2.1, Definitions 2.9, 2.11, Remark 2.10, pp. 18–20).** The neck $Z_a^{\{x,y\}}(-h)$ is the part $h\leq s\leq\varphi(|a|)-h$ of the glued cylinder, and the core is the complement of the necks. A point of $S_a$ outside the necks has one preimage in $S$, a point of a neck has two. A sequence of points $z_k\in S_{a_k}$ stays in finite distance to the core if for some $h$ the $z_k$ are not in the necks $Z(-h)$ for large $k$.

**Proved in Lean.** The sub-neck of radius $r$ at $x$ is the image of $\{|z_x|\leq r\}\cup\{|z_y|\leq r\}$; for $a\neq 0$ and $r=e^{-2\pi h}$ it is the image of $h\leq s\leq\varphi(|a|)-h$. The core is the image of the complement of the open discs, and is homeomorphic to it. The preimages of a point of the glued surface are determined, and finite distance to the core is characterized by a preimage outside the discs of radius $e^{-2\pi h}$ for some $h>0$ and all large $k$.

- `GWMemoir.General.SmallDiskStructure.neck` — GWMemoir/General/GluedNecks.lean, line 116
- `GWMemoir.General.SmallDiskStructure.neck_glue` — GWMemoir/General/GluedNecks.lean, line 673
- `GWMemoir.General.SmallDiskStructure.core` — GWMemoir/General/GluedNecks.lean, line 516
- `GWMemoir.General.SmallDiskStructure.lifts_eq` — GWMemoir/General/GluedNecks.lean, line 91
- `GWMemoir.General.SmallDiskStructure.FiniteDistToCore` — GWMemoir/General/GluedNecks.lean, line 635
- `GWMemoir.General.SmallDiskStructure.finiteDistToCore_iff` — GWMemoir/General/GluedNecks.lean, line 640

### V2.9. Proposition 2.5: the operator $\bar\partial$ and $H^1(\alpha)$

*restated* · index as kernel and cokernel

**HWZ (§2.1, Proposition 2.5, p. 15).** Let $\alpha$ be stable and connected, $\Gamma_0(\alpha)$ the smooth vector fields on $S$ which vanish at the points of $M\cup|D|$, and $\Omega^{0,1}(\alpha)$ the smooth complex antilinear bundle maps $TS\to TS$. Then $\bar\partial:\Gamma_0(\alpha)\to\Omega^{0,1}(\alpha)$ is complex linear, injective and Fredholm with index $-(3g_a+\#M-\#D-3)$. So the cokernel $H^1(\alpha)$ has complex dimension $3g_a+\#M-\#D-3$.

**Proved in Lean.** For every admissible stable $\alpha$ with labelled marked points: a field in $\Gamma_0(\alpha)$ with $\bar\partial\xi=0$ is zero, $H^1(\alpha)=\Omega^{0,1}(\alpha)/\bar\partial\Gamma_0(\alpha)$ has finite dimension over $\mathbb C$, and the dimension is $3g_a+\#M-\#D-3$. There are no further hypotheses.

- `GWMemoir.General.prop_2_5` — GWMemoir/General/IndexVectorFields.lean, line 371
- `GWMemoir.General.Prop_2_5` — GWMemoir/General/DeligneMumford.lean, line 139
- `GWMemoir.General.H1` — GWMemoir/General/DbarCohomology.lean, line 406
- `GWMemoir.General.exists_isDbar` — GWMemoir/General/DbarCohomology.lean, line 303

*What differs.*
- The Fredholm property and the index are expressed by the kernel, which is $0$, and the dimension of the cokernel, on smooth fields.

### V2.10. Definition 2.6: good deformations

*restated* · one structure for all conditions

**HWZ (§2.1, Definition 2.6, p. 16).** Let $v\mapsto j(v)$ be a smooth family of complex structures with $j(0)=j$, with parameter $v$ in an open neighbourhood of $0$ in a complex vector space $E$ on which $G$ acts, the action being the natural one on $H^1(\alpha)$. The Kodaira differential sends $\delta v$ to the class of $Dj(v)\delta v$ in $H^1$. The family is effective if all Kodaira differentials are isomorphisms, symmetric if each $g:(S,j(v))\to(S,j(g*v))$ is biholomorphic, complex if the differentials are complex linear; it is good if it is effective, symmetric, and constant near $M\cup|D|$.

**Proved in Lean.** A good deformation of $\alpha$ consists of a finite-dimensional complex vector space $E$ with a complex linear action of the automorphism group which is isomorphic to the natural one on $H^1(\alpha)$, an open invariant set $V\ni 0$, and almost complex structures $j(v)$, smooth in $(v,x)$ for $v\in V$, with $j(0)=j$; the three conditions are fields of the structure: symmetric, equal to $j$ on a neighbourhood of $M\cup|D|$ which is independent of $v$, and Kodaira differential bijective for all $v\in V$. *Complex* is the additional property that the differentials are complex linear.

- `GWMemoir.General.GoodDeformation` — GWMemoir/General/DeformationFamily.lean, line 288
- `GWMemoir.General.ks` — GWMemoir/General/DeformationFamily.lean, line 242
- `GWMemoir.General.MarkedSurface.act` — GWMemoir/General/DeformationFamily.lean, line 204
- `GWMemoir.General.GoodDeformation.IsComplex` — GWMemoir/General/DeformationFamily.lean, line 321

### V2.11. Proposition 2.7: existence of good complex deformations

*as in the memoir* · proved, not cited

**HWZ (§2.1, Proposition 2.7, p. 16).** Every stable noded Riemann surface has a good complex deformation $j(v)$, and it can be chosen with $Dj(v)(i\,\delta v)=j(v)\circ Dj(v)\delta v$.

**Proved in Lean.** Every admissible stable surface with labelled marked points has a good deformation with $Dj(v)(i\,\delta v)=j(v)\circ Dj(v)\delta v$ for all $v\in V$ and $\delta v\in E$. This identity implies that the Kodaira differentials are complex linear.

- `GWMemoir.General.prop_2_7` — GWMemoir/General/DeformationStable.lean, line 29
- `GWMemoir.General.Prop_2_7` — GWMemoir/General/DeligneMumford.lean, line 147
- `GWMemoir.General.GoodDeformation.IsStronglyComplex` — GWMemoir/General/DeformationFamily.lean, line 325
- `GWMemoir.General.GoodDeformation` — GWMemoir/General/DeformationFamily.lean, line 288

### V2.12. Proposition 2.8: small disk structures on which $j(v)$ is constant

*as in the memoir*

**HWZ (§2.1, Proposition 2.8, p. 16).** Let $j(v)$ be a good deformation of a stable $\alpha$ and $U$ a neighbourhood of the nodal points on which it is constant. Then there is a small disk structure with all discs in $U$.

**Proved in Lean.** For every admissible stable $\alpha$, every good deformation of $\alpha$ and every open neighbourhood $N$ of the nodal points there is a small disk structure whose discs lie in $N$, whose union is mapped to itself by the automorphisms, which does not meet $M$, and on which $j(v)=j$ for all $v\in V$. A pair of this kind is called gluing data.

- `GWMemoir.General.exists_gluingData` — GWMemoir/General/MarkedGluing.lean, line 189
- `GWMemoir.General.GluingData` — GWMemoir/General/MarkedGluing.lean, line 177
- `GWMemoir.General.prop_2_8` — GWMemoir/General/DeformationStable.lean, line 33

### V2.13. The families $\alpha_{(a,v)}$ and the action of $G$

*as in the memoir*

**HWZ (§2.1, pp. 17–18).** From $\alpha$, a good deformation and a small disk structure one obtains the surfaces $\alpha_{(a,v)}=(S_a,j(a,v),M_a,D_a)$. The group $G$ acts on the gluing parameters by $(g*a)_{\{g(x),g(y)\}}=\sigma_{\{x,y\}}(g)\,a_{\{x,y\}}$, with numbers $|\sigma|=1$ determined by the differentials of $g$ at the nodal points, and $g$ induces isomorphisms $g_a:\alpha_{(a,v)}\to\alpha_{(g*a,g*v)}$.

**Proved in Lean.** The family is defined for the parameters in an open invariant set $O$ of gluing parameters and deformation parameters. The number $\sigma_{\{x,y\}}(g)$ is defined in the coordinates of the discs, is independent of the order of the pair, satisfies $\sigma(hg)=\sigma(h)\sigma(g)$ at the corresponding pairs, and is the factor of the composition of differentials in the memoir. The isomorphism $g_a$ is the map induced by $g$ on the glued surfaces.

- `GWMemoir.General.LocalFamily` — GWMemoir/General/MarkedGluing.lean, line 250
- `GWMemoir.General.LocalFamily.surf` — GWMemoir/General/MarkedGluing.lean, line 281
- `GWMemoir.General.GluingData.act` — GWMemoir/General/MarkedGluing.lean, line 212
- `GWMemoir.General.twist` — GWMemoir/General/DiskSymmetry.lean, line 303
- `GWMemoir.General.twist_spec` — GWMemoir/General/DiskSymmetry.lean, line 367
- `GWMemoir.General.LocalFamily.canon` — GWMemoir/General/MarkedGluing.lean, line 312

### V2.14. Definition 2.12: good uniformizing families

*restated* · continuous and open map for the quotient · existence of one frozen family

**HWZ (§2.1, Definition 2.12, pp. 20–21, and p. 19).** A family $(a,v)\mapsto\alpha_{(a,v)}$, $(a,v)\in O$, is a good uniformizing family if the classes form an open set $U\subset\mathcal N$; the map $O\to U$ induces a homeomorphism $G\backslash O\to U$; every isomorphism between two members is one of the maps $g_a$; and at every $(a,v)\in O$ the partial Kodaira differential, obtained by freezing the nonzero gluing parameters into a family of complex structures on the single surface $S_a$, is an isomorphism, complex linear for the logarithmic profile and a complex deformation.

**Proved in Lean.** For a gluing profile and a family over $O$: the centre is admissible and all members are stable; $(a,v)\mapsto[\alpha_{(a,v)}]$ is a continuous and open map into $\mathcal N$; every isomorphism $\alpha_o\to\alpha_{o'}$ is $g_a$ for an automorphism $g$ with $o'=g*o$; at every $o_0\in O$ there is a frozen family, that is a smooth family of complex structures on $S_{a_0}$ with a core-smooth family of isomorphisms to the members near $o_0$ which is the natural identification on the core, with bijective Kodaira differential, complex linear in the case named. The homeomorphism $G\backslash O\cong U$ is derived.

- `GWMemoir.General.IsUniformizing` — GWMemoir/General/DeligneMumford.lean, line 223
- `GWMemoir.General.IsUniformizing.homeo` — GWMemoir/General/DeligneMumford.lean, line 288
- `GWMemoir.General.LocalFamily.FrozenFamily` — GWMemoir/General/DeligneMumford.lean, line 191
- `GWMemoir.General.LocalFamily.FrozenFamily.pks` — GWMemoir/General/DeligneMumford.lean, line 206

*What differs.*
- The construction of the frozen family, which the memoir describes on p. 19, enters as the existence of a family with the listed properties.

### V2.15. Theorem 2.13: existence of good uniformizing families

*stronger* · for all choices of the data · proved, not cited

**HWZ (§2.1, Theorem 2.13, p. 21).** For every stable connected noded Riemann surface $\alpha$ there is a good uniformizing family with centre $\alpha$.

**Proved in Lean.** Exponential profile: for every admissible stable $\alpha$, every good deformation and every small disk structure as in Proposition 2.8 there is an open invariant $O\ni 0$ for which the family of these data is a good uniformizing family. Both profiles: the same if $Dj(v)(i\,\delta v)=j(v)\circ Dj(v)\delta v$, with $O$ so small that all gluing constants are below $\frac14$; such deformations exist by Proposition 2.7.

- `GWMemoir.General.theorem_2_13` — GWMemoir/General/DomainFamilyUniformizing.lean, line 42
- `GWMemoir.General.theorem_2_13_of_isStronglyComplex` — GWMemoir/General/DomainFamilyUniformizing.lean, line 45
- `GWMemoir.General.Theorem_2_13` — GWMemoir/General/DeligneMumford.lean, line 245
- `GWMemoir.General.IsUniformizing` — GWMemoir/General/DeligneMumford.lean, line 223

*What differs.*
- The memoir asserts one family for each $\alpha$; here every choice of the deformation and the discs gives one, for the exponential profile without further conditions.

### V2.16. Theorem 2.14: the isomorphisms between two families

*narrower* · smooth germs, not a complex manifold · short families

**HWZ (§2.1, Theorem 2.14, pp. 21–22).** Let $\mathcal G,\mathcal G'$ be good uniformizing families for the logarithmic profile. The set $M(\mathcal G,\mathcal G')$ of the isomorphisms between members has a natural structure of a complex manifold for which the source and target maps are locally biholomorphic and $s\times t$ is proper; inversion, unit and composition are holomorphic. This gives a holomorphic orbifold structure on $\mathcal N_{g,m}$.

**Proved in Lean.** For each of the two profiles, consider the good uniformizing families with short gluing constants (below $\frac14$). Through every isomorphism $\varphi_0:\alpha_{o_0}\to\alpha'_{o'_0}$ there is a germ $o\mapsto(o,\varphi_o,f(o))$ of isomorphisms, where $f$ is a local diffeomorphism of the parameters and the $\varphi_o$ are core-smooth in $o$; the germ is unique, and germs may be composed, inverted and translated by the groups. These are the axioms from which the polyfold structure of the next row is built.

- `GWMemoir.General.stableCurves_thm313` — GWMemoir/General/StableCurvesTransitions.lean, line 417
- `GWMemoir.General.IsUniformizing.exists_curveGerm` — GWMemoir/General/StableCurvesTransitions.lean, line 264
- `GWMemoir.General.exists_familyTransition` — GWMemoir/General/StableCurvesTransitions.lean, line 41
- `GWMemoir.General.stableCurveUniformizers` — GWMemoir/General/StableCurvesTransitions.lean, line 343

*What differs.*
- The structure on $M(\mathcal G,\mathcal G')$ is smooth, by germs of transitions; that the source and target maps are locally biholomorphic is not stated. Holomorphic germs are proved for the map which forgets a point (row V2.19).
- The topology and the smooth structure of the space of all isomorphisms, with proper $s\times t$, come from the general construction of a polyfold structure from such germs, not from a statement about $M(\mathcal G,\mathcal G')$.

### V2.17. Theorem 2.16 and Remark 2.15: the orbifolds $\mathcal N$ and $\overline{\mathcal M}_{g,m}$

*narrower* · no orientation of the orbifold · orbifold as a finite-dimensional polyfold

**HWZ (§2.1, Remark 2.15 and Theorem 2.16, pp. 23–24).** The same constructions with the exponential gluing profile give naturally oriented smooth orbifold structures on $\mathcal N$ and on the space $\overline{\mathcal M}_{g,m}$ of stable surfaces with ordered marked points.

**Proved in Lean.** For each of the two profiles and finitely many labels, the good uniformizing families define a polyfold structure on the space of classes, all of whose local models are open sets of finite-dimensional vector spaces; its topology is that of $\mathcal N$. $\overline{\mathcal M}_{g,m}$ is the open set of the classes of genus $g$ with exactly one marked point for each label $1,\dots,m$, with the induced structure; it is a compact Hausdorff space.

- `GWMemoir.General.stableCurves_orbifoldData` — GWMemoir/General/StableCurvesOrbifold.lean, line 162
- `GWMemoir.General.isHomeomorph_stableCurvesOrbitEquiv` — GWMemoir/General/StableCurvesOrbifold.lean, line 182
- `GWMemoir.General.OrbifoldData` — GWMemoir/General/OrbifoldFromTransitions.lean, line 54
- `GWMemoir.General.moduliBarClass` — GWMemoir/General/StableCurvesType.lean, line 141
- `GWMemoir.General.ModuliBar` — GWMemoir/General/StableCurvesType.lean, line 138
- `GWMemoir.General.compactSpace_moduliBar` — GWMemoir/General/StableCurvesCompact.lean, line 325

*What differs.*
- The natural orientation of $\mathcal N$ and $\overline{\mathcal M}_{g,m}$ is not formalized. Theorem 1.12 is stated with a class $[\beta]\in H^*(\overline{\mathcal M}_{g,m};\mathbb R)$ in the place of a Poincaré dual, and does not use it.
- The structure contains all uniformizing families at once instead of a countable choice of them.

### V2.18. Lemma 2.17: the stabilized surfaces depend smoothly on $(b,w)$

*restated* · added marked points are data · statement on germs

**HWZ (§2.1, Lemma 2.17, p. 25).** Let $\alpha$ be connected, not necessarily stable, with $2g+m\geq 3$, with discs at the nodal points invariant under a finite group, and $j(w)$ a deformation with $j(w)=j$ on the discs. Then $(b,w)\mapsto[(S_b,j(b,w),M_b,D_b)_{\mathrm{stable}}]$, with the exponential profile, is a smooth map from an open neighbourhood of $0$ into the Deligne–Mumford space with the smooth structure of the logarithmic profile.

**Proved in Lean.** Let $w\mapsto(b,k,\sigma)(w)$ be a smooth family, with parameter in a finite-dimensional real space, of gluing parameters, complex structures equal to $j$ on the discs, and positions of finitely many labelled points on a noded surface, for the exponential profile. Suppose that the surface at $w_0$ with all points is stable, and that forgetting the points with labels in a list, removing unstable components, gives the class of a member $\alpha'_{o'_0}$ of a good uniformizing family for the logarithmic profile, short and with complex deformation. Then there is a smooth germ $\mu$ with $\mu(w_0)=o'_0$ such that forgetting these points at $w$ gives the class of $\alpha'_{\mu(w)}$ for all $w$ near $w_0$.

- `GWMemoir.General.lemma_2_17_smooth` — GWMemoir/General/StabilizationProposition218.lean, line 556
- `GWMemoir.General.ForgetsAll` — GWMemoir/General/ForgetfulMap.lean, line 86
- `GWMemoir.General.Forgets` — GWMemoir/General/ForgetfulMap.lean, line 80
- `GWMemoir.General.IsUniformizing` — GWMemoir/General/DeligneMumford.lean, line 223

*What differs.*
- The stabilization is the result of adding points and forgetting them, as in the memoir's proof; the added points are part of the hypotheses. No finite group enters.
- The points may move with the parameter and the statement holds near every $w_0$.

### V2.19. Proposition 2.18: the map which forgets a marked point

*hypotheses explicit* · holomorphic in uniformizing families · short families · proved, not cited

**HWZ (§2.1, Proposition 2.18, p. 25).** The map $\overline{\mathcal M}_{g,m}\to\overline{\mathcal M}_{g,m-1}$ which forgets the $l$-th marked point and removes a component which becomes unstable is holomorphic.

**Proved in Lean.** For a label $\ell$: if $\alpha$ has exactly one marked point with label $\ell$ and $2g_a+\#M\geq 4$, the class obtained by forgetting it exists; it is unique in all cases. If two good uniformizing families for the logarithmic profile have short gluing constants and complex deformations, and the class of $\alpha_{o_0}$ is sent to that of $\alpha'_{o'_0}$, there is a map $\mu$ of the parameters, complex differentiable of class $C^\infty$ at $o_0$, with $\mu(o_0)=o'_0$, such that $[\alpha_o]$ is sent to $[\alpha'_{\mu(o)}]$ for all $o$ near $o_0$.

- `GWMemoir.General.proposition_2_18` — GWMemoir/General/StabilizationProposition218.lean, line 496
- `GWMemoir.General.Proposition_2_18` — GWMemoir/General/StabilizationProposition218.lean, line 483
- `GWMemoir.General.Forgets` — GWMemoir/General/ForgetfulMap.lean, line 80
- `GWMemoir.General.IsContraction` — GWMemoir/General/ForgetfulMap.lean, line 64

*What differs.*
- Holomorphic is meant in the parameters of good complex uniformizing families; a complex structure on $\overline{\mathcal M}_{g,m}$ is not a separate object (row V2.16).
- *Short* means that all gluing constants are below $\frac14$. Such families exist around every stable surface, so they cover the space.

### V2.20. Theorem 2.19: the universal property

*stronger* · at every parameter, not only b = 0 · proved, not cited

**HWZ (§2.1, Theorem 2.19, p. 26).** Let $\alpha_{(a,v)}$ be a good uniformizing family for the exponential profile, $\beta_{(b,k,\sigma)}$ the surfaces obtained from another noded surface by gluing, with complex structures $k$ equal to the given one on the discs and marked points $\sigma$, and $\psi$ an isomorphism of $\beta$ at a parameter $(0,j',\sigma_0)$ with a member $\alpha_{(a_0,v_0)}$. (1) There is a unique germ of a continuous map $\mu$ with $\mu(0,j',\sigma_0)=(a_0,v_0)$ and a core-continuous germ of isomorphisms $\beta_t\to\alpha_{\mu(t)}$ which extends $\psi$. (2) Along finite-dimensional smooth families $w\mapsto(b,k,\sigma)(w)$ the germs are smooth and core-smooth.

**Proved in Lean.** For every good uniformizing family of the exponential profile (all label sets): for every parameter $t_0=(b_0,k_0,\sigma_0)$, also with $b_0\neq 0$, and every isomorphism $\psi:\beta_{t_0}\to\alpha_{o_0}$ there are $\mu$ and maps $f_t:\beta_t\to\alpha_{\mu(t)}$, defined for all $t$, with $\mu(t_0)=o_0$, $f_{t_0}=\psi$, which for $t$ near $t_0$ are isomorphisms and are continuous and core-continuous in $t$; along smooth families with parameter in a finite-dimensional space they are smooth and core-smooth. Uniqueness: two such core-continuous germs with the same value at $t_0$ agree near $t_0$; this is a separate theorem, for both profiles.

- `GWMemoir.General.theorem_2_19` — GWMemoir/General/DomainFamilyPksUnique.lean, line 178
- `GWMemoir.General.Theorem_2_19` — GWMemoir/General/DeligneMumford.lean, line 388
- `GWMemoir.General.UniversalProperty` — GWMemoir/General/DeligneMumford.lean, line 373
- `GWMemoir.General.IsUniformizing.germ_unique` — GWMemoir/General/UniversalFamilies.lean, line 131

*What differs.*
- The base parameter is arbitrary, and the marked points may lie in the discs.
- For the logarithmic profile the property is proved for parameters with gluing constants below $\frac14$ (`shortUniversalProperty_of_isUniformizing`).

### V2.21. Section 2.2: sc-smooth maps, retracts, M-polyfolds

*restated* · definitions of the 2021 book

**HWZ (§2.2, Definitions 2.20–2.27, pp. 29–32, and Proposition 2.53, p. 55).** Definitions of sc-smooth maps between open sets of partial quadrants in sc-Banach spaces, sc-smooth retractions and their images, local M-polyfold models (2.22: with a condition on the kernel of $1-Dr(x)$ at smooth points and an approximation condition for the degeneracy index), sc-smooth maps between retracts, splicings, and M-polyfolds. Proposition 2.53: an $sc^0$-map $f:U\to F$ for which all induced maps $U_{m+k}\to F_m$ are of class $C^{k+1}$ is sc-smooth.

**Proved in Lean.** The notions are those of the formalization of the later book by the same authors. For Definition 2.22 the memoir's three conditions are written out; if the partial quadrant is the whole space, a set satisfies them exactly if it is an sc-smooth retract. For Definition 2.24 it suffices to test with one retraction. Proposition 2.53 is stated as in the memoir, for $U$ relatively open in a partial quadrant.

- `GWMemoir.IsScSmoothMemoir` — GWMemoir/Recollections.lean, line 83
- `GWMemoir.IsLocalMPolyfoldModel` — GWMemoir/Recollections.lean, line 144
- `GWMemoir.memoir_definition_2_22_univ_iff` — GWMemoir/Recollections.lean, line 234
- `GWMemoir.MPolyfoldMemoir` — GWMemoir/Recollections.lean, line 274
- `GWMemoir.memoir_proposition_2_53` — GWMemoir/Recollections.lean, line 356

*What differs.*
- M-polyfolds are modelled on sc-smooth retracts. The memoir's local models are a special class of them, and agree with them in the case without boundary, the only one which occurs for stable maps.

### V2.22. Section 2.2: ep-groupoids, polyfolds, strong bundles

*restated* · one additional condition, (ZHOU) · definitions of the 2021 book

**HWZ (§2.2, Definitions 2.28–2.38 and Lemma 2.35, pp. 33–38).** An ep-groupoid is a groupoid with M-polyfold structures on objects and morphisms for which source and target are local sc-diffeomorphisms, the structure maps are sc-smooth, and every object has a neighbourhood $V(x)$ with $t:s^{-1}(V(x))\to X$ proper. A polyfold is a paracompact Hausdorff space with an equivalence class of homeomorphisms from orbit spaces. Strong bundles over M-polyfolds, over ep-groupoids, and over polyfolds are defined similarly. Lemma 2.35: the fibred product of a local sc-diffeomorphism $f:X\to Y$ and an sc-smooth $g:Z\to Y$ is an M-polyfold, and its projection to $Z$ is a local sc-diffeomorphism.

**Proved in Lean.** The memoir's properness implies the condition of the later book on the closure of a neighbourhood; the memoir's equivalence relation of polyfold structures, by a third structure and two equivalences, is the relation by generalized isomorphisms. A polyfold structure of the memoir is one of the book if in addition its groupoid satisfies the condition called (ZHOU), that an automorphism of a smooth object which acts trivially on the tangent space acts trivially near the object; an example shows that this does not follow. A bundle over an ep-groupoid as in Definition 2.37 is one of the book. Lemma 2.35 is proved as stated, the fibred product being a sub-M-polyfold of $X\times Z$.

- `GWMemoir.MemoirProper` — GWMemoir/PolyfoldStructures.lean, line 96
- `GWMemoir.MemoirPolyfoldStructure.memoirEquiv_iff` — GWMemoir/PolyfoldStructures.lean, line 257
- `GWMemoir.MemoirPolyfoldStructure` — GWMemoir/PolyfoldStructures.lean, line 224
- `GWMemoir.epStrongBundleOfMemoir` — GWMemoir/PolyfoldStructures.lean, line 413
- `GWMemoir.MemoirStrongPolyfoldBundleStructure` — GWMemoir/PolyfoldStructures.lean, line 439
- `GWMemoir.memoir_lemma_2_35` — GWMemoir/Recollections.lean, line 338

*What differs.*
- The polyfolds constructed for stable maps and stable surfaces satisfy (ZHOU), so they are polyfolds in both senses.
- In Definition 2.37 the condition for the composition is read as $s(g)=p(e)$. That the first condition there follows from the other two is not formalized, and neither is the part of the first condition on level 1.

### V2.23. Regularizing sections and fillings, Propositions 2.41 and 2.42

*hypotheses explicit* · f(0) = 0 and r(0) = 0 written out

**HWZ (§2.2, Definitions 2.39, 2.40, Propositions 2.41, 2.42, pp. 39–41).** A section $f$ of a strong bundle is regularizing if $f(x)\in Y_{m,m+1}$ and $x\in X_m$ imply $x\in X_{m+1}$. A filling of a section over a retract is a section over an open set which extends it, with the same zeros, and whose linearization at $0$ is an isomorphism between the complements. Proposition 2.41: $f'(0)$ is surjective if and only if $g'(0)$ is, with the same kernel, and one is Fredholm if and only if the other is, with equal index. Proposition 2.42: if $g$ fills $f$ and $s$ is an $sc^+$-section, then $g+s\circ r$ fills $f+s$.

**Proved in Lean.** The definitions are written for sections of strong bundles over M-polyfolds and for germs at $0$ with $r(0)=0$. Proposition 2.41 is proved for $f(0)=0$, with all its parts: surjectivity, equality of kernels, Fredholm property, index. Proposition 2.42 is proved for every section $s$ of the bundle over the retract with $s\circ r$ sc-smooth into $F$.

- `GWMemoir.IsRegularizingMemoir` — GWMemoir/RecollectionsFredholm.lean, line 316
- `GWMemoir.IsFillingMemoir` — GWMemoir/RecollectionsFredholm.lean, line 262
- `GWMemoir.memoir_proposition_2_41` — GWMemoir/RecollectionsFredholm.lean, line 272
- `GWMemoir.memoir_proposition_2_42` — GWMemoir/RecollectionsFredholm.lean, line 241

*What differs.*
- The filling is that of the later book, in the version for germs, with $r(0)=0$ as a hypothesis.

### V2.24. Theorem 2.46: Fredholm sections and the implicit function theorem

*as in the memoir*

**HWZ (§2.2, Definitions 2.43–2.45, Theorem 2.46, pp. 42–43).** A Fredholm section is an sc-smooth regularizing section which near every smooth point becomes, after subtraction of an $sc^+$-section, filling and a change of coordinates, a contraction germ $(a,w)\mapsto(\,\cdot\,,w-B(a,w))$. Theorem 2.46: if $f(x)=0$ and $f'(x)$ is surjective, the solution set near $x$ is a smooth finite-dimensional manifold contained in $X_\infty$, and the linearizations at its points are surjective.

**Proved in Lean.** The definitions follow the memoir's order of operations. Let $f$ be a Fredholm section in this sense, $f(x_0)=0$ and $f'(x_0)$ surjective. Then there are an open $U\ni x_0$ and $d\in\mathbb N$ such that all zeros of $f$ in $U$ are smooth points at which the linearization is surjective of index $d$, and the zero set in $U$ is a sub-M-polyfold whose induced structure is that of a $d$-dimensional manifold without boundary.

- `GWMemoir.memoir_theorem_2_46` — GWMemoir/RecollectionsFredholm.lean, line 482
- `GWMemoir.IsFredholmSectionMemoir` — GWMemoir/RecollectionsFredholm.lean, line 361
- `GWMemoir.IsFredholmGermMemoir` — GWMemoir/RecollectionsFredholm.lean, line 347
- `GWMemoir.IsBasicGermMemoir` — GWMemoir/RecollectionsFredholm.lean, line 152

*What differs.*
- This row is a general theorem. For the Cauchy–Riemann section the Fredholm property is proved in the sense of the later book (Chapter 4), and that it is a Fredholm section in the sense of this row is not stated.

### V2.25. Gluing and anti-gluing, Lemma 2.48

*hypotheses explicit* · exponential profile · all nodes at once

**HWZ (§2.4, pp. 43–49, Lemma 2.48, p. 47).** On $E$, the pairs $(h^+,h^-)$ on the half-cylinders with a common asymptotic constant, the gluing $\oplus_a$ interpolates by the cut-off $\beta(s-\frac R2)$, $R=\varphi(|a|)$, and the anti-gluing $\ominus_a$ is the complementary combination. The total gluing $(\oplus_a,\ominus_a)$ is a linear isomorphism, with explicit inverse, and gives the projections $\pi_a$.

**Proved in Lean.** For the exponential profile, $0<|a|<\frac12$, and every cut-off $\beta$ as in the memoir, the total gluing map on pairs of continuous functions on the closed half-cylinders with values in a real vector space and equal limits is bijective, with the memoir's formulas for the inverse and for $\pi_a$. For a noded surface with several nodes, $\oplus_a$ is a linear bijection from the continuous sections $\eta$ along $u$ with $\pi_a\eta=\eta$ onto the continuous sections over $S_a$, provided the gluing parameters are small.

- `GWMemoir.Neck.memoir_lemma_2_48` — GWMemoir/GluingSplicing.lean, line 379
- `GWMemoir.Neck.memoir_eq_2_10` — GWMemoir/GluingSplicing.lean, line 134
- `GWMemoir.Neck.glue` — GWMemoir/Gluing.lean, line 253
- `GWMemoir.Neck.anti` — GWMemoir/Gluing.lean, line 270
- `GWMemoir.General.HolAtlas.totalGlueEquiv` — GWMemoir/General/TotalGluing.lean, line 845

### V2.26. Theorem 2.49: the splicing of the maps

*stronger* · no upper bound on the weights · all nodes at once

**HWZ (§2.4, Theorem 2.49, p. 50).** Let $E_m=\{(h^+,h^-)\}$ with $h^\pm-c\in H^{3+m,\delta_m}$, $0<\delta_0<\delta_1<\cdots<2\pi$, and the exponential profile. (1) For every $a$ with $|a|<\frac12$ the total gluing is an sc-isomorphism $E\to G^a$. (2) The map $(a,h)\mapsto\pi_a h$ is sc-smooth on $\{|a|<\frac12\}\oplus E$.

**Proved in Lean.** In the coordinates $h^\pm=c+r^\pm$, for real-valued functions, every cut-off and strictly increasing weights: (1) for $0<|a|<\frac12$ and $\delta_0\geq 0$ the total gluing is an sc-isomorphism onto $G^a$; (2) for $\delta_0>0$ the map $(a,h)\mapsto\pi_ah$ is sc-smooth for $|a|<\frac12$. For a noded surface with a finite number of nodes and values in a finite-dimensional space, $(a,\eta)\mapsto\pi_a\eta$ with one parameter for each node is sc-smooth on the product of the discs $|a|<\frac12$.

- `GWMemoir.Neck.memoir_theorem_2_49_two` — GWMemoir/ScSmoothGlue249.lean, line 383
- `GWMemoir.Neck.memoir_theorem_2_49_one` — GWMemoir/GluingIso.lean, line 159
- `GWMemoir.General.HolAtlas.memoir_theorem_2_49_nodes` — GWMemoir/General/Splicing.lean, line 433
- `GWMemoir.General.HolAtlas.splicingProj_eq_self_iff` — GWMemoir/General/Splicing.lean, line 419

*What differs.*
- The functions are real-valued; maps into $\mathbb R^{2n}$ are treated coordinate by coordinate, which is done in the version for all nodes.
- For $a=0$, where the total gluing is $(\mathrm{id},0)$, part (1) has no separate statement.

### V2.27. Theorem 2.50: the splicing of the forms

*stronger* · weights from δ₀ = 0 · all nodes at once

**HWZ (§2.4, Theorem 2.50, p. 52).** The same two statements for the hat gluing $\hat\oplus_a$, $\hat\ominus_a$ on the pairs in $F_m=H^{2+m,\delta_m}$ without asymptotic constants: the total hat gluing is an sc-isomorphism onto $\hat G^a$, and $(a,\xi)\mapsto\hat\pi_a\xi$ is sc-smooth.

**Proved in Lean.** For real-valued functions, every cut-off, $0\leq\delta_0$ and strictly increasing weights: for $0<|a|<\frac12$ the total hat gluing is an sc-isomorphism $F\to\hat G^a$, and $(a,\xi)\mapsto\hat\pi_a\xi$ is sc-smooth for $|a|<\frac12$. For a noded surface the same is proved with one gluing parameter for each node, and $\hat\oplus_a$ is a bijection from the forms with $\rho_a\xi=\xi$ onto the forms over $S_a$ for small parameters.

- `GWMemoir.Neck.memoir_theorem_2_50_two` — GWMemoir/ScSmoothHatAll.lean, line 152
- `GWMemoir.Neck.memoir_theorem_2_50_one` — GWMemoir/Scales.lean, line 353
- `GWMemoir.General.memoir_theorem_2_50_nodes` — GWMemoir/General/HatSplicing.lean, line 402
- `GWMemoir.General.HolAtlas.hatTotalGlueEquiv` — GWMemoir/General/HatTotalGluing.lean, line 743

*What differs.*
- The memoir prints the space of the maps as the domain; it is read as the space $F$ of the forms.

### V2.28. Proposition 2.51: gluing and the exponential map

*hypotheses explicit* · on the whole glued surface

**HWZ (§2.5, Proposition 2.51, p. 53).** If the exponential map is flat in a chart near the nodal value $q$, $u$ takes values there on the discs, and $\eta$ is small, then $\exp_{\oplus_au}(\oplus_a\eta)=\oplus_a(\exp_u\eta)$.

**Proved in Lean.** For a continuous section $\eta$ along $u$ with equal values at the nodal pairs which is small on the discs, in charts at the nodal values in which $\exp$ is flat, the glued map of $\exp_u(\eta)$ is $\exp_{\oplus_au}(\oplus_a\eta)$ on all of $S_a$. For one neck and a global chart $\psi$ the bounds are written out: $|\psi\circ u|<2$ and $|d\psi\,\eta|\leq 2$ on both half-cylinders.

- `GWMemoir.General.SmallDiskStructure.gluedMap_expMap_eq` — GWMemoir/General/GluedMapSymmetry.lean, line 112
- `GWMemoir.Neck.memoir_proposition_2_51` — GWMemoir/GluingSplicing.lean, line 438

### V2.29. Proposition 2.54: transversal constraints

*stronger* · for families of maps · version for exp_u(η) in Q

**HWZ (§2.6, Proposition 2.54, p. 56).** Let $u$ be a smooth map on the disc with $u(0)=0$, with injective differential at $0$, and $H$ a complement of its image. For $v$ in a small $C^1$-neighbourhood of $u$ the map $v$ meets $H$ in exactly one point $z_v$, transversally, and $v\mapsto z_v$ is sc-smooth for the levels $H^{3+m}$. The same follows for a submanifold of $Q$ which is transversal to $u$ at a point.

**Proved in Lean.** Let $\Phi(v,z)$ be a family of maps on a disc, $v$ in an open set of an sc-Banach space, of class $C^{m+1}$ on level $m$, and $f$ of class $C^1$ at $0$ with $f(0)=0$, injective derivative and $H$ a complement of the image. For small $r$ and $0<r'<r$ there is an open $C^1$-neighbourhood of $f$ in which $\Phi(v,\cdot)$ is injective on the disc of radius $r$, transversal to $H$, and meets $H$ in exactly one point $z_v$, $|z_v|<r'$; $v\mapsto z_v$ and $v\mapsto\Phi(v,z_v)$ are sc-smooth. The version for $Q$ is stated for the maps $\exp_u(\eta)$, $\eta$ near $0$ in the space of sections along a smooth $u$.

- `GWMemoir.General.memoir_proposition_2_54` — GWMemoir/General/TransversalConstraint.lean, line 221
- `GWMemoir.General.HolAtlas.exists_transversalConstraint` — GWMemoir/General/TransversalSections.lean, line 281

*What differs.*
- The memoir's case is $\Phi(v,z)=v(z)$. The second statement contains the case of the maps into $Q$ used in Chapter 3.

### V2.30. Theorem 2.55: composition with families of diffeomorphisms

*hypotheses explicit* · one compact set for all supports · all orders ℓ

**HWZ (§2.6, Theorem 2.55, p. 56, and the corollary on p. 57).** Let $\varphi_v$, $v\in V\subset\mathbb R^N$ open, be a smooth family of diffeomorphisms of the closed disc $D$ with compact supports in the interior. Then $(v,u)\mapsto u\circ\varphi_v$ is sc-smooth on $V\oplus E$, $E_m=H^{3+m}(D,\mathbb R^n)$. A corollary treats smooth families of embeddings between pieces of Riemann surfaces and the restriction to a compact part.

**Proved in Lean.** The theorem is proved for $E_m=H^{\ell+m}(D,\mathbb R^n)$ with any $\ell$ and $n$, for a family which is jointly smooth and for which one compact subset of the interior contains the supports of all $\varphi_v$, $v\in V$. The corollary is used as a local statement: if $F(x)$ is a family of maps, sc-smooth near $(x_0,z_1)$, and $G(\theta,\cdot)$ a smooth family of local diffeomorphisms of the plane with $G(\theta(x_0),z_0)=z_1$, $\theta$ sc-smooth, then $F(x)\circ G(\theta(x),\cdot)$ is sc-smooth near $(x_0,z_0)$.

- `GWMemoir.Reparam255Disc.memoir_theorem_2_55_disc` — GWMemoir/Reparam255Disc.lean, line 295
- `GWMemoir.Reparam255Disc.rpD_DiscFamily` — GWMemoir/Reparam255Disc.lean, line 117
- `GWMemoir.General.ScAt.comp` — GWMemoir/General/TransitionLocal.lean, line 566

*What differs.*
- A common compact set for the supports is a hypothesis; locally in $v$ it is no loss if the supports vary in a compact set of the interior.

### V2.31. Theorem 2.57: composition with embeddings of the necks

*narrower* · normal form is a hypothesis · near the parameters a = 0

**HWZ (§2.6, Theorem 2.57, p. 58).** Let $b(a,v)$ be smooth with $b(0,v)=0$, and let $\varphi_{(a,v)}:Z_a(-h)\to Z'_{b(a,v)}$ be, for large $h$, a core-smooth family of holomorphic embeddings whose images contain a sub-cylinder $Z'_b(-H)$. Let $\eta=\Phi(a,v,\xi)$ be the solution of $\oplus_a\eta=\oplus'_b(\xi)\circ\varphi_{(a,v)}$, $\ominus_a\eta=0$. Then $\Phi$ is sc-smooth.

**Proved in Lean.** For data as in the memoir, written in cylinder coordinates, for the exponential profile, $\delta_0>0$: suppose in addition that near every $(0,v_0)$ and for every $\Delta>1$ the maps have the normal form (5.4)–(5.5) of the appendix, $\mathrm{id}+d^\pm(a,v)+r^\pm(a,v,\cdot)$, with invertible derivative at $(0,v_0)$ on the closed half-cylinders. Then $\Phi$ is sc-smooth on $O\oplus E$ for some open $O$ containing all $(0,v)$. The same for $h>0$ and for one family restricted to $Z_a(-h)$. The full statement is only written down as a proposition.

- `GWMemoir.Neck.Trans257.memoir_theorem_2_57_germ_det` — GWMemoir/Glue257Germ.lean, line 382
- `GWMemoir.Neck.Trans257.glue257_DetGerm` — GWMemoir/Glue257Germ.lean, line 201
- `GWMemoir.Neck.Trans257.memoir_theorem_2_57_h_germ` — GWMemoir/Germ257Thm.lean, line 367
- `GWMemoir.Neck.Trans257.memoir_theorem_2_57_family_det` — GWMemoir/Glue257HFam.lean, line 189
- `GWMemoir.Neck.Trans257.MemoirTheorem257` — GWMemoir/Trans257Data.lean, line 179
- `GWMemoir.General.NeckFactorAt.exists_polar` — GWMemoir/General/TransitionNeckFactor.lean, line 222

*What differs.*
- The normal form is a hypothesis of the theorem, not derived from the data (1)–(3); the conclusion holds near $\{0\}\times V$.
- For the isomorphisms which occur in Theorem 3.13 and in the construction of the bundle, the normal form is proved (`NeckFactorAt.exists_polar`), and the sc-smoothness follows from Theorem 5.1. The proof of Theorem 1.12 therefore does not use this row as a hypothesis.

### V2.32. Proposition 2.59: limits of embeddings of necks

*hypotheses explicit* · limit near the boundary is an embedding · nonzero gluing parameters

**HWZ (§2.6, Proposition 2.59, p. 58).** Let $a_k,a'_k\to 0$ and let $\varphi_k:Z_{a_k}\to Z'_{a'_k}$ be holomorphic embeddings which converge in $C^\infty$ near the two boundary circles, as maps into the discs. Then they converge in $C^\infty$, in finite distance to the boundaries, to holomorphic embeddings $\varphi^\pm$ of the discs which send nodal points to nodal points. If $\xi_k\to(\xi^+,\xi^-)$ on level $0$ and $\eta_k$ solves $\oplus_{a_k}\eta_k=\oplus_{a'_k}(\xi_k)\circ\varphi_k$, $\ominus_{a_k}\eta_k=0$, then $\eta_k\to(\xi^+\circ\varphi^+,\xi^-\circ\varphi^-)$ on level $0$.

**Proved in Lean.** Exponential profile, $\delta_0>0$; all $a_k$ and $a'_k$ are nonzero, of absolute value below $\frac12$, and $a_k\to 0$. The embeddings converge near the two boundary circles in the coordinates of the cylinder, with limits which are embeddings there. Then all derivatives converge uniformly on strips of finite width from each end to those of holomorphic embeddings of the half-cylinders; for $\xi_k\to\xi_0$ on level $0$ the equations have solutions $\eta_k$ for large $k$, the limit equation has a solution $\eta_0$, and $\eta_k\to\eta_0$ on level $0$.

- `GWMemoir.General.NeckSequence.proposition_2_59` — GWMemoir/General/NeckConvergence.lean, line 518
- `GWMemoir.General.NeckSequence` — GWMemoir/General/NeckConvergence.lean, line 82
- `GWMemoir.General.NeckSequence.length_bdd` — GWMemoir/General/NeckConvergence.lean, line 118
- `GWMemoir.General.drifting_translations` — GWMemoir/General/NeckConvergence.lean, line 555

*What differs.*
- With convergence near the boundary only as maps into the discs, the statement does not hold as we read it: embeddings $w\mapsto e^{-2\pi k}w$ converge to a constant. The hypothesis on the limit excludes this.
- That $a'_k\to 0$ need not be assumed: the lengths of the two cylinders differ by a bounded amount.

## Chapter 3

*Good data, good uniformizing families, the polyfold structure and the bundle*

### V3.1. Definition 3.1: stabilizations

*restated* · (3) read on the components

**HWZ (§3.1, Definition 3.1, pp. 61–62).** A stabilization of a stable map $\alpha=(S,j,M,D,u)$ is a finite set $\Sigma\subset S$ such that (1) $\Sigma$ is disjoint from $M\cup|D|$; (2) automorphisms of $\alpha$ map $\Sigma$ onto itself; (3) $(S,j,M\cup\Sigma,D)$, with $M\cup\Sigma$ un-ordered, is stable; (4) points of $\Sigma$ with the same image under $u$ lie in one orbit of the automorphism group; (5) $u(\Sigma)$ is disjoint from $u(|D|\cup M)$; (6) at $z\in\Sigma$ the map $Tu(z)$ is injective and $u^*\omega$ is non-degenerate and defines the orientation of $j$.

**Proved in Lean.** `IsStabilization α A` has the clauses (1), (2), (4), (5), (6) for a finite set $A\subset S$, and clause (3) in the form: no component of $S$ is unstable for the special points $M\cup A\cup|D|$. By V1.3 this is the same as a finite group of automorphisms.

- `GWMemoir.General.IsStabilization` — GWMemoir/General/Stabilization.lean, line 150
- `GWMemoir.General.IsPartialStabilization` — GWMemoir/General/Stabilization.lean, line 134
- `GWMemoir.General.isStable_iff_hasStableComponents` — GWMemoir/General/DomainFamilyStableComponents.lean, line 279

### V3.2. Lemma 3.2: stabilizations exist; the groups $G\subset G^*$

*as in the memoir*

**HWZ (§3.1, Lemma 3.2, p. 62).** Every stable map has a stabilization. If $G$ is the automorphism group of $\alpha$ and $G^*$ the one of the stable noded surface $(S,j,M\cup\Sigma,D)$, then $G$ is a subgroup of $G^*$, and both groups are finite.

**Proved in Lean.** Every stable map of class $(k,\delta)$, $k\ge 3$, into a Hausdorff symplectic manifold has a stabilization. For a stabilization the map $G\to G^*$ is injective, and $G^*$ is finite.

- `GWMemoir.General.exists_isStabilization` — GWMemoir/General/FiniteAutStableMap.lean, line 47
- `GWMemoir.General.finite_stableMap_automorphisms` — GWMemoir/General/FiniteAutStableMap.lean, line 38
- `GWMemoir.General.IsPartialStabilization.toMarkedAut_injective` — GWMemoir/General/Stabilization.lean, line 197
- `GWMemoir.General.IsStabilization.finite_markedAut` — GWMemoir/General/Stabilization.lean, line 203

*What differs.*
- It is proved first that the automorphism group of a stable map is finite; no compactness of $Q$ is needed.

### V3.3. Propositions 3.3 and 3.5: isomorphisms near the centre

*restated* · radii in place of $h$ and $H$

**HWZ (§3.1, Propositions 3.3, 3.5, pp. 64–65).** Let $h>0$. There are a $G^*$-invariant neighbourhood of $(0,0)$ in the parameters $(a,v)$ and a $C^0$-neighbourhood of $u$ such that every isomorphism between two glued stable maps from them sends $Z_a^{\{x,y\}}(-h)$ into the full neck $Z_b^{\{g(x),g(y)\}}$ and $D_z(-h)$ into $D_{g(z)}$, for some $g\in G$. Moreover, for given $h$ there is $H$ such that $D_z(-H)$ is sent into $D_{g(z)}(-h)$ and $Z_a^{\{x,y\}}(-H)$ into $Z_b^{\{g(x),g(y)\}}(-h)$.

**Proved in Lean.** Let discs and charts as in Definition 3.6 (1)–(4), (6), (7) be given at $\alpha$. For radii $s<r$ and $\rho<1$ and for all pairs of triples (gluing parameter, complex structure, continuous map) near $(0,j,u)$, every isomorphism of the glued surfaces with maps sends the part $\{|\kappa_z|\le s\}$ of $D_z$ into $D_{g(z)}$ and the neck of radius $\rho$ at $x$ into the neck at $g(x)$, for some automorphism $g$ of $\alpha$. For given $s',\rho'>0$ there are $s,\rho>0$ such that the discs $\{|\kappa_z|\le s\}$ go into $\{|\kappa_{g(z)}|\le s'\}$ and the necks of radius $\rho$ into those of radius $\rho'$.

- `GWMemoir.General.GoodDiscs.proposition_3_3` — GWMemoir/General/IsomorphismsNearCentre.lean, line 408
- `GWMemoir.General.GoodDiscs.proposition_3_5` — GWMemoir/General/IsomorphismsNearCentre.lean, line 439
- `GWMemoir.General.GoodDiscs` — GWMemoir/General/GoodDiscs.lean, line 229

*What differs.*
- The neighbourhood is a neighbourhood of $(0,j,u)$ in the space of gluing parameters, complex structures and continuous maps. That it can be taken $G^*$-invariant is not part of the statement.
- Smaller radii take the place of the shortened necks $Z(-h)$ and discs $D(-h)$.

### V3.4. Lemma 3.4: limits of isomorphisms

*restated* · $C^0$ convergence, ultrafilters

**HWZ (§3.1, Lemma 3.4, p. 64).** Let $(a_k,v_k)\to 0$, $(b_k,w_k)\to 0$, and let continuous maps $u_k$, $u'_k$ converge to $u$ in $C^0$. Isomorphisms between the glued stable maps have a subsequence which converges in $C^\infty_{loc}$ off the nodal points to an automorphism of $\alpha$.

**Proved in Lean.** Isomorphisms $\Phi_n$ between glued surfaces with maps, whose data converge to $(0,j,u)$ along an ultrafilter, have a limit along it: there is an automorphism $g$ of $(S,j,M,D,u)$ such that $\Phi_n\to g$ uniformly near every point which is not nodal, and small necks are sent into small necks. For two good uniformizing families and parameters $q_n\to q$, $q'_n\to q'$, isomorphisms $\alpha_{q_n}\to\alpha'_{q'_n}$ have a limit isomorphism $\alpha_q\to\alpha'_{q'}$ in the same sense.

- `GWMemoir.General.exists_limit_aut_of_near` — GWMemoir/General/IsomorphismsNearCentre.lean, line 178
- `GWMemoir.General.GoodData.exists_limit_iso_fam` — GWMemoir/General/GoodFamilyIsomorphisms.lean, line 179
- `GWMemoir.General.GoodData.exists_limit_aut` — GWMemoir/General/GoodFamilyIsomorphisms.lean, line 204

*What differs.*
- The convergence is locally uniform and along an ultrafilter in place of a subsequence. Convergence of the derivatives is not part of the statement.
- The second form, at arbitrary parameters of two families, is used for Theorem 3.22.

### V3.5. Definition 3.6: good data, as used in the construction

*narrower* · $u$ smooth also at the nodes · local addition in place of $\exp$ · (9), (10) in a second structure

**HWZ (§3.1, Definition 3.6, pp. 65–66).** Good data centred at $\alpha=(S,j,M,D,u)$ consist of: (1) a stabilization $\Sigma$, a good uniformizing family $(a,v)\mapsto(S_a,j(a,v),(M\cup\Sigma)_a,D_a)$ with small disk structure, and mutually disjoint discs, whose union is $G^*$-invariant; (2) charts $\psi_w$ of $Q$ onto $\mathbb R^{2n}$ around the points of $u(|D|\cup\Sigma)$ with $u(D_z)\subset R_1$; (3) a metric which is flat over $R_4(w)$, with an exponential map on a neighbourhood $\tilde{\mathcal O}$ of the zero section; (4) submanifolds $M_w$ of codimension two, linear in $\psi_w$, transversal to $u$ at $\Sigma$; (5) an open $G$-invariant set $U$ of sections in $H_c^{3,\delta_0}(S,u^*TQ)$ with values in $\tilde{\mathcal O}$; (6) concentric subdiscs $SD_z$; (7), (8) $u$ and $\exp_u(\eta)$, $\eta\in U$, embed $D_z$ transversally to $M_{u(z)}$ and meet it in one point; (9), (10) isomorphisms between members map $SD_z$ into $D_{g(z)}$, and are canonical, $\varphi=g_a$, if they preserve $M\cup\Sigma$.

**Proved in Lean.** `GoodDiscs` and `GoodData` have the clauses (1)–(8), for a map $u$ of class $C^\infty$ on all of $S$. In place of the exponential map there is a local addition $L$, which is the addition in the chart $\psi_w$ over $R_4(w)$. The clauses (9) and (10) belong to `UniformizingDomain`: an open $G$-invariant neighbourhood $O$ of $0$ in the parameter set such that every isomorphism between members of the family over $O$ is $g_a$ for some $g\in G$, with $q'=g*q$.

- `GWMemoir.General.GoodData` — GWMemoir/General/GoodData.lean, line 95
- `GWMemoir.General.GoodDiscs` — GWMemoir/General/GoodDiscs.lean, line 229
- `GWMemoir.General.TargetCharts` — GWMemoir/General/TargetCharts.lean, line 64
- `GWMemoir.General.GoodData.UniformizingDomain` — GWMemoir/General/GoodUniformizer.lean, line 67

*What differs.*
- The centre $u$ is smooth at the nodal points as well; the memoir asks for class $(m+3,\delta_m)$ for all $m$.
- The local addition need not be the exponential map of the metric in the data. The case of an exponential map is compared in V3.6.
- The discs around $\Sigma$ are mapped to each other by those $g\in G^*$ which map their centres into $\Sigma$; a $G^*$-invariant union does not exist for every $\Sigma$ as we read it, and invariance under $G$ is what the proofs use.
- A few conditions of smallness are added, for example that maps $C^1$-close to $u$ on $D_z$ also satisfy (8).

### V3.6. Definitions 3.6, 3.9 with the exponential map of a metric

*narrower* · $\exp$ is given, its existence not proved · over a smaller neighbourhood

**HWZ (§3.1, Definitions 3.6, 3.9, pp. 65–68).** The good data of Definition 3.6 with the exponential map of a Riemannian metric $g$, and the family $(a,v,\eta)\mapsto(S_a,j(a,v),M_a,D_a,\oplus_a\exp_u(\eta))$ which they define.

**Proved in Lean.** `MemoirData` has the clauses (1)–(10) with the exponential map of $g$, described by the geodesic equation (`IsExpOf`). Let such data be given at a stable map with $u$ of class $C^\infty$ on $S$, $Q$ closed. Then there are good data in the sense of V3.5 and an open neighbourhood $N$ of $0$ in the parameter set of the memoir with a homeomorphism from one of our parameter sets onto the part in $N$, such that the noded surfaces and the maps are equal, $a$ and $\eta$ are unchanged, $v$ changes by a linear isomorphism with the same $j(v)$, and the action of $G$ is respected. The family over $N$ is one of the uniformizers of the construction.

- `GWMemoir.General.MemoirData.exists_goodUniformizer` — GWMemoir/General/MemoirCharts.lean, line 904
- `GWMemoir.General.MemoirData` — GWMemoir/General/MemoirChartData.lean, line 701
- `GWMemoir.General.MemoirDiscs` — GWMemoir/General/MemoirChartData.lean, line 597
- `GWMemoir.General.IsExpOf` — GWMemoir/General/MemoirChartData.lean, line 244
- `GWMemoir.General.IsShrinking.secIso` — GWMemoir/General/MemoirCharts.lean, line 678

*What differs.*
- That a metric has an exponential map with these properties is not proved; it is part of the data.
- The centre is smooth at the nodal points, and the coordinates of the discs at the nodal points extend beyond the closed discs.
- It is not proved that the families of this kind alone cover the space of stable maps.

### V3.7. Proposition 3.7: good data exist

*narrower* · at smooth centres only

**HWZ (§3.1, Proposition 3.7, p. 66).** For every $[\alpha]\in Z$ there are good data centred at a stable map which represents $[\alpha]$.

**Proved in Lean.** Let $\alpha$ be a stable map of class $(3,\delta_0)$ into a closed manifold with $u$ of class $C^\infty$ on $S$. Data with the clauses (1)–(4), (6), (7) can be completed to good data with (5) and (8) (`exists_goodData`), and the clauses (9) and (10) hold on a neighbourhood of $0$ (`nonempty_uniformizingDomain`). For an arbitrary $\alpha$ good data exist at a smooth map near $u$, see V3.8.

- `GWMemoir.General.GoodDiscs.exists_goodData` — GWMemoir/General/GoodData.lean, line 217
- `GWMemoir.General.GoodData.nonempty_uniformizingDomain` — GWMemoir/General/GoodUniformizer.lean, line 75
- `GWMemoir.General.exists_goodData_near` — GWMemoir/General/GoodDataNear.lean, line 211

*What differs.*
- Good data at a stable map which is only of class $(3,\delta_0)$ are not defined here. Every class is reached by a family with a smooth centre (V3.10), which is what the construction uses.

### V3.8. Theorem 3.8: good data at a smooth map

*hypotheses explicit* · $\eta$ short in the metric · local addition in place of $\exp$

**HWZ (§3.1, Theorem 3.8, p. 67).** For every stable map $\alpha=(S,j,M,D,u)$ which represents an element of $Z$ there are good data centred at a smooth stable map $\alpha'=(S,j,M,D,u')$ with $u=\exp_{u'}(\eta)$, where $\eta\in U$ is arbitrarily small. The maps $\alpha$ and $\alpha'$ have the same automorphism group.

**Proved in Lean.** Let $\alpha$ be a stable map of class $(3,\delta_0)$ into a closed manifold and $A$ a stabilization of $\alpha$. There are a map $v$ and good data centred at $(S,j,M,D,v)$ with the stabilization $A$, and a $G$-invariant element of $U$ whose section $\eta$ satisfies $u=\exp_v(\eta)$ and $\eta(z)\in H_{v(z)}$ for $z\in A$. An automorphism of $(S,j,M,D)$ preserves $v$ if and only if it preserves $u$. All sections in $U$ may be taken shorter than a radius given in advance for the metric and the local addition. The hypothesis `Theorem_2_13` is proved in the project (`theorem_2_13`).

- `GWMemoir.General.exists_goodData_near` — GWMemoir/General/GoodDataNear.lean, line 211
- `GWMemoir.General.exists_goodData_near_short` — GWMemoir/General/GoodDataWithinRadius.lean, line 126
- `GWMemoir.General.exists_smooth_stableMap` — GWMemoir/General/SmoothCentre.lean, line 342
- `GWMemoir.General.theorem_2_13` — GWMemoir/General/DomainFamilyUniformizing.lean, line 42

*What differs.*
- The smallness of $\eta$ is stated for its length in the metric. Smallness in $H^{3,\delta_0}_c$ is stated in `exists_smooth_stableMap`.
- The section $\eta$ is invariant and satisfies the linear constraints; the memoir obtains this in the proof of Proposition 3.10.

### V3.9. The parameter set (3.1) and Definition 3.9: good uniformizing families

*hypotheses explicit* · bound on the gluing parameter

**HWZ (§3.1, (3.1) and Definition 3.9, p. 68).** Given smooth good data, let $E_u$ be the sc-Banach space of the sections $\eta\in H_c^{3,\delta_0}(S,u^*TQ)$ with $\eta(z)\in H_{u(z)}$, $z\in\Sigma$, and let $O$ be the set of $(a,v,\eta)$ in the splicing core, $\pi_a\eta=\eta$, with $(a,v)\in O$ and $\eta\in U\cap E_u$. The good uniformizing family is $(a,v,\eta)\mapsto\alpha_{(a,v,\eta)}=(S_a,j(a,v),M_a,D_a,\oplus_a\exp_u(\eta))$.

**Proved in Lean.** `params` is the set of triples with $(a,v)$ in the parameter set of the domains, $|a|$ smaller than a radius given by the data, $\eta\in U$ with the linear constraints, and $\pi_a\eta=\eta$. For such $q$ the member `fam q` is a stable map of class $(3,\delta_0)$ on $(S_a,j(a,v),M_a,D_a)$, and its map is $\exp$ applied to $\oplus_a\eta$ along $\oplus_a u$.

- `GWMemoir.General.GoodData.fam` — GWMemoir/General/GoodFamily.lean, line 102
- `GWMemoir.General.GoodData.params` — GWMemoir/General/GoodParameters.lean, line 154
- `GWMemoir.General.GoodData.mem_params_iff` — GWMemoir/General/GoodParameters.lean, line 159
- `GWMemoir.General.GoodData.fam_u_eq` — GWMemoir/General/GoodFamily.lean, line 113

*What differs.*
- A bound on $|a|$ is added, so that the necks are long.
- In the flat region of the charts, $\oplus_a\exp_u(\eta)$ and $\exp_{\oplus_a u}(\oplus_a\eta)$ are the same map.

### V3.10. Proposition 3.10: every class is in a good family

*as in the memoir*

**HWZ (§3.1, Proposition 3.10, p. 69).** Every element of $Z$ is represented by a member $\alpha_{(a,v,\eta)}$ of a good uniformizing family.

**Proved in Lean.** Let $Q$ be closed and $0<\delta_0<\delta_1<\dots<2\pi$. Every stable map of class $(3,\delta_0)$, for every number of marked points and every genus, is isomorphic to a member of a good uniformizing family over a uniformizing domain whose sections are within the radius on which the local addition embeds the fibres. In terms of the construction: every class has a uniformizer. The hypothesis `Theorem_2_13` of the first form is proved in the project, and `gwPolyfoldData` has no such hypothesis.

- `GWMemoir.General.inGoodFamily_all` — GWMemoir/General/GenusFamily.lean, line 84
- `GWMemoir.General.hasClassUniformizers_all` — GWMemoir/General/GenusFamily.lean, line 91
- `GWMemoir.General.InGoodFamily` — GWMemoir/General/GoodUniformizer.lean, line 260
- `GWMemoir.General.goodUniformizers` — GWMemoir/General/GoodUniformizer.lean, line 253
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53

### V3.11. Definition 3.11 and Proposition 3.12: the action of $G$

*hypotheses explicit* · on a neighbourhood of the centre

**HWZ (§3.1, Definition 3.11, Proposition 3.12, p. 69).** The group $G$ acts on $O$ by $g*(a,v,\eta)=(g*(a,v),\eta\circ g^{-1})$, by sc-diffeomorphisms. If $\varphi:\alpha_q\to\alpha_{q'}$ is an isomorphism between members of a good uniformizing family, then there is $g\in G$ with $q'=g*q$ and $\varphi=g_a$, the canonical isomorphism.

**Proved in Lean.** `act` is this action; it is sc-smooth. If $q'=g*q$, then `famIso` is the canonical isomorphism $\alpha_q\to\alpha_{q'}$. There is an open $G$-invariant neighbourhood of $0$ in the parameter set such that for $q$, $q'$ in it every isomorphism $\alpha_q\to\alpha_{q'}$ is the canonical one of some $g\in G$ with $q'=g*q$. Over such a neighbourhood the functor from $G\ltimes O$ to the category of stable maps is injective on objects, full and faithful.

- `GWMemoir.General.GoodData.exists_open_full` — GWMemoir/General/GoodFamilyFull.lean, line 261
- `GWMemoir.General.GoodData.act` — GWMemoir/General/GoodParameters.lean, line 254
- `GWMemoir.General.GoodData.isScSmooth_act` — GWMemoir/General/GoodParameters.lean, line 334
- `GWMemoir.General.GoodData.famIso` — GWMemoir/General/GoodFamily.lean, line 149
- `GWMemoir.General.GoodData.uniformizer` — GWMemoir/General/GoodUniformizer.lean, line 194

*What differs.*
- The memoir has this property by the clauses (9), (10) of the definition of good data. Here the domain $O$ is made smaller, and the property is the condition in `UniformizingDomain`.

### V3.12. Theorem 3.13: transitions between good families

*restated* · a stronger notion of core-smooth

**HWZ (§3.1, Theorem 3.13, p. 70).** Let two good uniformizing families over $O$ and $O'$ be given, and an isomorphism $\varphi_0:\alpha_{q_0}\to\alpha'_{q'_0}$. There is a unique germ of sc-diffeomorphisms $f:(O,q_0)\to(O',q'_0)$ with a core-smooth germ of isomorphisms $\varphi_q:\alpha_q\to\alpha'_{f(q)}$ with $\varphi_{q_0}=\varphi_0$.

**Proved in Lean.** For any two good uniformizing families and every isomorphism $h$ from a member of the first to a member of the second there are an open neighbourhood $V$ of its source and a family $\Phi(q)$, $q\in V$, of isomorphisms $\alpha_q\to\alpha'_{f(q)}$ with $\Phi(q_0)=h$, such that $f$ is an sc-diffeomorphism onto an open set and $\Phi$ is core-smooth. Two such families agree near $q_0$. Core-smooth families are closed under composition, inversion and the group actions. The hypothesis `Theorem_2_19` of `thm313_good` is proved in the project (`theorem_2_19`).

- `GWMemoir.General.thm313_good` — GWMemoir/General/CoreSmoothExistence.lean, line 233
- `GWMemoir.Thm313` — GWMemoir/Reductions.lean, line 77
- `GWMemoir.General.goodCS` — GWMemoir/General/CoreSmoothGerms.lean, line 207
- `GWMemoir.General.transGerm_unique` — GWMemoir/General/CoreSmoothUniqueness.lean, line 194
- `GWMemoir.General.csClosed_good` — GWMemoir/General/CoreSmoothGermsClosed.lean, line 452
- `GWMemoir.General.theorem_2_19` — GWMemoir/General/DomainFamilyPksUnique.lean, line 178

*What differs.*
- Core-smooth means here that the isomorphisms and their inverses are smooth families in finitely many sc-smooth parameters, also on the necks. So the existence says more. The uniqueness is stated among families with this property.

### V3.13. Lemmas 3.14–3.16: the parameters $(a',v')(q)$

*restated* · one structure for three lemmas

**HWZ (§3.1, Lemmas 3.14–3.16, pp. 70–72).** In the situation of Theorem 3.13, for $q$ near $q_0$ there are unique points near $\varphi_0^{-1}(\Sigma')$ at which the glued map meets the submanifolds of the second family, and they depend sc-smoothly on $q$. The surface with these points added is a stable surface near a member of the second family of domains, so there are sc-smooth parameters $(a',v')(q)$ and a core-smooth family of isomorphisms of the domains which extends $\varphi_0$.

**Proved in Lean.** `ScAt.exists_zero`: a transversal zero of an sc-smooth family of maps from $\mathbb C$ to a finite-dimensional space continues to a unique sc-smooth family of zeros. `exists_domainTransition`: if the family of domains of the second good data has the universal property of Chapter 2 (this is proved), then near $q_0$ there are finitely many sc-smooth coordinates $\theta(q)$, which contain the intersection points with the submanifolds and determine them uniquely, and a smooth family $w\mapsto(\mu(w),f_w)$ of isomorphisms onto the surfaces with parameters $(a',v')=\mu(\theta(q))$, which starts at $\varphi_0$.

- `GWMemoir.General.GoodData.exists_domainTransition` — GWMemoir/General/TransitionDomain.lean, line 227
- `GWMemoir.General.DomainTransition` — GWMemoir/General/TransitionDomain.lean, line 137
- `GWMemoir.General.ScAt.exists_zero` — GWMemoir/General/TransitionZeros.lean, line 132
- `GWMemoir.General.exists_markedGerm` — GWMemoir/General/TransitionDomain.lean, line 50

*What differs.*
- The three lemmas are the existence of the structure `DomainTransition`, whose fields are the properties used later.

### V3.14. Lemma 3.17: the section $\eta'(q)$

*restated* · defined on an open set of the sc-space

**HWZ (§3.1, Lemma 3.17, p. 72).** For $q=(a,v,\eta)$ near $q_0$ there is a unique section $\eta'(q)$ near $\eta'_0$ in the splicing core with $\oplus_{a'}\exp_{u'}(\eta'(q))\circ\varphi_q=\oplus_a\exp_u(\eta)$. It satisfies the linear constraints, and $q\mapsto\eta'(q)$ is sc-smooth.

**Proved in Lean.** Let the data of V3.13 be given, and let the sections of the second good data be within the radius of the local addition. There are an open neighbourhood $N$ of $q_0$ in the sc-Banach space of all $(a,v,\eta)$ and an sc-smooth map $F$ on $N$ with $F(q_0)=q'_0$ such that for parameters $q\in N$ the value $F(q)=(a',v',\eta')$ lies in the parameter set of the second family, $(a',v')$ is the one of V3.13, and the isomorphism $f_{\theta(q)}$ carries $\oplus_a\exp_u(\eta)$ to $\oplus_{a'}\exp_{u'}(\eta')$.

- `GWMemoir.General.DomainTransition.exists_transitionMap` — GWMemoir/General/TransitionParameterMap.lean, line 191
- `GWMemoir.General.DomainTransition` — GWMemoir/General/TransitionDomain.lean, line 137
- `GWMemoir.General.transGerm_unique` — GWMemoir/General/CoreSmoothUniqueness.lean, line 194

*What differs.*
- That $\eta'(q)$ is unique is not in this statement; it is contained in the uniqueness of the transitions, `transGerm_unique`.
- The linear constraints on $\eta'$ are part of the condition that $F(q)$ lies in the parameter set.

### V3.15. §3.2: the morphism sets $\mathbf M(\mathcal G,\mathcal G')$

*restated* · by the general theory of the book

**HWZ (§3.2, Lemma 3.18, Propositions 3.19–3.21, pp. 74–77).** For two good uniformizing families let $\mathbf M$ be the set of triples $(q,\varphi,q')$ with an isomorphism $\varphi:\alpha_q\to\alpha'_{q'}$. The germs of Theorem 3.13 give a basis of a topology, which is Hausdorff (3.18). With it $\mathbf M$ is an M-polyfold and the source and target maps are local sc-diffeomorphisms (3.19). The unit and inversion maps (3.20) and the multiplication on the fibred product (3.21) are sc-smooth.

**Proved in Lean.** From the core-smooth germs of V3.12 one gets transition data for the good uniformizing families, that is, a choice of germs with the properties of the book on polyfolds (`PolyfoldData.T`). For every category with such data the library `Polyfold` has the topology on the sets of triples, that it is Hausdorff, the M-polyfold structure (`TransitionData.transPolyfold` in `Chapter19/PolyfoldStructure`), and the structure maps of the resulting groupoid. These statements are applied to the category of stable maps; they are not repeated for it.

- `GWMemoir.General.PolyfoldData.T` — GWMemoir/General/TopologyPolyfold.lean, line 118
- `GWMemoir.General.PolyfoldData.T_germ` — GWMemoir/General/TopologyPolyfold.lean, line 122
- `GWMemoir.General.csClosed_good` — GWMemoir/General/CoreSmoothGermsClosed.lean, line 452
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53

*What differs.*
- The memoir proves the four statements for stable maps. Here they are instances of theorems on categories with uniformizers, for which the good families are shown to satisfy the hypotheses.

### V3.16. Theorem 3.22: the compactness property

*as in the memoir*

**HWZ (§3.3, Theorem 3.22, p. 78).** Every point $q$ of a good uniformizing family $\mathcal G$ over $O$ has an open neighbourhood $U^{\mathcal G}(q)$ with the following property. For every good uniformizing family $\mathcal G'$ and every sequence $\Phi_k\in\mathbf M(\mathcal G,\mathcal G')$ with $s(\Phi_k)\in U^{\mathcal G}(q)$ and $t(\Phi_k)$ convergent in $O'$, a subsequence of $\Phi_k$ converges in $\mathbf M(\mathcal G,\mathcal G')$.

**Proved in Lean.** The same statement, for the good uniformizing families of the construction and the topology on $\mathbf M$ given by the transition data. In the part on objects: for $q_k\in V$, $q'_k\to q'$ and $\alpha_{q_k}\cong\alpha'_{q'_k}$, a subsequence of $q_k$ converges to a point $q$ with $\alpha_q\cong\alpha'_{q'}$.

- `GWMemoir.General.PolyfoldData.theorem_3_22` — GWMemoir/General/TopologyPolyfold.lean, line 127
- `GWMemoir.Theorem_3_22` — GWMemoir/Skeleton.lean, line 322
- `GWMemoir.General.objectsConverge_goodUniformizers` — GWMemoir/General/TopologyClosure.lean, line 413
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53

*What differs.*
- The proof does not use metrics on the surfaces $S_a$; it uses V3.4 and the description of the morphisms by germs.

### V3.17. Definition 3.26 and Lemma 3.28: the topology on $Z$

*as in the memoir*

**HWZ (§3.4, Definition 3.26, Lemma 3.28, p. 83).** A subset $W$ of $Z$ belongs to $\mathcal T$ if for every $z\in W$ there are a good uniformizing family and a parameter $q$ with $[\alpha_q]=z$, and an open neighbourhood $V$ of $q$ in $O$, such that $[\alpha_p]\in W$ for all $p\in V$. The collection $\mathcal T$ is a topology on $Z$.

**Proved in Lean.** `orbitTop` is the collection of the sets with this property, as a topology on the orbit space of the category of stable maps. That it is one uses that every class has a uniformizer and the transitions of V3.12. It is the natural topology of the book for any choice of transition data.

- `GWMemoir.General.orbitTop` — GWMemoir/General/TopologyFromTransitions.lean, line 85
- `GWMemoir.General.natTop_eq_orbitTop` — GWMemoir/General/TopologyFromTransitions.lean, line 93
- `GWMemoir.General.goodUniformizers` — GWMemoir/General/GoodUniformizer.lean, line 253

### V3.18. Theorem 3.27 with Lemmas 3.29–3.31 and 3.34: properties of $\mathcal T$

*narrower* · dense sequence not stated · un-noded part stated in the charts

**HWZ (§3.4, Theorem 3.27, pp. 83–88).** The topology $\mathcal T$ on $Z$ is second countable, paracompact, Hausdorff, completely regular and metrizable. The set of un-noded elements is open and dense, and there is a sequence of smooth un-noded elements which is dense; so $Z$ is separable. The lemmas give countable neighbourhood bases (3.29), Hausdorff (3.30), completely regular (3.31) and second countable (3.34).

**Proved in Lean.** For a closed manifold $Q$ of positive dimension and weights $0<\delta_0<\delta_1<\dots<2\pi$ the topology on $Z$ is metrizable and second countable. For every covering by lifted families the parameters whose surface has no nodes are an open set in the model of $Z_{A,g,m}$, and every point has arbitrarily small neighbourhoods in which this set is connected and not empty. In particular the set is dense.

- `GWMemoir.General.PolyfoldData.metrizable` — GWMemoir/General/TopologyPolyfold.lean, line 114
- `GWMemoir.General.PolyfoldData.secondCountable` — GWMemoir/General/TopologyPolyfold.lean, line 107
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53
- `GWMemoir.General.isThin_typeSmoothPart` — GWMemoir/General/Theorem112Orientation.lean, line 54

*What differs.*
- That the un-noded part is open and dense is stated for the parameters in the charts, not for the subset of $Z$. There it says more: the noded part does not separate locally.
- A dense sequence of smooth un-noded elements is not stated. Separability follows from second countability.
- The other properties follow from metrizability. The order of the proof differs: first metrizable, by V3.16, then the rest.

### V3.19. Lemmas 3.32–3.34: countably many types

*restated* · countable covering by families

**HWZ (§3.4, Lemmas 3.32–3.34, pp. 87–88).** For every type $d$ of domains let $Z_d$ be the set of the classes with domain of this type. The map $\Phi_d:\mathcal J_d\times\mathcal H_d\to Z_d$ from pairs of a complex structure and a map is continuous, open and surjective (3.32), $Z_d$ is second countable (3.33), and there are countably many types, so $\mathcal T$ is second countable (3.34).

**Proved in Lean.** `countableStrata`: countably many deformations $v\mapsto(S,j(v),M,D)$ contain all stable noded surfaces with finitely many labels, up to isomorphism (the hypothesis `Theorem_2_13` is proved). `exists_countable_unif_stratum`: for one such deformation and a separable space of maps, countably many good uniformizing families contain all stable maps over it which are described by its data. Together countably many families cover $Z$, and this gives the second countability.

- `GWMemoir.General.countableStrata` — GWMemoir/General/TopologyCountableTypes.lean, line 313
- `GWMemoir.General.exists_countable_unif_stratum` — GWMemoir/General/TopologyCountableCover.lean, line 304
- `GWMemoir.General.PolyfoldData.secondCountable` — GWMemoir/General/TopologyPolyfold.lean, line 107

*What differs.*
- The map $\Phi_d$ and its properties are not stated. The countable covering is obtained directly from the separability of the spaces of maps.

### V3.20. Theorems 3.35 and 3.36: the ep-groupoid and the polyfold $Z$

*restated* · any covering family · by the general theory of the book

**HWZ (§3.5, Theorems 3.35, 3.36, p. 90).** Choose a family of good uniformizing families whose images form a locally finite covering of $Z$, with suitably shrunken domains. The disjoint union $X$ of their parameter sets, with the disjoint union of the sets $\mathbf M(\mathcal G,\mathcal G')$ as morphisms, is an ep-groupoid (3.35). With the map $|p|:|X|\to Z$, $[q]\mapsto[\alpha_q]$, which is a homeomorphism, it is a polyfold structure on $Z$ (3.36).

**Proved in Lean.** For the uniformizer construction of the good uniformizing families the conditions of the book are proved: every class has a uniformizer, the transitions exist, are unique and closed under composition, the images satisfy the closure condition, countably many families cover, and the groups act faithfully on tangent spaces. Then every covering family of uniformizers has a model which is an ep-groupoid, its orbit space is homeomorphic to $Z$, and $Z$ has a polyfold class.

- `GWMemoir.General.PolyfoldData.polyfold` — GWMemoir/General/TopologyPolyfold.lean, line 155
- `GWMemoir.General.PolyfoldData` — GWMemoir/General/TopologyPolyfold.lean, line 86
- `GWMemoir.General.gwPolyfoldData` — GWMemoir/General/Theorem112Unconditional.lean, line 53
- `GWMemoir.General.stableMaps_polyfold_of_families` — GWMemoir/General/TopologyAssemblyFamilies.lean, line 76

*What differs.*
- The covering need not be locally finite, and no shrunken domains are chosen: V3.16 is used in the form that each point has a neighbourhood whose image has its closure in the image of the family.
- The construction of the ep-groupoid from uniformizers is a theorem of the library `Polyfold`.

### V3.21. Theorem 3.37 and Remark 3.38: independence of the choices

*as in the memoir* · weights fixed

**HWZ (§3.5, Theorem 3.37, Remark 3.38, p. 91).** For a fixed sequence $(\delta_m)$ and the exponential gluing profile, any two of the polyfold structures of Theorem 3.36 are equivalent, so $Z$ has a natural equivalence class of polyfold structures. By the remark it depends neither on the choices in the construction nor on the cut-off function $\beta$.

**Proved in Lean.** The construction contains the good uniformizing families for all choices, among them all cut-off functions $\beta$, all local additions and all metrics, and the polyfold class is the one of the whole construction. For $Z_{A,g,m}$: the polyfold classes of the base for two coverings by lifted families, also for two almost complex structures $J$, $J'$, are equal.

- `GWMemoir.General.gwBase_eq` — GWMemoir/General/IndependenceForms.lean, line 176
- `GWMemoir.General.goodUniformizers` — GWMemoir/General/GoodUniformizer.lean, line 253
- `GWMemoir.General.PolyfoldData.polyfold` — GWMemoir/General/TopologyPolyfold.lean, line 155

*What differs.*
- As in the memoir the sequence of weights is fixed. Nothing is stated about two sequences.

### V3.22. §3.6, (3.7)–(3.9): the lifted families

*narrower* · another family $\Gamma$

**HWZ (§3.6, pp. 91–94).** Let smooth good data at $(S,j,M,D,u)$ and a complex connection on $(TQ,J)$ be given, with parallel transport $\Gamma$ along the paths $t\mapsto\exp_p(tv)$. For $(a,v,\eta)\in O$ and $\xi$ in the fibre $\rho_a\xi=\xi$ of the hat splicing let $\delta(a,v)=\tfrac12(id-j(a,0)\circ j(a,v))$ and $\Xi(a,v,\eta,\xi)=\Gamma[\oplus_a\exp_u(\eta),\oplus_a u]\circ\hat\oplus_a(\xi)\circ\delta(a,v)$. The lifted family $(a,v,\eta,\xi)\mapsto(\alpha_{(a,v,\eta)},\Xi(a,v,\eta,\xi))$ is $G$-equivariant and is a bijection from the fibres onto the spaces of forms, for all bi-levels.

**Proved in Lean.** `liftForm` is the form $\Xi(a,v,\eta,\xi)$ of (3.9), where $\Gamma$ is the complex linear part $\tfrac12(T-JTJ)$ of the derivative of the local addition. If the sections are short for $J$, then over a parameter of level $n$ the map $\xi\mapsto\Xi$ is a linear bijection from the vectors of level $i\le n+1$ with $\rho_a\xi=\xi$ onto the anti-linear forms of class $(i+2,\delta_i)$ along $\alpha_q$. The group acts by strong bundle maps, and $\Xi(g*(q,\xi))\circ Tg_a=\Xi(q,\xi)$.

- `GWMemoir.General.GoodData.liftForm` — GWMemoir/General/LiftedFamily.lean, line 287
- `GWMemoir.General.GoodData.liftFibreEquiv` — GWMemoir/General/LiftedFamily.lean, line 338
- `GWMemoir.General.GoodData.isStrongBundleMap_act` — GWMemoir/General/LiftedFamily.lean, line 444
- `GWMemoir.General.GoodData.pullbackForm_liftForm` — GWMemoir/General/LiftedFamily.lean, line 474

*What differs.*
- The maps $\Gamma$ are complex linear and the identity for $\eta=0$, but they are not a parallel transport. The two choices are compared in V3.23.
- The condition that sections are short is satisfied after $U$ is made smaller. It ensures that the maps $\Gamma$ are invertible.

### V3.23. The lifted families for two transports

*not in the memoir* · comparison with the memoir's choice · existence of transport not proved

**HWZ (§3.6, (3.9), p. 93).** The parallel transport $\Gamma$ of a complex connection along $t\mapsto\exp_p(tv)$ is complex linear, depends smoothly on $(p,v)$ and is the identity for $v=0$. It is used in (3.9).

**Proved in Lean.** Let $Q$ be closed, and let $\Gamma(p,v):T_pQ\to T_{L(p,v)}Q$ be any smooth family of complex linear maps near the zero section with $\Gamma(p,0)=id$, for the local addition $L$ of the good data. After $U$ is replaced by a smaller $G$-invariant neighbourhood of $0$, there is a strong bundle isomorphism over the identity from the lifted family for $\Gamma$ to the lifted family of V3.22. It preserves the forms on the glued surfaces, carries $\bar\partial_J$ to $\bar\partial_J$ and commutes with $G$.

- `GWMemoir.General.GoodData.UniformizingDomain.exists_isLiftedFamilyIso` — GWMemoir/General/MemoirTransportIso.lean, line 1137
- `GWMemoir.General.GoodData.UniformizingDomain.IsLiftedFamilyIso` — GWMemoir/General/MemoirTransportIso.lean, line 1098
- `GWMemoir.General.ComplexTrivialization` — GWMemoir/General/MemoirTransport.lean, line 53

*What differs.*
- The parallel transport of a complex connection is such a family by the classical theory of linear differential equations. This is not proved in Lean.
- The statement is for good data as in V3.5. With V3.6 it applies to the families with the exponential map of a metric.

### V3.24. Proposition 3.39: the strong bundle maps $\mu$

*restated* · (2), (3) are part of the functor

**HWZ (§3.6, Proposition 3.39, p. 95).** Let $E\to X$ be the bundle of the lifted families over the ep-groupoid $X$. The map $\mu:\mathbf X\,{}_s\times_p E\to E$, $(\Phi,\xi)\mapsto\xi'$, where $\Xi'(q',\xi')\circ T\varphi=\Xi(q,\xi)$ for $\Phi=(q,\varphi,q')$, is a strong bundle map covering the target map $t$. (1) It is a surjective local sc-diffeomorphism which is linear in the fibres. (2) Units act as the identity. (3) $\mu(\Phi\circ\Psi,\xi)=\mu(\Phi,\mu(\Psi,\xi))$.

**Proved in Lean.** For every covering of the stable maps by lifted families, and any two of them, the transition map from the pull-back by $s$ of the first bundle to the second is a strong bundle map which covers $t$, and near every transition it is a strong bundle isomorphism between open sets. The hypotheses of `lifted_proposition_3_39` are that the transitions exist, that $Z$ is metrizable, that the covering meets every class, and that $\xi'$ depends sc-smoothly on $(q,\xi)$; they are proved for the good uniformizing families.

- `GWMemoir.General.lifted_proposition_3_39` — GWMemoir/General/LiftedProposition339.lean, line 327
- `GWMemoir.Proposition_3_39` — GWMemoir/Bundle.lean, line 84
- `GWMemoir.General.PolyfoldData.liftedTransitionsSmooth` — GWMemoir/General/LiftedGermTheorem.lean, line 117
- `GWMemoir.General.LiftedChart.trans` — GWMemoir/General/LiftedCocycle.lean, line 131
- `GWMemoir.General.liftedBundle` — GWMemoir/General/LiftedProposition339.lean, line 311

*What differs.*
- The structure `Proposition_3_39` contains (1). The properties (2) and (3) say that the fibres form a functor on the category of stable maps, and this is part of the definition of `liftedBundle`.
- The statement is about each pair of families; the ep-groupoid of a covering is the disjoint union of these pieces.

### V3.25. End of §3.6: $W\to Z$ is a strong polyfold bundle

*narrower* · $W$ is the total space of the functor

**HWZ (§3.6, pp. 97–98).** The bundle $P:E\to X$ with $\mu$ is a strong bundle over the ep-groupoid $X$. The map $|\Gamma|:|E|\to W$ induced by the lifted families is a bijection which covers $|p|:|X|\to Z$; with the topology carried over to $W$ it is a homeomorphism, and $(E\to X,|\Gamma|,|p|)$ is a strong polyfold bundle structure on $p:W\to Z$. This proves Theorem 1.10.

**Proved in Lean.** The total space of `liftedBundle` over the orbit space $Z$ has a strong polyfold bundle structure over the polyfold class of the good uniformizing families, and the structure given by any covering family of strong bundle uniformizers is the same one. Its topology is metrizable. Over the image of one family, the quotient of $\hat K$ by $G$ is in bijection with the set of the classes $[\alpha,\xi]$.

- `GWMemoir.General.PolyfoldData.lifted_theorem_1_10` — GWMemoir/General/TopologyLiftedCharts.lean, line 129
- `GWMemoir.General.liftedBundle` — GWMemoir/General/LiftedProposition339.lean, line 311
- `GWMemoir.General.lifted_metrizable` — GWMemoir/General/LiftedProposition339.lean, line 332
- `GWMemoir.General.GoodData.UniformizingDomain.liftOrbitEquiv` — GWMemoir/General/LiftedUniformizer.lean, line 114
- `GWMemoir.bundleOf` — GWMemoir/Bundle.lean, line 149

*What differs.*
- The statement on $W$ as the set of all classes $[\alpha,\xi]$ is made over each good uniformizing family. A bijection $|E|\to W$ for the whole set is not stated.

## Chapter 4

*The Cauchy–Riemann section: regularizing, Fredholm, compactness*

### V4.1. Definitions 4.1–4.4: sc-Fredholm and proper sections of a strong polyfold bundle

*restated* · the notion of the 2021 book

**HWZ (§4.1, Definitions 4.1–4.4, pp. 99–100).** A section of a strong polyfold bundle $p : W \to Z$ is sc-smooth, sc$^+$ or sc-Fredholm if it is represented in a model $P : E \to X$ over an ep-groupoid by a section functor with this property. A Fredholm section is proper if its solution set is compact, and component-proper if this holds on every connected component of $Z$.

**Proved in Lean.** The section functors of a strong bundle over an ep-groupoid are the sections compatible with the morphisms. A section of the polyfold bundle is Fredholm exactly if some representative is an sc-Fredholm section functor. *Proper* is compactness of the solution set; for a Fredholm section this is equivalent to properness in the sense of the book *Polyfold and Fredholm Theory*. *Component-proper* is compactness of the solution set in the connected component of every point; proper sections are component-proper.

- `GWMemoir.memoir_definition_4_1` — GWMemoir/FredholmSections.lean, line 92
- `GWMemoir.memoir_definition_4_4_fredholm_iff` — GWMemoir/FredholmSections.lean, line 130
- `GWMemoir.memoir_definition_4_4_proper_iff` — GWMemoir/FredholmSections.lean, line 141
- `GWMemoir.IsComponentProper` — GWMemoir/FredholmSections.lean, line 147
- `GWMemoir.IsMemoirProper.isComponentProper` — GWMemoir/FredholmSections.lean, line 151

*What differs.*
- The local condition behind sc-Fredholm is the one of the 2021 book: regularizing, and near every smooth point a filling which after an sc$^+$-correction is conjugate to a basic germ.

### V4.2. Theorem 4.6: the Cauchy–Riemann section is Fredholm, component-proper, with its index

*hypotheses explicit* · A is a real class · compact on all of $Z_{g,m,A}$

**HWZ (§4.2, Theorem 4.6, p. 101).** Let $(Q, \omega)$ be closed and $J$ compatible. The Cauchy–Riemann section $\bar\partial_J$ of $W \to Z$ is an sc-smooth, component-proper Fredholm section. On the part of $Z$ of genus $g$, with $k$ marked points and class $A$, its index is $2n(1-g) + 2c_1(A) + 6g - 6 + 2k$, where $\dim Q = 2n$. It has a natural orientation.

**Proved in Lean.** Let $Q$ be closed, symplectic, of positive dimension, $J$ compatible, $0 < \delta_0 < \delta_1 < \cdots < 2\pi$, $A$ a real class. For every covering of the space of stable maps by lifted families with the estimates of Chapter 4 (countable ones exist) $\bar\partial_J$ is a Fredholm section of $W \to Z_{g,m,A}$. Its solution set consists of the classes of the stable maps with $\bar\partial_J w = 0$, and it is compact. If $d = 2c_1(A) + (\dim_{\mathbb R} Q - 6)(1-g) + 2m$ is an integer, the index at every smooth point is $d$. The orientation is in V5.12.

- `GWMemoir.General.typeCRSection` — GWMemoir/General/Theorem112Section.lean, line 240
- `GWMemoir.General.solutionSet_typeCRSection` — GWMemoir/General/Theorem112Section.lean, line 263
- `GWMemoir.General.gwSection_hasCompactSolutionSet` — GWMemoir/General/Theorem112Unconditional.lean, line 72
- `GWMemoir.General.gwSection_isIndexAt` — GWMemoir/General/Theorem112Unconditional.lean, line 77
- `GWMemoir.General.exists_gwCovering` — GWMemoir/General/Theorem112Unconditional.lean, line 58
- `GWMemoir.General.IsExpectedIndex` — GWMemoir/General/FilledIndexCentre.lean, line 205

*What differs.*
- The class $A$ is a functional on $H^2(Q;\mathbb R)$, so $Z_{g,m,A}$ is the union of the spaces of all integral classes with this real image, and the solution set in this union is compact.
- The index is stated for an integer $d$ which equals the real number of the formula. That $c_1(A)$ is an integer is not proved.
- The target has positive dimension; the memoir does not mention a point as target.

### V4.3. Proposition 4.7: sc-smooth and regularizing

*hypotheses explicit* · good data with short sections

**HWZ (§4.2, Proposition 4.7, p. 102).** The section $\bar\partial_J$ is sc-smooth and regularizing. In the local coordinates $(a, v, \eta) \mapsto (a, v, \eta, \xi)$ over the parameter set $O$ of a good uniformizing family all expressions are sc-smooth, and if $\xi$ is of level $m+1$ over a point of level $m$, then this point is of level $m+1$.

**Proved in Lean.** Let $D$ be good data at a stable map, with sections so short that the local formulas for $J$ hold and which stay within the radius of the exponential map. The filled section $\hat f$ is sc-smooth on every open part of the domain of the retraction, and if $\hat f(q)$ is of level $m+1$ for $q$ of level $m$, then $q$ is of level $m+1$. The section $q \mapsto (q, \hat f(q))$ over the parameter set $O$ has the same two properties, for families with the estimates of Chapter 4.

- `GWMemoir.General.GoodData.prop_4_7_fill` — GWMemoir/General/RegularityFilled.lean, line 366
- `GWMemoir.General.GoodData.UniformizingDomain.prop_4_7_section` — GWMemoir/General/FredholmCRSectionSmoothPoints.lean, line 90
- `GWMemoir.Prop_4_7` — GWMemoir/FilledSection.lean, line 69

*What differs.*
- The conditions on the good data are written out; every stable map is a member of a family with such data (V4.6).
- The statement holds for the filled section, not only on the splicing core.

### V4.4. Proposition 4.8: the filled section and the contraction germ

*restated* · at every smooth point · $s$ constant

**HWZ (§4.2, Proposition 4.8, p. 104).** The map $\hat f$ defined by the equations (4.4), without the condition that $(a, v, \eta)$ lies in the splicing core, is an sc-smooth filled version of the Cauchy–Riemann section near $(0,0,0)$. If $s$ is an sc$^+$-section with $s(0) = \hat f(0)$, then $\hat f - s$ is conjugate near $0$ to an sc$^0$-contraction germ.

**Proved in Lean.** For a lifted family with the estimates of Chapter 4 and every smooth point $e$ of the parameter set $O$ there is an open $N \ni e$ in the domain such that $v \mapsto \hat f(v + e)$ is sc-smooth and $v \mapsto \hat f(v+e) - \hat f(e)$ is conjugate near $0$ to a basic germ. For $e = 0$ this is the form of the memoir. That $\hat f$ is a filled version at $0$ is a separate theorem (V4.5).

- `GWMemoir.General.GoodData.UniformizingDomain.prop_4_8_fill` — GWMemoir/General/ContractionFormGerm.lean, line 68
- `GWMemoir.General.GoodData.UniformizingDomain.prop_4_8_fill_zero` — GWMemoir/General/ContractionFormGerm.lean, line 77
- `GWMemoir.Prop_4_8` — GWMemoir/FilledSection.lean, line 108
- `GWMemoir.General.GoodData.UniformizingDomain.CRSectionEstimates` — GWMemoir/General/FredholmCRSectionSmoothPoints.lean, line 79
- `GWMemoir.General.GoodData.isFilledVersion_of_liftForm` — GWMemoir/General/CRSectionLifted.lean, line 436

*What differs.*
- The germ is studied at every smooth point of the parameter set and not only at the centre. The Fredholm property at all smooth points is read off from this.
- The section $s$ is the constant $\hat f(e)$. Other sc$^+$-sections with the same value are not treated in this statement.
- The clause on the filled version is not part of the definition `Prop_4_8`; it is proved separately.

### V4.5. Propositions 4.20–4.22: the filled section is sc-smooth and a filling

*hypotheses explicit* · all nodes at once

**HWZ (§4.5, (4.3)–(4.4), Propositions 4.20, 4.21, 4.22, pp. 102–103, 115–117).** Near a node the map $(a, h) \mapsto \xi$ defined by the glued equation and by the linear equation on the complementary cylinder is sc-smooth (4.20). The whole filled section $\hat f(a, v, \eta)$ is sc-smooth on an open neighbourhood of $(0,0,0)$ (4.21), and it is a filled version of the Cauchy–Riemann section (4.22).

**Proved in Lean.** For every noded surface, all nodes at once, all structures $j(v)$ and good data with short sections, $\hat f$ is sc-smooth on its whole domain, an open set of parameters $(a, v, \eta)$. If $f$ is the principal part of $\bar\partial_J$ in the lifted family, then $\hat f$ is a filled version of $f$ at $0$. The linearization of the filler at every point of the parameter set restricts to an isomorphism between the complements. An abstract form of the step from the first two conditions to the third is stated separately.

- `GWMemoir.General.GoodData.isScSmooth_fill` — GWMemoir/General/FilledCRSection.lean, line 246
- `GWMemoir.General.GoodData.fill` — GWMemoir/General/FilledCRSection.lean, line 238
- `GWMemoir.General.GoodData.isFilledVersion_of_liftForm` — GWMemoir/General/CRSectionLifted.lean, line 436
- `GWMemoir.General.GoodData.exists_fillComplement_equiv` — GWMemoir/General/FredholmCRSectionFiller.lean, line 432
- `GWMemoir.memoir_proposition_4_22` — GWMemoir/FredholmSections.lean, line 207

*What differs.*
- The local statement 4.20 for one node is not stated by itself; it is a part of the proof for the whole surface.
- The Lean comments call the filling Proposition 4.12. In the memoir this number belongs to the statement on bundle maps in V4.10.

### V4.6. Every stable map lies in a family with the estimates of Chapter 4

*hypotheses explicit* · smaller parameter sets

**HWZ (§4.2, after Proposition 4.8, p. 104).** The Propositions 4.7 and 4.8 are proved in a good uniformizing family around a smooth stable map, near the centre $(0,0,0)$. Together they give the Fredholm property of $\bar\partial_J$ everywhere, since such families cover $Z$.

**Proved in Lean.** Let $Q$ be closed and $0 < \delta_0 < \delta_1 < \cdots < 2\pi$. Every stable map of class $(3, \delta_0)$ is isomorphic to a member of a lifted family for which $\hat f$ is regularizing and has the properties 4.23 and 4.25 at all smooth points of the parameter set. For given good data with short sections, every parameter with $a = 0$ which is fixed by the automorphisms has such a smaller parameter set around it.

- `GWMemoir.General.exists_liftedChart_estimates` — GWMemoir/General/CoreJoinConclusion.lean, line 61
- `GWMemoir.General.GoodData.UniformizingDomain.exists_subset_crSectionEstimates` — GWMemoir/General/CoreJoinConclusion.lean, line 52

*What differs.*
- The memoir uses this without a separate statement. In Lean the first theorem has Theorem 2.13 as a hypothesis, which is proved elsewhere in the library.

### V4.7. Proposition 4.9 and Remark 4.10: component-proper, Gromov compactness

*stronger* · proved in full

**HWZ (§4.2, Proposition 4.9, Remark 4.10, p. 104).** The section $\bar\partial_J$ is component-proper. This is essentially Gromov compactness, sharpened at the nodes so that it holds in the topology of $Z$; the details are left to the reader.

**Proved in Lean.** Let $Q$ be closed, $J$ compatible, $0 < \delta < 2\pi$. A sequence of $J$-holomorphic stable maps of class $(3,\delta)$ with $m$ marked points, genus $g$ and real class $A$ has a subsequence which converges geometrically to a $J$-holomorphic stable map. For $0 < \delta_0 < \delta_1 < \cdots < 2\pi$ the classes of the $J$-holomorphic maps of type $(g, m, A)$ form a compact subset of $Z$ with its polyfold topology, so the solution set in $Z_{g,m,A}$ is compact.

- `GWMemoir.General.gromovCompactness` — GWMemoir/General/CompactnessTheorem.lean, line 34
- `GWMemoir.General.GromovCompactness` — GWMemoir/General/CompactnessStatement.lean, line 30
- `GWMemoir.General.isCompact_holomorphicClasses_of_thm213` — GWMemoir/General/CompactnessTheorem.lean, line 40
- `GWMemoir.General.gwSection_hasCompactSolutionSet` — GWMemoir/General/Theorem112Unconditional.lean, line 72

*What differs.*
- Compactness holds for the whole of $Z_{g,m,A}$, which contains all components with this real class.
- The proof, including the behaviour at the nodes, is carried out and not taken from the literature.

### V4.8. Proposition 4.11: derivatives of glued and anti-glued maps

*as in the memoir*

**HWZ (§4.3, Proposition 4.11, p. 106).** With the hat gluing $\hat\Phi_a$ let $D^a\eta$ be the pair whose hat gluing is $(\partial(\oplus_a\eta), 0)$ and $C^a\eta$ the one whose hat gluing is $(0, \partial(\ominus_a\eta))$, for $\partial = \partial_s$ or $\partial_t$. The four maps $B_{1/2} \oplus E \to F$ are sc-smooth, for fixed $a$ they are sc-operators, and on every level they are bounded uniformly in $a$.

**Proved in Lean.** For every strictly increasing sequence of weights $\delta_m \ge 0$ and every cut-off function: the four maps $(a, \eta) \mapsto D^a_s\eta, D^a_t\eta, C^a_s\eta, C^a_t\eta$ are sc-smooth on $\{|a| < 1/2\} \oplus E$. For every $a$ they are sc-operators, and for every $m$ there is $C_m$ which bounds all four on level $m$ for $|a| < 1/2$. For $a = 0$ one has $D^0 = \partial$ and $C^0 = 0$.

- `GWMemoir.Neck.memoir_proposition_4_11` — GWMemoir/Prop411Main.lean, line 224
- `GWMemoir.Neck.MemoirProposition411` — GWMemoir/Prop411Main.lean, line 200

### V4.9. Propositions 4.13 and 4.14: uniform estimates for the total gluing

*as in the memoir* · squares of the norms

**HWZ (§4.3, Propositions 4.13, 4.14, p. 108).** For $0 < |a| < 1/2$ the total hat gluing $F \to \hat G^a$ and the total gluing $E \to G^a$, with the weighted norms (4.7) and (4.8) on the glued cylinders, are isomorphisms on every level $m$, and the norms are equivalent with constants which do not depend on $a$.

**Proved in Lean.** For every $m$ there is $C$ such that for all $0 < |a| < 1/2$ and all pairs $\xi$ on the half cylinders $|\xi|^2_{F_m} \le C\,|\hat\Phi_a\xi|^2_{\hat G^a_m}$ and $|\hat\Phi_a\xi|^2_{\hat G^a_m} \le C\,|\xi|^2_{F_m}$. The same holds for $\Phi_a$ on pairs with a common asymptotic constant. The norms are the weighted integral norms of the memoir on the half cylinders, on $Z_a$ and on $C_a$.

- `GWMemoir.Neck.memoir_proposition_4_13_intrinsic_full` — GWMemoir/HalfNormProps.lean, line 195
- `GWMemoir.Neck.memoir_proposition_4_14_intrinsic_full` — GWMemoir/HalfNormProps.lean, line 229

*What differs.*
- The estimates are written for the squares of the norms, so the constant is the square of the memoir's constant.

### V4.10. Proposition 4.12: superposition with a smooth matrix function

*narrower* · no gluing parameter · uniform estimates not stated

**HWZ (§4.3, Proposition 4.12, p. 107; Appendix 5.7, p. 165).** Let $A : \mathbb R^N \to L(\mathbb R^K, \mathbb R^M)$ be smooth, and let $\hat A(a, u, \eta)$ be the pair whose hat gluing is $(A(\oplus_a u)\,\hat\oplus_a\eta, 0)$. Then (1) $\hat A$ is an sc-smooth bundle map, close to $\hat A(a, u_0, \cdot)$ in the operator norm on the levels $m$ and $m+1$ for $u$ near $u_0$ on level $m$, uniformly in $a$; (2) $u \mapsto \hat A(a, u, \cdot)$ is $C^1$ on every level, and the derivative is of class sc$^\infty$ in all variables; (3) the derivative is continuous in $u$, uniformly in $a$.

**Proved in Lean.** For smooth functions $\alpha_i$ on $\mathbb R^N$ and strictly increasing weights $\delta_m \ge 0$ the map $(c, r, g) \mapsto \sum_i \alpha_i(c + r)\,g_i$, with $c \in \mathbb R^N$, $r_l \in H^{3+m,\delta_m}$ and $g_i \in H^{2+m,\delta_m}$ on the cylinder, is $C^\infty$ on every level and sc-smooth. For $k \ge 3$ and $G$ smooth, $(c, r) \mapsto G(c + r) - G(c)$ is $C^\infty$ on $\mathbb R^n \times (H^{k,\delta})^n$. There is no gluing parameter in these statements; for a special case with it see below.

- `GWMemoir.General.substMap_isScSmooth` — GWMemoir/General/FilledCRSectionSubstitution.lean, line 97
- `GWMemoir.General.isScSmooth_of_val` — GWMemoir/General/FilledCRSectionSubstitution.lean, line 110
- `GWMemoir.SobCompNC1.sobCompNCk_shift_contDiff` — GWMemoir/SobolevCompNCk.lean, line 146
- `GWMemoir.saQJVE_prop412_one_disk` — GWMemoir/SaQFredJVEOne.lean, line 391

*What differs.*
- The bundle map $\hat A(a, u, \eta)$ of the memoir and its three clauses are not stated for a general matrix function $A$.
- The dependence on $a$ and the uniform estimates enter where they are needed: in the sc-smoothness of $\hat f$ (V4.5) and in the estimate 4.25 (V4.14).
- For one matrix function, the one which comes from $J$ in a chart of the target, and a surface of two spheres, the three clauses are proved with the gluing parameter, $a = 0$ included, in the files `SaQFredJV*.lean`.

### V4.11. Proposition 4.15: the Cauchy–Riemann operator on the infinite cylinder

*restated* · on $\mathbb R\times S^1$, no parameter $a$

**HWZ (§4.3, Proposition 4.15, p. 109).** For the weights $0 < \delta_0 < \delta_1 < \cdots < 2\pi$ and $0 < |a| < 1/2$ the operator $\partial_s + J(0)\partial_t$ from the maps on $C_a$ with antipodal asymptotic constants, of class $(3, \delta_0)$, to the maps of class $(2, \delta_0)$ is an sc-isomorphism. On every level the norms of the operator and its inverse are bounded independently of $a$.

**Proved in Lean.** Let $J \in \mathbb R^{n\times n}$, $J^2 = -1$, and $0 < \delta_0 < \delta_1 < \cdots < 2\pi$. For every $m$ the operator $\partial_s + J\partial_t$ from the maps of class $(3+m, \delta_m)$ on $\mathbb R \times S^1$ with antipodal asymptotic constants to those of class $(2+m,\delta_m)$ is bijective, and there is $C_m$ with $C_m^{-1}|\xi| \le |(\partial_s + J\partial_t)\xi| \le C_m|\xi|$.

- `GWMemoir.memoir_proposition_4_15` — GWMemoir/NeckModels.lean, line 405

*What differs.*
- The gluing parameter does not occur in the formal statement. The norms on $C_a$ are centred at the middle, so the translation by half the gluing length identifies all $C_a$ with $\mathbb R \times S^1$; this step is explained in the file but is not part of the theorem.

### V4.12. Proposition 4.16: the operator with negative weights

*stronger* · every order $k$ and every $a$

**HWZ (§4.3, Proposition 4.16 and (4.9), p. 110).** On the cylinder $Z_a^*$ with the negative weight $-\delta_m$ the operator $\partial_s + J(0)\partial_t$ is a surjective Fredholm operator from class $m+3$ to class $m+2$, whose kernel consists of the constant maps and has dimension $2n$. After subtracting the average over the middle circle its norm is bounded from above and below with constants which do not depend on $a$.

**Proved in Lean.** Let $J \in \mathbb R^{n\times n}$, $J^2 = -1$, $0 < \delta < 2\pi$. For every $k$ and every $a \in \mathbb C$ the operator from class $(k+1, -\delta)$ to class $(k, -\delta)$ on $Z_a^*$ is onto, its kernel is the space of constant maps and has dimension $n$, and there is one $C$ for all $a$ and all $u$ with $C^{-1}\|u - [u]_a\| \le \|\bar\partial_0(u - [u]_a)\| \le C\|u - [u]_a\|$. For the sequence of weights this is (4.9).

- `GWMemoir.NegWeight.memoir_proposition_4_16_Za` — GWMemoir/NegWeightProp.lean, line 492
- `GWMemoir.NegWeight.memoir_equation_4_9` — GWMemoir/NegWeightProp.lean, line 522

*What differs.*
- The memoir states this for the levels of the sc-structure and small gluing parameters; here $n$ is the real dimension.

### V4.13. Theorem 4.17 and Proposition 4.18: regularity

*stronger* · $J$ need not be compatible · all weights below $2\pi$

**HWZ (§4.4, Theorem 4.17, p. 110; Proposition 4.18, p. 111).** If a stable map $\zeta$ is of level $m$ and $\bar\partial_J\zeta$ is of bi-level $(m, m+1)$, then $\zeta$ is of level $m+1$ (4.17). The step at a node: if $v$ is of class $(m+3, \delta_m)$ on the half cylinder and $v_s + J(v)v_t = g$ with $g$ of class $(m+3, \delta_{m+1})$, then $v$ is of class $(m+4, \delta_{m+1})$ on a smaller half cylinder (4.18).

**Proved in Lean.** Let $u : S \to Q$ be a map on a noded surface and $J$ an almost complex structure. If $u$ is of class $(k, \delta)$, $k \ge 3$, and $\bar\partial_J u$ is of class $(k, \delta')$ with $0 < \delta \le \delta' < 2\pi$, then $u$ is of class $(k+1, \delta')$. The step at a node is stated separately: if $v \to c$ is of class $(k, \delta)$ near the end $s = \infty$ and $v_s + J(v)v_t = g$ there with $g$ of class $(k, \delta')$, then $v$ is of class $(k+1, \delta')$ near the end. The first statement holds in particular for stable maps, and a stable map with $\bar\partial_J u = 0$ is of every class $(k, \delta')$, $0 \le \delta' < 2\pi$.

- `GWMemoir.General.MapClass.regularity` — GWMemoir/General/RegularityMaps.lean, line 219
- `GWMemoir.General.StableMap.regularity` — GWMemoir/General/RegularityMaps.lean, line 257
- `GWMemoir.General.StableMap.mapClass_of_stableCR_eq_zero` — GWMemoir/General/RegularityMaps.lean, line 274
- `GWMemoir.General.EndClass.regularity` — GWMemoir/General/RegularityEquation.lean, line 307

*What differs.*
- The step at the node gives the class for large $s$; the regularity at finite points is the interior regularity, a separate step of the proof.

### V4.14. Propositions 4.23 and 4.25: the linearizations of the filled section

*stronger* · at all smooth points

**HWZ (§4.5, Proposition 4.23, p. 118; Proposition 4.25, p. 121).** Near $(0,0,0)$ the filled section has these properties. At smooth points $D\hat f$ is sc-Fredholm, always of the same index. For small $(a, v)$ the map $\eta \mapsto \hat f(a, v, \eta)$ is $C^1$ on every level. If $k_j$ converges in a finite-dimensional space of smooth sections, $h_j$ is bounded on level $m$ and $D_3\hat f(a_j, v_j, k_j)h_j$ is the sum of a null sequence on level $m$ and a bounded sequence on level $m+1$, then $h_j$ has a convergent subsequence. Finally $|[D_3\hat f(a, v, 0) - D_3\hat f(a, v, \eta)]h|_m \le \lambda|h|_m$ for $(a, v, \eta)$ small on level $m$ (4.25).

**Proved in Lean.** Every point $e_0$ of the domain of the filled section near which there are uniform parametrices has an open neighbourhood $N$, the same for all levels, such that the four properties hold at every smooth $e \in N$, for $\hat f(e + \cdot)$ in place of $\hat f$. In the last estimate $\eta$ is of level $m+1$ and small on level $m$. The parametrices exist for the families of V4.6, so these families have the four properties at all smooth points.

- `GWMemoir.General.GoodData.filledEstimates_of_parametrices` — GWMemoir/General/CoreJoinEstimates.lean, line 489
- `GWMemoir.General.FilledEstimates` — GWMemoir/General/FredholmCRSectionTranslation.lean, line 48
- `GWMemoir.General.GoodData.exists_subseq_fill` — GWMemoir/General/CoreJoinEstimates.lean, line 406
- `GWMemoir.General.GoodData.contDiffOn_fill` — GWMemoir/General/ContractionFormGoodData.lean, line 320
- `GWMemoir.General.GoodData.contraction_fill` — GWMemoir/General/ContractionFormGoodData.lean, line 341
- `GWMemoir.General.exists_liftedChart_estimates` — GWMemoir/General/CoreJoinConclusion.lean, line 61

*What differs.*
- The memoir proves the statement at the centre. Here it holds at all nearby smooth points, with nonzero gluing parameters as well.
- The words *small on level* $m$ are read as: $(a, v)$ small, $\eta$ of level $m+1$ and small on level $m$.

### V4.15. Proposition 4.24: the inverse of an sc-smooth family of isomorphisms

*as in the memoir*

**HWZ (§4.5, Proposition 4.24, p. 119).** Let $L(v) : E \to F$, $v$ in an open set $V$ of a finite-dimensional space, be sc-isomorphisms such that $(v, h) \mapsto L(v)h$ is sc-smooth and, for every $m$, $|L(v)h|_m \ge C_m|h|_m$ with $C_m > 0$ independent of $v$. Then $(v, k) \mapsto L(v)^{-1}k$ is sc-smooth.

**Proved in Lean.** Let $V$ be an open subset of a finite-dimensional normed space and $L(v) : X \to Y$, sc-isomorphisms for which $(v, h) \mapsto L(v)h$ is sc-smooth on $V \oplus X$. If for every $m$ there is $c > 0$ with $c|h|_m \le |L(v)h|_m$ for all $v \in V$ and $h \in X_m$, then $(v, k) \mapsto L(v)^{-1}k$ is sc-smooth on $V \oplus Y$.

- `GWMemoir.memoir_proposition_4_24` — GWMemoir/FredholmSections.lean, line 275

### V4.16. Proposition 4.26: a criterion for contraction germs

*hypotheses explicit* · levels written out

**HWZ (§4.5, Proposition 4.26, p. 122).** Let $f : U \to F$ be sc-smooth on an open $U \ni 0$. Suppose that $Df(x)$ is sc-Fredholm of constant index at smooth points, that $E = B \oplus X$ is an sc-splitting with $B$ finite-dimensional and $\ker Df(0) \subset B$ for which the compactness property holds along $B$, and that $|[D_2f(b, 0) - D_2f(b, x)]h|_m \le \varepsilon|h|_m$ for $b$, $x$ small on level $m$. Then $f - f(0)$ is conjugate near $0$ to an sc$^0$-contraction germ.

**Proved in Lean.** The same hypotheses, with $x \in X_{m+1}$ small on level $m$ in the last one, give an open $V \ni 0$ such that $f - f(0)$ on $U \cap V$ is conjugate to a basic germ.

- `GWMemoir.memoir_proposition_4_26` — GWMemoir/FredholmSections.lean, line 320

*What differs.*
- The name *basic germ* is that of the 2021 book for the memoir's sc$^0$-contraction germ with a finite-dimensional part.

## Chapter 5

*The appendix: estimates, linear theory, orientation*

### V5.1. Theorem 5.1: composition with a family of diffeomorphisms of the half cylinder

*restated* · bounds in place of $r\in H^{m,\varepsilon}$ · maps given on the whole cylinder

**HWZ (§5.1, Theorem 5.1, p. 137; Lemmas 5.2, 5.3, pp. 142–145).** Let $\varphi_{a,v}$ be diffeomorphisms of $\mathbb R^+ \times S^1$ of the form identity plus $d(a,v) + r(a,v)$, where the constant $d$ is smooth in $(a, v)$ and $r$ is smooth as a map into every $H^{m,\varepsilon}$, $m \ge 3$, $0 < \varepsilon < 2\pi$. Then $(a, v, u) \mapsto u \circ \varphi_{a,v}$ is well defined and sc-smooth on $B_\delta \oplus V \oplus H^{3,\delta_0}(\mathbb R^+ \times S^1)$.

**Proved in Lean.** Let $p$ vary in an open subset of a finite-dimensional space and let $\varphi_p$ be maps of the whole cylinder $\mathbb R \times S^1$, given by periodic lifts $x \mapsto x + d_p + r_p(x)$, injective, with invertible derivative and mapping the positive half into itself. Let $d$, $r$ be smooth in $(p, x)$, with all derivatives of $r$ bounded and $D_xr_p(x) \to 0$ for $|s| \to \infty$, locally uniformly in $p$. Then $(p, u) \mapsto u \circ \varphi_p$ is sc-smooth for real functions $u$ on the half cylinder, for all strictly increasing weights $\delta_m \ge 0$ and every order at level $0$.

- `GWMemoir.Comp51.memoir_theorem_5_1` — GWMemoir/Comp51.lean, line 172
- `GWMemoir.Comp51.memoir_theorem_5_1_nf` — GWMemoir/Comp51.lean, line 187
- `GWMemoir.Comp51.memoir_theorem_5_1_cyl` — GWMemoir/Comp51.lean, line 88
- `GWMemoir.Comp51.c51_NormalForm` — GWMemoir/Comp51NF.lean, line 139
- `GWMemoir.Comp51.c51_famC` — GWMemoir/Comp51Fam.lean, line 314
- `GWMemoir.Comp51.c51_famD` — GWMemoir/Comp51Deriv.lean, line 197

*What differs.*
- The memoir's condition that $r$ is smooth into the weighted spaces is replaced by bounds on the derivatives of $r$ and decay of $D_xr$.
- The diffeomorphisms are assumed to be given on the whole cylinder and to map the half cylinder into itself.
- The two last declarations are the steps corresponding to Lemmas 5.2 and 5.3.

### V5.2. Theorem 5.7: products of weighted Sobolev functions

*restated* · on the whole cylinder · no relation between the weights

**HWZ (§5.6, Theorem 5.7, p. 164).** On $\mathbb R^+ \times S^1$, for $m \ge 3$, $2 \le k \le m$ and $0 \le \sigma \le \delta$: $\|fg\|_{k,\delta} \le C\,\|f\|_{m,\delta}\,\|g\|_{k,\sigma}$. Moreover multiplication is continuous (1) $H_c^{m,\delta} \times H^{k,\delta} \to H^{k,\delta}$, and (2) for $k \ge 3$ and $0 \le \sigma < \delta$, $H_c^{k,\sigma} \times H^{k,\delta} \to H^{k,\delta}$.

**Proved in Lean.** On $\mathbb R \times S^1$, for real functions, $m \ge 3$, $2 \le k \le m$ and all $\delta, \sigma \ge 0$: if $f \in H^{m,\delta}$ and $g \in H^{k,\sigma}$, then $fg \in H^{k,\delta+\sigma}$ and $\|fg\|_{k,\delta} \le C\,\|f\|_{m,\delta}\,\|g\|_{k,\sigma}$. The two statements on functions with asymptotic constants hold with the same bounds, (2) for all $\delta, \sigma \ge 0$.

- `GWMemoir.SobAlg.memoir_theorem_5_7` — GWMemoir/SobolevAlgebraH.lean, line 446
- `GWMemoir.SobAlg.memoir_theorem_5_7_one` — GWMemoir/SobolevAlgebraH.lean, line 485
- `GWMemoir.SobAlg.memoir_theorem_5_7_two` — GWMemoir/SobolevAlgebraH.lean, line 493

*What differs.*
- The domain is the cylinder $\mathbb R \times S^1$ in place of the half cylinder.
- The conditions $\sigma \le \delta$ and $\sigma < \delta$ are not needed.

### V5.3. Definitions 5.8–5.10 and Lemma 5.11: the determinant and exact sequences

*as in the memoir*

**HWZ (§5.10, Definitions 5.8–5.10, Lemma 5.11, pp. 173–175).** For a Fredholm operator $T$ let $\det T = \Lambda^{\max}\ker T \otimes \Lambda^{\max}(\operatorname{coker} T)^*$. An exact sequence $0 \to A \to B \to C \to D \to 0$ of finite-dimensional spaces defines isomorphisms $\Phi : \Lambda^{\max}A \otimes \Lambda^{\max}D^* \to \Lambda^{\max}B \otimes \Lambda^{\max}C^*$ and the corresponding $\Psi$ for the alternating forms. They do not depend on the chosen bases and complements.

**Proved in Lean.** The same definitions, with explicit formulas: $\Phi$ is computed from any basis of $A$ completed to a basis of $B$, and from a basis of $D$ lifted to $C$. The formula is proved for all choices, and $\Phi$ and $\Psi$ are linear isomorphisms.

- `GWMemoir.memoirDet` — GWMemoir/Orientation.lean, line 73
- `GWMemoir.memoir_definition_5_8_equiv` — GWMemoir/Orientation.lean, line 78
- `GWMemoir.memoirPhi` — GWMemoir/Orientation.lean, line 141
- `GWMemoir.memoir_definition_5_9` — GWMemoir/Orientation.lean, line 155
- `GWMemoir.memoir_definition_5_10` — GWMemoir/Orientation.lean, line 219
- `GWMemoir.memoir_lemma_5_11` — GWMemoir/Orientation.lean, line 242

### V5.4. Theorem 5.16: the determinant line bundle over the Fredholm operators

*as in the memoir*

**HWZ (§5.10, Lemmas 5.12–5.15, pp. 176–180; Theorem 5.16, p. 181).** Let $E$, $F$ be Hilbert spaces. The union $\mathrm{DET}(E, F)$ of the lines $\{T\} \times \det T$ is in a natural way a topological line bundle over the space of Fredholm operators. The charts come from the orthogonal projections $P$ of finite corank for which $R(PT) = R(P)$, by the exact sequence $0 \to \ker T \to \ker PT \to F/R(P) \to \operatorname{coker} T \to 0$.

**Proved in Lean.** For Hilbert spaces $E$, $F$ the family $T \mapsto \det T$ over $\mathrm{Fred}(E, F)$ is a topological vector bundle with fibre $\mathbb R$, and the sets given by the memoir's charts, with orthogonal projections and orthogonal complements, are a basis of its topology. Lemma 5.12 (a common smaller projection), 5.13 (the exact sequence), 5.14 (compatibility of the isomorphisms) and 5.15 (local trivializations) are stated separately.

- `GWMemoir.memoir_theorem_5_16` — GWMemoir/Orientation.lean, line 482
- `GWMemoir.memoir_lemma_5_12` — GWMemoir/Orientation.lean, line 327
- `GWMemoir.memoir_lemma_5_13` — GWMemoir/Orientation.lean, line 359
- `GWMemoir.memoir_lemma_5_14` — GWMemoir/Orientation.lean, line 413
- `GWMemoir.memoir_lemma_5_15` — GWMemoir/Orientation.lean, line 451

### V5.5. Definition 5.17, Proposition 5.18: orientations at a smooth point

*hypotheses explicit* · sc$^+$-sections through given points

**HWZ (§5.10, Definitions 5.17, 5.19, Proposition 5.18, pp. 181–182).** For an sc-Fredholm section $f$ and a smooth point $x_0$ the set $\mathrm{Lin}(f, x_0)$ consists of the operators $(f-s)'(x_0) + a$, where $s$ is an sc$^+$-section with $s(x_0) = f(x_0)$ and $a$ an sc$^+$-operator. The determinants form a line bundle over this convex set, which has two orientations. An orientation of $f$ at $x_0$ is one of them.

**Proved in Lean.** The same, read in a chart at $x_0$: $\mathrm{Lin}(f, x_0)$ is convex, its operators are Fredholm, the restriction of the determinant bundle to it is a line bundle, and it has exactly two orientations. The hypothesis is that there is an sc$^+$-section through $-f(x_0)$, which follows from sc-smooth bump functions.

- `GWMemoir.memoir_proposition_5_18` — GWMemoir/OrientationHomotopy.lean, line 108
- `GWMemoir.memoirLin` — GWMemoir/OrientationHomotopy.lean, line 92
- `GWMemoir.memoirDET` — GWMemoir/OrientationHomotopy.lean, line 97
- `GWMemoir.memoirOr` — GWMemoir/OrientationHomotopy.lean, line 102

*What differs.*
- The existence of sc$^+$-sections with a given value is a hypothesis of the abstract statement. For the Cauchy–Riemann section it is proved.

### V5.6. Lemmas 5.20–5.24, Definition 5.25: propagation of orientations along paths

*hypotheses explicit* · bump functions written out

**HWZ (§5.10, Lemmas 5.20–5.24, Definition 5.25, pp. 182–184).** Along an sc-smooth path $\varphi : [0,1] \to X$ there are sc$^+$-sections $s(t, \cdot)$ with $s(t, \varphi(t)) = f(\varphi(t))$ and finitely many $s_i$ which make the linearizations onto. They define a continuation of the orientation from $\varphi(0)$ to $\varphi(1)$ which depends only on the homotopy class of the path. An orientation of $f$ is a choice $o_x$ at every smooth point which is preserved by the continuation.

**Proved in Lean.** For $X$ with sc-smooth bump functions there is an sc$^+$-section over $[0,1] \times X$ with $s(t, \varphi(t)) = f(\varphi(t))$. If $X$ has no boundary, the finitely many $s_i$ exist, the continuation is independent of the choices, and it is a functor on homotopy classes of sc-smooth paths, unique with the property that describes it by the solution sets. Definition 5.25 is as in the memoir and is equivalent to the definition of the 2021 book.

- `GWMemoir.App520.memoir_lemma_5_20` — GWMemoir/App520.lean, line 421
- `GWMemoir.memoir_lemma_5_21` — GWMemoir/OrientationHomotopy.lean, line 142
- `GWMemoir.memoir_lemma_5_24` — GWMemoir/OrientationHomotopy.lean, line 184
- `GWMemoir.App520.IsMemoirSectionOrientation` — GWMemoir/Def525.lean, line 116
- `GWMemoir.App520.isMemoirSectionOrientation_iff` — GWMemoir/Def525.lean, line 127

*What differs.*
- The memoir also assumes here that $X$ has no boundary. The bump functions replace its partitions of unity.

### V5.7. Proposition 5.26: the solution set is an oriented manifold

*hypotheses explicit* · general position written out

**HWZ (§5.10, Proposition 5.26, p. 184).** Let $f$ be an oriented proper sc-Fredholm section of a strong bundle over an M-polyfold $X$ without boundary, whose linearization is onto at every solution. Then $f^{-1}(0)$ is a smooth compact manifold with a natural orientation from the one of $f$.

**Proved in Lean.** Let $X$ be without boundary and $f$ a proper tame sc-Fredholm section in general position at every zero, with an orientation. Then the solution set is compact and an oriented smooth submanifold, and at every point the orientation of its tangent space, the kernel of $f'(x)$, is the one given by $o_x$.

- `GWMemoir.memoir_proposition_5_26` — GWMemoir/OrientationHomotopy.lean, line 208

*What differs.*
- On a space without boundary general position means that the linearization is onto.

### V5.8. Definitions 5.27–5.32: orientations over ep-groupoids and polyfolds

*hypotheses explicit* · bump functions, tameness

**HWZ (§5.10, Definitions 5.27–5.32, pp. 185–187).** A morphism $\phi : x \to y$ carries $\mathrm{Lin}(F, x)$, the determinant bundle and its orientations to those at $y$. An orientation of a section functor $F$ over an ep-groupoid is an orientation over the object space which is preserved by all morphisms. Equivalences of bundles carry orientations to orientations, in both directions. A section of a strong polyfold bundle is orientable if a representative in one model is, and this does not depend on the model.

**Proved in Lean.** For every morphism between smooth points the push-forward is a bijection of $\mathrm{Lin}$ and of the two orientations, compatible with composition, and it commutes with bundle equivalences. The definitions of orientations over ep-groupoids and polyfolds are those of the memoir and are equivalent to those of the 2021 book. If one model of the section is orientable, every model given by a covering family is.

- `GWMemoir.App520.memoir_lemma_5_28` — GWMemoir/Def525.lean, line 247
- `GWMemoir.App520.memoir_lemma_5_30` — GWMemoir/Def525.lean, line 299
- `GWMemoir.App520.IsMemoirEpOrientation` — GWMemoir/Def525.lean, line 326
- `GWMemoir.App520.isMemoirEpOrientation_iff` — GWMemoir/Def525.lean, line 334
- `GWMemoir.App520.IsMemoirOrientable` — GWMemoir/Def525.lean, line 387
- `GWMemoir.App520.IsMemoirOrientable.forall_model` — GWMemoir/Def525.lean, line 414

*What differs.*
- The spaces are tame and have sc-smooth bump functions in these statements; both are proved for the spaces of stable maps.

### V5.9. Definition 5.35, Lemma 5.37: the class of Cauchy–Riemann type operators

*narrower* · one $u$, $j$, $J$ at a time

**HWZ (§5.11, Definition 5.35, Lemma 5.37, p. 188).** On a closed surface $S$ without nodes the class $\mathcal F(S, M)$ consists of the operators $L(\eta) = \nabla\eta + J(u)\circ\nabla\eta\circ j + A(\eta)$ for smooth $u : S \to Q$, almost complex structures $J$, complex structures $j$, and compact $A$. For fixed $u$, $j$, $J$ this is a contractible space of Fredholm operators.

**Proved in Lean.** For a Fredholm operator $L_0$ the class of all $L_0 + K$, $K$ compact, is convex, hence contractible, consists of Fredholm operators, and the determinant bundle over it has exactly two orientations. In good data at a map without nodes the class at a parameter $q$ is $\{D\hat f(q) + K\}$ on the full tangent space $E \oplus H^3$; it contains $L_q$ of (5.88)–(5.91).

- `GWMemoir.memoir_lemma_5_37` — GWMemoir/Orientation.lean, line 531
- `GWMemoir.General.GoodData.crClass` — GWMemoir/General/MemoirOrientation.lean, line 360
- `GWMemoir.General.compactClass` — GWMemoir/General/MemoirOrientation.lean, line 74
- `GWMemoir.General.exists_orientation_compactClass` — GWMemoir/General/MemoirOrientation.lean, line 209
- `GWMemoir.General.orientation_compactClass_unique` — GWMemoir/General/MemoirOrientation.lean, line 217
- `GWMemoir.General.GoodData.linearizedAt_mem_crClass` — GWMemoir/General/MemoirOrientationTheorem.lean, line 461

*What differs.*
- The space of all operators with varying $u$, $j$, $J$ is not formed as one topological space.
- The deformation space $E$ is included in the domain from the start.

### V5.10. Proposition 5.39: the natural orientation of the operators

*narrower* · no paths with varying $J$

**HWZ (§5.11, Proposition 5.39, p. 189; Proposition 5.42, p. 191).** The operators $L$ in $\mathcal F(S, M)$ have orientations $o_L$ of $\det L$ which are characterized by two properties: they are continued into each other along smooth paths of operators, where $u$, $j$ and $J$ may vary, and $o_L$ is the complex orientation if $L$ is complex linear. Isomorphisms of the underlying data carry $o_L$ to the orientation of the transported operator (5.42).

**Proved in Lean.** Let $T_0$ be a Fredholm operator between Banach spaces with complex structures $J_1$, $J_F$, and $C$ the set of all $T_0 + K$, $K$ compact. If $T_0 + J_F T_0 J_1$ is compact, then $C$ contains complex linear operators. There is exactly one orientation of the determinants over $C$ which is the complex orientation at one of them, and it is then the complex orientation at all of them. The dependence on $u$ and $j$ is part of the statement on the whole section (V5.12): the orientation is continuous and preserved by all morphisms.

- `GWMemoir.General.exists_complexLinear_mem` — GWMemoir/General/MemoirOrientation.lean, line 138
- `GWMemoir.General.IsComplexOrientation` — GWMemoir/General/MemoirOrientation.lean, line 119
- `GWMemoir.General.IsComplexOrientation.of_apply` — GWMemoir/General/MemoirOrientation.lean, line 124
- `GWMemoir.General.exists_orientation_compactClass` — GWMemoir/General/MemoirOrientation.lean, line 209
- `GWMemoir.General.orientation_compactClass_unique` — GWMemoir/General/MemoirOrientation.lean, line 217

*What differs.*
- Paths in which $u$, $j$ and $J$ vary are not considered at this level. Continuity in $u$ and $j$ is proved for the orientation of $\bar\partial_J$; $J$ is fixed.
- Proposition 5.42 has no separate statement; it is contained in the invariance under morphisms.

### V5.11. Definition 5.43, Proposition 5.45: orientation with constraints

*narrower* · orientation condition on $H'$ · $u$, $J$ and $H$ do not vary

**HWZ (§5.11, Definitions 5.43, 5.44, Proposition 5.45, pp. 191–192).** Let $\Xi \subset S$ be a finite set at whose points the image of $Tu$ is a symplectic plane with the orientation of $T_zS$, and let $H_z$ be complements of these planes in $T_{u(z)}Q$. The operators on the sections with $\eta(z) \in H_z$ for $z \in \Xi$ have natural orientations, characterized by continuation along paths, in which $J$ and $H$ may vary, and by being complex if $H$ is invariant under $J$ and the operator is complex linear.

**Proved in Lean.** Let $q$ be a smooth parameter in good data centred at a map without nodes, close to the centre, for which $D\hat f(q)$ is Fredholm, and suppose there are $J$-invariant complements $H'_z$ of the images of $T_zw$ such that $H'_z \oplus T_zS \to T_{w(z)}Q$ preserves the orientations. There is exactly one orientation of the determinants over $\{D\hat f(q) + K\}$ which is complex for all such $H'$ and all subspaces $N$ of V5.13. Such $H'$ exist if the constraint points are a stabilization set for $w$, and always at the centre.

- `GWMemoir.General.GoodData.existsUnique_memoirOr` — GWMemoir/General/MemoirOrientation.lean, line 436
- `GWMemoir.General.GoodData.PosConstraints` — GWMemoir/General/MemoirConstraints.lean, line 450
- `GWMemoir.General.GoodData.nonempty_posConstraints_of_symplectic` — GWMemoir/General/MemoirConstraints.lean, line 842
- `GWMemoir.General.GoodData.nonempty_posConstraints_zero` — GWMemoir/General/MemoirConstraints.lean, line 854
- `GWMemoir.General.GoodData.memoirOr` — GWMemoir/General/MemoirOrientation.lean, line 454
- `GWMemoir.General.invariantComplement_reverses` — GWMemoir/General/MemoirConstraints.lean, line 332

*What differs.*
- The second property for every invariant complement does not hold as we read it. In $\mathbb C^2$ the plane $\{(z, c\bar z)\}$, $0 < c < 1$, is symplectic and has the invariant complement $\mathbb C \times 0$, but the sum reverses the orientation; this example is proved.
- With the condition that $H'_z \oplus T_zS \to T_{w(z)}Q$ preserves orientations, which is the convention of Proposition 5.53, it holds. The condition is automatic if the image of $T_zw$ is a complex line with its orientation.
- The characterization by paths in $J$ and $H$ is replaced by uniqueness over the convex class at one parameter.

### V5.12. Theorem 5.34: the complex orientation of the Cauchy–Riemann section

*hypotheses explicit* · values near the centres of the families

**HWZ (§5.11, Theorem 5.34, p. 187; proof pp. 206–208).** The Cauchy–Riemann section $\bar\partial_J$ of $W \to Z$ is orientable and has a natural orientation, called the complex orientation. At smooth maps without nodes it is the orientation of the operator $L_q$, and it is extended to maps with nodes by continuity.

**Proved in Lean.** Let $Q$ be closed, symplectic, of positive dimension, $J$ compatible, $0 < \delta_0 < 2\pi$, and take a covering by lifted families with estimates, in which also the smooth maps without nodes are covered by families centred at such maps with complex deformation spaces. An orientation $o$ of $\bar\partial_J$ is the one used in Theorem 1.12 if and only if it is continuous, preserved by all morphisms, and equal to $o_{L_q}$ of V5.11 at the smooth maps without nodes near the centres of these families which have constraints. In particular there is exactly one such orientation. Countable coverings of this kind exist for $\delta_0 < \delta_1 < \cdots < 2\pi$.

- `GWMemoir.General.isMemoirOrientation_iff_eq_gwOrientation` — GWMemoir/General/MemoirOrientationTheorem.lean, line 597
- `GWMemoir.General.gwOrientation` — GWMemoir/General/Theorem112Final.lean, line 253
- `GWMemoir.General.IsMemoirOrientation` — GWMemoir/General/MemoirOrientation.lean, line 600
- `GWMemoir.General.gwOrientation_isInvariantOrientation` — GWMemoir/General/MemoirOrientationTheorem.lean, line 578
- `GWMemoir.General.exists_orientationRep_of_coversSmoothPart` — GWMemoir/General/OrientationTypeAtlas.lean, line 129
- `GWMemoir.General.exists_countable_coversSmoothPart` — GWMemoir/General/OrientationTypeCover.lean, line 50

*What differs.*
- The orientation is constructed from complex structures on the tangent spaces near the centres of the families. The theorem identifies it with the memoir's orientation.
- The values are prescribed only at the maps without nodes in the open sets where these complex structures are defined and constraints exist. These maps are dense enough to determine the orientation.

### V5.13. Proposition 5.53: change of the constraints

*narrower* · only $\Xi_0=\emptyset$ · no product formula

**HWZ (§5.11, Definitions 5.47–5.52, Proposition 5.53, pp. 192–194).** Let $\Xi_0 \subset \Xi$ and let $N$ be a finite-dimensional complement of the sections with constraints on $\Xi$ in those with constraints on $\Xi_0$, oriented by its values at $\Xi \setminus \Xi_0$. For an operator $L$ with restriction $L'$ and the projection $P$ along $N$, the natural orientation of $L$, continued to $L' \circ P$, is the product of the orientations of $N$ and $L'$.

**Proved in Lean.** For $\Xi_0 = \emptyset$ the subspaces $N$ with $H^3 = N \oplus H^3_{H'}$ exist, together with the projection along $N$. For every $H'$ as in V5.11 the complex structure on the finite-dimensional quotient obtained from $N$ and $H'$ defines the same orientation as the one of the chart, and the orientation of V5.11 is complex for all $N$.

- `GWMemoir.General.GoodData.XiSubspace` — GWMemoir/General/MemoirConstraints.lean, line 462
- `GWMemoir.General.GoodData.nonempty_xiSubspace` — GWMemoir/General/MemoirConstraints.lean, line 866
- `GWMemoir.General.GoodData.XiSubspace.proj` — GWMemoir/General/MemoirConstraints.lean, line 499
- `GWMemoir.General.GoodData.PosConstraints.preservesRay_partJ` — GWMemoir/General/MemoirConstraints.lean, line 798
- `GWMemoir.General.GoodData.existsUnique_memoirOr` — GWMemoir/General/MemoirOrientation.lean, line 436

*What differs.*
- The formula for the orientation of $L' \circ P$ as a product is not a separate statement. Its convention enters through the orientation condition on $H'$ and the independence of $N$.
- Two nonempty sets $\Xi_0 \subset \Xi$ are not compared in this form; changes of the constraint points are treated in V5.15.

### V5.14. Proposition 5.54: operators with a finite-dimensional summand

*narrower* · $E$ is the deformation space

**HWZ (§5.11, Proposition 5.54, p. 195).** The orientations of Propositions 5.45 and 5.53 extend to operators on $E \oplus H^3_H$, where $E$ is an oriented finite-dimensional space, with the same characterization.

**Proved in Lean.** The orientation of V5.11 is from the start one for operators on $E \oplus H^3$, where $E$ is the complex deformation space of the marked surface. The complex structure is multiplication by $i$ on $E$ and $J(w)$ on the sections with values in $H'$, extended along $N$.

- `GWMemoir.General.GoodData.existsUnique_memoirOr` — GWMemoir/General/MemoirOrientation.lean, line 436
- `GWMemoir.General.GoodData.PosConstraints.tangentJ` — GWMemoir/General/MemoirConstraints.lean, line 591

*What differs.*
- A general oriented space $E$ is not treated. Theorem 5.34 uses only the deformation space, which is complex.

### V5.15. Theorem 5.63, Proposition 5.64, Lemma 5.65: change of the stabilization

*restated* · tangent maps in place of push-forwards

**HWZ (§5.11, Theorem 5.63, Proposition 5.64, p. 200; Lemma 5.65, p. 201).** A morphism between two un-noded local models of the same map, with different stabilization points, constraints and deformations, carries the complex orientation of one operator to that of the other (5.63). The case of additional points is treated first (5.64), and it rests on the fact that the Kodaira–Spencer map for additional marked points is compatible with the complex orientations (5.65).

**Proved in Lean.** For complex-linear effective deformations, adding marked points gives an isomorphism $V \times \prod T_{z_i}S \to H^1(S, Z \cup \{z_i\})$ which preserves the orientations. For two good families and smooth points $q$, $q'$ without nodes in the sets where the complex structures are defined, with isomorphic maps, the derivative of the transition from one family to the other is complex linear on the vectors whose finite part and values at the constraint points vanish, and it preserves the orientations of the finite-dimensional quotients.

- `GWMemoir.General.GoodData.exists_tangentChange` — GWMemoir/General/OrientationTangentSlices.lean, line 397
- `GWMemoir.General.exists_stabilizationChange` — GWMemoir/General/OrientationTransitionRay.lean, line 170
- `GWMemoir.General.exists_kodairaSlice` — GWMemoir/General/OrientationStabilizationSlices.lean, line 187
- `GWMemoir.General.StabSlice.exists_slice` — GWMemoir/General/OrientationStabilizationSlices.lean, line 335
- `GWMemoir.General.StabSlice.change_aux` — GWMemoir/General/OrientationStabilizationSlices.lean, line 498

*What differs.*
- The memoir compares orientations of operators under a morphism. Here the tangent map of the transition is compared with the complex structures; the statement on operators follows from it.
- The category of deformation germs and general morphisms is not formed.

### V5.16. Theorem 5.66, Proposition 5.68: invariance under isomorphisms

*restated* · stated for the whole section

**HWZ (§5.11, Theorem 5.66, p. 204; Proposition 5.68, p. 206).** In every un-noded local situation there is a preferred orientation, which is continued along paths and preserved by morphisms (5.66). Isomorphisms between the un-noded local models of the space of stable maps preserve the orientations of the linearizations (5.68).

**Proved in Lean.** The orientation of $\bar\partial_J$ is continuous on the smooth points of the object space and is preserved by every morphism between smooth objects, with or without nodes. At the smooth maps without nodes of V5.12 its value is the orientation of $L_q$.

- `GWMemoir.General.gwOrientation_isInvariantOrientation` — GWMemoir/General/MemoirOrientationTheorem.lean, line 578
- `GWMemoir.General.gwOrientation_eq_memoirOr` — GWMemoir/General/MemoirOrientation.lean, line 686
- `GWMemoir.General.gwOrientation_hasMemoirValues` — GWMemoir/General/MemoirOrientation.lean, line 692
- `GWMemoir.General.GoodData.exists_tangentChange` — GWMemoir/General/OrientationTangentSlices.lean, line 397

*What differs.*
- The two statements are read off from the orientation over the whole ep-groupoid; they are not stated for isolated local models.

### V5.17. Proposition 5.67: the linearization in the local model

*hypotheses explicit* · the compact term written out

**HWZ (§5.11, (5.88)–(5.91), Proposition 5.67, p. 206).** At a smooth point $q$ over a map $w$ without nodes the linearization of the local representative of $\bar\partial_J$ is, after the natural isomorphisms, an operator $L_q$ of the Cauchy–Riemann type on $E \oplus H^3_H$ up to compact terms, so it receives the natural orientation of $L_q$.

**Proved in Lean.** For good data at a map without nodes, a smooth parameter $q$ and isomorphisms $\Theta_q$, $\tilde\Phi_q$ given by the exponential map: $\Theta_q \circ D\hat f(q) = L_q \circ \tilde\Phi_q + K \circ D_2\exp$, where $L_q$ is the linearized Cauchy–Riemann operator at $w$ with its deformation term and $K$ is an operator of order zero, which is an sc$^+$-operator. So the difference is compact and $L_q$, carried to the chart, lies in the class $\{D\hat f(q) + K\}$.

- `GWMemoir.General.GoodData.exists_scPlus_thetaOp_comp` — GWMemoir/General/MemoirLinearization.lean, line 516
- `GWMemoir.General.GoodData.isCompactOperator_scDeriv_sub` — GWMemoir/General/MemoirLinearization.lean, line 527
- `GWMemoir.General.GoodData.exists_scPlus_linearization` — GWMemoir/General/MemoirLinearization.lean, line 496
- `GWMemoir.General.GoodData.linearizedAt` — GWMemoir/General/MemoirLinearization.lean, line 436
- `GWMemoir.General.GoodData.linearizedAt_mem_crClass` — GWMemoir/General/MemoirOrientationTheorem.lean, line 461
- `GWMemoir.General.memoirValue` — GWMemoir/General/MemoirOrientation.lean, line 582

*What differs.*
- The point $q$ need not be a solution; the term $K$ comes from $\bar\partial_Jw$ and the derivative of the identifications.

## Values of the invariant

*Not in the memoir: the numbers computed as a test of the definitions*

### V6.1. Constant spheres with three marked points: the triple intersection

*not in the memoir* · every closed symplectic target

**HWZ (Not in the memoir; cf. Theorem 1.12, p. 9).** The memoir computes no values. In the literature the invariant of the class $A = 0$, of genus $0$ and with three marked points, is the integral of the product of the three classes.

**Proved in Lean.** Let $Q$ be a closed symplectic manifold of dimension $2d > 0$, $\Psi$ the map of Theorem 1.12 for $A = 0$, $g = 0$, $m = 3$, and $\alpha_1, \alpha_2, \alpha_3$ closed forms with $\sum\deg\alpha_i = 2d$. Then $\Psi([\alpha_1], [\alpha_2], [\alpha_3])([1]) = \int_Q\alpha_1 \wedge \alpha_2 \wedge \alpha_3$, with the orientation of $Q$ given by $\omega$. The index is $2d$. In particular $\Psi([1], [1], [\tau])([1]) = \int_Q\tau$.

- `GWMemoir.General.IsGromovWittenMap.constant_eq_integral` — GWMemoir/General/GromovWittenConstant.lean, line 100
- `GWMemoir.General.isGromovWittenIndex_constant` — GWMemoir/General/GromovWittenConstant.lean, line 45
- `GWMemoir.General.IsGromovWittenMap.constant_one_one` — GWMemoir/General/GromovWittenConstant.lean, line 120

*What differs.*
- This holds for every weight sequence $0 < \delta_0 < \delta_1 < \cdots < 2\pi$ and does not depend on the choices, since $\Psi$ is unique.

### V6.2. A criterion for transversality without perturbation

*not in the memoir* · nodes allowed

**HWZ (Not in the memoir; cf. §1.4, p. 8).** The memoir remarks that in some cases the section $\bar\partial_J$ is already transversal for a suitable $J$, and that the classical theory then applies.

**Proved in Lean.** Call the type $(g, m, A)$ regular for $J$ if the linearized operator $D_u$ is onto at every $J$-holomorphic stable map $u$ of this type, on surfaces with or without nodes. Then for $J$ compatible the linearization of $\bar\partial_J$ is onto at every zero in the model of every covering. If the index is at least $1$, the multisection $\lambda = 0$ is an admissible perturbation with the canonical orientation.

- `GWMemoir.General.isLinSurjAt_of_isRegularType` — GWMemoir/General/SphereDegreeOneTransversal.lean, line 166
- `GWMemoir.General.IsRegularType` — GWMemoir/General/SphereDegreeOneTransversal.lean, line 88
- `GWMemoir.General.isInGeneralPosition_of_isRegularType` — GWMemoir/General/SphereDegreeOneTransversal.lean, line 183
- `GWMemoir.General.exists_canonicalPerturbation_of_isRegularType` — GWMemoir/General/SphereDegreeOneTransversal.lean, line 194
- `GWMemoir.General.GoodData.surjective_scDeriv_fill` — GWMemoir/General/TransversalCentre.lean, line 439

*What differs.*
- The gluing parameters do not enter the condition: it concerns only maps with the given nodes.

### V6.3. Spheres of degree one in $\mathbb P^1$: the index

*not in the memoir*

**HWZ (Not in the memoir; cf. Theorem 1.11, p. 8).** By the formula of Theorem 1.11 with $2n = 2$, $c_1(A) = 2$, $g = 0$ and $m = 3$ the index is $4 - 4 + 6 = 6$.

**Proved in Lean.** Let $Q = S^2 = \mathbb P^1$ with its area form and $A$ the class of the identity. For every compatible $J$ one has $c_1(A) = 2$, and the index for genus $0$ and three marked points is $6$.

- `GWMemoir.General.isGromovWittenIndex_sphereClass` — GWMemoir/General/SphereDegreeOneIndex.lean, line 315
- `GWMemoir.General.chernNumber_sphereClass` — GWMemoir/General/SphereDegreeOneIndex.lean, line 308
- `GWMemoir.General.sphereClass` — GWMemoir/General/SphereDegreeOneIndex.lean, line 295

### V6.4. Spheres of degree one in $\mathbb P^1$: regularity

*not in the memoir* · standard complex structure

**HWZ (Not in the memoir; cf. Theorem 1.12, p. 9).** In the classical theory the standard structure on $\mathbb P^1$ is regular for spheres of degree one.

**Proved in Lean.** For the standard complex structure of $S^2$ the type of genus $0$, three marked points and the class of the identity is regular: $D_u$ is onto at every holomorphic stable map of this type, also when a marked point lies on a constant component. So the linearization of $\bar\partial_J$ is onto at every zero, for every covering, and no perturbation is needed.

- `GWMemoir.General.isRegularType_sphereClass` — GWMemoir/General/SphereDegreeOneTransversal.lean, line 220
- `GWMemoir.General.isLinSurjAt_sphereClass` — GWMemoir/General/SphereDegreeOneTransversal.lean, line 236
- `GWMemoir.General.GoodData.surjective_op_of_sphereClass` — GWMemoir/General/SphereDegreeOneKernel.lean, line 227

### V6.5. Spheres of degree one in $\mathbb P^1$: the solutions

*not in the memoir*

**HWZ (Not in the memoir; cf. Theorem 1.12, p. 9).** The holomorphic maps $\mathbb P^1 \to \mathbb P^1$ of degree one are the Möbius transformations, and such a map with three marked points is determined by the three values.

**Proved in Lean.** For the standard structure every triple of different points $(w_0, w_1, w_2)$ of $S^2$ is the value of $\mathrm{ev}$ at a solution, given by the identity map with these marked points. Solutions with three different values have no nodes and trivial isotropy, and two of them with the same values are isomorphic. So $\mathrm{ev}$ is a bijection over the triples of different points.

- `GWMemoir.General.exists_solution_modelEv_eq` — GWMemoir/General/SphereDegreeOneSolutions.lean, line 271
- `GWMemoir.General.γ_eq_of_modelEv_eq` — GWMemoir/General/SphereDegreeOneSolutions.lean, line 262
- `GWMemoir.General.nodes_modelStableMap_eq_empty` — GWMemoir/General/SphereDegreeOneSolutions.lean, line 250
- `GWMemoir.General.subsingleton_isotropy_of_injective_ev` — GWMemoir/General/SphereDegreeOneSolutions.lean, line 255
- `GWMemoir.General.mobiusClass_mem_solutionSet` — GWMemoir/General/SphereDegreeOneSolutions.lean, line 203

### V6.6. Spheres of degree one in $\mathbb P^1$: the orientation

*not in the memoir* · three different marked values

**HWZ (Not in the memoir; cf. Theorem 5.34, p. 187).** The orientation of the solution set comes from the complex orientation of Theorem 5.34. One expects that $\mathrm{ev}$ carries it to the orientation of $(\mathbb P^1)^3$.

**Proved in Lean.** Let $y$ be a solution with three different marked values, on a sheet of the unperturbed solution set with the orientation of Theorem 1.12. Six vectors $v_1, \ldots, v_6$ tangent to the sheet at $y$ form a positive frame if and only if $d\,\mathrm{ev}(v_1), \ldots, d\,\mathrm{ev}(v_6)$ is a positive basis of $T_w(S^2)^3$, with the product of the complex orientations.

- `GWMemoir.General.isPos_orTangent_sphere_iff` — GWMemoir/General/SphereDegreeOneOrientation.lean, line 1216

### V6.7. Spheres of degree one in $\mathbb P^1$: the value one

*not in the memoir* · a value of the general theorem

**HWZ (Not in the memoir; cf. Theorem 1.12, p. 9).** The memoir computes no values. In the literature there is exactly one sphere of degree one in $\mathbb P^1$ through three given points, so the invariant for three point classes is $1$.

**Proved in Lean.** Let $0 < \delta_0 < \delta_1 < \cdots < 2\pi$. For $S^2$, the class of the identity, $g = 0$ and $m = 3$ there is exactly one map $\Psi$ with the integral formula of Theorem 1.12, and $\Psi([\alpha_1], [\alpha_2], [\alpha_3])([1]) = \int\alpha_1 \cdot \int\alpha_2 \cdot \int\alpha_3$ for all closed $2$-forms on $S^2$. The value is $1$ if the three integrals are $1$, and such forms exist.

- `GWMemoir.General.existsUnique_gromovWittenMap_sphereClass` — GWMemoir/General/SphereDegreeOneValue.lean, line 123
- `GWMemoir.General.IsGromovWittenMap.sphereClass_eq_prod` — GWMemoir/General/SphereDegreeOneValue.lean, line 89
- `GWMemoir.General.IsGromovWittenMap.sphereClass_eq_one` — GWMemoir/General/SphereDegreeOneValue.lean, line 105
- `GWMemoir.General.exists_closedForm_integral_one` — GWMemoir/General/SphereDegreeOneValue.lean, line 111

*What differs.*
- The value belongs to the map $\Psi$ of the general theorem. The standard structure and $\lambda = 0$ are used only to compute it.

### V6.8. Genus one, class zero, in a flat torus: the value $-1/24$

*not in the memoir* · a separate, explicit polyfold · constant $J_0$, target of dimension 2

**HWZ (Not in the memoir; cf. Theorem 1.12, p. 9).** The memoir computes no values. In the literature the invariant of genus $1$, class $0$ and one marked point is $-\frac{1}{24}\int c_{n-1}(Q) \cup \alpha$, which for a torus of real dimension two is $-\frac{1}{24}\int\alpha$.

**Proved in Lean.** Let $Q = E/\Lambda$ be a flat torus, $\dim_{\mathbb R}E = 2$, with a constant compatible structure $J_0$, and take an explicitly constructed polyfold of null-homotopic maps on tori and on the sphere with one pair of nodal points, with one marked point. For every pair which controls compactness there are admissible perturbations of $\bar\partial_{J_0}$ with the natural orientation, and for each of them $\int\mathrm{ev}^*\alpha = -\frac{1}{24}\int_{E/\Lambda}\alpha$ for every smooth $2$-form $\alpha$. For $\mathbb R^2/\mathbb Z^2$ and $dx \wedge dy$ the value is $-\frac{1}{24}$.

- `GWMemoir.g3g_main` — GWMemoir/G3E6.lean, line 61
- `GWMemoir.g3g_main_std` — GWMemoir/G3E6.lean, line 76
- `GWMemoir.G3gValue` — GWMemoir/G3G1.lean, line 289

*What differs.*
- The polyfold is constructed for this case. It is not proved that it agrees with the space of the general theory, so the value is not stated for the map $\Psi$ of Theorem 1.12.
- The domains are the tori $\mathbb C/(i\mathbb Z + \tau\mathbb Z)$ and the sphere with one node. That these are all domains is not proved.
- The factor from the space of stable curves $\overline{\mathcal M}_{1,1}$ is not included.

## Not formalized

*Statements of the memoir with no formal counterpart, and what is used in their place*

### G.1. Invariance under deformations of the symplectic form

*not formalized*

**HWZ (§1.4, p. 10).** The invariants do not change if $\omega$ is deformed through symplectic forms; the memoir indicates the argument with arcs of sections.

**Proved in Lean.** Not formalized. Independence of the compatible $J$ for a fixed $\omega$ is part of `gromovWitten_theorem_1_12`; a deformation of $\omega$ is not considered.


### G.2. Rationality of the invariants

*not formalized*

**HWZ (§1.4, p. 10).** For integral classes the invariants are rational numbers; the memoir says that this needs additional work.

**Proved in Lean.** Not formalized. The map $\Psi$ is defined on real cohomology, and nothing is stated about integral or rational classes.


### G.3. Remark 1.13: reference for the orientation and the integration theory

*not formalized*

**HWZ (§1.4, Remark 1.13, p. 10).** A remark on the definitions of orientation and integration for branched suborbifolds which are used in Theorem 1.12, with a reference to the general theory.

**Proved in Lean.** Not formalized as a statement, since it is a reference. The integration theory of the book on polyfolds is formalized in the library `Polyfold`, and Theorem 1.12 uses it.


### G.4. Connectedness of $\mathcal N_{g,m}$

*not formalized*

**HWZ (§2.1, Theorem 2.2, p. 12).** For $2g+m\geq 3$ the space $\mathcal N_{g,m}$ of stable noded surfaces of arithmetic genus $g$ with $m$ marked points is connected.

**Proved in Lean.** Not formalized. The proved parts of Theorem 2.2 (open, closed, compact, not empty) suffice for Theorem 1.12, which never uses that the space is connected.


### G.5. The complex manifolds $M(\mathcal G,\mathcal G')$ and the holomorphic orbifold structure

*not formalized*

**HWZ (§2.1, Theorem 2.14, pp. 21–22).** For the logarithmic profile the spaces of isomorphisms between uniformizing families are complex manifolds with locally biholomorphic source and target maps, so that $\mathcal N_{g,m}$ is a holomorphic orbifold.

**Proved in Lean.** Not formalized. The transitions are proved to be smooth, which gives the smooth structure of $\overline{\mathcal M}_{g,m}$; the holomorphic dependence is proved for the map which forgets a marked point.


### G.6. The natural orientation of $\mathcal N$ and $\overline{\mathcal M}_{g,m}$

*not formalized*

**HWZ (§2.1, Theorem 2.16, p. 24).** The smooth orbifold structures of the exponential profile are naturally oriented, by the complex structures of the logarithmic profile.

**Proved in Lean.** Not formalized. Theorem 1.12 is stated with cohomology classes of $\overline{\mathcal M}_{g,m}$, and only the solution sets of the perturbed Cauchy–Riemann section are oriented.


### G.7. Theorem 2.57 for arbitrary data

*not formalized*

**HWZ (§2.6, Theorem 2.57, p. 58).** The substitution operator $\Phi$ of a core-smooth family of holomorphic embeddings of necks is sc-smooth, with no condition except the memoir's (1)–(3).

**Proved in Lean.** Not formalized. It is proved under a normal form near $a=0$ (row V2.31), and the constructions of Chapter 3 use Theorem 5.1 for the isomorphisms between good families, for which the normal form is proved.


### G.8. General gluing profiles

*not formalized*

**HWZ (§2.1, Definition 2.1, p. 11).** A gluing profile is an arbitrary diffeomorphism $(0,1]\to[0,\infty)$.

**Proved in Lean.** Not formalized. Only the exponential and the logarithmic profile are defined; the memoir uses no other.


### G.9. Definition 3.24 and Lemma 3.25: metrics on the glued surfaces

*not formalized*

**HWZ (§3.3, Definition 3.24, Lemma 3.25, pp. 79–81).** The surfaces $S_a$ without their nodal points carry metrics $g_a$ which are standard on the necks and equal on the cores. For the isomorphisms $\varphi_k$ in the proof of Theorem 3.22 the gradients, measured in these metrics, are uniformly bounded.

**Proved in Lean.** Not formalized. These statements are used in the memoir inside the proof of Theorem 3.22; here the limit of the isomorphisms is obtained from `exists_limit_iso_fam` (V3.4), without metrics on $S_a$.


### G.10. Remark 3.23: on the compactness property

*not formalized*

**HWZ (§3.3, Remark 3.23, p. 78).** The remark announces that Theorem 3.22 will give the Hausdorff property and the complete regularity of $Z$, and says what is needed for the first of them alone.

**Proved in Lean.** Not formalized. It is a comment and is not used; the consequences for the topology and for ep-groupoids are V3.18 and V3.20.


### G.11. Lemma 3.32: the maps $\Phi_d$

*not formalized*

**HWZ (§3.4, Lemma 3.32, p. 87).** For every type $d$ the map $\Phi_d:\mathcal J_d\times\mathcal H_d\to Z_d$, which sends a complex structure and a map on a fixed noded surface to the class of the stable map, is continuous, open and surjective.

**Proved in Lean.** Not formalized. Second countability is proved with countably many good uniformizing families, see V3.19.


### G.12. Theorem 3.27: a dense sequence of smooth un-noded elements

*not formalized*

**HWZ (§3.4, Theorem 3.27, p. 83).** There is a sequence of smooth elements of $Z$ without nodes which is dense in $Z$.

**Proved in Lean.** Not formalized. It is not used; the un-noded points are dense in the charts by `isThin_typeSmoothPart`, and $Z$ is second countable.


### G.13. Remark 4.5: sc-plus multisections which vanish near the nodes

*not formalized*

**HWZ (§4.1, Remark 4.5, p. 100).** A remark on the choice of perturbations: one may use sc$^+$-multisections which are supported away from the nodes of the maps.

**Proved in Lean.** Not formalized. The remark is not used for Theorem 1.12: the perturbations come from the general transversality theorem, without a condition near the nodes.


### G.14. Lemma 4.19: the difference of the structures near the end

*not formalized*

**HWZ (§4.4, Lemma 4.19, p. 112).** For $\varepsilon > 0$ there is $R_\varepsilon$ such that the term of order one with coefficient $J(v) - J(0)$, cut off to $s \ge R$, has norm at most $\varepsilon$ on the two levels used, for all $R \ge R_\varepsilon$.

**Proved in Lean.** Not formalized. The regularity at a node (V4.13) is proved by another argument: first the weight is improved, then the order.


### G.15. Remark 4.27: centres which are not smooth

*not formalized*

**HWZ (§4.5, Remark 4.27, p. 122).** A variant of the scheme in which the centre of the chart is a map of level $0$ only, useful for compactness in symplectic field theory.

**Proved in Lean.** Not formalized. All families are centred at smooth maps, and every stable map lies in such a family.


### G.16. Lemma 4.28: compactness on a disc

*not formalized*

**HWZ (§4.6, Lemma 4.28, p. 126 (Proposition 5.4, p. 151)).** A bounded sequence in $H^{m+3}$ on the disc whose images under converging Cauchy–Riemann operators are the sum of a null sequence and a sequence bounded one level higher has, on a smaller disc, a convergent subsequence.

**Proved in Lean.** Not formalized. The compactness property 4.23 is proved for the whole surface at once, from parametrices which are uniform in the parameters (V4.14).


### G.17. Propositions 5.4 and 5.5: compactness for sequences of operators

*not formalized*

**HWZ (§5.4, Proposition 5.4, p. 151; §5.5, Proposition 5.5, p. 152).** Bounded sequences on the disc, or on glued necks of growing length, whose images under converging Cauchy–Riemann operators are a null sequence plus a sequence bounded one level higher, have convergent subsequences on smaller domains.

**Proved in Lean.** Not formalized. Parametrices of the linearized filled section with bounds uniform in the parameters give the compactness for the whole surface (V4.14).


### G.18. Lemma 5.6: operators with small coefficients

*not formalized*

**HWZ (§5.5, Lemma 5.6, p. 157).** An estimate for zero-order terms with small coefficients on the glued necks, and the surjectivity of the perturbed operators there, uniformly in the length of the neck.

**Proved in Lean.** Not formalized. It is a step for Proposition 5.5; the uniform parametrices take its place.


### G.19. Definitions 5.56, 5.57, Lemmas 5.58–5.61: deformation germs and morphisms

*not formalized*

**HWZ (§5.11, Definitions 5.56, 5.57, Lemmas 5.58–5.61, pp. 196–199).** Un-noded local situations, with a surface, constraints and a deformation germ, and the morphisms between them, which consist of an isomorphism and a linear map of the finite-dimensional parts.

**Proved in Lean.** Not formalized as a category. The transition maps between good families are compared directly (V5.15).


