# The construction cheatsheet: Chapter 19 in four layers

Appendix A of the book, "Construction Cheatsheet" (pp. 959–972), is the authors' guide to the
constructions of Chapter 19. It describes four layers. Each layer starts from combinatorial data
on groupoidal categories, with no topology, asks for a short list of checks, and returns
topological and sc-smooth structure. Each layer reuses the previous ones. This page follows the
appendix and names, for every step, the Lean declaration that delivers it.

The statements are in three files of `Polyfold/Chapter19/`:

* `ConstructionCheatsheetBasic.lean`: layers 1 and 2 (Theorems A.1.2, A.1.4, A.2.1);
* `ConstructionCheatsheetCovering.lean`: layers 3 and 4 (Theorem A.3.1, Summary A.4.3);
* `ConstructionCheatsheet.lean`: the same guide as a module docstring, and for every layer a
  construction that satisfies all its hypotheses.

Nothing is proved anew there. Each statement is assembled from the results of Chapters 17 and 19,
and each docstring gives its relation to the book: *as in the book*, *hypotheses explicit* (a
hypothesis the appendix leaves to the standing conventions is written out) or *restated* (the
closest statement available under the existing definitions). All Lean names below are in the
namespace `Polyfold.GroupoidalCategory`. Numbers and pages are those of the 2021 edition.

## Layer 1: a basic construction (§A.1; §§19.1–19.5)

**Start with** a groupoidal category `S`, a uniformizer construction `F`, which assigns to each
object `α` a set of uniformizers `Ψ : G ⋉ O → S` at `α`, and a transition construction `𝓕`, which
gives the transition sets `M(Ψ, Ψ')` and their structure maps. The pair `(F, 𝓕)` is a basic
construction.

**Check** two things. Every class of `|S|` must contain an object `α` with `F(α) ≠ ∅`; this makes
the natural topology `T` on `|S|` a topology. And `T` must be metrizable. The practical test is
the properness condition together with paracompactness, or properness together with second
countability.

**You get** the GCT `(S, T)`. Every `Ψ ∈ F(α)` becomes a local uniformizer. Every `M(Ψ, Ψ')`
becomes a metrizable M-polyfold, with `s` and `t` local sc-diffeomorphisms and the unit, the
inversion and the multiplication sc-smooth. Together these form the polyfold structure `(F, M)`,
so `((S, T), (F, M))` is a polyfold. If the domains `O` are tame, the polyfold is tame. If in
addition `F(α) ≠ ∅` for every object and every uniformizer is centred, its tame boundary is again
a polyfold.

| Step | Book label, page | Lean declaration | File |
|---|---|---|---|
| Groupoidal category | Def 19.1.1, p. 863 | `GroupoidalCategory` | Chapter17/GroupoidalCategory.lean |
| Uniformizer construction `F` | Defs 19.1.2, 19.1.3, pp. 864–865 | `UniformizerConstruction` | Chapter19/BasicConstruction.lean |
| Basic construction `(F, 𝓕)` | Defs 19.1.6, 19.1.7, pp. 867–868 | `BasicConstruction` | Chapter19/BasicConstruction.lean |
| Natural topology `T` | Def 19.2.1, Thm 19.2.2, p. 869 | `BasicConstruction.natTop` | Chapter19/NaturalTopology.lean |
| Properness and metrizability | Props 19.4.4, 19.4.5, Thm 19.4.6, Prop 19.4.7, pp. 883–885 | `BasicConstruction.theorem_A_1_2_properness` | Chapter19/ConstructionCheatsheetBasic.lean |
| M-polyfolds `M(Ψ, Ψ')` | Thm A.1.2 (1), p. 961; Thm 19.5.1, Cor 19.5.2, pp. 886–887 | `BasicConstruction.theorem_A_1_2_one` | Chapter19/ConstructionCheatsheetBasic.lean |
| GCT and local uniformizers | Thm A.1.2 (2), p. 961; Defs 17.1.1–17.1.6, pp. 744–746 | `BasicConstruction.theorem_A_1_2_two` | Chapter19/ConstructionCheatsheetBasic.lean |
| Polyfold structure `(F, M)` | Thm A.1.2 (3), p. 961; Def 17.1.8, p. 747; Thm 19.5.3, p. 888 | `BasicConstruction.theorem_A_1_2_three` | Chapter19/ConstructionCheatsheetBasic.lean |
| The polyfold `((S, T), (F, M))` | Thm A.1.4, p. 963 | `BasicConstruction.toCategoryPolyfold`, `BasicConstruction.theorem_A_1_4` | Chapter19/ConstructionCheatsheetBasic.lean |
| Tame boundary | p. 962; Thm 17.4.26, p. 809 | `BasicConstruction.theorem_A_1_2_tameBoundary` | Chapter19/ConstructionCheatsheetBasic.lean |
| Witnesses | | `reflectionBasic_theorem_A_1_4`, `z3Basic_theorem_A_1_2_tameBoundary` | Chapter19/ConstructionCheatsheet.lean |

Theorems A.1.2 and A.1.4 have their hypotheses explicit: `F(α) ≠ ∅` on every class is written out.
The appendix cites Theorem 19.4.6 for the equivalence "`T` metrizable ⇔ properness and
paracompactness". In the book the equivalence is Proposition 19.4.7, and Theorem 19.4.6 is its
direction from right to left. Both appear in `theorem_A_1_2_properness`. The tame boundary
statement also writes out the standing hypotheses of §17.4.

## Layer 2: a strong bundle over it (§A.2; §19.6)

**Start with** a functor `μ : S → Ban`, giving the category `E_μ` and the projection
`P : E_μ → S`. Add a strong bundle uniformizer construction `F̄`, whose members
`Ψ̄ : G ⋉ K → E_μ` lie over strong bundles `p : K → O`, and which induces `F`. With a strong
bundle transition construction this is a basic strong bundle construction. Its base is a layer-1
basic construction.

**Check** layer 1 for the base: class uniformizers, and `T` metrizable. Then check the coherency
condition: every change of description `C = H'⁻¹ ∘ H` must be a strong bundle isomorphism. For a
basic strong bundle construction, coherency follows from the transition data.

**You get** a metrizable topology `T̄` on `|E_μ|`, with `|P|` continuous and onto, every `|Ψ̄|` an
open embedding, and the zero section an embedding. Every `p : M(Ψ̄, Ψ̄') → M(Ψ, Ψ')` is a strong
bundle over the layer-1 M-polyfold. Its `s` and `t` are local strong bundle isomorphisms, the
unit and the multiplication are strong bundle maps, and the inversion is a strong bundle
isomorphism. Any strong bundle structure on `p` for which `s` is, near every fibre, a strong
bundle isomorphism agrees with this one (the comparison of p. 905).

| Step | Book label, page | Lean declaration | File |
|---|---|---|---|
| `μ : S → Ban`, `E_μ`, `P` | §19.6, p. 891 | `BanFunctor`, `BanFunctor.cat`, `BanFunctor.proj` | Chapter19/StrongBundleUniformizer.lean |
| Strong bundle uniformizer construction `F̄` | Defs 19.6.1, 19.6.3, pp. 891–892 | `StrongBundleUniformizerConstruction` | Chapter19/StrongBundleUniformizer.lean |
| Basic strong bundle construction | Def 19.6.6, p. 896 | `BasicStrongBundleConstruction` | Chapter19/StrongBundleTransition.lean |
| Topology `T̄` on `\|E_μ\|` | Def 19.6.7, Thm 19.6.8, p. 897; Prop 19.6.9, p. 898 | `BasicStrongBundleConstruction.topE` | Chapter19/StrongBundleTopology.lean |
| Coherency | Def 19.6.15, p. 902 | `StrongBundleUniformizerConstruction.IsCoherent` | Chapter19/StrongBundleAlternative.lean |
| Strong bundles `M(Ψ̄, Ψ̄') → M(Ψ, Ψ')` | Thm 19.6.13, p. 900; comparison, p. 905 | `bundleBar`, `BasicStrongBundleConstruction.theorem_19_6_13` | Chapter19/StrongBundleTheorem.lean |
| Theorem A.2.1 | Thm A.2.1, p. 966 | `BasicStrongBundleConstruction.theorem_A_2_1` | Chapter19/ConstructionCheatsheetBasic.lean |
| Witness | | `reflBanBasic_theorem_A_2_1` | Chapter19/ConstructionCheatsheet.lean |

Theorem A.2.1 is restated. The appendix takes coherency as the hypothesis and builds everything
from `F̄` and the base transition construction `𝓕`. The formalization of §19.6 builds `T̄` and the
transition bundles from a strong bundle transition construction, and coherency is then a
conclusion. The construction from coherency alone is carried out in §19.8, for the bundle `P_B` of
a covering square (layer 4). The vector bundle GCT of Definition 17.7.1 and the strong polyfold
bundle construction of Definition 17.7.4 are not formed. Chapter 17's `μ` has normed fibres,
while Chapter 19's has Banachable ones, so the theorem states the content of those definitions
listed above instead.

## Layer 3: a finite-to-one covering (§A.3; §19.7)

**Start with** a finite-to-one covering functor `P : A → B` between groupoidal categories. Add a
proper covering uniformizer construction `F̂`, whose members are pairs `(Ψ, Ψ̂)` of a uniformizer
of `B` and a covering uniformizer of `A` over it. Add a transition construction `𝓕` for the
induced `F` of `B`. This is a basic construction for `P`, and its underlying `(F, 𝓕)` is a
layer-1 basic construction for `B`.

**Check** layer 1 for `B`: class uniformizers, and `T_{|B|}` metrizable. Then check that the top
target maps `t̂ : M(Ψ̂, Ψ̂') → E'` are continuous (`IsCompatible`). This is how the opening of §19.7
is read here, and without it `t̂` need not be continuous.

**You get** natural metrizable topologies on `|A|` and `|B|`, and the GCTs `A` and `B`. `P` is a
proper covering functor (Definition 17.8.1), and `|P|` is continuous and onto. Every
`M(Ψ̂, Ψ̂')` is an M-polyfold, the only one for which `p : M(Ψ̂, Ψ̂') → M(Ψ, Ψ')` is a surjective
local sc-diffeomorphism, and the structural diagrams are sc-smooth. Together these form a proper
polyfold covering structure `(F̂, M)`.

| Step | Book label, page | Lean declaration | File |
|---|---|---|---|
| Finite-to-one covering functor | Def 19.7.1, p. 906 | `IsFiniteToOneCovering` | Chapter19/CoveringConstruction.lean |
| Proper covering uniformizer construction `F̂` | Defs 19.7.3, 19.7.7, pp. 906, 908 | `CoveringUniformizerConstruction` | Chapter19/CoveringConstruction.lean |
| Basic construction for `P` | Def 19.7.11, p. 910 | `CoveringBasicConstruction` | Chapter19/CoveringConstruction.lean |
| Continuity of `t̂` | opening of §19.7 | `CoveringBasicConstruction.IsCompatible` | Chapter19/CoveringTopology.lean |
| Topology on `\|A\|` | Def 19.7.16, p. 916; Thm 19.7.25, pp. 925–926 | `CoveringBasicConstruction.natTopA` | Chapter19/CoveringOrbitTopology.lean |
| M-polyfolds `M(Ψ̂, Ψ̂')`, structural diagrams | Thm A.3.1 (1), p. 969; Prop 19.7.26, Def 19.7.27, Thm 19.7.28 (1), pp. 926–928 | `CoveringBasicConstruction.theorem_A_3_1_one` | Chapter19/ConstructionCheatsheetCovering.lean |
| GCTs, `P` proper covering | Thm A.3.1 (2), p. 970; Def 17.8.1, p. 828 | `CoveringBasicConstruction.theorem_A_3_1_two` | Chapter19/ConstructionCheatsheetCovering.lean |
| Proper polyfold covering structure | Thm A.3.1 (3), p. 970; Def 17.8.13, p. 836; Thm 19.7.28 (3), pp. 928–929 | `CoveringBasicConstruction.theorem_A_3_1_three` | Chapter19/ConstructionCheatsheetCovering.lean |
| Witness | | `absBasic_theorem_A_3_1` | Chapter19/ConstructionCheatsheet.lean |

Theorem A.3.1 has its hypotheses explicit: `IsCompatible` and the class uniformizers are written
out. Subsection A.3.2 (p. 969) describes `T_{|A|}` through `|P|` being a surjective local
homeomorphism. For the absolute-value covering `absBasic`, `|P|` is not injective on any
neighbourhood of the class of `(1, 0)` (`not_theorem_19_7_25_four_b`, `not_proposition_19_7_18`).
So `|P|` is stated as continuous, surjective and a proper covering, which is what Theorem A.3.1 (2)
asks.

## Layer 4: a covering of strong bundles (§A.4; §19.8)

**Start with** a bundle covering square `𝔈`. It consists of a finite-to-one covering `P : A → B`,
functors `μ_A`, `μ_B` into Ban, and a natural transformation `Θ : μ_A → μ_B ∘ P`. Add a
uniformizer construction `F̃`, whose members are squares `(Γ̂, Γ, Ψ̂, Ψ)` of uniformizers, and a
compatible transition construction. Together these form a basic construction for `𝔈`.

**Check** layer 1 for `B`, coherency of `(F̄, 𝓕)` for `P_B : E_B → B` (layer 2), and continuity of
the top target maps (layer 3).

**You get** natural metrizable topologies on `|A|`, `|B|`, `|E_A|` and `|E_B|`. For members
`Γ̂, Γ̂'`, the map `p̂ : M(Γ̂, Γ̂') → M(Γ, Γ')` over `p : M(Ψ̂, Ψ̂') → M(Ψ, Ψ')` is a proper strong
bundle covering square, and the source and target maps are local isomorphisms. The inversion is
an isomorphism, and the unit and the multiplication are strong bundle maps, all between proper
strong bundle covering squares.

| Step | Book label, page | Lean declaration | File |
|---|---|---|---|
| Bundle covering square `𝔈` | Def 19.8.7, p. 941 | `BundleCoveringSquare` | Chapter19/CoveringSquare.lean |
| Uniformizer construction `F̃` | Defs 19.8.10, 19.8.13, pp. 943, 948 | `SquareUniformizerConstruction` | Chapter19/CoveringSquareTheorem.lean |
| Basic construction for `𝔈` | Defs 19.8.14, 19.8.15, pp. 948–949 | `SquareBasicConstruction` | Chapter19/CoveringSquareTheorem.lean |
| Topologies on `\|E_B\|`, `\|E_A\|` from coherency | Def 19.8.20, Lemma 19.8.21, p. 956 | `natTopEB`, `natTopEA` | Chapter19/CoveringSquareTopology.lean |
| Metrizable `\|A\|`, `\|B\|`, `\|E_A\|`, `\|E_B\|` | A.4.3, p. 972; Thm 19.8.22, pp. 956–957 | `SquareBasicConstruction.summary_A_4_3_one` | Chapter19/ConstructionCheatsheetCovering.lean |
| Proper strong bundle covering squares, `s`, `t` | A.4.3, p. 972; Def 19.8.19, p. 954; Thm 19.8.22 | `SquareBasicConstruction.summary_A_4_3_two` | Chapter19/ConstructionCheatsheetCovering.lean |
| Inversion, unit, multiplication | A.4.3, p. 972; Thm 19.8.22 | `SquareBasicConstruction.summary_A_4_3_three` | Chapter19/ConstructionCheatsheetCovering.lean |
| Witness | | `absSqBasic_summary_A_4_3` | Chapter19/ConstructionCheatsheet.lean |

A.4.3 has its hypotheses explicit: `IsCompatible` is written out, as in layer 3. The full
statement, with the commuting faces of every cube, is `SquareBasicConstruction.theorem_19_8_22_hyp`
(Chapter19/CoveringSquareFibredProper.lean).

## The dependencies

```
basic construction (F, 𝓕)                                 Def 19.1.7
  → natural topology T on |S|                             Def 19.2.1
  → T metrizable (properness + paracompact)               Prop 19.4.7
  → GCT (S, T) + polyfold ((S, T), (F, M))                Thm 19.5.3, Thm A.1.4
  → (+ μ, coherency)   strong bundle E_μ → S              Thm 19.6.13, Thm A.2.1
  → (+ P)              covering A → B                     Thm 19.7.28, Thm A.3.1
  → (+ Θ)              covering square E_A → E_B          Thm 19.8.22, A.4.3
```

Each arrow adds one piece of data or one check. Layers 2, 3 and 4 each contain a copy of layer 1:
`BasicStrongBundleConstruction.base`, `CoveringBasicConstruction.toBasic`, and, for
`Bs : SquareBasicConstruction S`, the basic construction `(Bs.Ft.toPullback.toCBC Bs.T.𝓕).toBasic`.

## How to read the theory with this

Read the four structures first, in this order: `BasicConstruction` (with `UniformizerConstruction`
and `TransitionConstruction` in Chapter19/BasicConstruction.lean), `BasicStrongBundleConstruction`,
`CoveringBasicConstruction` and `SquareBasicConstruction`. They are the data. Then read the
checks: `HasClassUniformizers`, `natTop` and `PropernessV2` for layer 1, `IsCoherent` for layer 2,
`IsCompatible` for layers 3 and 4. Then read the targets in Chapter 17: `GCT` (Definition 17.1.1),
`PolyfoldConstruction` and `CategoryPolyfold` (Definition 17.1.8),
`GroupoidFunctor.IsProperCoveringGCT` (Definition 17.8.1) and
`IsProperStrongBundleCoveringSquare` (Definition 19.8.19). With these in hand, each statement in
`ConstructionCheatsheetBasic.lean` and `ConstructionCheatsheetCovering.lean` reads as "data plus
checks gives target", and its docstring points to the section of Chapter 19 where the proof lives.
The witnesses in `ConstructionCheatsheet.lean` show that the hypotheses of each layer can be met.
