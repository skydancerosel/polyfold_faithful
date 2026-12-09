import Polyfold.Chapter19.CoveringPolyfold
import Polyfold.Chapter19.CoveringSquareFibredProper

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Appendix A "Construction
Cheatsheet", §A.3 "Finite-to-One Covering Functors" (pp. 968–970) and §A.4 "Coverings of Strong
Bundles" (pp. 970–972).  Numbers and pages are the 2021 text's.

# Construction cheatsheet, layers 3 and 4: coverings and covering squares

The guide to the four layers is the module docstring of `ConstructionCheatsheet`; layers 1 and 2
are in `ConstructionCheatsheetBasic`.  Nothing is proved anew here: every statement is assembled
from the results of §§19.7–19.8.

## The text, paraphrased

(Theorem A.3.1) For a finite-to-one covering functor `P : A → B` and a basic construction
`(F̂, 𝓕)` for `P` whose underlying `(F, 𝓕)` has metrizable `T_{|B|}`: (1) the `M(Ψ̂, Ψ̂')` and
`M(Ψ, Ψ')` have natural M-polyfold structures with `p` a surjective local sc-diffeomorphism and
the structural diagrams sc-smooth; (2) `A`, `B` are GCTs and `P` is a proper covering functor
(Definition 17.8.1); (3) `F̂` consists of proper covering uniformizers and gives a proper polyfold
covering structure `(F̂, M)`.  (A.4.3) A basic construction `(F̃, 𝓕)` for a covering square gives
metrizable topologies on `|A|`, `|B|`, `|E_A|`, `|E_B|`, proper strong bundle covering squares
`M(Γ̂, Γ̂') → M(Γ, Γ')` over `M(Ψ̂, Ψ̂') → M(Ψ, Ψ')`, local isomorphisms `s`, `t`, an
isomorphism `ι`, and strong bundle maps `u`, `m` between such squares (Theorem 19.8.22).

## What is formalized (namespace `Polyfold.GroupoidalCategory`)

* **Theorem A.3.1**: `CoveringBasicConstruction.theorem_A_3_1_one`, `theorem_A_3_1_two`,
  `theorem_A_3_1_three`.
* **A.4.3**: `SquareBasicConstruction.summary_A_4_3_one`, `summary_A_4_3_two`,
  `summary_A_4_3_three`.

## Readings

* `IsCompatible` (every top target map `t̂ : M(Ψ̂, Ψ̂') → E'` is continuous) is written out: it is
  the reading of the opening of §19.7 under which §§19.7–19.8 are formalized (the `_hyp` forms
  of Theorems 19.7.25, 19.7.28 and 19.8.22); without it `t̂` need not be continuous
  (`proposition_19_7_15_two_without_compatible`).  `HasClassUniformizers` is the standing
  reading `F(α) ≠ ∅` of §17.1, as in layer 1.
* Subsection A.3.2 describes `T_{|A|}` through `|P|` being a surjective local homeomorphism.  For
  the absolute-value covering `absBasic`, `|P|` is not injective on any neighbourhood of the class
  of `(1, 0)` (`not_theorem_19_7_25_four_b`, `not_proposition_19_7_18`), so `|P|` is stated as
  continuous, surjective, with finite fibres and evenly covered (Definition 17.8.1), which is
  what Theorem A.3.1 (2) asks.
-/

set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace

noncomputable section

namespace Polyfold

universe u

namespace GroupoidalCategory

open GroupoidStr (TransitionSet)

variable {A B : GroupoidalCategory.{u}}

/-! ### A.3 Finite-to-one covering functors -/

namespace CoveringBasicConstruction

variable {P : GroupoidFunctor A.toGroupoidStr B.toGroupoidStr} (Bh : CoveringBasicConstruction P)
  (hP : IsFiniteToOneCovering P) (hC : Bh.IsCompatible) (hU : Bh.HasClassUniformizers)
  (hm : @MetrizableSpace B.OrbitSpace (Bh.toBasic.natTop hU.toBasic))

include hC hU hm in
/-- **2021 Theorem A.3.1 (1), p. 969**: "`p : M(Ψ̂, Ψ̂') → M(Ψ, Ψ')` is a surjective local
sc-diffeomorphism".  For members `Ψ̂, Ψ̂'` of `F̂`: `M(Ψ, Ψ')` carries the M-polyfold structure of
layer 1 and `M(Ψ̂, Ψ̂')` the structure of Proposition 19.7.26 (pp. 926–927), for which `p` is a
surjective local sc-diffeomorphism and which is the only one with this property; in the
structural diagrams (Definition 19.7.27, p. 928) the bottom and top source and target maps are
local sc-diffeomorphisms, the inversions sc-diffeomorphisms, the units sc-smooth (Theorem
19.7.28 (1), p. 928; the multiplications are in `theorem_19_7_28_one_hyp`).

Relation to the book: hypotheses explicit (`IsCompatible`, `HasClassUniformizers`). -/
theorem theorem_A_3_1_one (x y : Bh.hatU.Unif) :
    haveI := Bh.t2Space_MHat hP
    haveI := Bh.paracompactSpace_MHat hP
    ((Bh.hatPolyfold hP x y).IsLocalScDiffeo (Bh.basePolyfold x y) (Bh.pB x y) ∧
      Surjective (Bh.pB x y)) ∧
    (∀ Q : MPolyfold (Bh.MHat x y), Q.IsLocalScDiffeo (Bh.basePolyfold x y) (Bh.pB x y) →
      Q.IsScDiffeoOn (Bh.hatPolyfold hP x y) id id univ univ) ∧
    ((Bh.basePolyfold x y).IsLocalScDiffeo x.toUnif.1.P
        (fun a : Bh.MB x y => (a : x.toUnif.1.Trans y.toUnif.1).src) ∧
      (Bh.basePolyfold x y).IsLocalScDiffeo y.toUnif.1.P
        (fun a : Bh.MB x y => (a : x.toUnif.1.Trans y.toUnif.1).tgt) ∧
      (Bh.hatPolyfold hP x y).IsLocalScDiffeo x.Ψh.E.PObj (Bh.srcHat x y) ∧
      (Bh.hatPolyfold hP x y).IsLocalScDiffeo y.Ψh.E.PObj (Bh.tgtHat x y)) ∧
    ((Bh.basePolyfold x y).IsScDiffeoOn (Bh.basePolyfold y x)
        (fun a : Bh.MB x y => Bh.toBasic.rep.toTr (a : x.toUnif.1.Trans y.toUnif.1).inv)
        (fun a : Bh.MB y x => Bh.toBasic.rep.toTr (a : y.toUnif.1.Trans x.toUnif.1).inv)
        univ univ ∧
      (Bh.hatPolyfold hP x y).IsScDiffeoOn (Bh.hatPolyfold hP y x) (Bh.invHat x y)
        (Bh.invHat y x) univ univ) ∧
    (x.toUnif.1.P.IsScSmoothMap (Bh.basePolyfold x x)
        (fun o => Bh.toBasic.rep.toTr (TransitionSet.unit o : x.toUnif.1.Trans x.toUnif.1)) ∧
      x.Ψh.E.PObj.IsScSmoothMap (Bh.hatPolyfold hP x x) (Bh.unitHat x)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := Bh.theorem_19_7_28_one_hyp hP hC hU hm x y x
  exact ⟨h1, (Bh.proposition_19_7_26 hP hU hm x y).2.2.1, h2, h3, h4⟩

/-- **2021 Theorem A.3.1 (2), p. 970**: "`P : A → B` is a proper covering functor in the sense of
Definition 17.8.1".  `T_{|A|}` (Definition 19.7.16) is metrizable, `|P|` is continuous and onto
(Theorem 19.7.25 (1), p. 925), `A` and `B` with their natural topologies are the GCTs `gctA`,
`gctB` (Theorem 19.7.25 (2)), and `P` is a proper covering functor between them (Definition
17.8.1, p. 828; Theorem 19.7.25 (3), Theorem 19.7.28 (2), p. 928).

Relation to the book: hypotheses explicit (`IsCompatible`, `HasClassUniformizers`). -/
theorem theorem_A_3_1_two :
    @MetrizableSpace _ (Bh.natTopA hP hC hU) ∧
      Continuous[Bh.natTopA hP hC hU, Bh.toBasic.natTop hU.toBasic] P.orbitMap ∧
      Surjective P.orbitMap ∧
      (Bh.gctA hP hC hU hm).toGroupoidalCategory = A ∧
      (Bh.gctB hU hm).toGroupoidalCategory = B ∧
      @GroupoidFunctor.IsProperCoveringGCT (Bh.gctA hP hC hU hm) (Bh.gctB hU hm) P :=
  let h := Bh.theorem_19_7_25_one_hyp hP hC hU hm
  ⟨h.1, h.2.1, h.2.2, rfl, rfl, (Bh.theorem_19_7_28_two_hyp hP hC hU hm).2.2.2.2.2.2⟩

/-- **2021 Theorem A.3.1 (3), p. 970**: "a proper polyfold covering structure `(F̂, M)` for
`P : A → B`".  The proper covering uniformizers (Definition 17.8.10, p. 834) of the
construction `toProperPolyfoldCoveringStructure` are exactly the members of `F̂`; its polyfold
structure of `B` is the one of layer 1, its M-polyfolds on the `M(Ψ̂, Ψ̂')` are those of
Proposition 19.7.26, with every `p` onto; so `(F̂, M)` is a proper polyfold covering structure
(Definition 17.8.13, p. 836) and `P` a proper polyfold covering functor (Theorem 19.7.28 (3),
pp. 928–929).

Relation to the book: hypotheses explicit (`IsCompatible`, `HasClassUniformizers`). -/
theorem theorem_A_3_1_three :
    (∀ (β : B.Obj) (V : @ProperCoveringUniformizer (Bh.gctA hP hC hU hm) (Bh.gctB hU hm) P β),
      V ∈ (Bh.toProperPolyfoldCoveringStructure hP hC hU hm).toC.F β ↔
        ∃ (Ψh : CoveringUniformizer P β) (hmem : Ψh ∈ Bh.hatU.F β),
          V = Bh.toProperCoveringUniformizer hP hC hU hm Ψh hmem) ∧
    (Bh.toProperPolyfoldCoveringStructure hP hC hU hm).SB = Bh.toBasic.toPolyfoldConstruction hm ∧
    (∀ U U' : (Bh.toProperPolyfoldCoveringStructure hP hC hU hm).toC.Unif,
      (Bh.toProperPolyfoldCoveringStructure hP hC hU hm).MH U U' =
        Bh.hatPolyfold hP (Bh.unifOf hP hC hU hm U) (Bh.unifOf hP hC hU hm U') ∧
      Surjective fun a => (ProperCoveringUniformizer.transMap U.unif U'.unif a :
        (Bh.toProperPolyfoldCoveringStructure hP hC hU hm).BaseTr U U')) ∧
    (Bh.toProperPolyfoldCoveringFunctor hP hC hU hm).P = P :=
  Bh.theorem_19_7_28_three_hyp hP hC hU hm

end CoveringBasicConstruction

/-! ### A.4 Coverings of strong bundles -/

namespace SquareBasicConstruction

variable {S : BundleCoveringSquare A B} (Bs : SquareBasicConstruction S)
  (hC : (Bs.Ft.toPullback.toCBC Bs.T.𝓕).IsCompatible)

/-- **2021 A.4.3, p. 972, the topologies**: "natural metrizable topologies for `|A|`, `|B|`,
`|E_A|` and `|E_B|`".  For a basic construction `(F̃, 𝓕)` of the covering square (Definition
19.8.15, p. 949): `T_{|B|}` is metrizable (Definition 19.8.14 (1), p. 948), and so are
`T_{|A|}` (Theorem 19.7.25), `T̄_B` on `|E_B|` (Definition 19.6.7 for `(F̄, 𝓕)`, built from
coherence) and `T̄_A` on `|E_A|` (Definition 19.8.20, Lemma 19.8.21, p. 956); Theorem 19.8.22
(pp. 956–957).

Relation to the book: hypotheses explicit (`IsCompatible`). -/
theorem summary_A_4_3_one :
    @MetrizableSpace _ ((Bs.Ft.toPullback.toCBC Bs.T.𝓕).toBasic.natTop
        Bs.T.hasClassUniformizers.toBasic) ∧
      @MetrizableSpace _ ((Bs.Ft.toPullback.toCBC Bs.T.𝓕).natTopA S.isFiniteToOneCovering hC
        Bs.T.hasClassUniformizers) ∧
      @MetrizableSpace _ (Bs.Ft.toPullback.natTopEB Bs.T.𝓕 Bs.T.isCoherent
        Bs.T.hasClassUniformizers) ∧
      @MetrizableSpace _ (Bs.Ft.natTopEA Bs.T.𝓕 Bs.T.isCoherent hC Bs.T.hasClassUniformizers) :=
  let h := Bs.theorem_19_8_22_hyp hC
  ⟨Bs.T.metrizable, h.1.1, h.1.2.1, h.1.2.2.1⟩

/-- **2021 A.4.3, p. 972, the transition squares**: "a proper strong bundle covering square".
For members `Γ̂, Γ̂'` of `F̃`, the square `p̂ : M(Γ̂, Γ̂') → M(Γ, Γ')` over
`p : M(Ψ̂, Ψ̂') → M(Ψ, Ψ')` is a proper strong bundle covering square (Definition 19.8.19,
p. 954), and the source and target maps of `M(Γ̂, Γ̂')` and of `M(Γ, Γ')` are, near every point,
strong bundle isomorphisms onto open sets (the local isomorphisms `K ← M(Γ̂, Γ̂') → K'`);
Theorem 19.8.22 (pp. 956–957).

Relation to the book: hypotheses explicit (`IsCompatible`). -/
theorem summary_A_4_3_two (X Y : Bs.Ft.Unif) :
    IsProperStrongBundleCoveringSquare (Bs.Ft.bundleSq Bs.T.𝓕 X Y)
      (Bs.Ft.toPullback.bundleG Bs.T.𝓕 X.toPU Y.toPU)
      (Bs.Ft.toPullback.pBmap Bs.T.𝓕 X.toPU Y.toPU) (Bs.Ft.pbarSq Bs.T.𝓕 X Y) ∧
    (∀ a, ∃ (U : Set (Bs.Ft.toPullback.MHatB Bs.T.𝓕 X.toPU Y.toPU))
      (U' : Set X.x.Ψh.ObjE), a ∈ U ∧
      (Bs.Ft.bundleSq Bs.T.𝓕 X Y).IsStrongBundleIsoOn X.x.K.BWh
        (Bs.Ft.isStrongBundleMap_srcSq Bs.T.𝓕 X Y) U U') ∧
    (∀ a, ∃ (U : Set (Bs.Ft.toPullback.MHatB Bs.T.𝓕 X.toPU Y.toPU))
      (U' : Set Y.toPU.x.Ψh.ObjE), a ∈ U ∧
      (Bs.Ft.bundleSq Bs.T.𝓕 X Y).IsStrongBundleIsoOn Y.x.K.BWh
        (Bs.Ft.isStrongBundleMap_tgtSq Bs.T.𝓕 X Y Bs.T.isCoherent hC) U U') ∧
    (∀ k, ∃ (U : Set (Bs.Ft.toPullback.MBase Bs.T.𝓕 X.toPU Y.toPU))
      (U' : Set X.toPU.x.Ψh.Ψ.O), k ∈ U ∧
      (Bs.Ft.toPullback.bundleG Bs.T.𝓕 X.toPU Y.toPU).IsStrongBundleIsoOn X.x.K.BW
        (Bs.Ft.isStrongBundleMap_srcG Bs.T.𝓕 X Y) U U') ∧
    ∀ k, ∃ (U : Set (Bs.Ft.toPullback.MBase Bs.T.𝓕 X.toPU Y.toPU))
      (U' : Set Y.toPU.x.Ψh.Ψ.O), k ∈ U ∧
      (Bs.Ft.toPullback.bundleG Bs.T.𝓕 X.toPU Y.toPU).IsStrongBundleIsoOn
        Y.toPU.x.bun.bundle
        (Bs.Ft.toPullback.isStrongBundleMap_tgtGmap Bs.T.𝓕 X.toPU Y.toPU Bs.T.isCoherent)
        U U' :=
  (Bs.theorem_19_8_22_hyp hC).1.2.2.2 X Y

/-- **2021 A.4.3, p. 972, the structure maps**: "the unit map and the multiplication map are strong
bundle maps".  The inversions `ι` of `M(Γ̂, Γ̂')` and of `M(Γ, Γ')` are strong bundle isomorphisms,
compatible with `m̂` and `p̂` (an isomorphism of proper strong bundle covering squares); the
units are strong bundle maps, from the proper square `K` (`Ξ` over `τ`); the multiplications are
strong bundle maps, from the proper square `p̂ ₛ×ₜ p̂` over `p ₛ×ₜ p`; Theorem 19.8.22
(pp. 956–957), the commuting faces being in `theorem_19_8_22_hyp`.

Relation to the book: hypotheses explicit (`IsCompatible`). -/
theorem summary_A_4_3_three :
    (∀ X Y : Bs.Ft.Unif,
      (Bs.Ft.bundleSq Bs.T.𝓕 X Y).IsStrongBundleIso (Bs.Ft.bundleSq Bs.T.𝓕 Y X)
        (Bs.Ft.invH Bs.T.𝓕 X Y) (Bs.Ft.invSq Bs.T.𝓕 X Y) (Bs.Ft.invH Bs.T.𝓕 Y X)
        (Bs.Ft.invSq Bs.T.𝓕 Y X) ∧
      (Bs.Ft.toPullback.bundleG Bs.T.𝓕 X.toPU Y.toPU).IsStrongBundleIso
        (Bs.Ft.toPullback.bundleG Bs.T.𝓕 Y.toPU X.toPU)
        (Bs.Ft.toPullback.invB Bs.T.𝓕 X.toPU Y.toPU) (Bs.Ft.toPullback.invG Bs.T.𝓕 X.toPU Y.toPU)
        (Bs.Ft.toPullback.invB Bs.T.𝓕 Y.toPU X.toPU) (Bs.Ft.toPullback.invG Bs.T.𝓕 Y.toPU X.toPU) ∧
      (∀ h, Bs.Ft.mSq Bs.T.𝓕 Y X (Bs.Ft.invSq Bs.T.𝓕 X Y h) =
        Bs.Ft.invH Bs.T.𝓕 X Y (Bs.Ft.mSq Bs.T.𝓕 X Y h)) ∧
      ∀ h, Bs.Ft.pbarSq Bs.T.𝓕 Y X (Bs.Ft.invSq Bs.T.𝓕 X Y h) =
        Bs.Ft.toPullback.invG Bs.T.𝓕 X.toPU Y.toPU (Bs.Ft.pbarSq Bs.T.𝓕 X Y h)) ∧
    (∀ X : Bs.Ft.Unif,
      X.x.K.BWh.IsStrongBundleMap (Bs.Ft.bundleSq Bs.T.𝓕 X X) (Bs.Ft.unitH Bs.T.𝓕 X)
        (Bs.Ft.unitSq Bs.T.𝓕 X) ∧
      X.toPU.x.bun.bundle.IsStrongBundleMap (Bs.Ft.toPullback.bundleG Bs.T.𝓕 X.toPU X.toPU)
        (Bs.Ft.toPullback.unitB Bs.T.𝓕 X.toPU) (Bs.Ft.toPullback.unitG Bs.T.𝓕 X.toPU) ∧
      IsProperStrongBundleCoveringSquare X.x.K.BWh X.x.K.BW X.x.Ψh.τ.obj X.x.K.Ξ) ∧
    ∀ X Y Z : Bs.Ft.Unif,
      (Bs.Ft.mulBundleSq Bs.T.𝓕 X Y Z hC).IsStrongBundleMap (Bs.Ft.bundleSq Bs.T.𝓕 X Z)
        (Bs.Ft.mulH Bs.T.𝓕 X Y Z) (Bs.Ft.mulSq Bs.T.𝓕 X Y Z) ∧
      (Bs.Ft.toPullback.mulBundleG Bs.T.𝓕 X.toPU Y.toPU Z.toPU).IsStrongBundleMap
        (Bs.Ft.toPullback.bundleG Bs.T.𝓕 X.toPU Z.toPU)
        (Bs.Ft.toPullback.mulB Bs.T.𝓕 X.toPU Y.toPU Z.toPU)
        (Bs.Ft.toPullback.mulG Bs.T.𝓕 X.toPU Y.toPU Z.toPU) ∧
      IsProperStrongBundleCoveringSquare (Bs.Ft.mulBundleSq Bs.T.𝓕 X Y Z hC)
        (Bs.Ft.toPullback.mulBundleG Bs.T.𝓕 X.toPU Y.toPU Z.toPU) (Bs.Ft.pFP Bs.T.𝓕 X Y Z)
        (Bs.Ft.pbarFP Bs.T.𝓕 X Y Z) := by
  obtain ⟨-, hi, hu, hmul⟩ := Bs.theorem_19_8_22_hyp hC
  refine ⟨hi, fun X => ?_, fun X Y Z => ?_⟩
  · obtain ⟨h1, h2, -, -, h5⟩ := hu X
    exact ⟨h1, h2, h5⟩
  · obtain ⟨h1, h2, -, -, h5⟩ := hmul X Y Z
    exact ⟨h1, h2, h5⟩

end SquareBasicConstruction

end GroupoidalCategory

end Polyfold
