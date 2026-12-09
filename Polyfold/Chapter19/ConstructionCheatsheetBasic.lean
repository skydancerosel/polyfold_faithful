import Polyfold.Chapter19.PolyfoldStructureGCT
import Polyfold.Chapter17.TameBoundaryTame
import Polyfold.Chapter19.StrongBundleComparison
import Polyfold.Chapter19.StrongBundleMultiplication

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Appendix A "Construction
Cheatsheet", §A.1 "Groupoidal Categories" (pp. 959–963) and §A.2 "Strong Bundle Structures"
(pp. 963–968).  Numbers and pages are the 2021 text's.

# Construction cheatsheet, layers 1 and 2: basic constructions and strong bundles

The guide to the four layers is the module docstring of `ConstructionCheatsheet`; the covering
layers are in `ConstructionCheatsheetCovering`.  Nothing is proved anew here: every statement is
assembled from the results of §§17.1, 17.4 and 19.2–19.6.

## The text, paraphrased

(Theorem A.1.2) For a basic construction `(F, 𝓕)` with metrizable natural topology `T`: (1) every
`M(Ψ, Ψ')` has a natural metrizable topology and M-polyfold structure, `s`, `t` local
sc-diffeomorphisms, the other structure maps sc-smooth; (2) `(S, T)` is a GCT, every `Ψ ∈ F(α)` a
local uniformizer, `F` a uniformizer construction; (3) with the M-polyfolds `M(Ψ, Ψ')`, `F`
becomes a polyfold structure `(F, M)`, so `((S, T), (F, M))` is a polyfold.  (Theorem A.1.4)
The same, as one sentence.  (p. 962) Tame domains give a tame polyfold, whose tame boundary
carries a polyfold structure (Theorem 17.4.26).  (Theorem A.2.1) For `μ : S → Ban`, a strong
bundle uniformizer construction `F̄` inducing `F`, and `𝓕` with `T` metrizable, coherence of
`(F̄, 𝓕)` makes `P : E_μ → S` a vector bundle GCT with a strong polyfold bundle structure.

## What is formalized (namespace `Polyfold.GroupoidalCategory`)

* `BasicConstruction.toCategoryPolyfold hB hm`: the polyfold `((S, T), (F, M))` of Definition
  17.1.8.
* **Theorem A.1.2**: `BasicConstruction.theorem_A_1_2_one`, `theorem_A_1_2_two`,
  `theorem_A_1_2_three`; the facts quoted with it: `theorem_A_1_2_properness` (Propositions
  19.4.4, 19.4.5, Theorem 19.4.6, Proposition 19.4.7) and `theorem_A_1_2_tameBoundary` (Theorem
  17.4.26 for the polyfold of a basic construction).
* **Theorem A.1.4**: `BasicConstruction.theorem_A_1_4`.
* **Theorem A.2.1**: `BasicStrongBundleConstruction.theorem_A_2_1`.

## Readings

* `hB : B.U.HasClassUniformizers` (every class of `|S|` contains an `α` with `F(α) ≠ ∅`) is
  written out wherever `T` occurs: it is what makes `T` a topology (Theorem 19.2.2 (1),
  `theorem_19_2_2_empty_family`).
* Theorem A.2.1 is restated; see its docstring.
-/

set_option maxSynthPendingDepth 3

open Set Function Topology TopologicalSpace

noncomputable section

namespace Polyfold

universe u

namespace GroupoidalCategory

variable {C : GroupoidalCategory.{u}}

/-! ### A.1 Groupoidal categories -/

namespace BasicConstruction

open GroupoidStr (TransitionSet)

variable (B : C.BasicConstruction) (hB : B.U.HasClassUniformizers)

/-- **The properness and metrizability facts quoted in A.1.2** (Appendix A, p. 961; §19.4,
pp. 883–885).  Under the properness condition (Definition 19.4.1 (v2), p. 879) every
`T_{Ψ,Ψ'}` is metrizable (Proposition 19.4.4, p. 883) and `T` is Hausdorff and completely
regular (Proposition 19.4.5, p. 884); properness with second countability or paracompactness
gives metrizability (Theorem 19.4.6, p. 885); and `T` is metrizable iff properness holds and `T`
is paracompact.

Relation to the book: hypotheses explicit (`hB`).  The appendix cites Theorem 19.4.6 for "the
metrizability of `T|S|` is equivalent to the properness condition"; the equivalence is
Proposition 19.4.7 (p. 885), of which Theorem 19.4.6 is the direction from right to left. -/
theorem theorem_A_1_2_properness :
    (B.PropernessV2 hB → (∀ Ψ Ψ' : B.U.Unif, MetrizableSpace (B.M Ψ Ψ')) ∧
        @T2Space _ (B.natTop hB) ∧ @CompletelyRegularSpace _ (B.natTop hB)) ∧
      (B.PropernessV2 hB →
        @SecondCountableTopology _ (B.natTop hB) ∨ @ParacompactSpace _ (B.natTop hB) →
          @MetrizableSpace _ (B.natTop hB)) ∧
      (@MetrizableSpace _ (B.natTop hB) ↔
        B.PropernessV2 hB ∧ @ParacompactSpace _ (B.natTop hB)) :=
  ⟨fun hv => ⟨B.proposition_19_4_4 hB hv, B.proposition_19_4_5 hB hv⟩,
    fun hv h => h.elim (B.theorem_19_4_6_one hB hv) (B.theorem_19_4_6_two hB hv),
    B.proposition_19_4_7 hB⟩

variable (hm : @MetrizableSpace C.OrbitSpace (B.natTop hB))

/-- **The polyfold `((S, T), (F, M))`** of a basic construction with metrizable `T` (Definition
17.1.8, p. 747; Theorem 19.5.3 (2), p. 888): the GCT `toGCTOfMetrizable` with the polyfold
structure `toPolyfoldConstruction`. -/
abbrev toCategoryPolyfold : CategoryPolyfold.{u} :=
  ⟨B.toGCTOfMetrizable hB hm, toPolyfoldConstruction hm⟩

include hm in
/-- **2021 Theorem A.1.2 (1), p. 961**: "Every `M(Ψ, Ψ')` has a natural metrizable topology and
M-polyfold structure".  Every `M(Ψ, Ψ')` is metrizable (Corollary 19.4.8, p. 885) and carries
the M-polyfold structure of Theorem 19.5.1 (p. 886), for which `s` and `t` are local
sc-diffeomorphisms; it is the only structure on the space `M(Ψ, Ψ')` with `s` a local
sc-diffeomorphism (the "natural"); the unit, the inversion and the multiplication are sc-smooth
(Corollary 19.5.2, p. 887).  The topology is `T_{Ψ,Ψ'}` of Definition 19.3.2 (Theorem 19.3.3,
p. 873).

Relation to the book: hypotheses explicit (`hB`). -/
theorem theorem_A_1_2_one (Ψ Ψ' Ψ'' : B.U.Unif) :
    MetrizableSpace (B.M Ψ Ψ') ∧
      (B.transPolyfold Ψ Ψ').IsLocalScDiffeo Ψ.1.P
        (fun a : B.M Ψ Ψ' => (a : Ψ.1.Trans Ψ'.1).src) ∧
      (B.transPolyfold Ψ Ψ').IsLocalScDiffeo Ψ'.1.P
        (fun a : B.M Ψ Ψ' => (a : Ψ.1.Trans Ψ'.1).tgt) ∧
      (∀ Q : MPolyfold (B.M Ψ Ψ'),
        Q.IsLocalScDiffeo Ψ.1.P (fun a : B.M Ψ Ψ' => (a : Ψ.1.Trans Ψ'.1).src) →
          Q.IsScDiffeoOn (B.transPolyfold Ψ Ψ') id id univ univ) ∧
      Ψ.1.P.IsScSmoothMap (B.transPolyfold Ψ Ψ)
        (fun o => B.rep.toTr (TransitionSet.unit o : Ψ.1.Trans Ψ.1)) ∧
      (B.transPolyfold Ψ Ψ').IsScSmoothMap (B.transPolyfold Ψ' Ψ)
        (fun a : B.M Ψ Ψ' => B.rep.toTr (a : Ψ.1.Trans Ψ'.1).inv) ∧
      MPolyfold.IsScSmoothOnFibredProduct (B.transPolyfold Ψ' Ψ'') (B.transPolyfold Ψ Ψ')
        (B.transPolyfold Ψ Ψ'') (B.rep.isLocalScDiffeo_src Ψ' Ψ'')
        (B.rep.isLocalScDiffeo_tgt Ψ Ψ').isScSmoothMap
        (fun p => (B.rep.toTr (GroupoidStr.TransitionSet.mul p) : B.M Ψ Ψ'')) :=
  let h1 := B.theorem_19_5_1 hB hm Ψ Ψ'
  let h2 := B.corollary_19_5_2 Ψ Ψ' Ψ''
  ⟨B.corollary_19_4_8 hB hm Ψ Ψ', h1.1, h1.2.1, (B.theorem_19_5_1_natural Ψ Ψ').1, h2.1, h2.2.1,
    h2.2.2⟩

/-- **2021 Theorem A.1.2 (2), p. 961**: "`(S, T|S|)` is a GCT".  `toGCTOfMetrizable` is `S`
with `T` (Definition 17.1.1, p. 744; Theorem 19.5.3 (1), p. 888); for `Ψ ∈ F(α)` the map `|Ψ|`
is an open embedding whose image contains `|α|` (Theorem 19.2.2 (3), p. 869), so `Ψ` is a local
uniformizer at `α` (Definition 17.1.3, p. 745; `toLocalUniformizer`), and these form the
uniformizer construction `gctF` of Definition 17.1.6 (p. 746), whose members are exactly the
local uniformizers with underlying functor in `F`.

Relation to the book: hypotheses explicit (`hB`). -/
theorem theorem_A_1_2_two :
    (B.toGCTOfMetrizable hB hm).toGroupoidalCategory = C ∧
      (B.toGCTOfMetrizable hB hm).top = B.natTop hB ∧
      (∀ (α : C.Obj) (Ψ : C.Uniformizer), Ψ ∈ B.U.F α →
        @IsOpenEmbedding _ _ _ (B.natTop hB) Ψ.functor.orbitMap ∧
          C.π α ∈ range Ψ.functor.orbitMap ∧
          ∃ Ψ' ∈ (gctF hm).F α, Ψ'.toUniformizer = Ψ) ∧
      ∀ (α : C.Obj) (Ψ' : (B.toGCTOfMetrizable hB hm).LocalUniformizer),
        Ψ' ∈ (gctF hm).F α ↔ Ψ'.toUniformizer ∈ B.U.F α :=
  ⟨rfl, rfl, fun _ _ hΨ => ⟨(B.theorem_19_2_2_three hB hΨ).1, (B.theorem_19_2_2_three hB hΨ).2,
    toLocalUniformizer hm hΨ, toLocalUniformizer_mem hm hΨ, rfl⟩, fun _ _ => mem_gctF_iff hm⟩

/-- **2021 Theorem A.1.2 (3), p. 961**: "`((S, T|S|), (F, M))` is a polyfold".  The polyfold
structure `toPolyfoldConstruction` of Theorem 19.5.3 (2) (p. 888; Definition 17.1.8, p. 747) has
uniformizer construction `gctF`, transition M-polyfolds those of Theorem 19.5.1, footprints
covering `|S|`, and is tame when the domains `O` are tame.

Relation to the book: hypotheses explicit (`hB`). -/
theorem theorem_A_1_2_three :
    (toPolyfoldConstruction hm).toUniformizerConstruction = gctF hm ∧
      (∀ Ψ Ψ' : (toPolyfoldConstruction hm).Unif,
        (toPolyfoldConstruction hm).M Ψ Ψ' = B.transPolyfold (toUnif hm Ψ) (toUnif hm Ψ')) ∧
      (toPolyfoldConstruction hm).HasCoveringUniformizers ∧
      ((∀ Ψ : B.U.Unif, Ψ.1.P.IsTame) → (toPolyfoldConstruction hm).IsTame) :=
  let h := theorem_19_5_3_two hm
  ⟨rfl, h.2.1, h.2.2.1, fun ht => (h.2.2.2.2 ht).1⟩

/-- **2021 Theorem A.1.4, p. 963**: "`((S, T), (F, M))` is a polyfold".  The polyfold
`toCategoryPolyfold` (Definition 17.1.8, p. 747) has the groupoidal category `S` with the natural
topology `T` (Definition 19.2.1, p. 869) as its GCT; its uniformizers are exactly the members of
`F` (a local uniformizer construction, Definition 17.1.6), their footprints cover `|S|`, and its
transition M-polyfolds are those defined by `(F, 𝓕)` (Theorem 19.5.1, p. 886).

Relation to the book: hypotheses explicit (`hB`). -/
theorem theorem_A_1_4 :
    (B.toCategoryPolyfold hB hm).C.toGroupoidalCategory = C ∧
      (B.toCategoryPolyfold hB hm).C.top = B.natTop hB ∧
      (∀ (α : C.Obj) (Ψ : C.Uniformizer), Ψ ∈ B.U.F α ↔
        ∃ Ψ' ∈ (B.toCategoryPolyfold hB hm).S.F α, Ψ'.toUniformizer = Ψ) ∧
      (B.toCategoryPolyfold hB hm).S.HasCoveringUniformizers ∧
      ∀ Ψ Ψ' : (B.toCategoryPolyfold hB hm).S.Unif,
        (B.toCategoryPolyfold hB hm).S.M Ψ Ψ' = B.transPolyfold (toUnif hm Ψ) (toUnif hm Ψ') :=
  let h := theorem_19_5_3_two hm
  ⟨rfl, rfl, h.1, h.2.2.1, h.2.1⟩

/-- **The tame boundary pointer of A.1.2** (Appendix A, p. 962; Theorem 17.4.26, p. 809):
"`((S, T|S|), (F, M))` is a tame polyfold" when the domains `O` are tame, and its tame boundary
carries the polyfold structure of Theorem 17.4.26.  Precisely: the polyfold structure
`toPolyfoldConstruction` is tame, has a uniformizer at every object, has continuous `Ψ̂`, and is
centred; so §17.4 applies, and the tame boundary has a uniformizer at every object, and a tame
polyfold structure with tame transition M-polyfolds (`theorem_17_4_26_tame`).

Relation to the book: hypotheses explicit.  Besides tameness, the standing hypotheses of §17.4
are written out: `F(α) ≠ ∅` for every object (`HasUniformizers`) and every `Ψ ∈ F(α)` centred at
`α`, i.e. `G` acts trivially on the point over `α` (`IsCentred`); continuity of `Ψ̂` holds for every basic
construction (`continuous_hat`). -/
theorem theorem_A_1_2_tameBoundary (ht : ∀ Ψ : B.U.Unif, Ψ.1.P.IsTame)
    (hS : B.U.HasUniformizers) (hc : B.U.IsCentred) :
    ∃ (hT : (toPolyfoldConstruction hm).IsTame) (hS' : (toPolyfoldConstruction hm).HasUniformizers)
      (hc' : (toPolyfoldConstruction hm).HatContinuous)
      (hcent : (toPolyfoldConstruction hm).IsCentred),
      ((toPolyfoldConstruction hm).bdryConstruction hT hS' hc' hcent).HasUniformizers ∧
      ((toPolyfoldConstruction hm).bdryConstruction hT hS' hc' hcent).IsTame ∧
      ∀ L L' : ((toPolyfoldConstruction hm).bdryConstruction hT hS' hc' hcent).Unif,
        (((toPolyfoldConstruction hm).bdryConstruction hT hS' hc' hcent).transPolyfold
          L L').IsTame := by
  have hT : (toPolyfoldConstruction hm).IsTame := ((theorem_19_5_3_two hm).2.2.2.2 ht).1
  have hS' : (toPolyfoldConstruction hm).HasUniformizers := fun α => by
    obtain ⟨Ψ, hΨ⟩ := hS α
    exact ⟨toLocalUniformizer hm hΨ, toLocalUniformizer_mem hm hΨ⟩
  have hc' : (toPolyfoldConstruction hm).HatContinuous := continuous_hat hm
  have hcent : (toPolyfoldConstruction hm).IsCentred := fun α Ψ hΨ => hc α Ψ.toUniformizer hΨ
  exact ⟨hT, hS', hc', hcent, GCT.PolyfoldConstruction.hasUniformizers_bdryConstruction hc' hcent,
    GCT.PolyfoldConstruction.theorem_17_4_26_tame hT hS' hc' hcent⟩

end BasicConstruction

/-! ### A.2 Strong bundle structures -/

namespace BasicStrongBundleConstruction

open StrongBundleUniformizerConstruction

variable {μ : C.BanFunctor} (B : C.BasicStrongBundleConstruction μ)
  (hB : B.base.U.HasClassUniformizers) (hm : @MetrizableSpace _ (B.topS hB))

include hm in
/-- **2021 Theorem A.2.1, p. 966**: "`(F̄, 𝓕)` defines a strong polyfold bundle structure
`(F̄, M)` for `P`", for a basic strong bundle construction `(F̄, 𝓕̄)` (Definition 19.6.6,
p. 896) whose underlying basic construction `(F, 𝓕)` has metrizable `T`:

* `(F̄, 𝓕)` is coherent (Definition 19.6.15, p. 902; `isCoherent_of_bundleTransitionData`);
* the natural topology `T̄` on `|E_μ|` (Definition 19.6.7) is metrizable (Proposition 19.6.9,
  p. 898), `|P| : |E_μ| → |S|` is continuous (Theorem 19.6.8 (5), p. 897) and onto, every
  `|Ψ̄|` is an open embedding (Theorem 19.6.8 (3)), and the zero section is an embedding;
* every `p : M(Ψ̄, Ψ̄') → M(Ψ, Ψ')` is a strong bundle over the M-polyfold `M(Ψ, Ψ')` of layer 1,
  with `s`, `t` locally diffeomorphic strong bundle maps, the unit a strong bundle map and the
  inversion a strong bundle isomorphism (Theorem 19.6.13, p. 900), and the multiplication a
  strong bundle map;
* this structure (`bundleBar`) is the one of the alternative approach (pp. 900–905), and any
  strong bundle structure on `p` for which `s` is a strong bundle map and, near every fibre, a
  strong bundle isomorphism agrees with it (the comparison I = II, p. 905).

Relation to the book: restated.  The appendix takes `𝓕` for `F` with coherence as the data; in
the formalization of §19.6 the topology `T̄` and the M-polyfolds `M(Ψ̄, Ψ̄')` are built from a
strong bundle transition construction `𝓕̄` (Definition 19.6.6), and coherence is then a
consequence.  The construction from coherence alone is carried out in §19.8 for the bundle
`P_B` of a covering square (`natTopEB`, `bundleG`; layer 4).  The vector bundle GCT of
Definition 17.7.1 (p. 825) and the strong polyfold bundle construction of Definition 17.7.4
(p. 827) are not formed: Chapter 17's functor `μ` has normed fibres, Chapter 19's (`BanFunctor`)
Banachable ones; what is stated is their content listed above. -/
theorem theorem_A_2_1 :
    IsCoherent B.rep.toTD ∧
      @MetrizableSpace _ (B.topE hB) ∧
      Continuous[B.topE hB, B.topS hB] μ.orbitProj ∧ Surjective μ.orbitProj ∧
      (∀ (α : C.Obj) (Ψe : μ.cat.Uniformizer), Ψe ∈ B.U.F α →
        @IsOpenEmbedding _ _ _ (B.topE hB) Ψe.functor.orbitMap) ∧
      @IsEmbedding _ _ (B.topS hB) (B.topE hB) μ.zeroOrbit ∧
      (∀ Ψ Ψ' : B.U.Unif, Theorem_19_6_13_Statement B.rep Ψ Ψ') ∧
      (∀ Ψ Ψ' Ψ'' : B.U.Unif, (mulBundle B.rep Ψ Ψ' Ψ'').IsStrongBundleMap
        (bundleBar B.rep Ψ Ψ'') (mulBase B.rep Ψ Ψ' Ψ'') (mBar B.rep Ψ Ψ' Ψ'')) ∧
      ∀ (Ψ Ψ' : B.U.Unif)
        (BI : StrongBundle (B.rep.toTD.transPolyfold (B.U.baseUnif Ψ) (B.U.baseUnif Ψ'))
          (projBar B.rep Ψ Ψ'))
        (hs : BI.IsStrongBundleMap (B.U.strU Ψ).B (trSrc B.rep.toTD Ψ Ψ')
          fun g : MB B.rep Ψ Ψ' => (g : Ψ.1.Trans Ψ'.1).src),
        (∀ x, ∃ (U : Set (MS B.rep Ψ Ψ')) (U' : Set (B.U.strU Ψ).O), x ∈ U ∧
          BI.IsStrongBundleIsoOn (B.U.strU Ψ).B hs U U') →
        BI.IsStrongBundleIso (bundleBar B.rep Ψ Ψ') id id id id :=
  ⟨isCoherent_of_bundleTransitionData B.rep, (B.proposition_19_6_9 hB).1 hm,
    B.theorem_19_6_8_five hB, LeftInverse.surjective μ.orbitProj_zeroOrbit,
    fun _ _ h => B.theorem_19_6_8_three hB h, B.isEmbedding_zeroOrbit hB,
    B.theorem_19_6_13, B.theorem_19_6_13_m,
    fun Ψ Ψ' BI hs hloc => comparison_I_II B.rep Ψ Ψ' BI hs hloc⟩

end BasicStrongBundleConstruction

end GroupoidalCategory

end Polyfold
