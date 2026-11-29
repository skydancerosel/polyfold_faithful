import Polyfold.Chapter6.Theorem671
import Polyfold.Chapter6.PathCategoryInterval
import Polyfold.Chapter18.OrientationWitness

/-!
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*
(Memoirs AMS 248, 2017), Appendix 5.10.3–5.10.4, pp. 184–187: **Definitions 5.25, 5.27, 5.31,
5.32**, with **Lemma 5.28**, **Remark 5.29** and **Lemma 5.30**, which come between them.

# Orientations by propagation along paths, and the polyfold case

## The text, paraphrased

* **Definition 5.25** (p. 184): for `E → X` over an M-polyfold without boundary and an
  sc-Fredholm section `f`, an orientation `o` is a choice of an orientation `o_x` of `DET(f, x)` at
  every smooth point such that along every sc-smooth path `φ : [0, 1] → X` the propagation of
  `o_{φ(0)}` is `o_{φ(1)}`.
* **Definition 5.27** (p. 185): for a morphism `φ₀ : x₀ → y₀` of the ep-groupoid and
  `L ∈ Lin(F, x₀)`, `(φ₀)_* L = φ₀ ∘ L ∘ (Tφ₀)⁻¹ ∈ Lin(F, y₀)`, and the push-forward of an
  orientation of `det(L)` (5.76).
* **Lemma 5.28**: `L ↦ φ_* L` gives `φ_* : DET(F, x) → DET(F, y)` and `φ_* o`.
* **Remark 5.29**: if the automorphisms of `x` act orientation-preservingly, `φ_* o = ψ_* o` for
  all `φ, ψ : x → y`.
* **Lemma 5.30**: a strong bundle equivalence `Γ` over `γ` with `Γ^* G = F` induces
  `(Γ_x)_* : DET(F, x) → DET(G, γ(x))`.
* **Definition 5.31** (p. 186): `F` is orientable if there is `o_x` at every smooth `x` with
  (1) `o_{ϕ(1)}` the continuation of `o_{ϕ(0)}` along every smooth path `ϕ`, and (2)
  `φ_* o_x = o_y` for every morphism `φ : x → y` between smooth points.
* **Definition 5.32** (p. 187): an sc-Fredholm section `f` of a strong polyfold bundle is
  orientable if some model `E → X` and section functor `F` representing `f` admit an orientation.

## What is formalized

* `memoirPropagate` (the propagation along an sc-smooth `φ : [0, 1] → X`: the functor `Γ_f` of
  the book's Theorem 6.6.13, which is the memoir's Lemma 5.24, on the class of `φ`) and
  **`IsMemoirSectionOrientation`** (**Definition 5.25**).  `isMemoirSectionOrientation_iff`:
  Definition 5.25 is the book's Definition 6.6.16 (`IsSectionOrientation`); so the reading in
  `OrientationHomotopy.lean` (`memoirSectionOrientation`) is a theorem.
  `memoir_def_5_25_witness`: on the point `ℝ⁰` with `f = 0` both orientations of `DET(f, 0)` are
  orientations in the sense of Definition 5.25, and they differ.
* `memoirPushLin`, `memoirPushOr` (**Definition 5.27**: the book's `linMor`, `orMor`, Definition
  12.5.2), `memoirPushLin_mem` (the push-forward lies in `Lin(F, y₀)`, Lemma 12.5.1 (1)).
* `memoir_lemma_5_28`: `φ_*` is a bijection `Lin(F, x) → Lin(F, y)` (Lemma 12.5.1 (2)), and on
  orientations `(ψφ)_* = ψ_* φ_*`, `(1_x)_* = Id`.
* `memoir_remark_5_29`: if every automorphism of `x` fixes `o`, then `φ_* o = ψ_* o`.
* `memoirGammaPush`, `memoir_lemma_5_30`: `(Γ_x)_*` on orientations (the inverse of the book's
  `orEqv`), natural with respect to morphisms.
* **`IsMemoirEpOrientation`** (**Definition 5.31**, clause (1) by Definition 5.25 on the object
  M-polyfold, clause (2) `IsOrInvariant`), `isMemoirEpOrientation_iff`: it is the book's Definition
  12.5.4 with the topology of Theorem 6.6.17.  `memoir_def_5_31_witness`: the model of the diagonal
  section of the reflection bundle `ℤ/2 ⋉ (ℝ × ℝ) → ℤ/2 ⋉ ℝ` has an orientation in this sense,
  although the isotropy `−1` of `0` acts on the fibre by `v ↦ −v`.
* **`IsMemoirOrientable`** (**Definition 5.32**: some covering model of the strong polyfold bundle
  construction carries an orientation in the sense of Definition 5.31),
  `isMemoirOrientable_iff`: it is the book's Definition 18.5.4 (`IsOrientable`), by Proposition
  18.5.6 (1).  `memoir_def_5_32_witness`: the diagonal section of the reflection bundle.

## Readings

* "Without boundary" (5.25) enters only through tameness of `X`, which the book's Theorem 6.6.13
  asks (`MPolyfold.isTame_of_degIndex_eq_zero` gives it from `∂X = ∅`); the definitions take
  `PX.IsTame`, more general than `∂X = ∅`.  As in `OrientationHomotopy.lean`, the germs of `f`
  are asked to be tame (`IsScFredholmSectionTame`), and "sc-smooth partitions of unity" is read as
  `AdmitsBumpFunctions`.
* The orientation of `DET(f, x)` is the book's `Orx` (`Or_x^f`), the chart-independent form of
  `memoirOr`.
* The propagation of Lemmas 5.23–5.24 is read as the unique functor `Γ_f` with property (∗)
  (`orFunctorMap`, Theorem 6.6.13), applied to the class of the path on `[0, 1]`
  (`ScPathI.toScPath`).
* In Definition 5.31 the paths are those of the object M-polyfold `X.PObj`; the ep-groupoid's
  bundle `B` over it carries `F`.
* In Definition 5.32 "a model `E → X` and an sc-smooth section functor `F` representing `f`" is
  read as a covering family of strong bundle uniformizers of the construction (Chapter 18), with
  its model section `f^Ψ̄`.
* Lemma 5.28 and Lemma 5.30 assert topological isomorphisms of the line bundles `DET`; here they
  are stated on the orientation sets `Or_x^F` (the bijections the definitions use).  The
  topological statements are the book's Theorem 12.5.3 and 12.5.7 (1).
-/

open Set Function Topology CategoryTheory
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir.App520

universe u v

/-! ### Definition 5.25 -/

section Def525

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **The propagation of orientations along an sc-smooth path `φ : [0, 1] → X`** (memoir pp.
183–184, Lemmas 5.23–5.24): `Γ_f([φ]) : Or_{φ(0)}^f ≃ Or_{φ(1)}^f`, the unique functor with
property (∗) of the book's Theorem 6.6.13 (`orFunctorMap`) on the class of `φ`. -/
def memoirPropagate (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) {x y : X} (φ : ScPathI PX x y) :
    Orx f hf.toIsScFredholmSection x φ.toScPath.source_mem_smoothSet ≃
      Orx f hf.toIsScFredholmSection y φ.toScPath.target_mem_smoothSet :=
  haveI := paracompactSpace_rn_prod PX
  haveI := paracompactSpace_rn_pullback B
  haveI := paracompactSpace_rn_rn_prod PX
  haveI := paracompactSpace_rn_rn_pullback B
  orFunctorMap hX hbump hf hbump.hasScPlusSectionsThrough
    (x := ⟨x, φ.toScPath.source_mem_smoothSet⟩) (y := ⟨y, φ.toScPath.target_mem_smoothSet⟩)
    (PathCat.homMk φ.toScPath)

/-- **Memoir Definition 5.25, p. 184**: `y ↦ o_y ∈ Or_y^f` (an orientation of `DET(f, y)` at every
smooth point) is an orientation of `f` if along every sc-smooth path `φ : [0, 1] → X` the
propagation of `o_{φ(0)}` is `o_{φ(1)}`. -/
def IsMemoirSectionOrientation (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy) : Prop :=
  ∀ (x y : X) (φ : ScPathI PX x y),
    memoirPropagate hX hbump hf φ (o x φ.toScPath.source_mem_smoothSet) =
      o y φ.toScPath.target_mem_smoothSet

/-- **Definition 5.25 is the book's Definition 6.6.16**: `o` propagates along every sc-smooth path
on `[0, 1]` iff it is an orientation in the sense of `IsSectionOrientation` (by
`isSectionOrientation_iff`, every morphism of `PX` being the class of a path on `[0, 1]`,
`ScPathI.toScPath_ofScPath`). -/
theorem isMemoirSectionOrientation_iff (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f)
    (o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy) :
    haveI := paracompactSpace_rn_prod PX
    haveI := paracompactSpace_rn_pullback B
    (IsMemoirSectionOrientation hX hbump hf o ↔ IsSectionOrientation f hf.toIsScFredholmSection o) := by
  have := paracompactSpace_rn_prod PX
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod PX
  have := paracompactSpace_rn_rn_pullback B
  rw [isSectionOrientation_iff hX hbump hf hbump.hasScPlusSectionsThrough o]
  constructor
  · intro h x y a
    obtain ⟨φ, rfl⟩ := PathCat.exists_eq_mk a
    have e : PathCat.homMk φ = PathCat.homMk (x := x) (y := y) (ScPathI.ofScPath φ).toScPath :=
      Quotient.sound (ScPathI.toScPath_ofScPath φ).symm
    rw [e]
    exact h x.pt y.pt (ScPathI.ofScPath φ)
  · intro h x y φ
    exact h ⟨x, _⟩ ⟨y, _⟩ _

/-- **The orientations of Definition 5.25 are the book's `SectionOrientation`.** -/
theorem exists_sectionOrientation_of_isMemoir (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f)
    {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (ho : IsMemoirSectionOrientation hX hbump hf o) :
    ∃ o' : SectionOrientation f hf.toIsScFredholmSection, o'.1 = o :=
  ⟨⟨o, (isMemoirSectionOrientation_iff hX hbump hf o).1 ho⟩, rfl⟩

/-- **The propagation of Definition 5.25 is a functor** on paths: the constant path propagates
by the identity (`orFunctorMap_id`). -/
theorem memoirPropagate_const (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hf : B.IsScFredholmSectionTame f) {x : X} (hx : x ∈ PX.smoothSet)
    (ox : Orx f hf.toIsScFredholmSection x hx) :
    memoirPropagate hX hbump hf (ScPathI.const x hx) ox = ox := by
  have := paracompactSpace_rn_prod PX
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod PX
  have := paracompactSpace_rn_rn_pullback B
  unfold memoirPropagate
  rw [ScPathI.toScPath_const]
  exact DFunLike.congr_fun (orFunctorMap_id hX hbump hf hbump.hasScPlusSectionsThrough
    ⟨x, hx⟩) ox

/-- **Definition 5.25 is satisfiable, with two different orientations**: on the point `ℝ⁰` with
the zero bundle and `f = 0` (tame, with bump functions), both orientations of `DET(f, 0)` are
orientations in the sense of Definition 5.25 (every path is constant). -/
theorem memoir_def_5_25_witness :
    ∃ (hX : (rnPolyfold 0).IsTame) (hbump : (rnPolyfold 0).AdmitsBumpFunctions)
      (hf : (TrivialBundle.bundle 0 0).IsScFredholmSectionTame ptSection)
      (o₁ o₂ : ∀ y (hy : y ∈ (rnPolyfold 0).smoothSet),
        Orx ptSection hf.toIsScFredholmSection y hy),
      IsMemoirSectionOrientation hX hbump hf o₁ ∧ IsMemoirSectionOrientation hX hbump hf o₂ ∧
        o₁ ≠ o₂ := by
  have hX := rnPolyfold_isTame (n := 0)
  have hbump := rnPolyfold_zero_admitsBumpFunctions
  have hf := isScFredholmSectionTame_ptSection
  have hs : (0 : Fin 0 → ℝ) ∈ (rnPolyfold 0).smoothSet :=
    MPolyfold.maxLevel_eq_top_iff.1 (rnPolyfold_maxLevel 0 0)
  obtain ⟨a, b, hab, -⟩ := exists_two_orx hf.toIsScFredholmSection hs
      hbump.hasScPlusSectionsThrough
  have hsub : ∀ y : Fin 0 → ℝ, y = 0 := fun y => Subsingleton.elim _ _
  let o₁ : ∀ y (hy : y ∈ (rnPolyfold 0).smoothSet),
      Orx ptSection hf.toIsScFredholmSection y hy := fun y hy => by
    obtain rfl := hsub y; exact a
  let o₂ : ∀ y (hy : y ∈ (rnPolyfold 0).smoothSet),
      Orx ptSection hf.toIsScFredholmSection y hy := fun y hy => by
    obtain rfl := hsub y; exact b
  refine ⟨hX, hbump, hf, o₁, o₂, (isMemoirSectionOrientation_iff hX hbump hf o₁).2
    (isSectionOrientation_pt o₁), (isMemoirSectionOrientation_iff hX hbump hf o₂).2
    (isSectionOrientation_pt o₂), fun h => hab ?_⟩
  have := congrFun (congrFun h 0) hs
  exact this

end Def525

/-! ### Definition 5.27, Lemma 5.28, Remark 5.29, Lemma 5.30 and Definition 5.31 -/

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}

/-- **Memoir Definition 5.27, p. 185, (5.76)**: for a morphism `φ₀ : x₀ → y₀` between smooth
points and `L : T_{x₀}X → E_{x₀}`, the push-forward `(φ₀)_* L = φ₀ ∘ L ∘ (Tφ₀)⁻¹`, with
`φ₀ = μ(φ₀, ·)` on the fibres; read in the chosen chart points (the book's `linMor`,
Definition 12.5.2). -/
abbrev memoirPushLin (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x')
    (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    (L : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K) : ↥(orPt B x' hs').T →L[ℝ] ↥(orPt B x' hs').K :=
  E.linMor σ hx hx' hs hs' L

variable {E}

/-- **Memoir p. 185, after Definition 5.27**: "(5.76) defines an element in `Lin(F, y₀)`" (the
book's Lemma 12.5.1 (1); `hsec`, sc⁺-sections through smooth fibre points, makes
`Lin(F, x) ≠ ∅`). -/
theorem memoirPushLin_mem (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
    (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) {L : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K}
    (hL : L ∈ (orPt B x hs).linSet f) :
    memoirPushLin E σ hx hx' hs hs' L ∈ (orPt B x' hs').linSet f :=
  E.lemma_12_5_1_one hF hsec σ hx hx' hs hs' hL

/-- **Memoir Definition 5.27, p. 185, the orientations**: the push-forward `(φ₀)_* o` of an
orientation of `det(L)`, `(h₁ ∧ … ∧ h_k) ⊗ (h₁* ∧ … ∧ h_l*) ↦ (Tφ₀h₁ ∧ …) ⊗ (h₁* ∘ φ₀⁻¹ ∧ …)`,
on the orientations of `DET(F, x₀)` (the book's `orMor`, the conjugation by `Tφ₀` and
`μ(φ₀, ·)`, `orMor_apply`). -/
abbrev memoirPushOr (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
    (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) : Orx f hF.2 x hs ≃ Orx f hF.2 x' hs' :=
  E.orMor hF hsec σ hx hx' hs hs'

/-- **Memoir Lemma 5.28, p. 185**, on `Lin` and on the orientations: for a morphism `φ : x → y`
between smooth points, `L ↦ φ_* L` is a bijection `Lin(F, x) → Lin(F, y)` (the book's Lemma
12.5.1 (2)), and `o ↦ φ_* o` is a bijection of the orientations of `DET(F, x)` and `DET(F, y)`
with `(ψφ)_* = ψ_* φ_*` and `(1_x)_* = Id`. -/
theorem memoir_lemma_5_28 (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
    {φ ψ : Mor} {x y z : Obj} (hφx : X.src φ = x) (hφy : X.tgt φ = y) (hψy : X.src ψ = y)
    (hψz : X.tgt ψ = z) (hs : x ∈ X.PObj.smoothSet) (hs' : y ∈ X.PObj.smoothSet)
    (hs'' : z ∈ X.PObj.smoothSet) :
    Set.BijOn (memoirPushLin E φ hφx hφy hs hs') ((orPt B x hs).linSet f)
        ((orPt B y hs').linSet f) ∧
      (memoirPushOr hF hsec φ hφx hφy hs hs').trans (memoirPushOr hF hsec ψ hψy hψz hs' hs'') =
        memoirPushOr hF hsec (X.comp ψ φ) (EpStrongBundle.src_comp_eq hφx hφy hψy)
          (EpStrongBundle.tgt_comp_eq hφy hψy hψz) hs hs'' ∧
      memoirPushOr hF hsec (X.unit x) (X.src_unit x) (X.tgt_unit x) hs hs = Equiv.refl _ :=
  ⟨E.lemma_12_5_1_two hF hsec φ hφx hφy hs hs', E.orMor_comp hF hsec hφx hφy hψy hψz hs hs' hs'',
    E.orMor_unit hF hsec rfl _ _ hs⟩

/-- **Memoir Remark 5.29, p. 185**: if every automorphism `g : x → x` acts on the orientations of
`DET(F, x)` fixing `o`, then `φ_* o = ψ_* o` for any two morphisms `φ, ψ : x → y`.
(`ψ = φ ∘ (φ⁻¹ ∘ ψ)` with `φ⁻¹ ∘ ψ ∈ Aut(x)`.) -/
theorem memoir_remark_5_29 (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
    {x y : Obj} (hs : x ∈ X.PObj.smoothSet) (hs' : y ∈ X.PObj.smoothSet) (o : Orx f hF.2 x hs)
    (haut : ∀ (g : Mor) (hg : X.src g = x) (hg' : X.tgt g = x),
      memoirPushOr hF hsec g hg hg' hs hs o = o)
    {φ ψ : Mor} (hφx : X.src φ = x) (hφy : X.tgt φ = y) (hψx : X.src ψ = x) (hψy : X.tgt ψ = y) :
    memoirPushOr hF hsec φ hφx hφy hs hs' o = memoirPushOr hF hsec ψ hψx hψy hs hs' o := by
  have h1 := DFunLike.congr_fun (E.orMor_comp hF hsec hψx hψy ((X.src_inv φ).trans hφy)
    ((X.tgt_inv φ).trans hφx) hs hs' hs) o
  rw [Equiv.trans_apply, E.orMor_inv hF hsec hφx hφy hs hs'] at h1
  have h2 := haut (X.comp (X.inv φ) ψ)
    (EpStrongBundle.src_comp_eq hψx hψy ((X.src_inv φ).trans hφy))
    (EpStrongBundle.tgt_comp_eq hψy ((X.src_inv φ).trans hφy) ((X.tgt_inv φ).trans hφx))
  rw [← h1, Equiv.symm_apply_eq] at h2
  exact h2.symm

/-- **Memoir Lemma 5.30, p. 186, the map**: for a strong bundle equivalence `Γ = Φ` covering the
equivalence `γ = ϕ` with `Γ^* G = F` (`f = h.pullback f'`), the push-forward
`(Γ_x)_* : Or_x^F ≃ Or_{γ(x)}^G` of the orientations of `DET(F, x)` and `DET(G, γ(x))`, the
conjugation by `Tγ(x)` and `Γ_x` (the inverse of the book's `orEqv`). -/
abbrev memoirGammaPush
    {Obj' Mor' : Type u} [TopologicalSpace Obj'] [T2Space Obj'] [ParacompactSpace Obj']
    [TopologicalSpace Mor'] [T2Space Mor'] [ParacompactSpace Mor'] {X' : EpGroupoid Obj' Mor'}
    {W' : Type u} [TopologicalSpace W'] [T2Space W'] [ParacompactSpace W'] {P' : W' → Obj'}
    [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle X'.PObj P'}
    [ParacompactSpace (pullbackSpace P' X'.src)] {E' : EpStrongBundle X' B'}
    {ϕ : EpFunctor X X'} {Φ : EpFunctor E.toEpGroupoid E'.toEpGroupoid}
    (h : E.IsStrongBundleEquivalence E' ϕ Φ) {f' : Obj' → W'}
    (hF : E.IsScFredholmSectionFunctor f) (hF' : E'.IsScFredholmSectionFunctor f')
    (hpb : f = h.pullback f') (hsec : B.HasScPlusSectionsThrough)
    (hsec' : B'.HasScPlusSectionsThrough) (a : Obj) (hs : a ∈ X.PObj.smoothSet) :
    Orx f hF.2 a hs ≃ Orx f' hF'.2 (ϕ.obj a) (h.smooth_obj hs) :=
  (h.orEqv hF hF' hpb hsec hsec' a hs).symm

/-- **Memoir Lemma 5.30, p. 186, naturality**: `(Γ_y)_* ∘ α_* = γ(α)_* ∘ (Γ_x)_*` for a morphism
`α : x → y` between smooth points (the book's `orMor_orEqv`); this is what makes the induced
orientation `Γ_* o` of p. 186 independent of the morphism `φ : γ(x) → y`. -/
theorem memoir_lemma_5_30
    {Obj' Mor' : Type u} [TopologicalSpace Obj'] [T2Space Obj'] [ParacompactSpace Obj']
    [TopologicalSpace Mor'] [T2Space Mor'] [ParacompactSpace Mor'] {X' : EpGroupoid Obj' Mor'}
    {W' : Type u} [TopologicalSpace W'] [T2Space W'] [ParacompactSpace W'] {P' : W' → Obj'}
    [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle X'.PObj P'}
    [ParacompactSpace (pullbackSpace P' X'.src)] {E' : EpStrongBundle X' B'}
    {ϕ : EpFunctor X X'} {Φ : EpFunctor E.toEpGroupoid E'.toEpGroupoid}
    (h : E.IsStrongBundleEquivalence E' ϕ Φ) {f' : Obj' → W'}
    (hF : E.IsScFredholmSectionFunctor f) (hF' : E'.IsScFredholmSectionFunctor f')
    (hpb : f = h.pullback f') (hsec : B.HasScPlusSectionsThrough)
    (hsec' : B'.HasScPlusSectionsThrough) {α : Mor} {a b : Obj} (ha : X.src α = a)
    (hb : X.tgt α = b) (hs : a ∈ X.PObj.smoothSet) (hsb : b ∈ X.PObj.smoothSet)
    (o : Orx f hF.2 a hs) :
    memoirGammaPush h hF hF' hpb hsec hsec' b hsb (memoirPushOr hF hsec α ha hb hs hsb o) =
      memoirPushOr hF' hsec' (ϕ.mor α) (EpStrongBundle.IsStrongBundleEquivalence.src_mor_eq ha)
        (EpStrongBundle.IsStrongBundleEquivalence.tgt_mor_eq hb) (h.smooth_obj hs)
        (h.smooth_obj hsb) (memoirGammaPush h hF hF' hpb hsec hsec' a hs o) := by
  have e := h.orMor_orEqv hF hF' hpb hsec hsec' ha hb hs hsb
    ((h.orEqv hF hF' hpb hsec hsec' a hs).symm o)
  rw [Equiv.apply_symm_apply] at e
  rw [memoirGammaPush, memoirGammaPush, Equiv.symm_apply_eq, memoirPushOr, e]

/-- **Memoir Definition 5.31, p. 186**: `y ↦ o_y ∈ Or_y^F` is an orientation of the sc-Fredholm
section functor `F` of `E → X` over the ep-groupoid if (1) along every smooth path
`ϕ : [0, 1] → X` the orientation `o_{ϕ(1)}` is the continuation of `o_{ϕ(0)}` (Definition 5.25 on
the object M-polyfold), and (2) `φ_* o_x = o_y` for every morphism `φ : x → y` between smooth
points (`IsOrInvariant`).  `F` is orientable if such `o` exists. -/
def IsMemoirEpOrientation (hX : X.PObj.IsTame) (hbump : X.PObj.AdmitsBumpFunctions)
    (hfT : B.IsScFredholmSectionTame f) (hF : E.IsScFredholmSectionFunctor f)
    (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) : Prop :=
  IsMemoirSectionOrientation hX hbump hfT o ∧ E.IsOrInvariant hF hbump.hasScPlusSectionsThrough o

/-- **Definition 5.31 is the book's Definition 12.5.4** with the topology of `O_F` of Theorem
6.6.17 (`orTopology`): clause (1) is the continuity of `y ↦ (y, o_y)`
(`isSectionOrientation_iff_continuous`), clause (2) is the invariance. -/
theorem isMemoirEpOrientation_iff (hX : X.PObj.IsTame) (hbump : X.PObj.AdmitsBumpFunctions)
    (hfT : B.IsScFredholmSectionTame f) (hF : E.IsScFredholmSectionFunctor f)
    (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) :
    haveI := paracompactSpace_rn_prod X.PObj
    haveI := paracompactSpace_rn_pullback B
    haveI := paracompactSpace_rn_rn_prod X.PObj
    haveI := paracompactSpace_rn_rn_pullback B
    (IsMemoirEpOrientation hX hbump hfT hF o ↔
      E.definition_12_5_4 hF hbump.hasScPlusSectionsThrough
        (orTopology (orLocalTransport hX hbump hfT hbump.hasScPlusSectionsThrough)) o) := by
  have := paracompactSpace_rn_prod X.PObj
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod X.PObj
  have := paracompactSpace_rn_rn_pullback B
  rw [EpStrongBundle.definition_12_5_4_iff, IsMemoirEpOrientation,
    isMemoirSectionOrientation_iff hX hbump hfT o,
    isSectionOrientation_iff_continuous hX hbump hfT hbump.hasScPlusSectionsThrough o]

/-- **Definition 5.31 in the form of a continuous orientation over all of `X`** (Definition
6.6.12, `IsContOrOn`) plus the invariance (`continuous_orSec_iff`). -/
theorem isMemoirEpOrientation_iff_contOrOn (hX : X.PObj.IsTame)
    (hbump : X.PObj.AdmitsBumpFunctions) (hfT : B.IsScFredholmSectionTame f)
    (hF : E.IsScFredholmSectionFunctor f) (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) :
    haveI := paracompactSpace_rn_prod X.PObj
    haveI := paracompactSpace_rn_pullback B
    haveI := paracompactSpace_rn_rn_prod X.PObj
    haveI := paracompactSpace_rn_rn_pullback B
    (IsMemoirEpOrientation hX hbump hfT hF o ↔
      IsContOrOn (orLocalTransport hX hbump hfT hbump.hasScPlusSectionsThrough) univ o ∧
        E.IsOrInvariant hF hbump.hasScPlusSectionsThrough o) := by
  have := paracompactSpace_rn_prod X.PObj
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod X.PObj
  have := paracompactSpace_rn_rn_pullback B
  rw [isMemoirEpOrientation_iff hX hbump hfT hF o, EpStrongBundle.definition_12_5_4_iff,
    continuous_orSec_iff _ (isTwoPointed_of_hasScPlusSectionsThrough (hf := hfT)
      (hsec := hbump.hasScPlusSectionsThrough))]

end Ep

/-! ### Witness for Definition 5.31 and Definition 5.32 -/

section Polyfolds

open GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {C : GCT.{u}} {V : C.VectorBundle} {S : C.PolyfoldConstruction}
  (Q : V.StrongPolyfoldBundleConstruction S) {f : V.SectionFunctor}

/-- **Memoir Definition 5.32, p. 187**: the sc-Fredholm section `f` of the strong polyfold bundle
is orientable if there are a model `E → X` (the model `W_Ψ̄ → X_Ψ` of a covering family `Ψ̄` of
strong bundle uniformizers) and the section functor `F = f^Ψ̄` representing `f` which admits an
orientation (Definition 5.31). -/
def IsMemoirOrientable (hf : Q.IsScFredholmSectionFunctor f) (hbump : S.AdmitsModelBumpFunctions)
    (hT : S.IsTame) (hfT : Q.IsScFredholmSectionFunctorTame f) : Prop :=
  ∃ (c : Q.BundleCoveringFamily) (o : Q.ModelOr hf c),
    IsMemoirEpOrientation (E := (Q.modelSEP c.Ψ).E) (Q.modelTame c.Ψ hT) (Q.modelBump hbump c)
      (Q.modelFredTame c.Ψ hfT) (Q.modelFred c.Ψ hf) o

/-- **Definition 5.32 is the book's Definition 18.5.4** (`IsOrientable`): by Proposition 18.5.6
(1), an orientation of `f` is the same as one of the model section in any covering model, and the
orientations of Definition 5.31 in a model are those of Definition 12.5.4 there
(`isMemoirEpOrientation_iff_contOrOn`).  "The definition does not depend on the choice of the
model" (p. 187) is the independence of the covering family in Proposition 18.5.6 (1). -/
theorem isMemoirOrientable_iff (hf : Q.IsScFredholmSectionFunctor f)
    (hbump : S.AdmitsModelBumpFunctions) (hT : S.IsTame) (hfT : Q.IsScFredholmSectionFunctorTame f)
    (hU : Q.HasStrongBundleUniformizers) :
    IsMemoirOrientable Q hf hbump hT hfT ↔ Q.IsOrientable hf hbump hT hfT hU := by
  constructor
  · rintro ⟨c, o, ho⟩
    refine (Q.proposition_18_5_6_one_hyp hf hbump hT hfT hU c).2 ⟨o, ?_⟩
    obtain ⟨h1, h2⟩ := (isMemoirEpOrientation_iff_contOrOn _ _ _ _ o).1 ho
    exact ⟨h2, h1⟩
  · intro h
    obtain ⟨o, h2, h1⟩ :=
      (Q.proposition_18_5_6_one_hyp hf hbump hT hfT hU (Q.refCoveringFamily hU)).1 h
    exact ⟨Q.refCoveringFamily hU, o, (isMemoirEpOrientation_iff_contOrOn _ _ _ _ o).2 ⟨h1, h2⟩⟩

/-- **The model independence of Definition 5.32**: if `f` is orientable, the model section of
every covering family admits an orientation in the sense of Definition 5.31. -/
theorem IsMemoirOrientable.forall_model {hf : Q.IsScFredholmSectionFunctor f}
    {hbump : S.AdmitsModelBumpFunctions} {hT : S.IsTame} {hfT : Q.IsScFredholmSectionFunctorTame f}
    (hU : Q.HasStrongBundleUniformizers) (h : IsMemoirOrientable Q hf hbump hT hfT)
    (c : Q.BundleCoveringFamily) :
    ∃ o : Q.ModelOr hf c,
      IsMemoirEpOrientation (E := (Q.modelSEP c.Ψ).E) (Q.modelTame c.Ψ hT) (Q.modelBump hbump c)
        (Q.modelFredTame c.Ψ hfT) (Q.modelFred c.Ψ hf) o := by
  obtain ⟨o, h2, h1⟩ := (Q.proposition_18_5_6_one_hyp hf hbump hT hfT hU c).1
    ((isMemoirOrientable_iff Q hf hbump hT hfT hU).1 h)
  exact ⟨o, (isMemoirEpOrientation_iff_contOrOn _ _ _ _ o).2 ⟨h1, h2⟩⟩

open GCT.VectorBundle.ReflectionBundle in
/-- **Definition 5.31 holds in a model with non-trivial isotropy**: the model `W_Ψ̄ → X_Ψ` of one
copy of `Ψ̄` for the diagonal section `f(x) = (x, x)` of the reflection bundle
`ℤ/2 ⋉ (ℝ × ℝ) → ℤ/2 ⋉ ℝ` (`−1` acts by `(x, v) ↦ (−x, −v)`) carries an orientation in the sense
of Definition 5.31 (`exists_isModelOrientation_reflDiag`). -/
theorem memoir_def_5_31_witness :
    ∃ o, IsMemoirEpOrientation (E := reflSingleModel.E)
      (reflQ.modelTame reflSingle.Ψ GCT.PolyfoldConstruction.reflectionConstruction_isTame)
      (reflQ.modelBump reflection_admitsModelBumpFunctions reflSingle)
      (reflQ.modelFredTame reflSingle.Ψ isScFredholmSectionFunctorTame_reflDiag)
      (reflQ.modelFred reflSingle.Ψ isScFredholmSectionFunctor_reflDiag) o := by
  obtain ⟨o, h2, h1⟩ := exists_isModelOrientation_reflDiag
  exact ⟨o, (isMemoirEpOrientation_iff_contOrOn _ _ _ _ o).2 ⟨h1, h2⟩⟩

open GCT.VectorBundle.ReflectionBundle in
/-- **Definition 5.32 is satisfiable**: the diagonal section of the reflection bundle is orientable
in the sense of Definition 5.32 (`reflDiag_isOrientable`). -/
theorem memoir_def_5_32_witness :
    IsMemoirOrientable reflQ isScFredholmSectionFunctor_reflDiag
      reflection_admitsModelBumpFunctions GCT.PolyfoldConstruction.reflectionConstruction_isTame
      isScFredholmSectionFunctorTame_reflDiag :=
  (isMemoirOrientable_iff reflQ _ _ _ _ reflQ_hasStrongBundleUniformizers).2 reflDiag_isOrientable

end Polyfolds

end GWMemoir.App520
