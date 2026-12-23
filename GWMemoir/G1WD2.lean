import GWMemoir.TorusOrientModel

/-!
# An orientation from charts in which the section is linear and onto

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.6.12 and
6.6.16.

Let the charts `cᵢ`, `i ∈ ι`, cover `X`, and let the section `f` read `v ↦ Tᵢ v` in `cᵢ`, with `Tᵢ`
onto (`AffOrient.IsAffChart`).  Let `θᵢ` be orientations of `ker Tᵢ` which the transitions of the
charts carry to each other.  Then there is one orientation of `f` which induces `θᵢ` on `ker Tᵢ` at
every smooth point of the domain of `cᵢ`.

## What is formalized (namespace `GWMemoir`)

* `G1wAffAtlas B f`: such a family of charts and orientations of the kernels.
* `G1wAffAtlas.or`: the orientation; `toChartOr_or`: its value in every chart;
  **`isSectionOrientation_or`**: it is an orientation of `f` (Definition 6.6.16).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold
open Polyfold.StrongBundle Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open AffOrient

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **An atlas of charts in which `f` is linear and onto, with compatible orientations of the
kernels.** -/
structure G1wAffAtlas (B : StrongBundle PX P) (f : X → Y) (hf : B.IsScFredholmSection f) where
  /-- The index set. -/
  ι : Type
  /-- The charts. -/
  c : ι → StrongBundleChart PX P
  /-- The linear map read by `f`. -/
  T : ∀ i, ScOperator (c i).φ.model.E (c i).F
  /-- The constant sections. -/
  s : ∀ i, (c i).F 0 → X → Y
  isAff : ∀ i, IsAffChart B f (c i) (T i) (s i)
  onto : ∀ i, Surjective (T i 0)
  /-- The orientations of the kernels. -/
  θ : ∀ i, Module.Ray ℝ (maxPow (kerOp (T i)))
  /-- A chart around every point. -/
  ix : X → ι
  mem_ix : ∀ x, x ∈ (c (ix x)).φ.source
  compat : ∀ i j {y : X} (hy : y ∈ (c i).φ.source) (hy' : y ∈ (c j).φ.source)
    (hs : y ∈ PX.smoothSet) (z : (c i).φ.model.E 1) (hz : (c i).φ.model.E.toBase 1 z = (c i).φ y)
    (z' : (c j).φ.model.E 1) (hz' : (c j).φ.model.E.toBase 1 z' = (c j).φ y),
    (chartPt (c i) (isAff i).isChart hy z hz).orTransfer
        (chartPt (c j) (isAff j).isChart hy' z' hz') hf hs
        ((isAff i).orθ hf (onto i) (θ i) hy z hz hs) =
      (isAff j).orθ hf (onto j) (θ j) hy' z' hz' hs

namespace G1wAffAtlas

variable {hf : B.IsScFredholmSection f} (𝒜 : G1wAffAtlas B f hf)

/-- The orientation at a point of a chart of the atlas, read in this chart. -/
def orAt (i : 𝒜.ι) {y : X} (hy : y ∈ (𝒜.c i).φ.source) (hs : y ∈ PX.smoothSet) :
    (chartPtOf (𝒜.c i) (𝒜.isAff i).isChart hy hs).Or f hf :=
  (𝒜.isAff i).orθ hf (𝒜.onto i) (𝒜.θ i) hy (exists_lift_of_smooth _ hy hs).choose
    (exists_lift_of_smooth _ hy hs).choose_spec hs

/-- **The orientation defined by the atlas.** -/
def or (y : X) (hs : y ∈ PX.smoothSet) : Orx f hf y hs :=
  (toChartOr hf hs (𝒜.c (𝒜.ix y)) (𝒜.isAff (𝒜.ix y)).isChart (𝒜.mem_ix y)).symm
    (𝒜.orAt (𝒜.ix y) (𝒜.mem_ix y) hs)

/-- **The orientation reads `θᵢ` in every chart of the atlas.** -/
theorem toChartOr_or (i : 𝒜.ι) {y : X} (hy : y ∈ (𝒜.c i).φ.source) (hs : y ∈ PX.smoothSet) :
    toChartOr hf hs (𝒜.c i) (𝒜.isAff i).isChart hy (𝒜.or y hs) = 𝒜.orAt i hy hs := by
  refine (toChartOr_eq_orTransfer hf hs _ (𝒜.isAff (𝒜.ix y)).isChart (𝒜.isAff i).isChart
    (𝒜.mem_ix y) hy).trans ?_
  refine Eq.trans ?_ (𝒜.compat (𝒜.ix y) i (𝒜.mem_ix y) hy hs
    (exists_lift_of_smooth _ (𝒜.mem_ix y) hs).choose
    (exists_lift_of_smooth _ (𝒜.mem_ix y) hs).choose_spec
    (exists_lift_of_smooth _ hy hs).choose (exists_lift_of_smooth _ hy hs).choose_spec)
  exact congrArg ((chartPtOf (𝒜.c (𝒜.ix y)) (𝒜.isAff (𝒜.ix y)).isChart (𝒜.mem_ix y) hs).orTransfer
    (chartPtOf (𝒜.c i) (𝒜.isAff i).isChart hy hs) hf hs) (Equiv.apply_symm_apply _ _)

end G1wAffAtlas

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]

/-- **The orientation of the atlas is an orientation of `f`** (Definition 6.6.16). -/
theorem G1wAffAtlas.isSectionOrientation_or (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hft : B.IsScFredholmSectionTame f) (𝒜 : G1wAffAtlas B f hft.toIsScFredholmSection) :
    IsSectionOrientation f hft.toIsScFredholmSection 𝒜.or :=
  (isSectionOrientation_iff hX hbump hft hbump.hasScPlusSectionsThrough _).2 fun _ _ a =>
    orFunctorMap_apply_eq_of_local hX hbump hft hbump.hasScPlusSectionsThrough _
      (fun x hx => exists_isContinuousOrientation_of_eq_orθ hX hbump hft (𝒜.isAff (𝒜.ix x))
        (𝒜.onto (𝒜.ix x)) (𝒜.θ (𝒜.ix x)) 𝒜.or
        (fun _ hyc hs => 𝒜.toChartOr_or (𝒜.ix x) hyc hs) hx (𝒜.mem_ix x)) a

end GWMemoir
