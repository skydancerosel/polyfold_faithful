import SFT.Invariance.ConstSphereGeneral
import SFT.Invariance.UnionNodeInjective
import SFT.Invariance.BlockPosition

/-!
# General position at buildings with one floor and without nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 15.3.5; Eliashberg–Givental–Hofer (arXiv math/0010059), Proposition 1.7.1.

At a `J̃`-holomorphic building with one floor and without nodes nothing is glued, and the linearization in a chart of the space of buildings is the operator `(ξ, η) ↦ D_u ξ + J̃ du (Dj · η)` on the domain with its punctures; `ξ` is a field along the map with constants at the punctures, `η` a deformation of the complex structure of the domain.

* `ChartData.IsKerVec`: the equation `D_u ξ + J̃ du (Dj · η) = 0` at all points of the punctured domain.
* `ChartData.IsCurveCentre`: the charts with such a building at the centre; `IsConstCentre.isCurveCentre`: for example a constant sphere.
* **`TrivAt.mem_ker_iff`**: a tangent vector is in the kernel of the linearization, if and only if its coordinates `(ξ, η)` solve this equation. `TrivAt.eq_zero_of_field`: a tangent vector with `ξ = 0` and `η = 0` is `0`.
* `Building.exists_curveCentre`: a chart with the given building at its centre.
* **`Building.isInGeneralPositionAt_iff_ker`**: if the number of the index formula is `i`, then `∂̄_J̃` is in general position at the building without a perturbation, if and only if the solutions `(ξ, η)` form a space of dimension at most `i - 1`. (The shift in the direction of `ℝ` is divided out.)
* **`Building.isInGeneralPositionAt_of_rigid`**: for `i = 1`: if there are no solutions `(ξ, η) ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData Building SFT.Perturbation SFT.Perturbation.Change StrongPolyfoldBundle EndSystem.EndBundle SFT.Filler
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The equation -/

/-- **The linearized equation** `D_u ξ + J̃ du (Dj · η) = 0` for the field `ξ` and the deformation `η` of a parameter, at the points off the punctures and the nodal points. -/
def ChartData.IsKerVec {X : ChartData δ} (𝒜 : Ambient J (emC X.L)) (w : X.Sp 0) : Prop :=
  ∀ y ∉ (endSystem δ X.hB).pts, ∀ v : E2, 𝒜.aP (glW X X.center y).2 (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w.1.2.2) y v + X.defR 𝒜 y v w.2) = 0

/-- **A chart whose centre is a holomorphic building with one floor and without nodes.** -/
structure ChartData.IsCurveCentre (X : ChartData δ) : Prop where
  nodes : (NodedSurface.sigma X.Y).nodes = ∅
  top : X.B.top = 0
  level : ∀ m, (bld X.hB).IsLevel δ m
  holo : ∀ y, (bld X.hB).crSection δ y = 0

namespace ChartData.IsCurveCentre

variable [CompactSpace Q] {X : ChartData δ} (hc : X.IsCurveCentre)
include hc

/-- The derivative of the section along a variation is zero, if and only if the variation solves the linearized equation. -/
theorem scDeriv_eq_zero_iff (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (u : X.Var 0) :
    scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u = 0 ↔ X.IsKerVec 𝒜 (X.dVar u) := by
  have key : ∀ y (hy : y ∉ (endSystem δ X.hB).pts) (v : E2), evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v = 0 ↔
      𝒜.aP (glW X X.center y).2 (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2) y v + X.defR 𝒜 y v (X.dVar u).2) = 0 := fun y hy v => by
    have h1 := evF_scDeriv_free hc.nodes K 𝒜 hc.level (hc.holo y) hy v u
    set w : ℝ × (Fin X.N → ℝ) := linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2) y v + X.defR 𝒜 y v (X.dVar u).2 with hw
    have h1' : crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) = upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • w) := h1
    constructor
    · intro h
      rw [h, map_zero] at h1'
      have h2 : 𝒜.aP (glW X X.center y).2 ((1 / 2 : ℝ) • w) = 0 := (congrArg Prod.fst h1').symm
      rw [map_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    · intro h
      refine (crdL X.N).injective (h1'.trans ?_)
      have h3 : 𝒜.aK (glW X X.center y).2 w = 0 := by
        have h4 : 𝒜.aK (glW X X.center y).2 w = 𝒜.A (glW X X.center y).2 (𝒜.aP (glW X X.center y).2 w) := rfl
        rw [h4, h, map_zero]
      rw [map_smul, map_zero, upC_apply, h, h3, neg_zero]
      exact smul_zero _
  constructor
  · intro h y hy v
    refine (key y hy v).1 ?_
    rw [h, map_zero]; rfl
  · intro h
    refine evF_ext fun y hy => ?_
    rw [map_zero]
    exact ContinuousLinearMap.ext fun v => (key y hy v).2 (h y hy v)

/-- **A parameter with the field `0` and the deformation `0` is `0`.** -/
theorem eq_zero_of_field [HasProperEmbedding E Q] {w : X.Sp 0} (hw : ∀ y ∉ X.B.punct, fldA X.𝓕.𝔅 X.L X.v₀ w.1.2.2 y = 0) (h2 : w.2 = 0) : w = 0 := by
  have h3 : IsEmpty (Fin X.B.top) := by rw [hc.top]; infer_instance
  have h4 : IsEmpty (FloorNode X.B) := ⟨fun e => by have := node_mem e; rw [hc.nodes] at this; exact this⟩
  have h5 : w.1.2.2 = 0 := derMap_injective fun y hy => (cvT X.N).symm.injective ((hw y hy).trans (map_zero _).symm)
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) h5)) h2

end ChartData.IsCurveCentre

/-- The charts around the constant spheres with three marked points are of this kind. -/
theorem ChartData.IsConstCentre.isCurveCentre [CompactSpace Q] {X : ChartData δ} {r : ℝ} {q₀ : Q} (h : X.IsConstCentre r q₀) : X.IsCurveCentre :=
  ⟨h.nodes, h.top, h.isLevel, fun y => by rw [h.crSection]; rfl⟩

/-! ## 2. The kernel of the linearization -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

namespace TrivAt

variable {x : R.S.A.X.PObj.Level 1} {i : CRChart δ fun _ => True} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (hc : i.X.IsCurveCentre) (𝒜 : Ambient J (emC i.X.L))
include hc

/-- **The kernel of the linearization**: the tangent vectors whose field and deformation solve the linearized equation. -/
theorem mem_ker_iff (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (h0 : R.F (R.S.A.X.PObj.levelVal 1 x) = fiberZero R.S.A.P (R.S.A.X.PObj.levelVal 1 x))
    {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support) (α : R.S.A.X.PObj.tangentFiber x) :
    L α = 0 ↔ i.X.IsKerVec 𝒜 (t.coord α) := by
  have hs := center_smooth_of_isLevel hc.level
  obtain ⟨u, hu⟩ := t.exists_dVar_eq hc.top hs α
  have h1 := t.fiberLin_eq_scDeriv_sec hR hF hs h0 hL hu
  rw [← hu, ← hc.scDeriv_eq_zero_iff i.D 𝒜 u, ← h1]
  exact ⟨fun h => (congrArg _ h).trans (map_zero _), fun h => t.toTriv.chart.fiberLin_injective t.mem_source (h.trans (map_zero _).symm)⟩

/-- A tangent vector with the field `0` and the deformation `0` is `0`. -/
theorem eq_zero_of_field {α : R.S.A.X.PObj.tangentFiber x} (hα : ∀ y ∉ i.X.B.punct, fieldAt t y α = 0) (h2 : (t.coord α).2 = 0) : α = 0 :=
  fiberCoord_injective t.mem_source ((hc.eq_zero_of_field hα h2).trans (map_zero _).symm)

end TrivAt

/-! ## 3. General position -/

namespace Building

theorem zeroMultisection_fiberZero_pos (y : R.S.A.Obj) : 0 < zeroMultisection R.S.A (fiberZero R.S.A.P y) := by
  have h1 : R.S.A.P (fiberZero R.S.A.P y) = y := (0 : R.S.A.P ⁻¹' {y}).2
  rw [zeroMultisection, if_pos (by rw [h1])]; exact one_pos

variable {α : Building H 3 (δ.δ 0).δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

/-- **A chart around a holomorphic building with one floor and without nodes.** -/
theorem exists_curveCentre (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic) (h1 : α.data.top = 0) (h2 : α.dom.nodes = ∅) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∃ (i : CRChart δ fun _ => True) (_ : TrivAt R i x), Nonempty (Building.Iso α (bld i.X.hB)) ∧ i.X.IsCurveCentre := by
  obtain ⟨_, T, _, _, ⟨f⟩⟩ := exists_triv_iso R α
  obtain ⟨T₀⟩ := ChartTriv.nonempty R x
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans hx)
  obtain ⟨t⟩ := exists_trivAt (T₀.rep T₀.mem) (e.trans f)
  refine ⟨_, t, ⟨f⟩, ?_, ?_, fun m => f.isLevel_near (hl m), fun y => ?_⟩
  · exact f.φ.nodes.symm.trans ((congrArg (Sym2.map f.φ.φ '' ·) h2).trans (image_empty _))
  · exact Nat.le_zero.1 (f.symm.top_le.trans h1.le)
  · rw [crSection_eq_zero_iff.2 (f.isHolomorphic_iff.1 hh)]; rfl

variable {x : R.S.A.X.PObj.Level 1} {i : CRChart δ fun _ => True}

/-- At a centre with one floor the operators have to be onto on the whole tangent space. -/
theorem isReducedOnto_of_surjective (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (ht : i.X.B.top = 0) {Λ : R.S.A.W → ℚ≥0} (h : ∀ L ∈ (linearization R.F Λ x).support, Surjective L) : IsReducedOntoAtLevel R.F Λ x := by
  intro L hL φ hφ hxφ k V T hT w
  obtain ⟨β, hβ⟩ := h L hL w
  exact ⟨⟨β, reducedTangentFiber_eq_top_of_top t ht φ hφ hxφ k V T hT β⟩, hβ⟩

set_option maxHeartbeats 1000000 in
include hR in
/-- **The criterion for general position.** Let `α` be a holomorphic building with one floor and without nodes, `x` an object over it, and `d` the number of the index formula. The section `∂̄_J̃` without a perturbation is in general position at `x`, if and only if the space of the tangent vectors `(ξ, η)` which solve the linearized equation has a dimension `≤ d - 1`. -/
theorem isInGeneralPositionAt_iff_ker (hn : 2 ≤ n) (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic) {d : ℤ} (hd : α.HasIndexNumber hl d) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (hc : i.X.IsCurveCentre) (𝒜 : Ambient J (emC i.X.L)) {N : Submodule ℝ (R.S.A.X.PObj.tangentFiber x)} (hN : ∀ β, β ∈ N ↔ i.X.IsKerVec 𝒜 (t.coord β)) :
    IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x) ↔ (finrank ℝ N : ℤ) ≤ d - 1 := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  have h0 := F_eq_fiberZero_of_isHolomorphic hR hh hx
  have hs := mem_smoothSet_of_isLevel hl hx
  obtain ⟨dt⟩ := nonempty_localLinData_of_hasRepNear ((isScPlusMultisection_zeroMultisection R.S.A).hasRepNear (R.S.A.X.PObj.levelVal 1 x))
  obtain ⟨y, hy, hi⟩ := (index_formula hn hR).2 ⟨hl, hd⟩
  have hi' : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 x) (d - 1) := by
    obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hy.trans hx.symm))
    exact isIndexAt_of_mor hF (hasScPlusSectionsThrough_rep R) φ h3 h4 (mem_smoothSet_of_isLevel hl hy) hs hi
  have hker : ∀ L ∈ (linearization R.F (zeroMultisection R.S.A) x).support, LinearMap.ker L = N := fun L hL => by
    ext β
    rw [LinearMap.mem_ker, t.mem_ker_iff hc 𝒜 hR hF h0 hL, hN]
  constructor
  · rintro ⟨_, h⟩
    have h' : IsReducedOntoAtPt R.F (zeroMultisection R.S.A) x := h
    obtain ⟨L, hL⟩ := support_nonempty hF dt (by rw [h0]; exact zeroMultisection_fiberZero_pos _)
    have h1 := (finrank_ker_of_isIndexAt hF (hasScPlusSectionsThrough_rep R) hs dt hL hi').2 (surjective_of_isReducedOntoAtPt h' L hL)
    rw [hker L hL] at h1
    exact h1.le
  · intro h
    exact ⟨mem_iInter.1 hs 1, isReducedOnto_of_surjective t hc.top fun L hL => surjective_of_finrank_ker_le hF (hasScPlusSectionsThrough_rep R) hs dt hL hi' (by rw [hker L hL]; exact h)⟩

set_option maxHeartbeats 1000000 in
include hR in
/-- **A rigid curve without infinitesimal deformations is in general position.** If the number of the index formula is `1` and every solution of the linearized equation has the field `0` and the deformation `0`, then `∂̄_J̃` is in general position at the building without a perturbation. -/
theorem isInGeneralPositionAt_of_rigid (hn : 2 ≤ n) (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic) (hd : α.HasIndexNumber hl 1) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (hc : i.X.IsCurveCentre) (𝒜 : Ambient J (emC i.X.L))
    (hker : ∀ β, i.X.IsKerVec 𝒜 (t.coord β) → (∀ y ∉ i.X.B.punct, fieldAt t y β = 0) ∧ (t.coord β).2 = 0) : IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x) := by
  refine (isInGeneralPositionAt_iff_ker hR hn hl hh hd hx t hc 𝒜 (N := ⊥) fun β => ⟨fun h => ?_, fun h => ?_⟩).2 (by rw [finrank_bot]; norm_num)
  · rw [(Submodule.mem_bot ℝ).1 h]
    obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
    have h0 := F_eq_fiberZero_of_isHolomorphic hR hh hx
    obtain ⟨dt⟩ := nonempty_localLinData_of_hasRepNear ((isScPlusMultisection_zeroMultisection R.S.A).hasRepNear (R.S.A.X.PObj.levelVal 1 x))
    obtain ⟨L, hL⟩ := support_nonempty hF dt (by rw [h0]; exact zeroMultisection_fiberZero_pos _)
    exact (t.mem_ker_iff hc 𝒜 hR hF h0 hL 0).1 (map_zero L)
  · exact (Submodule.mem_bot ℝ).2 (t.eq_zero_of_field hc (hker β h).1 (hker β h).2)

end Building

end SFT
