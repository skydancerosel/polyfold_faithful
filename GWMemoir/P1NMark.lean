import GWMemoir.P1NodeDom
import GWMemoir.SectionAtlasNodes
import GWMemoir.CauchyRiemann
import GWMemoir.AreaChart

/-!
# Re-marking noded Riemann surfaces and stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4) and Definition 3.1 (stabilizations, p. 63).  The surface `(S, j, M, D)` with its
marked points `M` replaced by any ordered set `z` of points off the nodal pairs.  The local
regularity, the areas, the Cauchy–Riemann operator and the section atlases see only `(S, j, D)`,
so they are unchanged; only the special points, hence the stability of the components, move.

## What is formalized

* **`NodalSurface.setMarked X z hz hzn`**: `(S, j, z, D)` for an injective `z : Fin n → S`
  missing the nodal pairs; `setMarked_marked`, `special_setMarked`, `setMarked_nodalPts`, and
  `Iff.rfl`/`rfl` lemmas for `IsHolChart`, `IsClassNear`, `IsHlocNear`, `area`, `dbar`, `polar`,
  `place`, `discPt`.  `forgetMarked_eq_setMarked`, `relabelMarked_eq_setMarked`,
  `setMarked_self`, `setMarked_setMarked`; `setMarked_not_unstable_of_three` (no finiteness
  hypothesis: the special points of every noded surface are finite, `special_finite`).
* `NodalSurface.Iso.toSetMarked`, `NodalSurface.Iso.ofSetMarked`: isomorphisms of the
  re-marked surfaces are the isomorphisms of `(S, j, D)` matching the new marked points.
* **`StableMap.setMarked α z hz hzn h`**: the stable map `(S, j, z, D, u)`, given positive area
  on the components which are unstable for `z`; `StableMap.setMarkedOfStable` when no
  component is unstable for `z`; `StableMap.forgetMarked_eq_setMarked`.
* `SectionAtlas.setMarked`: a section atlas of `(X, u)` is one of the re-marked surface, with the
  same representatives.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Re-marking a noded surface -/

namespace NodalSurface

variable {m n n' : ℕ}

/-- **`(S, j, z, D)`**: the surface, its complex structure and its nodal pairs, with the marked
points `z`, injective and off the nodal pairs. -/
def setMarked (X : NodalSurface m) (z : Fin n → X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) : NodalSurface n where
  S := X.S
  j := X.j
  marked := ⟨z, hz⟩
  nodes := X.nodes
  finite_nodes := X.finite_nodes
  not_diag := X.not_diag
  disjoint := X.disjoint
  marked_not_nodal := hzn
  connected := X.connected

variable (X : NodalSurface m) (z : Fin n → X.S) (hz : Injective z)
  (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p)

@[simp] lemma setMarked_marked (i : Fin n) : (X.setMarked z hz hzn).marked i = z i := rfl

lemma setMarked_marked_eq : ⇑(X.setMarked z hz hzn).marked = z := rfl

lemma setMarked_nodes : (X.setMarked z hz hzn).nodes = X.nodes := rfl

lemma setMarked_j : (X.setMarked z hz hzn).j = X.j := rfl

lemma setMarked_nodalPts : (X.setMarked z hz hzn).nodalPts = X.nodalPts := rfl

/-- The special points of the re-marked surface: the new marked points and the nodal points. -/
theorem special_setMarked : (X.setMarked z hz hzn).special = range z ∪ X.nodalPts := rfl

/-- The special points of a noded surface are finite. -/
theorem special_finite : X.special.Finite :=
  (finite_range _).union X.finite_nodalPts

/-- The marked points avoid the nodal points. -/
lemma marked_notMem_nodalPts (i : Fin m) : X.marked i ∉ X.nodalPts :=
  fun ⟨p, hp, hxp⟩ => X.marked_not_nodal i p hp hxp

lemma setMarked_isHolChart (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) :
    (X.setMarked z hz hzn).IsHolChart φ x ↔ X.IsHolChart φ x := Iff.rfl

lemma setMarked_polar (φ : OpenPartialHomeomorph X.S ℂ) :
    (X.setMarked z hz hzn).polar φ = X.polar φ := rfl

lemma setMarked_place (x : X.S) (ε : ℝ) :
    (X.setMarked z hz hzn).place x ε = X.place x ε := rfl

lemma setMarked_discPt (x : X.S) (ε : ℝ) :
    (X.setMarked z hz hzn).discPt x ε = X.discPt x ε := rfl

lemma setMarked_areaPt (x : X.S) : (X.setMarked z hz hzn).areaPt x = X.areaPt x := rfl

section Maps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

lemma setMarked_isClassNear (k : ℕ) (δ : ℝ) (u : X.S → Q) (x : X.S) :
    (X.setMarked z hz hzn).IsClassNear (E := E) k δ u x ↔ X.IsClassNear (E := E) k δ u x :=
  Iff.rfl

lemma setMarked_isHlocNear (k : ℕ) (u : X.S → Q) (x : X.S) :
    (X.setMarked z hz hzn).IsHlocNear (E := E) k u x ↔ X.IsHlocNear (E := E) k u x := Iff.rfl

lemma setMarked_surfaceIntegral (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    (X.setMarked z hz hzn).surfaceIntegral σ = X.surfaceIntegral σ := rfl

lemma setMarked_area (om : SymplecticForm E Q) (u : X.S → Q) (x : X.S) :
    (X.setMarked z hz hzn).area om u x = X.area om u x := rfl

lemma setMarked_Tu (u : X.S → Q) : (X.setMarked z hz hzn).Tu (E := E) u = X.Tu (E := E) u := rfl

lemma setMarked_dbar (J : AlmostComplexStructure E Q) (u : X.S → Q) :
    (X.setMarked z hz hzn).dbar J u = X.dbar J u := rfl

lemma setMarked_isMatchingSection (η : Section E X) :
    IsMatchingSection (X.setMarked z hz hzn) η ↔ IsMatchingSection X η := Iff.rfl

end Maps

/-- Re-marking by the marked points gives the surface back. -/
theorem setMarked_self :
    X.setMarked X.marked X.marked.injective X.marked_not_nodal = X := rfl

/-- Re-marking twice is re-marking by the second marking. -/
theorem setMarked_setMarked (w : Fin n' → X.S) (hw : Injective w)
    (hwn : ∀ i, ∀ p ∈ X.nodes, w i ∉ p) :
    (X.setMarked z hz hzn).setMarked w hw hwn = X.setMarked w hw hwn := rfl

/-- Equal markings give equal surfaces. -/
theorem setMarked_congr {z' : Fin n → X.S} (h : z = z') :
    X.setMarked z hz hzn = X.setMarked z' (h ▸ hz) (h ▸ hzn) := by
  subst h; rfl

/-- Forgetting marked points is re-marking by the kept ones. -/
theorem forgetMarked_eq_setMarked (ι : Fin n ↪ Fin m) :
    X.forgetMarked ι = X.setMarked (X.marked ∘ ι) (X.marked.injective.comp ι.injective)
      (fun i => X.marked_not_nodal (ι i)) := rfl

/-- Relabelling the marked points is re-marking. -/
theorem relabelMarked_eq_setMarked (τ : Equiv.Perm (Fin m)) :
    X.relabelMarked τ = X.setMarked (X.marked ∘ τ) (X.marked.injective.comp τ.injective)
      (fun i => X.marked_not_nodal (τ i)) := rfl

/-- **A component with three distinct special points for the new marking is not unstable.** -/
theorem setMarked_not_unstable_of_three (x a b c : X.S) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ∈ (range z ∪ X.nodalPts) ∩ connectedComponent x)
    (hb : b ∈ (range z ∪ X.nodalPts) ∩ connectedComponent x)
    (hc : c ∈ (range z ∪ X.nodalPts) ∩ connectedComponent x) :
    ¬ (X.setMarked z hz hzn).IsUnstableComponent x :=
  (X.setMarked z hz hzn).not_unstable_of_three ((X.setMarked z hz hzn).special_finite) x a b c
    hab hac hbc ha hb hc

/-- **The components unstable for the new marking**: a sphere with at most two new marked or
nodal points, or a torus with none. -/
theorem setMarked_isUnstableComponent_iff (x : X.S) :
    (X.setMarked z hz hzn).IsUnstableComponent x ↔
      (SimplyConnectedSpace (connectedComponent x) ∧
          ((range z ∪ X.nodalPts) ∩ connectedComponent x).ncard ≤ 2) ∨
        ((∀ (y : connectedComponent x) (a b : FundamentalGroup (connectedComponent x) y),
            a * b = b * a) ∧ (range z ∪ X.nodalPts) ∩ connectedComponent x = ∅) := Iff.rfl

/-! ### Isomorphisms -/

variable {Y : NodalSurface m} {w : Fin n → Y.S} {hw : Injective w}
  {hwn : ∀ i, ∀ p ∈ Y.nodes, w i ∉ p}

/-- An isomorphism of `(S, j, D)` sending the new marked points to the new marked points is an
isomorphism of the re-marked surfaces. -/
def Iso.toSetMarked (f : X.Iso Y) (h : ∀ i, f.φ (z i) = w i) :
    (X.setMarked z hz hzn).Iso (Y.setMarked w hw hwn) where
  φ := f.φ
  holo := f.holo
  marked := h
  nodes := f.nodes

/-- An isomorphism of the re-marked surfaces sending the old marked points to the old marked
points is an isomorphism of the original surfaces. -/
def Iso.ofSetMarked (f : (X.setMarked z hz hzn).Iso (Y.setMarked w hw hwn))
    (h : ∀ i, f.φ (X.marked i) = Y.marked i) : X.Iso Y where
  φ := f.φ
  holo := f.holo
  marked := h
  nodes := f.nodes

@[simp] lemma Iso.toSetMarked_φ (f : X.Iso Y) (h : ∀ i, f.φ (z i) = w i) (x : X.S) :
    (f.toSetMarked X z hz hzn (w := w) (hw := hw) (hwn := hwn) h).φ x = f.φ x := rfl

@[simp] lemma Iso.ofSetMarked_φ (f : (X.setMarked z hz hzn).Iso (Y.setMarked w hw hwn))
    (h : ∀ i, f.φ (X.marked i) = Y.marked i) (x : X.S) :
    (Iso.ofSetMarked X z hz hzn f h).φ x = f.φ x := rfl

/-- An isomorphism of the re-marked surfaces sends the new marked points to the new marked
points, and so their images onto each other. -/
theorem Iso.setMarked_image (f : (X.setMarked z hz hzn).Iso (Y.setMarked w hw hwn)) :
    (∀ i, f.φ (z i) = w i) ∧ f.φ '' range z = range w := by
  refine ⟨f.marked, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (f.marked i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨z i, ⟨i, rfl⟩, f.marked i⟩

end NodalSurface

/-! ## 2. Re-marking a stable map -/

section StableSet

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m n k : ℕ} {δ : ℝ}

/-- **The stable map `(S, j, z, D, u)`**: the map, its regularity and its areas are those of
`α`; the components which are unstable for the new marking `z` have to carry positive area. -/
def StableMap.setMarked (α : StableMap om m k δ) (z : Fin n → α.dom.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ α.dom.nodes, z i ∉ p)
    (h : ∀ x, (α.dom.setMarked z hz hzn).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    StableMap om n k δ where
  dom := α.dom.setMarked z hz hzn
  u := α.u
  continuous := α.continuous
  nodal := α.nodal
  regular := α.regular
  matching := α.matching
  area_nonneg := α.area_nonneg
  stable := h

variable (α : StableMap om m k δ) (z : Fin n → α.dom.S) (hz : Injective z)
  (hzn : ∀ i, ∀ p ∈ α.dom.nodes, z i ∉ p)

/-- **The stable map `(S, j, z, D, u)` when no component is unstable for `z`.** -/
def StableMap.setMarkedOfStable (hs : ∀ x, ¬ (α.dom.setMarked z hz hzn).IsUnstableComponent x) :
    StableMap om n k δ :=
  α.setMarked z hz hzn fun x h => absurd h (hs x)

@[simp] lemma StableMap.setMarked_u
    (h : ∀ x, (α.dom.setMarked z hz hzn).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    (α.setMarked z hz hzn h).u = α.u := rfl

lemma StableMap.setMarked_dom
    (h : ∀ x, (α.dom.setMarked z hz hzn).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    (α.setMarked z hz hzn h).dom = α.dom.setMarked z hz hzn := rfl

lemma StableMap.setMarkedOfStable_eq
    (hs : ∀ x, ¬ (α.dom.setMarked z hz hzn).IsUnstableComponent x) :
    α.setMarkedOfStable z hz hzn hs = α.setMarked z hz hzn fun x h => absurd h (hs x) := rfl

/-- Forgetting marked points of a stable map is re-marking it by the kept ones. -/
theorem StableMap.forgetMarked_eq_setMarked (ι : Fin n ↪ Fin m)
    (h : ∀ x, (α.dom.forgetMarked ι).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    α.forgetMarked ι h = α.setMarked (α.dom.marked ∘ ι)
      (α.dom.marked.injective.comp ι.injective) (fun i => α.dom.marked_not_nodal (ι i)) h :=
  rfl

/-- Re-marking a stable map by its marked points gives it back. -/
theorem StableMap.setMarked_self
    (h : ∀ x, (α.dom.setMarked α.dom.marked α.dom.marked.injective
      α.dom.marked_not_nodal).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    α.setMarked α.dom.marked α.dom.marked.injective α.dom.marked_not_nodal h = α := rfl

/-- An isomorphism of stable maps sending the new marked points to the new marked points is an
isomorphism of the re-marked stable maps. -/
def StableMap.Iso.toSetMarked {β : StableMap om m k δ} (f : StableMap.Iso α β)
    {w : Fin n → β.dom.S} {hw : Injective w} {hwn : ∀ i, ∀ p ∈ β.dom.nodes, w i ∉ p}
    (hfw : ∀ i, f.φ.φ (z i) = w i)
    (h : ∀ x, (α.dom.setMarked z hz hzn).IsUnstableComponent x → 0 < α.dom.area om α.u x)
    (h' : ∀ x, (β.dom.setMarked w hw hwn).IsUnstableComponent x → 0 < β.dom.area om β.u x) :
    StableMap.Iso (α.setMarked z hz hzn h) (β.setMarked w hw hwn h') where
  φ := f.φ.toSetMarked α.dom z hz hzn hfw
  comm := f.comm

end StableSet

/-! ## 3. Section atlases of the re-marked surface -/

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m n : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **A section atlas of `(X, u)` is one of the re-marked surface**: the disc and neck charts
see only `(S, j, D)`. -/
def SectionAtlas.setMarked (A : SectionAtlas (E := E) X u) (z : Fin n → X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) : SectionAtlas (E := E) (X.setMarked z hz hzn) u where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart := A.disc_chart
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart := A.neck_chart
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable (A : SectionAtlas (E := E) X u) (z : Fin n → X.S) (hz : Injective z)
  (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p)

lemma SectionAtlas.setMarked_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E))
    (η : Section E X) : discRep (A.setMarked z hz hzn) i k η = discRep A i k η := rfl

lemma SectionAtlas.setMarked_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (η : Section E X) : neckRep (A.setMarked z hz hzn) j k η = neckRep A j k η := rfl

lemma SectionAtlas.setMarked_neckConst (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (η : Section E X) : neckConst (A.setMarked z hz hzn) j k η = neckConst A j k η := rfl

end Atlas

end GWMemoir
