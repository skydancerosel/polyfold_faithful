import SFT.Invariance.MarkedPart
import SFT.Building.FiltrationLocal
import SFT.Perturbation.InductionClasses
import SFT.Perturbation.PieceLimitsTrivial

/-!
# The buildings with a marked sphere form an open and closed set

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.5 and 13.6.

* `NodedSurface.pieceOf_sigma`: the connected parts of a disjoint union of connected noded surfaces are these surfaces.
* **`ChartData.connInv_glued`**: the connected parts of a glued building correspond to those of the building at the centre and have the same invariants: area, Euler characteristic, number of marked points and orbits at the free ends. Here a part extends over all floors.
* **`isClopen_markedSet`**: the set of the points of the space of stable buildings with a marked sphere is open and closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

/-! ## 1. The connected parts of a disjoint union -/

namespace NodedSurface

variable {I : Type} [Finite I] {Y : I → NodalSurface 0}

theorem isClopen_fst (c : I) : IsClopen {x : (sigma Y).S | x.1 = c} := by
  have h1 : ∀ c, IsOpen {x : (sigma Y).S | x.1 = c} := fun c => by
    have h2 : {x : (sigma Y).S | x.1 = c} = range (Sigma.mk (β := fun c => (Y c).S) c) := by
      ext ⟨c', x⟩
      constructor
      · rintro (rfl : c' = c); exact ⟨x, rfl⟩
      · rintro ⟨x', h⟩; exact (congrArg Sigma.fst h).symm
    rw [h2]; exact isOpen_range_sigmaMk
  refine ⟨⟨?_⟩, h1 c⟩
  have h2 : {x : (sigma Y).S | x.1 = c}ᶜ = ⋃ c' ∈ {c' | c' ≠ c}, {x : (sigma Y).S | x.1 = c'} := by
    ext x; simp
  rw [h2]; exact isOpen_biUnion fun c' _ => h1 c'

theorem fst_eq_of_mem_nodes {a b : (sigma Y).S} (h : s(a, b) ∈ (sigma Y).nodes) : a.1 = b.1 := by
  obtain ⟨c, q, -, h1⟩ := h
  have h2 : ∀ x ∈ Sym2.map (Sigma.mk (β := fun c => (Y c).S) c) q, x.1 = c := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx; rfl
  rw [← h1] at h2
  exact (h2 a (Sym2.mem_mk_left a b)).trans (h2 b (Sym2.mem_mk_right a b)).symm

/-- **The connected parts of a disjoint union** of connected noded surfaces are these surfaces. -/
theorem pieceOf_sigma (x y : (sigma Y).S) : (sigma Y).pieceOf x = (sigma Y).pieceOf y ↔ x.1 = y.1 := by
  constructor
  · exact fun h => (mem_of_pieceOf_eq (isClopen_fst x.1) (fun a b hab ha => (fst_eq_of_mem_nodes hab).symm.trans ha) h rfl).symm
  · intro h
    obtain ⟨c, x⟩ := x
    obtain ⟨c', y⟩ := y
    obtain rfl : c = c' := h
    have h0 := (Y c).connected
    let f : (Quot fun x y : (Y c).S => s(x, y) ∈ (Y c).nodes) → (sigma Y).PieceIdx := Quot.lift (fun z => (sigma Y).pieceOf ⟨c, z⟩) fun a b hab => (sigma Y).pieceOf_eq ⟨c, s(a, b), hab, rfl⟩
    have hf : Continuous f := continuous_quot_lift _ ((sigma Y).continuous_pieceOf.comp continuous_sigmaMk)
    exact (isPreconnected_univ.image f hf.continuousOn).subsingleton (mem_image_of_mem f (mem_univ (Quot.mk _ x))) (mem_image_of_mem f (mem_univ (Quot.mk _ y)))

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

open Building

/-! ## 2. The glued buildings of a chart -/

section Member

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {N : ℕ} {𝓕 : BuildingFamily B P F} {L : BaseLoops B N} {β : ℝ → ℝ} {p : (𝓕.PSp N hB) 0}

/-- **The connected parts of a glued building** have the invariants of the corresponding parts of the building at the centre. -/
theorem connInv_member (hp : IsMember 𝓕 L β p) (ha : SameAreas (𝓕.agrees_parO p) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u) (ζ : hp.bld.dom.S) (y : (NodedSurface.sigma Y).S) (h : ζ.1 = y.1) :
    hp.bld.connInv (hp.bld.dom.pieceOf ζ) = (bld hB).connInv ((bld hB).dom.pieceOf y) := by
  have hS := isShape_withAngles 𝓕.𝔅 (hB := hB) p.1.2.2
  have hc := 𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi := MultiDisks.injOn_core (𝒟 := 𝓕.𝔅.𝒟) (a := gluePar p.1) (𝓕.agrees_parO p)
  have ho : ∀ y ∈ MultiDisks.core 𝓕.𝔅.𝒟 (gluePar p.1), hp.bld.data.orbit (𝓕.prP p y) = B.orbit y := fun y hy =>
    hS.glue_orbit (𝓕.agrees_parO p) hc (MultiDisks.core_subset_dom hy)
  have h1 : hp.bld.connSet (hp.bld.dom.pieceOf ζ) = {x | x.1 = y.1} := by
    ext x; exact (NodedSurface.pieceOf_sigma x ζ).trans (by rw [h]; rfl)
  have h2 : (bld hB).connSet ((bld hB).dom.pieceOf y) = {x | x.1 = y.1} := by
    ext x; exact NodedSurface.pieceOf_sigma x y
  have h3 : ∀ A : Set (NodedSurface.sigma Y).S, 𝓕.prP p '' A ∩ {x | x.1 = y.1} = 𝓕.prP p '' (A ∩ {x | x.1 = y.1}) := fun A => by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h4⟩; exact ⟨w, ⟨hw, h4⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h4⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, h4⟩
  unfold connInv
  rw [h1, h2]
  refine Prod.ext (partInv_glueBuilding _ ha (NodedSurface.isClopen_fst _) (NodedSurface.isClopen_fst _) (fun _ _ => Iff.rfl)) (Prod.ext ?_ ?_)
  · refine (congrArg (fun A => labels A hp.bld.data.orbit) (h3 B.neg)).trans ?_
    exact labels_image (hi.mono fun y hy => hc (Or.inl (Or.inl hy.1))) fun y hy => ho y (hc (Or.inl (Or.inl hy.1)))
  · refine (congrArg (fun A => labels A hp.bld.data.orbit) (h3 B.pos)).trans ?_
    exact labels_image (hi.mono fun y hy => hc (Or.inr hy.1)) fun y hy => ho y (hc (Or.inr hy.1))

/-- **The marked points of the spheres of a glued building** are the images of those of the building at the centre. -/
theorem sphereMark_member (hp : IsMember 𝓕 L β p) (ha : SameAreas (𝓕.agrees_parO p) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u) : hp.bld.data.sphereMark = 𝓕.prP p '' B.sphereMark := by
  have h1 : hp.bld.data.mark = 𝓕.prP p '' B.mark := rfl
  have h2 : ∀ y : (NodedSurface.sigma Y).S, y ∈ B.mark → (𝓕.prP p y ∈ hp.bld.data.sphereMark ↔ y ∈ B.sphereMark) := fun y hy =>
    (mem_sphereMark_iff le_rfl (δ.δ 0).pos).trans <| Iff.trans (and_congr (iff_of_true (h1 ▸ mem_image_of_mem _ hy) hy) (by rw [connInv_member hp ha (𝓕.prP p y) y rfl])) (mem_sphereMark_iff (α := bld hB) le_rfl (δ.δ 0).pos).symm
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := h1.subset hz.1
    exact ⟨y, (h2 y hy).1 hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (h2 y hy.1).2 hy

end Member

namespace ChartData

variable {X : ChartData δ}

/-- **The connected parts of a glued building of a chart.** -/
theorem connInv_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) (ζ : (glued p hp).dom.S) (y : (NodedSurface.sigma X.Y).S) (h : ζ.1 = y.1) :
    (glued p hp).connInv ((glued p hp).dom.pieceOf ζ) = (bld X.hB).connInv ((bld X.hB).dom.pieceOf y) :=
  connInv_member (isMember hp) ha ζ y h

/-- **The marked points of the spheres of a glued building of a chart.** -/
theorem sphereMark_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).data.sphereMark = pr p '' X.B.sphereMark :=
  sphereMark_member (isMember hp) ha

/-- **A glued building has a marked sphere if and only if the building at the centre has one.** -/
theorem isMarked_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).IsMarked ↔ (bld X.hB).IsMarked := by
  have h1 : (glued p hp).data.sphereMark.ncard = (bld X.hB).data.sphereMark.ncard := by
    rw [sphereMark_glued hp ha]
    exact ncard_image_of_injOn ((MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono fun y hy => X.𝓕.𝔅.free_subset_core (gluePar p.1) (Or.inl (Or.inr hy.1)))
  have h2 : ∀ c, ∃ c', (glued p hp).connInv c = (bld X.hB).connInv c' := fun c => by
    obtain ⟨ζ, rfl⟩ := (glued p hp).exists_pieceOf c
    obtain ⟨y, -, rfl⟩ := MultiDisks.exists_rep (X.𝓕.agrees_parO p) ζ
    exact ⟨_, connInv_glued hp ha _ y rfl⟩
  have h3 : ∀ c, ∃ c', (bld X.hB).connInv c = (glued p hp).connInv c' := fun c => by
    obtain ⟨y, rfl⟩ := (bld X.hB).exists_pieceOf c
    have h4 := (((X.𝓕.𝔅.𝒟 y.1).glueC (gluePar p.1 y.1) _ (X.𝓕.agrees_parO p y.1))).connected.toNonempty
    obtain ⟨z⟩ := h4
    obtain ⟨z, -⟩ := Quot.exists_rep z
    exact ⟨_, (connInv_glued hp ha ⟨y.1, z⟩ y rfl).symm⟩
  constructor
  · rintro ⟨a, ⟨c, b⟩, d⟩
    refine ⟨h1.symm.trans a, ?_, fun c P => ?_⟩
    · obtain ⟨c', h⟩ := h2 c; exact ⟨c', h.symm.trans b⟩
    · obtain ⟨c', h⟩ := h3 c; rw [h]; exact d c' P
  · rintro ⟨a, ⟨c, b⟩, d⟩
    refine ⟨h1.trans a, ?_, fun c P => ?_⟩
    · obtain ⟨c', h⟩ := h3 c; exact ⟨c', h.symm.trans b⟩
    · obtain ⟨c', h⟩ := h2 c; rw [h]; exact d c' P

end ChartData

/-! ## 3. The set of the buildings with a marked sphere -/

variable [CompactSpace Q]

/-- Near `[α]` all buildings have a marked sphere, or none. -/
theorem eventually_isMarked_iff (a : (buildings δ).Obj) :
    ∀ᶠ z in (@nhds (buildingsData δ).gct.toGroupoidStr.OrbitSpace _ ((buildingsData δ).gct.toGroupoidStr.π a)), ∀ b : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π b = z → (b.1.IsMarked ↔ a.1.IsMarked) := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  obtain ⟨X, hX, hA, ha, Ψ, hΨ⟩ := exists_areaChart a
  obtain ⟨Ψ, hΨ'⟩ := Ψ
  obtain rfl : Ψ = X.uniformizer hX := hΨ
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
  change ∀ᶠ z in 𝓝 ((buildings δ).π a), _
  have hiso : ∀ {b b' : (buildings δ).Obj}, (buildings δ).π b = (buildings δ).π b' → Nonempty (Building.Iso b.1 b'.1) := fun h => (namedBuildings_π_eq_iff _ _ _ _ _).1 h
  have hm : ∀ {β γ : Building H 3 (δ.δ 0).δ}, Building.Iso β γ → (β.IsMarked ↔ γ.IsMarked) := fun f => ⟨fun h => h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt, fun h => h.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt⟩
  obtain ⟨f, -⟩ := X.exists_isoCenter
  obtain ⟨g⟩ := hiso ha
  let e : Building.Iso (bld X.hB) a.1 := f.trans g
  rw [← ha]
  refine (ho.isOpenMap.nhds_le X.centerPt) ?_
  rw [mem_map]
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
  filter_upwards [hc.eventually hA] with x hx b hb
  obtain ⟨h⟩ := hiso hb
  change Building.Iso b.1 (ChartData.glued x.down.1 x.down.2) at h
  exact (hm h).trans ((ChartData.isMarked_glued x.down.2 (hx x.down.2)).trans (hm e))

/-- **The set of the points of the space of stable buildings with a marked sphere is open and closed.** -/
theorem isClopen_markedSet [HasProperEmbedding E Q] : IsClopen (markedSet δ) := by
  have key : ∀ a : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π a ∈ markedSet δ ↔ a.1.IsMarked := fun a => by
    obtain ⟨α, m⟩ := a
    rw [← mem_markedSet, show buildingClass δ α = (buildings δ).π (α, m) from (buildingClass_eq_iff m).2 ⟨Iso.refl _⟩]
    rfl
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun z hz => ?_⟩, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep z
    filter_upwards [eventually_isMarked_iff a] with z hz'
    obtain ⟨b, rfl⟩ := Quotient.exists_rep z
    exact fun h => hz ((key a).2 ((hz' b rfl).1 ((key b).1 h)))
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep z
    filter_upwards [eventually_isMarked_iff a] with z hz'
    obtain ⟨b, rfl⟩ := Quotient.exists_rep z
    exact (key b).2 ((hz' b rfl).2 ((key a).1 hz))

end SFT
