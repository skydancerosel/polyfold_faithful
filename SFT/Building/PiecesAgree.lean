import SFT.Building.PiecesEmbedding
import SFT.Building.TrivialCylinder

/-!
# Buildings on a part of a surface, and buildings covered by parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4. The conditions on a stable building are conditions near the points, together
with conditions on the floors.

* **`BuildingData.Agree ι C B s`**: the data `C` on `Y` are the data `B` on `X` read through the holomorphic open embedding `ι : Y → X`, the floors shifted by `s`. The positive and the negative punctures,
  free or on interfaces, correspond; a puncture on an interface of `B` may be a free puncture of `C`.
* `Agree.isTrivialCyl_iff`, `Agree.isUnstable_iff`, **`Agree.area_eq`**: trivial cylinders, stable components and the numbers `A(C)` correspond.
* **`Agree.isBuilding`**: if `B` is a stable building, so is `C`, if its free punctures are not nodal and lie on the lowest or highest floor, and every floor has a component which is not a
  trivial cylinder.
* **`IsBuilding.of_cover`**: if `X` is covered by parts on which `B` agrees with stable buildings, then `B` is a stable building, under the corresponding conditions on the floors and between the parts.
* **`Building.isoOfAgree`**: an isomorphism `f : β₁ ≅ β₂` which maps the part of `α₁` in `β₁` onto the part of `α₂` in `β₂` gives an isomorphism `α₁ ≅ α₂`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The integral over an open and closed part -/

/-- The pull-back of `v*ω` under an embedding. -/
theorem NodedSurface.IsEmb.pullOm_comp {om : Form E Q 2} {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (v : X.S → Q) (y : Y.S) :
    pullOm om (fun z => v (ι z)) y = (pullOm om v (ι y)).bilinearComp (tm Y X ι y) (tm Y X ι y) := by
  by_cases hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (ι y)
  · have h1 := mfderiv_comp y hv (h.mdiff y)
    have key : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E2 →L[ℝ] E) (S : E2 →L[ℝ] E2) (R : E2 →L[ℝ] E), R = T.comp S →
        B.bilinearComp R R = (B.bilinearComp T T).bilinearComp S S := by
      rintro B T S _ rfl; rfl
    exact key _ _ _ _ h1
  · have hv' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => v (ι z)) y := fun h1 => hv (by
      obtain ⟨g, hg, hg1⟩ := h.inv y
      have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => v (ι z)) (g (ι y)) := by rw [hg]; exact h1
      refine (h2.comp (ι y) (hg1.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
      filter_upwards [h.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with x hx
      obtain ⟨x, rfl⟩ := hx
      exact congrArg (fun z => v (ι z)) (hg x).symm)
    rw [pullOm_eq_zero (mfderiv_zero_of_not_mdifferentiableAt hv'), pullOm_eq_zero (mfderiv_zero_of_not_mdifferentiableAt hv)]
    rfl

/-- **The integral over an open and closed set in the image of an embedding.** -/
theorem NodedSurface.IsEmb.surfaceIntegral_eq {om : Form E Q 2} {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {v : X.S → Q}
    (hX : X.Integrable (pullOm om v)) (hY : Y.Integrable (pullOm om fun y => v (ι y))) {C : Set X.S} (hC : IsClopen C) (hr : C ⊆ range ι) :
    Y.surfaceIntegral ((ι ⁻¹' C).indicator (pullOm om fun y => v (ι y))) = X.surfaceIntegral (C.indicator (pullOm om v)) := by
  rcases isEmpty_or_nonempty Y.S with hye | hye
  · have hC0 : C = ∅ := eq_empty_of_forall_notMem fun x hx => by obtain ⟨y, -⟩ := hr hx; exact hye.elim y
    refine (Y.surfaceIntegral_of_isEmpty hye _).trans ?_
    rcases isEmpty_or_nonempty X.S with hxe | hxe
    · exact (X.surfaceIntegral_of_isEmpty hxe _).symm
    · rw [hC0, indicator_empty]
      exact (surfaceIntegral_zero (X := X.conn)).symm
  have hxe : Nonempty X.S := hye.map ι
  have hC' : IsClopen (ι ⁻¹' C) := hC.preimage h.continuous
  have key : ∀ y : Y.S, (ι ⁻¹' C).indicator (pullOm om fun y => v (ι y)) y = (C.indicator (pullOm om v) (ι y)).bilinearComp (tm Y X ι y) (tm Y X ι y) := fun y => by
    by_cases hy : ι y ∈ C
    · rw [indicator_of_mem (show y ∈ ι ⁻¹' C from hy), indicator_of_mem hy]
      exact h.pullOm_comp v y
    · rw [indicator_of_notMem (show y ∉ ι ⁻¹' C from hy), indicator_of_notMem hy]
      rfl
  let f : PartialBihol Y.conn X.conn :=
    { e := h.emb.toOpenPartialHomeomorph
      smooth := h.smooth.contMDiffOn
      smooth_symm := fun x hx => by
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hx
        obtain ⟨y, rfl⟩ := hx
        obtain ⟨g, hg, hg1⟩ := h.inv y
        refine (hg1.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [h.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with x hx
        obtain ⟨x, rfl⟩ := hx
        rw [hg]
        exact h.emb.toOpenPartialHomeomorph.left_inv (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
      holo := fun y _ w => h.holo y w }
  refine PartialBihol.surfaceIntegral_eq (X := Y.conn) (Y := X.conn) f (fun y a => ?_) (SurfIntegrable.indicator (X := X.conn) (hX hxe) hC) (fun y a => ?_)
    (SurfIntegrable.indicator (X := Y.conn) (hY hye) hC') (fun y _ => ?_) (fun y hy => (hy ?_).elim) (K := C) hC.1 ?_ fun x hx => indicator_of_notMem hx _
  · exact indicator_self (fun y a => pullOm_self a) _ y a
  · exact indicator_self (fun y a => pullOm_self a) _ y a
  · exact key y
  · change y ∈ h.emb.toOpenPartialHomeomorph.source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  · change C ⊆ h.emb.toOpenPartialHomeomorph.target
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target]

namespace BuildingData

variable {X Y : NodedSurface}

/-! ## 2. Punctures, marked points, nodes -/

section Disjoint

variable {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

theorem eq_of_nodes {x y z : X.S} (h : s(x, y) ∈ X.nodes) (h' : s(x, z) ∈ X.nodes) : y = z :=
  Sym2.congr_right.1 (X.disjoint _ h _ h' x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))

theorem IsBuilding.disjoint_mark_punct (h : B.IsBuilding k δ) : Disjoint B.mark B.punct := by
  refine disjoint_left.2 ?_
  rintro z hm ((hz | ⟨w, hw⟩) | (hz | ⟨w, hw⟩))
  · exact disjoint_left.1 h.mark_pos hm hz
  · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inr hm)) hw.mem_nodalPts.1
  · exact disjoint_left.1 h.neg_mark hz hm
  · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inr hm)) hw.mem_nodalPts.2

/-- The special points are the marked points, the punctures and the nodal points inside the floors. -/
theorem mem_special_iff (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) {z : X.S} :
    z ∈ B.special ↔ z ∈ B.mark ∨ z ∈ B.punct ∨ ∃ y, B.IsNode z y := by
  constructor
  · rintro (((h | h) | h) | ⟨p, hp, hz⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hz
      rcases hf z y hp with h | h | h
      · exact Or.inr (Or.inr ⟨y, hp, h⟩)
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨y, h⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨y, h⟩)))
  · rintro (h | h | ⟨y, h⟩)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact punct_subset_special h
    · exact Or.inr ⟨_, h.1, Sym2.mem_mk_left _ _⟩

end Disjoint

/-- **The data `C` are the data `B` read through the embedding `ι`**, with the floors shifted by `s`. A free puncture of `C` may be a puncture on an interface of `B`. -/
structure Agree (ι : Y.S → X.S) (C : BuildingData H Y) (B : BuildingData H X) (s : ℕ) : Prop where
  emb : NodedSurface.IsEmb (X := X) (Y := Y) ι
  floor : ∀ y, B.floor (ι y) = C.floor y + s
  nodes : ∀ y y', s(ι y, ι y') ∈ X.nodes ↔ s(y, y') ∈ Y.nodes
  node_mem : ∀ y x, B.IsNode (ι y) x → x ∈ range ι
  mark : ∀ y, ι y ∈ B.mark ↔ y ∈ C.mark
  pos : ∀ y, ι y ∈ B.posAll ↔ y ∈ C.posAll
  neg : ∀ y, ι y ∈ B.negAll ↔ y ∈ C.negAll
  orbit : ∀ y, C.orbit y = B.orbit (ι y)
  a : ∀ y, C.a y = B.a (ι y)
  u : ∀ y, C.u y = B.u (ι y)
  angle : ∀ y y', C.angle y y' = Prod.map (tm Y X ι y) (tm Y X ι y') ⁻¹' B.angle (ι y) (ι y')

namespace Agree

variable {ι : Y.S → X.S} {C : BuildingData H Y} {B : BuildingData H X} {s : ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ} (h : Agree ι C B s)
include h

theorem isIface_iff (y y' : Y.S) : B.IsIface (ι y) (ι y') ↔ C.IsIface y y' := by
  rw [IsIface, IsIface, h.nodes, h.floor, h.floor]
  exact and_congr_right fun _ => by omega

theorem isNode_iff (y y' : Y.S) : B.IsNode (ι y) (ι y') ↔ C.IsNode y y' := by
  rw [IsNode, IsNode, h.nodes, h.floor, h.floor]
  exact and_congr_right fun _ => by omega

theorem punct (y : Y.S) : ι y ∈ B.punct ↔ y ∈ C.punct := or_congr (h.pos y) (h.neg y)

theorem floor_node (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) (x y : Y.S) (hxy : s(x, y) ∈ Y.nodes) :
    C.floor x = C.floor y ∨ C.IsIface x y ∨ C.IsIface y x := by
  have h1 := hf _ _ ((h.nodes x y).2 hxy)
  rw [h.isIface_iff, h.isIface_iff, h.floor, h.floor] at h1
  exact h1.imp_left fun h2 => by omega

theorem special (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) (y : Y.S) : ι y ∈ B.special ↔ y ∈ C.special := by
  rw [mem_special_iff hf, mem_special_iff (h.floor_node hf), h.mark, h.punct]
  refine or_congr_right (or_congr_right ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨_, (h.isNode_iff _ _).2 hy⟩⟩)
  obtain ⟨y', rfl⟩ := h.node_mem y x hx
  exact ⟨y', (h.isNode_iff _ _).1 hx⟩

/-! ## 3. Components -/

theorem image_special (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) (y : Y.S) :
    ι '' (C.special ∩ connectedComponent y) = B.special ∩ connectedComponent (ι y) := by
  ext x
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨(h.special hf z).2 h1, h.emb.image_component y ▸ mem_image_of_mem ι h2⟩
  · rintro ⟨h1, h2⟩
    rw [← h.emb.image_component] at h2
    obtain ⟨z, hz, rfl⟩ := h2
    exact ⟨z, ⟨(h.special hf z).1 h1, hz⟩, rfl⟩

theorem isUnstable_iff (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) (y : Y.S) : C.IsUnstable y ↔ B.IsUnstable (ι y) := by
  have e := h.emb.componentHomeo y
  rw [IsUnstable, IsUnstable, ← h.image_special hf, ncard_image_of_injective _ h.emb.injective, image_eq_empty]
  refine or_congr (and_congr_left fun _ => ⟨fun _ => e.symm.toHomotopyEquiv.simplyConnectedSpace, fun _ => e.toHomotopyEquiv.simplyConnectedSpace⟩)
    (and_congr_left fun _ => ⟨loops_comm e, loops_comm e.symm⟩)

theorem isTrivialCyl_iff (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) (y : Y.S) : C.IsTrivialCyl y ↔ B.IsTrivialCyl (ι y) := by
  have e := h.emb.componentHomeo y
  have hs : ∀ z z', ι '' (connectedComponent y \ {z, z'}) = connectedComponent (ι y) \ {ι z, ι z'} := fun z z' => by
    rw [image_sdiff h.emb.injective, h.emb.image_component, image_pair]
  have hc : ∀ {T : Type} [TopologicalSpace T] {l : Filter T} {f : T → Y.S} {z : Y.S}, Tendsto (fun t => ι (f t)) l (𝓝 (ι z)) ↔ Tendsto f l (𝓝 z) := fun {T _ l f z} =>
    (h.emb.emb.isEmbedding.tendsto_nhds_iff (f := f)).symm
  constructor
  · rintro ⟨h0, z, hz, z', hz', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, c4, c5, c6⟩
    refine ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace, ι z, (h.pos z).2 hz, ι z', (h.neg z').2 hz', h.emb.injective.ne h1, ?_, ?_, P, ?_, γ, hγ,
      g.trans (h.emb.setHomeo (hs z z')), hh, θ, θ', hc.2 c1, hc.2 c2, c3, fun p => ?_, c5, c6⟩
    · rw [← h.image_special hf, h2, image_pair]
    · rw [← h.orbit, ← h.orbit, h3]
    · rw [← h.orbit, h4]
    · exact (c4 p).trans (h.u _)
  · rintro ⟨h0, x, hx, x', hx', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, c4, c5, c6⟩
    have hr : ∀ w ∈ B.special ∩ connectedComponent (ι y), ∃ z, ι z = w := fun w hw => by
      rw [← h.image_special hf] at hw
      obtain ⟨z, -, hz⟩ := hw
      exact ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := hr x (h2 ▸ mem_insert _ _)
    obtain ⟨z', rfl⟩ := hr x' (h2 ▸ mem_insert_of_mem _ rfl)
    have hg : ∀ p, ι (((h.emb.setHomeo (hs z z')).symm (g p) : ↥(connectedComponent y \ {z, z'})) : Y.S) = g p := fun p =>
      congrArg Subtype.val ((h.emb.setHomeo (hs z z')).apply_symm_apply (g p))
    refine ⟨e.toHomotopyEquiv.simplyConnectedSpace, z, (h.pos z).1 hx, z', (h.neg z').1 hx', fun h => h1 (congrArg ι h), ?_, ?_, P, ?_, γ, hγ,
      g.trans (h.emb.setHomeo (hs z z')).symm, hh, θ, θ', hc.1 ?_, hc.1 ?_, c3, fun p => ?_, c5, c6⟩
    · exact h.emb.injective.image_injective (by rw [h.image_special hf, h2, image_pair])
    · rw [h.orbit, h.orbit, h3]
    · rw [h.orbit, h4]
    · exact c1.congr fun p => (hg p).symm
    · exact c2.congr fun p => (hg p).symm
    · rw [h.u]
      exact (c4 p).trans (congrArg B.u (hg p).symm)

/-- **`A(C)` on corresponding components.** -/
theorem area_eq (hB : X.Integrable (pullOm H.om B.u)) (hC : Y.Integrable (pullOm H.om C.u)) (y : Y.S) : C.area y = B.area (ι y) := by
  have hu : C.u = fun y => B.u (ι y) := funext h.u
  have h1 := h.emb.surfaceIntegral_eq hB (hu ▸ hC) (C := connectedComponent (ι y)) isClopen_connectedComponent
    (h.emb.isClopen_range.connectedComponent_subset ⟨y, rfl⟩)
  rw [h.emb.preimage_component, ← hu] at h1
  exact h1

/-! ## 4. The conditions near a point -/

theorem continuousAt_iff (y : Y.S) : (ContinuousAt C.a y ↔ ContinuousAt B.a (ι y)) ∧ (ContinuousAt C.u y ↔ ContinuousAt B.u (ι y)) := by
  rw [show C.a = fun y => B.a (ι y) from funext h.a, show C.u = fun y => B.u (ι y) from funext h.u]
  exact ⟨h.emb.continuousAt_iff, h.emb.continuousAt_iff⟩

theorem regular_iff {y : Y.S} (hc : ∀ᶠ z in 𝓝 (ι y), ContinuousAt B.a z ∧ ContinuousAt B.u z) :
    (Y.IsHlocNear (F := ℝ) k C.a y ∧ Y.IsHlocNear (F := E) k C.u y) ↔ X.IsHlocNear (F := ℝ) k B.a (ι y) ∧ X.IsHlocNear (F := E) k B.u (ι y) := by
  rw [show C.a = fun y => B.a (ι y) from funext h.a, show C.u = fun y => B.u (ι y) from funext h.u]
  exact and_congr (h.emb.isHlocNear_iff (hc.mono fun _ h => h.1)) (h.emb.isHlocNear_iff (hc.mono fun _ h => h.2))

theorem class_iff {d : ℝ} (y : Y.S) : (Y.IsClassNear (F := ℝ) k d C.a y ∧ Y.IsClassNear (F := E) k d C.u y) ↔
    X.IsClassNear (F := ℝ) k d B.a (ι y) ∧ X.IsClassNear (F := E) k d B.u (ι y) := by
  rw [show C.a = fun y => B.a (ι y) from funext h.a, show C.u = fun y => B.u (ι y) from funext h.u]
  exact and_congr h.emb.isClassNear_iff h.emb.isClassNear_iff

theorem hasEnd_iff {d ε : ℝ} {P : PeriodicOrbit E Q} (y : Y.S) : Y.HasEnd k d ε P C.a C.u y ↔ X.HasEnd k d ε P B.a B.u (ι y) := by
  rw [show C.a = fun y => B.a (ι y) from funext h.a, show C.u = fun y => B.u (ι y) from funext h.u]
  exact h.emb.hasEnd_iff

theorem isDirLimit_iff {y : Y.S} {v : E2} {q : Q} : Y.IsDirLimit C.u y v q ↔ X.IsDirLimit B.u (ι y) (tm Y X ι y v) q := by
  rw [show C.u = fun y => B.u (ι y) from funext h.u]
  exact h.emb.isDirLimit_iff

theorem isAngle_iff {y y' : Y.S} : Y.IsAngle y y' (C.angle y y') ↔ X.IsAngle (ι y) (ι y') (B.angle (ι y) (ι y')) := by
  rw [h.angle]; exact h.emb.isAngle_iff

theorem angle_match_iff {y y' : Y.S} : (∀ v ∈ C.angle y y', ∃ q, Y.IsDirLimit C.u y v.1 q ∧ Y.IsDirLimit C.u y' v.2 q) ↔
    ∀ v ∈ B.angle (ι y) (ι y'), ∃ q, X.IsDirLimit B.u (ι y) v.1 q ∧ X.IsDirLimit B.u (ι y') v.2 q := by
  rw [h.angle]
  constructor
  · intro h1 v hv
    obtain ⟨v, rfl⟩ := h.emb.map_surjective y y' v
    obtain ⟨q, h2, h3⟩ := h1 v hv
    exact ⟨q, h.isDirLimit_iff.1 h2, h.isDirLimit_iff.1 h3⟩
  · intro h1 v hv
    obtain ⟨q, h2, h3⟩ := h1 _ hv
    exact ⟨q, h.isDirLimit_iff.2 h2, h.isDirLimit_iff.2 h3⟩

/-! ## 5. A part of a stable building -/

theorem integrable [T2Space Q] (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : Y.Integrable (pullOm H.om C.u) := by
  have hpu : ∀ y, y ∉ C.punct → ι y ∉ B.punct := fun y hy => fun h1 => hy ((h.punct y).1 h1)
  refine integrable_of_local hk ?_ (fun y hy => ?_) (fun y hy hn => ?_) (fun y hy hn => ?_) fun y hy => ?_
  · refine (hB.finite_punct.preimage h.emb.injective.injOn).subset fun y hy => (h.punct y).2 hy
  · exact ⟨(h.continuousAt_iff y).1.2 (hB.continuousAt (hpu y hy)).1, (h.continuousAt_iff y).2.2 (hB.continuousAt (hpu y hy)).2⟩
  · refine ((h.regular_iff ((hB.eventually_nhds (hpu y hy)).mono fun z hz => hB.continuousAt hz.1)).2 (hB.regular _ (hpu y hy) fun hn' => ?_)).2
    obtain ⟨x, hx⟩ := hB.exists_isNode (hpu y hy) hn'
    obtain ⟨y', rfl⟩ := h.node_mem y x hx
    exact hn ⟨_, ((h.isNode_iff _ _).1 hx).1, Sym2.mem_mk_left _ _⟩
  · obtain ⟨p, hp, hyp⟩ := hn
    obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hyp
    obtain ⟨x, hx⟩ := hB.exists_isNode (hpu y hy) ⟨_, (h.nodes y y').2 hp, Sym2.mem_mk_left _ _⟩
    obtain ⟨h1, h2, -⟩ := hB.nodal _ x hx
    exact ⟨_, hδ none, ((h.class_iff y).2 ⟨h1, h2⟩).2⟩
  · obtain ⟨P, hP⟩ := hB.exists_orbit ((h.punct y).2 hy)
    rcases hy with hy | hy
    · exact ⟨1, _, P.1, Or.inl rfl, hδ _, (h.hasEnd_iff y).2 (hB.end_pos _ ((h.pos y).2 hy) P hP)⟩
    · exact ⟨-1, _, P.1, Or.inr rfl, hδ _, (h.hasEnd_iff y).2 (hB.end_neg _ ((h.neg y).2 hy) P hP)⟩

/-- **A part of a stable building is a stable building**, if the free punctures are not nodal and lie on the lowest and on the highest floor, and if every floor has a component which is not a trivial cylinder. -/
theorem isBuilding [T2Space Q] (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hfree : Disjoint (C.neg ∪ C.pos) Y.nodalPts) (hle : ∀ y, C.floor y ≤ C.top)
    (hneg : ∀ y ∈ C.neg, C.floor y = 0) (hpos : ∀ y ∈ C.pos, C.floor y = C.top) (hang : ∀ y y', ¬ C.IsIface y y' → C.angle y y' = ∅)
    (hnt : ∀ i ≤ C.top, ∃ y, C.floor y = i ∧ ¬ B.IsTrivialCyl (ι y)) : C.IsBuilding k δ := by
  have hpu : ∀ y, y ∉ C.punct → ι y ∉ B.punct := fun y hy => fun h1 => hy ((h.punct y).1 h1)
  have hinj := h.emb.injective
  have hfp : C.punct.Finite := (hB.finite_punct.preimage hinj.injOn).subset fun y hy => (h.punct y).2 hy
  have hn : C.neg ⊆ C.negAll := subset_union_left
  have hp : C.pos ⊆ C.posAll := subset_union_left
  have hmp : Disjoint C.mark C.punct := disjoint_left.2 fun y h1 h2 => disjoint_left.1 hB.disjoint_mark_punct ((h.mark y).2 h1) ((h.punct y).2 h2)
  have hint := h.integrable hB hk hδ
  have harea := h.area_eq (hB.integrable hk hδ) hint
  constructor
  case finite_neg => exact hfp.subset (hn.trans subset_union_right)
  case finite_mark => exact (hB.finite_mark.preimage hinj.injOn).subset fun y hy => (h.mark y).2 hy
  case finite_pos => exact hfp.subset (hp.trans subset_union_left)
  case neg_mark => exact (hmp.mono_right (hn.trans subset_union_right)).symm
  case neg_pos => exact disjoint_left.2 fun y h1 h2 => disjoint_left.1 hB.disjoint_punct ((h.pos y).2 (hp h2)) ((h.neg y).2 (hn h1))
  case mark_pos => exact hmp.mono_right (hp.trans subset_union_left)
  case free_nodal =>
    refine disjoint_left.2 ?_
    rintro y ((h1 | h1) | h1) h2
    · exact disjoint_left.1 hfree (Or.inl h1) h2
    · obtain ⟨p, hp, hyp⟩ := h2
      obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hyp
      exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inr ((h.mark y).2 h1))) ⟨_, (h.nodes y y').2 hp, Sym2.mem_mk_left _ _⟩
    · exact disjoint_left.1 hfree (Or.inr h1) h2
  case floor_const =>
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    refine (h.emb.eventually_iff.1 ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const (ι y))).mono fun z hz => ?_
    rw [h.floor, h.floor] at hz; omega
  case floor_le => exact hle
  case floor_node => exact h.floor_node hB.floor_node
  case floor_neg => exact hneg
  case floor_pos => exact hpos
  case orbit_none => intro y; rw [h.orbit, hB.orbit_none, h.punct]
  case orbit_iface => intro y y' hy; rw [h.orbit, h.orbit]; exact hB.orbit_iface _ _ ((h.isIface_iff y y').2 hy)
  case continuousOn_a => exact fun y hy => ((h.continuousAt_iff y).1.2 (hB.continuousAt (hpu y hy)).1).continuousWithinAt
  case continuousOn_u => exact fun y hy => ((h.continuousAt_iff y).2.2 (hB.continuousAt (hpu y hy)).2).continuousWithinAt
  case regular =>
    intro y hy hn
    refine (h.regular_iff ((hB.eventually_nhds (hpu y hy)).mono fun z hz => hB.continuousAt hz.1)).2 (hB.regular _ (hpu y hy) fun hn' => ?_)
    obtain ⟨x, hx⟩ := hB.exists_isNode (hpu y hy) hn'
    obtain ⟨y', rfl⟩ := h.node_mem y x hx
    exact hn ⟨_, ((h.isNode_iff _ _).1 hx).1, Sym2.mem_mk_left _ _⟩
  case nodal =>
    intro x y hxy
    obtain ⟨h1, h2, h3, h4⟩ := hB.nodal _ _ ((h.isNode_iff x y).2 hxy)
    obtain ⟨h5, h6⟩ := (h.class_iff x).2 ⟨h1, h2⟩
    exact ⟨h5, h6, by rw [h.a, h.a, h3], by rw [h.u, h.u, h4]⟩
  case end_pos => intro z hz P hP; exact (h.hasEnd_iff z).2 (hB.end_pos _ ((h.pos z).2 hz) P (by rw [← h.orbit, hP]))
  case end_neg => intro z hz P hP; exact (h.hasEnd_iff z).2 (hB.end_neg _ ((h.neg z).2 hz) P (by rw [← h.orbit, hP]))
  case angle_iface => exact fun z z' hz => h.isAngle_iff.2 (hB.angle_iface _ _ ((h.isIface_iff z z').2 hz))
  case angle_empty => exact hang
  case angle_match => exact fun z z' => h.angle_match_iff.2 (hB.angle_match _ _)
  case area_nonneg => intro x; rw [harea]; exact hB.area_nonneg _
  case stable =>
    intro x h1 h2
    rw [harea]
    exact hB.stable _ (fun h3 => h1 ((h.isTrivialCyl_iff hB.floor_node x).2 h3)) ((h.isUnstable_iff hB.floor_node x).1 h2)
  case nontrivial =>
    intro i hi
    obtain ⟨y, hy, h1⟩ := hnt i hi
    exact ⟨y, hy, fun h2 => h1 ((h.isTrivialCyl_iff hB.floor_node y).1 h2)⟩

end Agree

/-! ## 6. A building covered by parts -/

section Cover

variable {I : Type} [Finite I] {𝒴 : I → NodedSurface} {ι : ∀ i, (𝒴 i).S → X.S} {C : ∀ i, BuildingData H (𝒴 i)} {B : BuildingData H X} {s : I → ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **Data which agree with stable buildings on the parts of a covering form a stable building**, if the floors satisfy the conditions, and at the interface pairs between different parts the orbits and the
limits along the angle agree. -/
theorem IsBuilding.of_cover [T2Space Q] (h : ∀ i, Agree (ι i) (C i) B (s i)) (hC : ∀ i, (C i).IsBuilding k δ) (hcov : ∀ x, ∃ i y, ι i y = x) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)
    (hfree : Disjoint (B.neg ∪ B.mark ∪ B.pos) X.nodalPts) (hle : ∀ x, B.floor x ≤ B.top) (hneg : ∀ x ∈ B.neg, B.floor x = 0) (hpos : ∀ x ∈ B.pos, B.floor x = B.top)
    (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) (hang : ∀ z z', ¬ B.IsIface z z' → B.angle z z' = ∅)
    (hcross : ∀ z z', B.IsIface z z' → (∀ i, z ∈ range (ι i) → z' ∉ range (ι i)) → B.orbit z = B.orbit z' ∧ X.IsAngle z z' (B.angle z z') ∧
      ∀ v ∈ B.angle z z', ∃ q, X.IsDirLimit B.u z v.1 q ∧ X.IsDirLimit B.u z' v.2 q)
    (hnt : ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ B.IsTrivialCyl x) : B.IsBuilding k δ := by
  have hpu : ∀ i y, ι i y ∉ B.punct → y ∉ (C i).punct := fun i y hy h1 => hy (((h i).punct y).2 h1)
  have hfin : ∀ (A : Set X.S), (∀ i, (ι i ⁻¹' A).Finite) → A.Finite := fun A hA => by
    refine (finite_iUnion fun i => (hA i).image (ι i)).subset fun x hx => ?_
    obtain ⟨i, y, rfl⟩ := hcov x
    exact mem_iUnion.2 ⟨i, y, hx, rfl⟩
  have hfp : B.punct.Finite := hfin _ fun i => (hC i).finite_punct.subset fun y hy => ((h i).punct y).1 hy
  have hn : B.neg ⊆ B.negAll := subset_union_left
  have hp : B.pos ⊆ B.posAll := subset_union_left
  have hmp : Disjoint B.mark B.punct := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨i, y, rfl⟩ := hcov x
    exact disjoint_left.1 (hC i).disjoint_mark_punct (((h i).mark y).1 h1) (((h i).punct y).1 h2)
  have hca : ∀ x, x ∉ B.punct → ContinuousAt B.a x ∧ ContinuousAt B.u x := fun x hx => by
    obtain ⟨i, y, rfl⟩ := hcov x
    have h1 := (hC i).continuousAt (hpu i y hx)
    exact ⟨((h i).continuousAt_iff y).1.1 h1.1, ((h i).continuousAt_iff y).2.1 h1.2⟩
  have hreg : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := ℝ) k B.a x ∧ X.IsHlocNear (F := E) k B.u x := fun x hx hn => by
    obtain ⟨i, y, rfl⟩ := hcov x
    refine ((h i).regular_iff ?_).1 ((hC i).regular y (hpu i y hx) fun ⟨p, hp, hyp⟩ => hn ?_)
    · filter_upwards [hfp.isClosed.isOpen_compl.mem_nhds hx] with z hz using hca z hz
    · obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hyp
      exact ⟨_, ((h i).nodes y y').2 hp, Sym2.mem_mk_left _ _⟩
  have hnode : ∀ x y, B.IsNode x y → X.IsClassNear (F := ℝ) k (δ none) B.a x ∧ X.IsClassNear (F := E) k (δ none) B.u x ∧ B.a x = B.a y ∧ B.u x = B.u y := fun x y hxy => by
    obtain ⟨i, x, rfl⟩ := hcov x
    obtain ⟨y, rfl⟩ := (h i).node_mem x y hxy
    obtain ⟨h1, h2, h3, h4⟩ := (hC i).nodal x y (((h i).isNode_iff x y).1 hxy)
    obtain ⟨h5, h6⟩ := ((h i).class_iff x).1 ⟨h1, h2⟩
    exact ⟨h5, h6, by rw [← (h i).a, ← (h i).a, h3], by rw [← (h i).u, ← (h i).u, h4]⟩
  have hep : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → X.HasEnd k (δ (some P)) 1 P.1 B.a B.u z := fun z hz P hP => by
    obtain ⟨i, z, rfl⟩ := hcov z
    exact ((h i).hasEnd_iff z).1 ((hC i).end_pos z (((h i).pos z).1 hz) P (by rw [(h i).orbit, hP]))
  have hen : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → X.HasEnd k (δ (some P)) (-1) P.1 B.a B.u z := fun z hz P hP => by
    obtain ⟨i, z, rfl⟩ := hcov z
    exact ((h i).hasEnd_iff z).1 ((hC i).end_neg z (((h i).neg z).1 hz) P (by rw [(h i).orbit, hP]))
  have hon : ∀ x, B.orbit x = none ↔ x ∉ B.punct := fun x => by
    obtain ⟨i, y, rfl⟩ := hcov x
    rw [← (h i).orbit, (hC i).orbit_none, (h i).punct]
  have hint : X.Integrable (pullOm H.om B.u) := by
    refine integrable_of_local hk hfp hca (fun x hx hn => (hreg x hx hn).2) (fun x hx ⟨p, hp, hxp⟩ => ?_) fun x hx => ?_
    · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
      rcases hf x y hp with h1 | h1 | h1
      · exact ⟨_, hδ none, (hnode x y ⟨hp, h1⟩).2.1⟩
      · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
      · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
    · rcases ho : B.orbit x with _ | P
      · exact absurd hx ((hon x).1 ho)
      · rcases hx with hx | hx
        · exact ⟨1, _, P.1, Or.inl rfl, hδ _, hep x hx P ho⟩
        · exact ⟨-1, _, P.1, Or.inr rfl, hδ _, hen x hx P ho⟩
  have harea : ∀ i y, B.area (ι i y) = (C i).area y := fun i y => ((h i).area_eq hint ((hC i).integrable hk hδ) y).symm
  have hsame : ∀ z z', B.IsIface z z' → B.orbit z = B.orbit z' ∧ X.IsAngle z z' (B.angle z z') := fun z z' hz => by
    by_cases hr : ∀ i, z ∈ range (ι i) → z' ∉ range (ι i)
    · exact ⟨(hcross z z' hz hr).1, (hcross z z' hz hr).2.1⟩
    · push Not at hr
      obtain ⟨i, ⟨y, rfl⟩, ⟨y', rfl⟩⟩ := hr
      have h1 := ((h i).isIface_iff y y').1 hz
      exact ⟨by rw [← (h i).orbit, ← (h i).orbit]; exact (hC i).orbit_iface y y' h1, (h i).isAngle_iff.1 ((hC i).angle_iface y y' h1)⟩
  constructor
  case finite_neg => exact hfp.subset (hn.trans subset_union_right)
  case finite_mark => exact hfin _ fun i => (hC i).finite_mark.subset fun y hy => ((h i).mark y).1 hy
  case finite_pos => exact hfp.subset (hp.trans subset_union_left)
  case neg_mark => exact (hmp.mono_right (hn.trans subset_union_right)).symm
  case neg_pos =>
    refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨i, y, rfl⟩ := hcov x
    exact disjoint_left.1 (hC i).disjoint_punct (((h i).pos y).1 (hp h2)) (((h i).neg y).1 (hn h1))
  case mark_pos => exact hmp.mono_right (hp.trans subset_union_left)
  case free_nodal => exact hfree
  case floor_const =>
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨i, y, rfl⟩ := hcov x
    refine (h i).emb.eventually_iff.2 (((IsLocallyConstant.iff_eventually_eq _).1 (hC i).floor_const y).mono fun z hz => ?_)
    rw [(h i).floor, (h i).floor, hz]
  case floor_le => exact hle
  case floor_node => exact hf
  case floor_neg => exact hneg
  case floor_pos => exact hpos
  case orbit_none => exact hon
  case orbit_iface => exact fun z z' hz => (hsame z z' hz).1
  case continuousOn_a => exact fun x hx => (hca x hx).1.continuousWithinAt
  case continuousOn_u => exact fun x hx => (hca x hx).2.continuousWithinAt
  case regular => exact hreg
  case nodal => exact hnode
  case end_pos => exact hep
  case end_neg => exact hen
  case angle_iface => exact fun z z' hz => (hsame z z' hz).2
  case angle_empty => exact hang
  case angle_match =>
    intro z z' v hv
    have hz : B.IsIface z z' := by
      by_contra hz; rw [hang z z' hz] at hv; exact hv
    by_cases hr : ∀ i, z ∈ range (ι i) → z' ∉ range (ι i)
    · exact (hcross z z' hz hr).2.2 v hv
    · push Not at hr
      obtain ⟨i, ⟨y, rfl⟩, ⟨y', rfl⟩⟩ := hr
      exact (h i).angle_match_iff.1 ((hC i).angle_match y y') v hv
  case area_nonneg =>
    intro x
    obtain ⟨i, y, rfl⟩ := hcov x
    rw [harea]; exact (hC i).area_nonneg y
  case stable =>
    intro x h1 h2
    obtain ⟨i, y, rfl⟩ := hcov x
    rw [harea]
    exact (hC i).stable y (fun h3 => h1 (((h i).isTrivialCyl_iff hf y).1 h3)) (((h i).isUnstable_iff hf y).2 h2)
  case nontrivial => exact hnt

end Cover

end BuildingData

/-! ## 7. Isomorphisms of parts -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

theorem mem_neg_iff (α : Building H k δ) (y : α.dom.S) : y ∈ α.data.neg ↔ y ∈ α.data.negAll ∧ ∀ z, ¬ α.data.IsIface z y :=
  ⟨fun h => ⟨Or.inl h, fun _ hz => disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inl h)) hz.mem_nodalPts.2⟩, fun h => h.1.resolve_right fun ⟨z, hz⟩ => h.2 z hz⟩

theorem mem_pos_iff (α : Building H k δ) (y : α.dom.S) : y ∈ α.data.pos ↔ y ∈ α.data.posAll ∧ ∀ z, ¬ α.data.IsIface y z :=
  ⟨fun h => ⟨Or.inl h, fun _ hz => disjoint_left.1 α.isBuilding.free_nodal (Or.inr h) hz.mem_nodalPts.1⟩, fun h => h.1.resolve_right fun ⟨z, hz⟩ => h.2 z hz⟩

section IsoOfAgree

variable {α₁ α₂ β₁ β₂ : Building H k δ} {ι₁ : α₁.dom.S → β₁.dom.S} {ι₂ : α₂.dom.S → β₂.dom.S} {s : ℕ} (h₁ : BuildingData.Agree ι₁ α₁.data β₁.data s)
  (h₂ : BuildingData.Agree ι₂ α₂.data β₂.data s) (f : Iso β₁ β₂) (hr : (fun y => f.φ.φ (ι₁ y)) '' univ = range ι₂)
include h₁ h₂ hr

private theorem exists_lift (y : α₁.dom.S) : ∃ z, ι₂ z = f.φ.φ (ι₁ y) := hr.subset ⟨y, trivial, rfl⟩

/-- The map of the parts. -/
private def lift (y : α₁.dom.S) : α₂.dom.S := (exists_lift h₁ h₂ f hr y).choose

private theorem ι_lift (y : α₁.dom.S) : ι₂ (lift h₁ h₂ f hr y) = f.φ.φ (ι₁ y) := (exists_lift h₁ h₂ f hr y).choose_spec

private theorem isEmb_lift : NodedSurface.IsEmb (X := α₂.dom) (Y := α₁.dom) (lift h₁ h₂ f hr) :=
  h₂.emb.factor ((NodedSurface.isEmb_iso f.φ).comp h₁.emb) (ι_lift h₁ h₂ f hr)

/-- The isomorphism of the domains. -/
private def liftIso : α₁.dom.Iso α₂.dom :=
  (isEmb_lift h₁ h₂ f hr).iso (fun z => by
    obtain ⟨y, -, hy⟩ := hr.superset ⟨z, rfl⟩
    exact ⟨y, h₂.emb.injective ((ι_lift h₁ h₂ f hr y).trans hy)⟩)
    fun y y' => by rw [← h₂.nodes, ι_lift h₁ h₂ f hr, ι_lift h₁ h₂ f hr, f.φ.mem_nodes_iff, h₁.nodes]

/-- **Isomorphisms of parts.** If `α₁`, `α₂` are parts of `β₁`, `β₂`, and the isomorphism `f : β₁ ≅ β₂` maps the first part onto the second, then it gives an isomorphism `α₁ ≅ α₂`. -/
def isoOfAgree : Iso α₁ α₂ := by
  have hφ : ∀ y, ι₂ ((liftIso h₁ h₂ f hr).φ y) = f.φ.φ (ι₁ y) := ι_lift h₁ h₂ f hr
  have hfl : ∀ y, α₂.data.floor ((liftIso h₁ h₂ f hr).φ y) = α₁.data.floor y := fun y => by
    have h1 := h₂.floor ((liftIso h₁ h₂ f hr).φ y)
    rw [hφ, f.floor, h₁.floor] at h1; omega
  have hif : ∀ y y', α₂.data.IsIface ((liftIso h₁ h₂ f hr).φ y) ((liftIso h₁ h₂ f hr).φ y') ↔ α₁.data.IsIface y y' := fun y y' => by
    rw [BuildingData.IsIface, BuildingData.IsIface, (liftIso h₁ h₂ f hr).mem_nodes_iff, hfl, hfl]
  have hpA : ∀ y, (liftIso h₁ h₂ f hr).φ y ∈ α₂.data.posAll ↔ y ∈ α₁.data.posAll := fun y => by
    rw [← h₂.pos, hφ, ← h₁.pos]
    have h1 := congrArg (fun A => ι₁ y ∈ A) f.rel.posAll
    rw [BuildingData.posAll_pull] at h1
    exact iff_of_eq h1
  have hnA : ∀ y, (liftIso h₁ h₂ f hr).φ y ∈ α₂.data.negAll ↔ y ∈ α₁.data.negAll := fun y => by
    rw [← h₂.neg, hφ, ← h₁.neg]
    have h1 := congrArg (fun A => ι₁ y ∈ A) f.rel.negAll
    rw [BuildingData.negAll_pull] at h1
    exact iff_of_eq h1
  have hT : ∀ y v, tm α₂.dom β₂.dom ι₂ ((liftIso h₁ h₂ f hr).φ y) ((liftIso h₁ h₂ f hr).D y v) = f.φ.D (ι₁ y) (tm α₁.dom β₁.dom ι₁ y v) := fun y v => by
    have h1 := h₂.emb.tm_comp (NodedSurface.isEmb_iso (liftIso h₁ h₂ f hr)) y v
    have h2 := (NodedSurface.isEmb_iso f.φ).tm_comp h₁.emb y v
    rw [show (fun z => ι₂ ((liftIso h₁ h₂ f hr).φ z)) = fun z => f.φ.φ (ι₁ z) from funext hφ] at h1
    exact h1.symm.trans h2
  refine Iso.ofRel (liftIso h₁ h₂ f hr) ⟨?_, ?_, ?_, funext hfl, ?_, fun y hy => ?_, ?_⟩
  · ext y
    change (liftIso h₁ h₂ f hr).φ y ∈ α₂.data.neg ↔ _
    rw [mem_neg_iff, mem_neg_iff, hnA]
    refine and_congr_right fun _ => ⟨fun h z hz => h _ ((hif z y).2 hz), fun h z hz => ?_⟩
    obtain ⟨z, rfl⟩ := (liftIso h₁ h₂ f hr).surjective z
    exact h z ((hif z y).1 hz)
  · ext y
    change (liftIso h₁ h₂ f hr).φ y ∈ α₂.data.mark ↔ _
    rw [← h₂.mark, hφ, ← h₁.mark, ← f.mark]
    exact f.φ.injective.mem_set_image
  · ext y
    change (liftIso h₁ h₂ f hr).φ y ∈ α₂.data.pos ↔ _
    rw [mem_pos_iff, mem_pos_iff, hpA]
    refine and_congr_right fun _ => ⟨fun h z hz => h _ ((hif y z).2 hz), fun h z hz => ?_⟩
    obtain ⟨z, rfl⟩ := (liftIso h₁ h₂ f hr).surjective z
    exact h z ((hif y z).1 hz)
  · funext y y'
    change Prod.map ((liftIso h₁ h₂ f hr).D y) ((liftIso h₁ h₂ f hr).D y') ⁻¹' α₂.data.angle _ _ = α₁.data.angle y y'
    have h3 : β₁.data.angle (ι₁ y) (ι₁ y') = Prod.map (f.φ.D (ι₁ y)) (f.φ.D (ι₁ y')) ⁻¹' β₂.data.angle (f.φ.φ (ι₁ y)) (f.φ.φ (ι₁ y')) := (congrFun (congrFun f.rel.angle _) _).symm
    rw [h₂.angle, h₁.angle, h3, hφ, hφ]
    ext v
    exact iff_of_eq (congrArg (· ∈ β₂.data.angle (f.φ.φ (ι₁ y)) (f.φ.φ (ι₁ y'))) (Prod.ext (hT y v.1) (hT y' v.2)))
  · change α₂.data.u ((liftIso h₁ h₂ f hr).φ y) = α₁.data.u y
    rw [h₂.u, hφ, h₁.u]
    exact f.comm_u _ fun h => hy ((h₁.punct y).1 h)
  · obtain ⟨c, hc⟩ := f.comm_a
    refine ⟨fun i => c (i + s), fun y hy => ?_⟩
    change α₂.data.a ((liftIso h₁ h₂ f hr).φ y) = _
    rw [h₂.a, hφ, h₁.a, hc _ fun h => hy ((h₁.punct y).1 h), h₁.floor]

/-- The isomorphism of the parts is the restriction of `f`. -/
theorem isoOfAgree_apply (y : α₁.dom.S) : ι₂ ((isoOfAgree h₁ h₂ f hr).φ.φ y) = f.φ.φ (ι₁ y) := ι_lift h₁ h₂ f hr y

/-- It is the only one. -/
theorem eq_isoOfAgree {g : Iso α₁ α₂} (hg : ∀ y, ι₂ (g.φ.φ y) = f.φ.φ (ι₁ y)) : g = isoOfAgree h₁ h₂ f hr :=
  Iso.ext (NodedSurface.Iso.ext fun y => h₂.emb.injective ((hg y).trans (isoOfAgree_apply h₁ h₂ f hr y).symm))

end IsoOfAgree

end Building

end SFT
