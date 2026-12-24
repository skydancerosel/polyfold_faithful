import SFT.Building.Building

/-!
# Isomorphisms of stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 3.3. A morphism is an isomorphism
of the domains which preserves the punctures, the marked and nodal points, the floors and the angles, and the maps up to a
shift of the `ℝ`-component on every floor.

* `BuildingData.pull`, `pull_pull`, `pull_symm`: transport of the data along an isomorphism of surfaces;
  `area_pull`, `isTrivialCyl_pull`, `isUnstable_pull`; **`IsBuilding.pull`**.
* **`Building.Iso`**, `Building.Iso.rel`, `Building.Iso.ofRel`: an isomorphism is one of the domains for which the data and the
  transported data differ by a shift on every floor and by values at the punctures.
* `Building.Iso.refl`, `trans`, `symm`, `ext`; the stable buildings form a groupoid: **`Building.category`**, **`Building.groupoid`**.
* **`Building.Iso.orbit`**, **`Building.Iso.top`**, `Building.Iso.isTrivialCyl`, `Building.Iso.area`: the periodic orbits, the
  height, the trivial cylinders and the numbers `A(C)` are preserved. The first is a consequence of the conditions at the ends and
  is not part of the definition.
* **`Building.transport`**, `transportIso`; **`Building.changeIso`**: shifts of the floors and other values at the punctures give
  an isomorphic building.

The numbers `A(C)` are integrals over non-compact surfaces, so for `transport` one needs that they converge: `3 ≤ k`, `0 < δ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}

/-! ## 1. Points of isomorphic surfaces -/

namespace NodedSurface.Iso

variable {X Y : NodedSurface} (e : X.Iso Y)

@[simp] theorem symm_symm : e.symm.symm = e := by ext x; rfl
@[simp] theorem self_trans_symm : e.trans e.symm = NodedSurface.Iso.refl X := by ext x; simp
@[simp] theorem symm_trans_self : e.symm.trans e = NodedSurface.Iso.refl Y := by ext x; simp

theorem injective : Injective ⇑e.φ := e.φ.injective
theorem surjective : Surjective ⇑e.φ := e.φ.surjective

theorem D_apply_symm (x : X.S) (v : E2) : e.D x (e.symm.D (e.φ x) v) = v := by
  have h := e.symm.D_symm_apply (e.φ x) v
  rwa [symm_symm, symm_φ_apply] at h

theorem preimage_nodalPts : e.φ ⁻¹' Y.nodalPts = X.nodalPts := by
  ext x
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    obtain ⟨y, rfl⟩ := e.surjective y
    exact ⟨_, (e.mem_nodes_iff x y).1 hp, Sym2.mem_mk_left _ _⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    exact ⟨_, (e.mem_nodes_iff x y).2 hp, Sym2.mem_mk_left _ _⟩

/-- The components of `x` and `e(x)`. -/
def componentHomeo (x : X.S) : connectedComponent x ≃ₜ connectedComponent (e.φ x) :=
  e.φ.toHomeomorph.sets (preimage_connectedComponent e x).symm

theorem angle_preimage (x y : X.S) (A : Set (E2 × E2)) :
    Prod.map (e.D x) (e.D y) ⁻¹' A = Prod.map (e.symm.D (e.φ x)) (e.symm.D (e.φ y)) '' A := by
  have h1 : LeftInverse (Prod.map (e.D x) (e.D y)) (Prod.map (e.symm.D (e.φ x)) (e.symm.D (e.φ y))) := fun v =>
    Prod.ext (e.D_apply_symm x _) (e.D_apply_symm y _)
  have h2 : RightInverse (Prod.map (e.D x) (e.D y)) (Prod.map (e.symm.D (e.φ x)) (e.symm.D (e.φ y))) := fun v =>
    Prod.ext (e.D_symm_apply x _) (e.D_symm_apply y _)
  exact (congrFun (Set.image_eq_preimage_of_inverse h1 h2) A).symm

end NodedSurface.Iso

/-- Commutativity of the fundamental groups is invariant under homeomorphisms. -/
theorem loops_comm {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] (h : B ≃ₜ B')
    (hB : ∀ (x : B) (a b : FundamentalGroup B x), a * b = b * a) (y : B') (a b : FundamentalGroup B' y) :
    a * b = b * a := by
  obtain ⟨x, rfl⟩ := h.surjective y
  let f : FundamentalGroup B x ≃* FundamentalGroup B' (h x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk x)
  obtain ⟨a, rfl⟩ := f.surjective a
  obtain ⟨b, rfl⟩ := f.surjective b
  rw [← map_mul, ← map_mul, hB]

/-! ## 2. Transport of the data -/

namespace BuildingData

variable {H : StableHamiltonian E Q n} {X Y Z : NodedSurface}

/-- The data on `X` which correspond to `B` under `e : X ≅ Y`. -/
def pull (B : BuildingData H Y) (e : X.Iso Y) : BuildingData H X where
  neg := e.φ ⁻¹' B.neg
  mark := e.φ ⁻¹' B.mark
  pos := e.φ ⁻¹' B.pos
  top := B.top
  floor x := B.floor (e.φ x)
  orbit x := B.orbit (e.φ x)
  a x := B.a (e.φ x)
  u x := B.u (e.φ x)
  angle x y := Prod.map (e.D x) (e.D y) ⁻¹' B.angle (e.φ x) (e.φ y)

section Pull

variable (B : BuildingData H Y) (e : X.Iso Y)

theorem pull_refl : B.pull (NodedSurface.Iso.refl Y) = B := by
  have h : (B.pull (NodedSurface.Iso.refl Y)).angle = B.angle := by
    funext x y
    ext v
    simp only [pull, NodedSurface.Iso.D_refl, mem_preimage]
    rfl
  exact congrArg (fun A => { B with angle := A }) h

theorem pull_pull (C : BuildingData H Z) (f : Y.Iso Z) : (C.pull f).pull e = C.pull (e.trans f) := by
  have h : ((C.pull f).pull e).angle = (C.pull (e.trans f)).angle := by
    funext x y
    ext v
    simp only [pull, NodedSurface.Iso.D_trans, mem_preimage]
    rfl
  exact congrArg (fun A => { C.pull (e.trans f) with angle := A }) h

theorem pull_symm : (B.pull e).pull e.symm = B := by
  rw [pull_pull, NodedSurface.Iso.symm_trans_self, pull_refl]

theorem isIface_pull (z z' : X.S) : (B.pull e).IsIface z z' ↔ B.IsIface (e.φ z) (e.φ z') :=
  and_congr_left fun _ => (e.mem_nodes_iff z z').symm

theorem isNode_pull (z z' : X.S) : (B.pull e).IsNode z z' ↔ B.IsNode (e.φ z) (e.φ z') :=
  and_congr_left fun _ => (e.mem_nodes_iff z z').symm

theorem posAll_pull : (B.pull e).posAll = e.φ ⁻¹' B.posAll := by
  ext z
  refine or_congr Iff.rfl ⟨fun ⟨z', h⟩ => ⟨_, (B.isIface_pull e z z').1 h⟩, fun ⟨z', h⟩ => ?_⟩
  obtain ⟨z', rfl⟩ := e.surjective z'
  exact ⟨z', (B.isIface_pull e z z').2 h⟩

theorem negAll_pull : (B.pull e).negAll = e.φ ⁻¹' B.negAll := by
  ext z
  refine or_congr Iff.rfl ⟨fun ⟨z', h⟩ => ⟨_, (B.isIface_pull e z' z).1 h⟩, fun ⟨z', h⟩ => ?_⟩
  obtain ⟨z', rfl⟩ := e.surjective z'
  exact ⟨z', (B.isIface_pull e z' z).2 h⟩

theorem punct_pull : (B.pull e).punct = e.φ ⁻¹' B.punct := by
  rw [punct, posAll_pull, negAll_pull]; rfl

theorem special_pull : (B.pull e).special = e.φ ⁻¹' B.special := by
  rw [special, ← e.preimage_nodalPts]; rfl

theorem special_component (x : X.S) : (B.pull e).special ∩ connectedComponent x =
    e.φ ⁻¹' (B.special ∩ connectedComponent (e.φ x)) := by
  rw [special_pull, preimage_inter, preimage_connectedComponent]

theorem isUnstable_pull_of {x : X.S} (h : B.IsUnstable (e.φ x)) : (B.pull e).IsUnstable x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨(e.componentHomeo x).toHomotopyEquiv.simplyConnectedSpace, ?_⟩
    rwa [special_component, ncard_preimage_of_injective_subset_range e.injective
      fun y _ => e.surjective y]
  · refine Or.inr ⟨loops_comm (e.componentHomeo x).symm h1, ?_⟩
    rw [special_component, h2, preimage_empty]

theorem isUnstable_pull (x : X.S) : (B.pull e).IsUnstable x ↔ B.IsUnstable (e.φ x) :=
  ⟨fun h => by
    have h1 := (B.pull e).isUnstable_pull_of e.symm (x := e.φ x) (by rwa [e.symm_φ_apply])
    rwa [pull_symm] at h1, B.isUnstable_pull_of e⟩

theorem isTrivialCyl_pull_of {x : X.S} (h : B.IsTrivialCyl (e.φ x)) : (B.pull e).IsTrivialCyl x := by
  obtain ⟨h0, z, hz, z', hz', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, c4, c5, c6⟩ := h
  obtain ⟨z, rfl⟩ := e.surjective z
  obtain ⟨z', rfl⟩ := e.surjective z'
  have hs : connectedComponent x \ {z, z'} = e.φ ⁻¹' (connectedComponent (e.φ x) \ {e.φ z, e.φ z'}) := by
    rw [← preimage_connectedComponent e x]
    ext y
    simp only [Set.mem_sdiff, mem_preimage, mem_insert_iff, mem_singleton_iff, e.injective.eq_iff]
  let ψ : ↥(connectedComponent x \ {z, z'}) ≃ₜ ↥(connectedComponent (e.φ x) \ {e.φ z, e.φ z'}) :=
    e.φ.toHomeomorph.sets hs
  have hψ : ∀ q, ((ψ.symm q : ↥(connectedComponent x \ {z, z'})) : X.S) = e.symm.φ q := fun q => rfl
  have hc : ∀ y : X.S, Tendsto e.symm.φ (𝓝 (e.φ y)) (𝓝 y) := fun y => by
    have := e.symm.φ.continuous.tendsto (e.φ y)
    rwa [e.symm_φ_apply] at this
  refine ⟨(e.componentHomeo x).toHomotopyEquiv.simplyConnectedSpace, z, by rwa [posAll_pull], z', by rwa [negAll_pull],
    fun h => h1 (congrArg _ h), ?_, h3, P, h4, γ, hγ, g.trans ψ.symm, hh, θ, θ', ?_, ?_, c3, fun p => ?_, c5, c6⟩
  · rw [special_component, h2]
    ext y
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, e.injective.eq_iff]
  · exact (hc z).comp c1
  · exact (hc z').comp c2
  · refine (c4 p).trans (congrArg B.u ?_)
    exact (e.φ_symm_apply _).symm

theorem isTrivialCyl_pull (x : X.S) : (B.pull e).IsTrivialCyl x ↔ B.IsTrivialCyl (e.φ x) :=
  ⟨fun h => by
    have h1 := (B.pull e).isTrivialCyl_pull_of e.symm (x := e.φ x) (by rwa [e.symm_φ_apply])
    rwa [pull_symm] at h1, B.isTrivialCyl_pull_of e⟩

variable {B} {k : ℕ} {δ : OrbitsStar H → ℝ}

private theorem IsBuilding.pull_integrable [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    X.Integrable (pullOm H.om (B.pull e).u) := by
  have hpu : ∀ x : X.S, x ∉ (B.pull e).punct → e.φ x ∉ B.punct := fun x hx => by rwa [punct_pull] at hx
  refine integrable_of_local hk ?_ (fun x hx => ?_) (fun x hx hn => ?_) (fun x hx hn => ?_) fun x hx => ?_
  · rw [punct_pull]; exact h.finite_punct.preimage e.injective.injOn
  · obtain ⟨h1, h2⟩ := h.continuousAt (hpu x hx)
    exact ⟨ContinuousAt.comp (f := e.φ) h1 e.φ.continuous.continuousAt,
      ContinuousAt.comp (f := e.φ) h2 e.φ.continuous.continuousAt⟩
  · rw [← e.preimage_nodalPts] at hn
    exact NodedSurface.IsHlocNear.comp_iso e ((h.eventually_nhds (hpu x hx)).mono fun y hy => (h.continuousAt hy.1).2)
      (h.regular _ (hpu x hx) hn).2
  · rw [← e.preimage_nodalPts] at hn
    obtain ⟨y, hy⟩ := h.exists_isNode (hpu x hx) hn
    exact ⟨_, hδ none, NodedSurface.IsClassNear.comp_iso e (h.nodal _ y hy).2.1⟩
  · rw [punct_pull] at hx
    obtain ⟨P, hP⟩ := h.exists_orbit hx
    rcases hx with hx | hx
    · exact ⟨1, _, P.1, Or.inl rfl, hδ _, (h.end_pos _ hx P hP).comp_iso e⟩
    · exact ⟨-1, _, P.1, Or.inr rfl, hδ _, (h.end_neg _ hx P hP).comp_iso e⟩

/-- `A(C)` is invariant under isomorphisms. -/
theorem IsBuilding.area_pull [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (x : X.S) :
    (B.pull e).area x = B.area (e.φ x) :=
  surfaceIntegral_comp_iso e (h.integrable hk hδ) (h.pull_integrable e hk hδ) x

/-- **Transport of stable buildings along isomorphisms of the domains.** -/
theorem IsBuilding.pull [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    (B.pull e).IsBuilding k δ := by
  have hinj := e.injective
  constructor
  case finite_neg => exact h.finite_neg.preimage hinj.injOn
  case finite_mark => exact h.finite_mark.preimage hinj.injOn
  case finite_pos => exact h.finite_pos.preimage hinj.injOn
  case neg_mark => exact h.neg_mark.preimage _
  case neg_pos => exact h.neg_pos.preimage _
  case mark_pos => exact h.mark_pos.preimage _
  case free_nodal => rw [← e.preimage_nodalPts]; exact h.free_nodal.preimage _
  case floor_const => exact h.floor_const.comp_continuous e.φ.continuous
  case floor_le => exact fun x => h.floor_le _
  case floor_node =>
    intro x y hxy
    rw [isIface_pull, isIface_pull]
    exact h.floor_node _ _ ((e.mem_nodes_iff x y).2 hxy)
  case floor_neg => exact fun x hx => h.floor_neg _ hx
  case floor_pos => exact fun x hx => h.floor_pos _ hx
  case orbit_none => intro x; rw [punct_pull]; exact h.orbit_none _
  case orbit_iface => exact fun z z' hz => h.orbit_iface _ _ ((B.isIface_pull e z z').1 hz)
  case continuousOn_a =>
    rw [punct_pull]
    exact h.continuousOn_a.comp e.φ.continuous.continuousOn fun x hx => hx
  case continuousOn_u =>
    rw [punct_pull]
    exact h.continuousOn_u.comp e.φ.continuous.continuousOn fun x hx => hx
  case regular =>
    intro x hx hn
    rw [punct_pull] at hx
    rw [← e.preimage_nodalPts] at hn
    obtain ⟨h1, h2⟩ := h.regular _ hx hn
    exact ⟨NodedSurface.IsHlocNear.comp_iso e ((h.eventually_nhds hx).mono fun y hy => (h.continuousAt hy.1).1) h1,
      NodedSurface.IsHlocNear.comp_iso e ((h.eventually_nhds hx).mono fun y hy => (h.continuousAt hy.1).2) h2⟩
  case nodal =>
    intro x y hxy
    obtain ⟨h1, h2, h3, h4⟩ := h.nodal _ _ ((B.isNode_pull e x y).1 hxy)
    exact ⟨NodedSurface.IsClassNear.comp_iso e h1, NodedSurface.IsClassNear.comp_iso e h2, h3, h4⟩
  case end_pos =>
    intro z hz P hP
    rw [posAll_pull] at hz
    exact (h.end_pos _ hz P hP).comp_iso e
  case end_neg =>
    intro z hz P hP
    rw [negAll_pull] at hz
    exact (h.end_neg _ hz P hP).comp_iso e
  case angle_iface =>
    intro z z' hz
    have h1 := NodedSurface.Iso.isAngle_image e.symm (h.angle_iface _ _ ((B.isIface_pull e z z').1 hz))
    rw [e.symm_φ_apply, e.symm_φ_apply, ← e.angle_preimage] at h1
    exact h1
  case angle_empty =>
    intro z z' hz
    rw [isIface_pull] at hz
    exact (congrArg _ (h.angle_empty _ _ hz)).trans preimage_empty
  case angle_match =>
    intro z z' v hv
    obtain ⟨q, h1, h2⟩ := h.angle_match _ _ _ hv
    exact ⟨q, NodedSurface.IsDirLimit.comp_iso e h1, NodedSurface.IsDirLimit.comp_iso e h2⟩
  case area_nonneg => intro x; rw [h.area_pull e hk hδ]; exact h.area_nonneg _
  case stable =>
    intro x h1 h2
    rw [h.area_pull e hk hδ]
    exact h.stable _ (fun h3 => h1 ((B.isTrivialCyl_pull e x).2 h3)) ((B.isUnstable_pull e x).1 h2)
  case nontrivial =>
    intro i hi
    obtain ⟨x, hx, h1⟩ := h.nontrivial i hi
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, hx, fun h2 => h1 ((B.isTrivialCyl_pull e x).1 h2)⟩

theorem Rel.pull {B B' : BuildingData H Y} (r : Rel B B') (e : X.Iso Y) : Rel (B.pull e) (B'.pull e) := by
  obtain ⟨c, hc⟩ := r.comm_a
  refine ⟨congrArg (e.φ ⁻¹' ·) r.neg, congrArg (e.φ ⁻¹' ·) r.mark, congrArg (e.φ ⁻¹' ·) r.pos, funext fun x => congrFun r.floor _, ?_, fun x hx => ?_, c,
    fun x hx => ?_⟩
  · funext x y
    exact congrArg (Prod.map (e.D x) (e.D y) ⁻¹' ·) (congrFun (congrFun r.angle _) _)
  · rw [punct_pull] at hx; exact r.comm_u _ hx
  · rw [punct_pull] at hx; exact hc _ hx

end Pull

end BuildingData

/-! ## 3. Isomorphisms of buildings -/

namespace Building

variable {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **Morphisms**: isomorphisms of the domains which preserve everything, the map up to a shift on every floor. -/
structure Iso (α β : Building H k δ) where
  φ : α.dom.Iso β.dom
  neg : φ.φ '' α.data.neg = β.data.neg
  mark : φ.φ '' α.data.mark = β.data.mark
  pos : φ.φ '' α.data.pos = β.data.pos
  floor : ∀ x, β.data.floor (φ.φ x) = α.data.floor x
  angle : ∀ z z', β.data.angle (φ.φ z) (φ.φ z') =
    Prod.map (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ z') '' α.data.angle z z'
  comm_u : ∀ x, x ∉ α.data.punct → β.data.u (φ.φ x) = α.data.u x
  comm_a : ∃ c : ℕ → ℝ, ∀ x, x ∉ α.data.punct → β.data.a (φ.φ x) = α.data.a x + c (α.data.floor x)

namespace Iso

variable {α β γ : Building H k δ}

@[ext] theorem ext {f g : Iso α β} (h : f.φ = g.φ) : f = g := by
  cases f; cases g; cases h; rfl

theorem rel (f : Iso α β) : α.data.Rel (β.data.pull f.φ) where
  neg := by rw [BuildingData.pull, ← f.neg]; exact preimage_image_eq _ f.φ.injective
  mark := by rw [BuildingData.pull, ← f.mark]; exact preimage_image_eq _ f.φ.injective
  pos := by rw [BuildingData.pull, ← f.pos]; exact preimage_image_eq _ f.φ.injective
  floor := funext f.floor
  angle := by
    funext x y
    refine (congrArg (Prod.map (f.φ.D x) (f.φ.D y) ⁻¹' ·) (f.angle x y)).trans ?_
    exact preimage_image_eq _ ((f.φ.D_injective x).prodMap (f.φ.D_injective y))
  comm_u := f.comm_u
  comm_a := f.comm_a

/-- The isomorphism given by `e` if the data differ by shifts and values at punctures. -/
def ofRel (e : α.dom.Iso β.dom) (r : α.data.Rel (β.data.pull e)) : Iso α β where
  φ := e
  neg := by rw [← r.neg]; exact image_preimage_eq _ e.surjective
  mark := by rw [← r.mark]; exact image_preimage_eq _ e.surjective
  pos := by rw [← r.pos]; exact image_preimage_eq _ e.surjective
  floor := congrFun r.floor
  angle z z' := by
    rw [← r.angle]
    refine (image_preimage_eq _ ?_).symm
    exact (show Surjective (e.D z) from fun v => ⟨_, e.D_apply_symm z v⟩).prodMap
      (show Surjective (e.D z') from fun v => ⟨_, e.D_apply_symm z' v⟩)
  comm_u := r.comm_u
  comm_a := r.comm_a

variable (α) in
/-- The identity. -/
def refl : Iso α α := ofRel (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact BuildingData.Rel.refl _)

/-- Composition. -/
def trans (f : Iso α β) (g : Iso β γ) : Iso α γ :=
  ofRel (f.φ.trans g.φ) (by rw [← BuildingData.pull_pull]; exact f.rel.trans (g.rel.pull f.φ))

/-- The inverse. -/
def symm (f : Iso α β) : Iso β α :=
  ofRel f.φ.symm (by have h := (f.rel.pull f.φ.symm).symm; rwa [BuildingData.pull_symm] at h)

@[simp] theorem refl_φ : (refl α).φ = NodedSurface.Iso.refl _ := rfl
@[simp] theorem trans_φ (f : Iso α β) (g : Iso β γ) : (f.trans g).φ = f.φ.trans g.φ := rfl
@[simp] theorem symm_φ (f : Iso α β) : f.symm.φ = f.φ.symm := rfl

/-- **Isomorphisms preserve the periodic orbits.** -/
theorem orbit [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (x : α.dom.S) :
    β.data.orbit (f.φ.φ x) = α.data.orbit x :=
  congrFun (α.isBuilding.orbit_eq (β.isBuilding.pull f.φ hk hδ) hk (fun o => (hδ o).le) hδ' f.rel) x

/-- **Isomorphisms preserve the height.** -/
theorem top (f : Iso α β) : β.data.top = α.data.top := by
  obtain ⟨x, hx, -⟩ := α.isBuilding.nontrivial _ le_rfl
  obtain ⟨y, hy, -⟩ := β.isBuilding.nontrivial _ le_rfl
  obtain ⟨y, rfl⟩ := f.φ.surjective y
  refine le_antisymm ?_ ?_
  · rw [← hy, f.floor]; exact α.isBuilding.floor_le y
  · rw [← hx, ← f.floor]; exact β.isBuilding.floor_le _

theorem isTrivialCyl [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (x : α.dom.S) :
    β.data.IsTrivialCyl (f.φ.φ x) ↔ α.data.IsTrivialCyl x := by
  rw [← BuildingData.isTrivialCyl_pull]
  exact f.rel.isTrivialCyl (funext fun x => f.orbit hk hδ hδ' x) x

theorem area [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (x : α.dom.S) :
    β.data.area (f.φ.φ x) = α.data.area x := by
  rw [← β.isBuilding.area_pull f.φ hk hδ]
  exact f.rel.area α.isBuilding.finite_punct x

end Iso

/-! ## 4. The groupoid of stable buildings, transport -/

/-- **The category of stable buildings.** -/
instance category : CategoryTheory.Category (Building H k δ) where
  Hom := Iso
  id := Iso.refl
  comp := Iso.trans
  id_comp f := Iso.ext (by ext x; rfl)
  comp_id f := Iso.ext (by ext x; rfl)
  assoc f g h := Iso.ext (by ext x; rfl)

/-- **All morphisms are isomorphisms.** -/
instance groupoid : CategoryTheory.Groupoid (Building H k δ) where
  inv := Iso.symm
  inv_comp f := Iso.ext (by ext x; exact NodedSurface.Iso.φ_symm_apply f.φ x)
  comp_inv f := Iso.ext (by ext x; exact NodedSurface.Iso.symm_φ_apply f.φ x)

/-- `α` on an isomorphic surface; the domain is `X` by definition. -/
def transport [T2Space Q] (α : Building H k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (X : NodedSurface) (e : X.Iso α.dom) :
    Building H k δ :=
  ⟨X, α.data.pull e, α.isBuilding.pull e hk hδ⟩

/-- `e` as an isomorphism of buildings. -/
def transportIso [T2Space Q] (α : Building H k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (X : NodedSurface) (e : X.Iso α.dom) :
    (α.transport hk hδ X e).Iso α :=
  Iso.ofRel (α := α.transport hk hδ X e) e (BuildingData.Rel.refl _)

/-- `α` with the `ℝ`-components shifted by `c i` on the floor `i`, and with other values at the punctures. -/
def change (α : Building H k δ) (hδ : ∀ o, 0 ≤ δ o) (a' : α.dom.S → ℝ) (u' : α.dom.S → Q) (c : ℕ → ℝ)
    (ha : ∀ x, x ∉ α.data.punct → a' x = α.data.a x + c (α.data.floor x)) (hu : ∀ x, x ∉ α.data.punct → u' x = α.data.u x) :
    Building H k δ :=
  ⟨α.dom, { α.data with a := a', u := u' }, α.isBuilding.congr_punct hδ c ha hu⟩

/-- **Changing `(a, u)` at the punctures, and shifting the floors, gives an isomorphic building.** -/
def changeIso (α : Building H k δ) (hδ : ∀ o, 0 ≤ δ o) (a' : α.dom.S → ℝ) (u' : α.dom.S → Q) (c : ℕ → ℝ)
    (ha : ∀ x, x ∉ α.data.punct → a' x = α.data.a x + c (α.data.floor x)) (hu : ∀ x, x ∉ α.data.punct → u' x = α.data.u x) :
    α.Iso (α.change hδ a' u' c ha hu) :=
  Iso.ofRel (β := α.change hδ a' u' c ha hu) (NodedSurface.Iso.refl _)
    ((⟨rfl, rfl, rfl, rfl, rfl, hu, c, ha⟩ : α.data.Rel (α.change hδ a' u' c ha hu).data).trans
      ((BuildingData.pull_refl (α.change hδ a' u' c ha hu).data).symm ▸ BuildingData.Rel.refl _))

end Building

end SFT
