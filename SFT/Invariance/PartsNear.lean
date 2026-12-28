import SFT.Perturbation.PiecesNearHolomorphic
import SFT.Perturbation.InductionPiecesNear
import SFT.Invariance.MarkedPartKeys

/-!
# Arbitrary parts of the buildings near `p` which are holomorphic at large depth

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3, 13 and §18.1.

Let `X` be a chart at a building `p` whose trivial cylinders are orbit cylinders. `piecesNearOfHolomorphic` treats the parts of a partition of the buildings `Ψ(x)`, `x` near the centre. Here the parts are arbitrary, so two of them may have components in common.

* `PartChart Φ`: a part `P` of `p` with a chart, a neighbourhood of its centre, and a test; `PartChart.Near`: a part `S` of `Ψ(x)` with one floor is near `P` in the norm of the chart, by an isomorphism which is compatible with the inclusions.
* **`partNear_of_holOff`**: one range `W` of floors of `p`, which contains with a point of an interface also its partner. If `Ψ(x)` has one floor and is holomorphic at large depth, then `Ψ(x)` has a part near `p|_W`.
* **`partsNear_of_holOff`**: every part `S` with one floor of such a `Ψ(x)` is near a part `p|_W`; if `S` contains the marked points of the sphere, then so does `W`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Parts and isomorphisms -/

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

/-- **The image of a part under an isomorphism is a part.** -/
theorem isPart_image (f : Iso α β) {S : Set α.dom.S} {l h : ℕ} (hP : α.data.IsPart S l h) : β.data.IsPart (f.φ.φ '' S) l h := by
  have hm : ∀ {x}, f.φ.φ x ∈ f.φ.φ '' S ↔ x ∈ S := f.φ.φ.injective.mem_set_image
  have hi : ∀ x y, β.data.IsIface (f.φ.φ x) (f.φ.φ y) ↔ α.data.IsIface x y := fun x y => by
    rw [← BuildingData.isIface_pull]; rw [f.rel.isIface]
  have hn : ∀ x, f.φ.φ x ∈ β.data.negAll ↔ x ∈ α.data.negAll := fun x => Set.ext_iff.1 ((BuildingData.negAll_pull (B := β.data) (e := f.φ)).symm.trans f.rel.negAll) x
  have hp : ∀ x, f.φ.φ x ∈ β.data.posAll ↔ x ∈ α.data.posAll := fun x => Set.ext_iff.1 ((BuildingData.posAll_pull (B := β.data) (e := f.φ)).symm.trans f.rel.posAll) x
  refine ⟨⟨f.φ.φ.toHomeomorph.isClosedMap _ hP.clopen.1, f.φ.φ.toHomeomorph.isOpenMap _ hP.clopen.2⟩, fun x y => ?_, hP.le, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun i h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := f.φ.surjective x
    obtain ⟨y, rfl⟩ := f.φ.surjective y
    rintro ⟨h1, h2⟩ h3
    rw [f.floor, f.floor] at h2
    exact hm.2 (hP.node x y ⟨(f.φ.mem_nodes_iff x y).1 h1, h2⟩ (hm.1 h3))
  · obtain ⟨x, rfl⟩ := f.φ.surjective x
    intro h3; rw [f.floor]; exact hP.floor_ge x (hm.1 h3)
  · obtain ⟨x, rfl⟩ := f.φ.surjective x
    intro h3; rw [f.floor]; exact hP.floor_le x (hm.1 h3)
  · obtain ⟨x, rfl⟩ := f.φ.surjective x
    rw [f.floor]
    exact fun h1 h2 h3 => hP.neg x (hm.1 h1) ((hn x).1 h2) fun w hw h => h3 _ ((hi w x).2 hw) (hm.2 h)
  · obtain ⟨x, rfl⟩ := f.φ.surjective x
    rw [f.floor]
    exact fun h1 h2 h3 => hP.pos x (hm.1 h1) ((hp x).1 h2) fun w hw h => h3 _ ((hi x w).2 hw) (hm.2 h)
  · obtain ⟨x, h3, h4, h5⟩ := hP.nontrivial i h1 h2
    exact ⟨f.φ.φ x, hm.2 h3, (f.floor x).trans h4, fun h => h5 ((isTrivialCyl_iso f x).1 h)⟩

theorem image_image_symm (f : Iso α β) (T : Set β.dom.S) : f.φ.φ '' (f.symm.φ.φ '' T) = T := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (f.φ.φ.apply_symm_apply z).symm ▸ hz
  · exact fun hy => ⟨_, ⟨y, hy, rfl⟩, f.φ.φ.apply_symm_apply y⟩

/-- **An isomorphism restricts to the parts**, over the inclusions. -/
theorem exists_iso_isPart (f : Iso α β) {S : Set α.dom.S} {S' : Set β.dom.S} {l h : ℕ} (hS : α.data.IsPart S l h) (hS' : β.data.IsPart S' l h) (e : f.φ.φ '' S = S') :
    ∃ g : Iso (α.restrict le_rfl (δ.δ 0).pos hS) (β.restrict le_rfl (δ.δ 0).pos hS'), ∀ y, β.dom.incl hS'.clopen (g.φ.φ y) = f.φ.φ (α.dom.incl hS.clopen y) := by
  have hr : (fun y => f.φ.φ (α.dom.incl hS.clopen y)) '' univ = range (β.dom.incl hS'.clopen) := by
    rw [image_univ, range_comp' f.φ.φ, α.dom.range_incl hS.clopen, β.dom.range_incl hS'.clopen, e]
  exact ⟨isoOfAgree hS.agree hS'.agree f hr, isoOfAgree_apply hS.agree hS'.agree f hr⟩

end Building

/-! ## 2. Parts of `p` with charts -/

section Part

variable [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem))

/-- **A part `P` of `p` with a full chart `X_c` at `P`**, a neighbourhood `U` of its centre, and a test. -/
structure PartChart where
  P : PartData p
  Xc : ChartData δ
  full : Xc.IsFull
  Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)
  U : Set (Xc.Sp 0)
  mem_U : U ∈ 𝓝 Xc.center
  𝒩 : PartTest Φ P Φc

variable {Φ}

/-- **The part `S` of `Ψ(x)` is near `P`**: it is isomorphic to a member of `X_c` with parameter in `U`, by an isomorphism which is near the inclusion `ε` of `P` for the test. -/
def PartChart.Near (c : PartChart Φ) {x : X.Sp 0} (hx : x ∈ X.O) {S : Set (X.glued x hx).dom.S} {l m : ℕ} (hS : (X.glued x hx).data.IsPart S l m) : Prop :=
  ∃ (r : c.Xc.Sp 0) (hr : r ∈ c.Xc.O) (G : Building.Iso (c.Xc.glued r hr) ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS)), r ∈ c.U ∧
    ∀ j, ∀ z ∈ c.𝒩.C () j, ∃ s ∈ c.𝒩.V () j, (X.glued x hx).dom.incl hS.clopen (G.φ.φ (c.Xc.pr r z)) = X.pr x s

theorem PartChart.Near.congr {c : PartChart Φ} {x : X.Sp 0} {hx : x ∈ X.O} {S : Set (X.glued x hx).dom.S} {l m l' m' : ℕ} {hS : (X.glued x hx).data.IsPart S l m} (h : c.Near hx hS) (e1 : l = l') (e2 : m = m') : ∃ hS' : (X.glued x hx).data.IsPart S l' m', c.Near hx hS' := by
  subst e1 e2
  exact ⟨hS, h⟩

/-- The parts of a cover are parts with charts. -/
def PartCover.partChart {K : Type} [PartKeys δ K] {a : K} (𝒞 : PartCover Φ a) (i : 𝒞.ι) : PartChart Φ :=
  ⟨𝒞.P i, 𝒞.Xc i, 𝒞.full i, 𝒞.Φc i, 𝒞.U i, 𝒞.mem_U i, 𝒞.𝒩 i⟩

/-- **The passage to a natural family**, for finitely many parts of `p`. If `x` is near the centre and `∂̄_J̃` vanishes on `Ψ(x)` at the depth `> ℓ₀` and at the points of the trivial cylinders of the centre, then `Ψ(x)` is isomorphic by an `e` to a member of a family at `p` whose components have the areas of the components at the centre,
and for each of the parts `P`: if the points of the member over `P` form a part, whose inner interfaces are glued, then every part `S` of `Ψ(x)` which corresponds to it by `e` is near `P`. The parts are treated one by one. -/
theorem exists_member_near (hn : 2 ≤ n) (hp : p.CylHolomorphic) {ι : Type} [Finite ι] (c : ι → PartChart Φ) (ℓ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down →
      ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ) (X.glued x hx).cr.down →
      ∃ (R F : Set (NodedSurface.sigma X.Y).S) (𝓕 : BuildingFamily (partBase Φ) R F) (N : ℕ) (L : BaseLoops (partBase Φ) N) (p' : (𝓕.PSp N (partBase_isBuilding Φ)) 0) (hp' : IsMember 𝓕 L X.β p') (e : Building.Iso (X.glued x hx) hp'.bld),
        SameAreas (𝓕.agrees_parO p') H (partBase Φ).u (glueBuilding X.β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u ∧
        ∀ i, (c i).P.h ≤ p.data.top → ∀ hq : IsPieceAt 𝓕 L X.β (partSet Φ (c i).P) (c i).P.l (c i).P.h p', (∀ m : Fin (partBase Φ).top, (c i).P.l ≤ m → (m : ℕ) < (c i).P.h → p'.1.1 m ≠ 0) →
          ∀ {S : Set (X.glued x hx).dom.S} {l m : ℕ} (hS : (X.glued x hx).data.IsPart S l m) (Ψ : Building.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS) (hp'.bld.restrict le_rfl (δ.δ 0).pos hq.isPart)),
            (∀ y, hp'.bld.dom.incl hq.isPart.clopen (Ψ.φ.φ y) = e.φ.φ ((X.glued x hx).dom.incl hS.clopen y)) → (c i).Near hx hS := by
  -- the sets for the tests, and the discs
  choose C' hC using fun i => exists_test_sets Φ (c i).P (c i).Φc (c i).𝒩
  have h1 : ∀ i, ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ((c i).P.h ≤ p.data.top → _) := fun i => by
    by_cases hh : (c i).P.h ≤ p.data.top
    · obtain ⟨V, hV, key⟩ := exists_part_member Φ (c i).P (c i).Φc hn hp hh (c i).mem_U (c i).𝒩 (hC i)
      exact ⟨V, hV, fun _ => @key⟩
    · exact ⟨fun _ => univ, fun _ => univ_mem, fun h => absurd h hh⟩
  choose V hV key using h1
  obtain ⟨V₀, hV₀, area⟩ := exists_areas_near (partBase_isBuilding Φ)
  -- the natural family
  obtain ⟨P', F', 𝓕, ρ, k1, ⟨k2, k3, k4, k5⟩, k6, k7⟩ := exists_one_target (hB := partBase_isBuilding Φ) (U := fun z => V₀ z ∩ ⋂ i, V i z) fun z => inter_mem (hV₀ z) (iInter_mem.2 fun i => hV i z)
  obtain ⟨N, L, hγ⟩ := exists_baseLoops_orbit (partBase_isBuilding Φ)
  obtain ⟨v₀, hv⟩ := exists_center 𝓕.𝔅 L (partBase_isBuilding Φ)
  obtain ⟨𝔗⟩ := k7 L X.hβ hv
  -- the transition from `X`
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  obtain ⟨ℓ₁, hℓ₁, tr⟩ := 𝔗.exists_near_holOff X.hβ X.h₀ Θ (le_max_right ℓ 0)
  have hT : IsTests Θ (fun t : Σ i, Fin ((c i).𝒩.m ()) => partIncl Φ (c t.1).P (c t.1).Φc '' C' t.1 t.2) fun t => (c t.1).𝒩.V () t.2 := by
    refine ⟨fun t => (hC t.1 t.2).1.image (isDrop_partIncl Φ (c t.1).P (c t.1).Φc).emb.emb.continuous, fun t => disjoint_left.2 ?_, fun t => (c t.1).𝒩.isOpen () t.2, fun t y hy => (hC t.1 t.2).2.2.2 ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h
      refine (hC t.1 t.2).2.2.1 z hz ?_
      rw [← mem_punct_partBase (c t.1).Φc]
      exact partIncl_ends Φ (c t.1).P (c t.1).Φc (.inr h)
    · rwa [show Θ.φ.φ y = y from hΘ y] at hy
  have hU := (area 𝓕 (fun z hz => (k6 z hz).trans inter_subset_left) L X.hβ hv).and (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hh : (c i).P.h ≤ p.data.top =>
    key i hh 𝓕 k1 k2 k3 k4 k5 (fun z hz => (k6 z hz).trans (inter_subset_right.trans (iInter_subset _ i))) L hγ X.hβ hv ℓ₁ hℓ₁)
  filter_upwards [tr hU hT] with x h hx van van'
  have hol := gluedHolOff_of_vanishesOn hx (le_max_right ℓ 0) (van.mono (union_subset_union_left _ (discPart_anti _ _ (le_max_left _ _)))) (van'.mono (discPart_anti _ _ (le_max_left _ _)))
  obtain ⟨p', ⟨u1, u2⟩, hp', e, t1, t2⟩ := h (ChartData.isMember hx)
  refine ⟨P', F', 𝓕, N, L, p', hp', e, u1 hp', fun i hh hq hr S l m hS Ψ hΨ => ?_⟩
  obtain ⟨r, r1, r2, G, hG⟩ := u2 i hh hp' hq hr ⟨_, t2 _ hol⟩
  refine ⟨r, r2, G.trans Ψ.symm, r1, fun j z hz => ?_⟩
  obtain ⟨y, hy, e1⟩ := hG j z hz
  obtain ⟨s, hs, -, e2⟩ := t1 ⟨i, j⟩ y hy
  refine ⟨s, hs, e.φ.φ.injective ((hΨ _).symm.trans (Eq.trans ?_ (e1.trans e2.symm)))⟩
  exact congrArg _ (Ψ.φ.φ.apply_symm_apply _)

/-! ## 3. The two directions -/

section Member

variable {R F : Set (NodedSurface.sigma X.Y).S} {𝓕 : BuildingFamily (partBase Φ) R F} {N : ℕ} {L : BaseLoops (partBase Φ) N} {β : ℝ → ℝ} {p' : (𝓕.PSp N (partBase_isBuilding Φ)) 0}

/-- The marked points of the sphere of the centre lie in the glued surface, and they are those of the member. -/
theorem mark_member (hp : IsMember 𝓕 L β p') (ha : SameAreas (𝓕.agrees_parO p') H (partBase Φ).u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u) : (partBase Φ).sphereMark ⊆ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1) ∧ hp.bld.data.sphereMark = 𝓕.prP p' '' (partBase Φ).sphereMark :=
  ⟨fun _ hy => MultiDisks.core_subset_dom (𝓕.𝔅.free_subset_core _ (Or.inl (Or.inr hy.1))), sphereMark_member hp ha⟩

/-- **Every part of the member with one floor lies over a range of floors of `p`**, whose inner interfaces are glued. Let `e : α ≅ Ψ(p')`, where the components of `Ψ(p')` have the areas of the components at the centre, and let `S` be a part of `α` on the floor `m`. Then there is a part `P` in the cover, such that `S` corresponds to the points over `P`. -/
theorem PartCover.exists_index {a : BClass H} (𝒞 : PartCover Φ a) (hp : IsMember 𝓕 L β p') (ha : SameAreas (𝓕.agrees_parO p') H (partBase Φ).u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u) {α : Building H 3 (δ.δ 0).δ} (e : Building.Iso α hp.bld)
    {S : Set α.dom.S} {m : ℕ} (hS : α.data.IsPart S m m) :
    ∃ i, (α.data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (𝒞.P i).h ≤ p.data.top ∧ ∃ hq : IsPieceAt 𝓕 L β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p', (∀ m : Fin (partBase Φ).top, (𝒞.P i).l ≤ m → (m : ℕ) < (𝒞.P i).h → p'.1.1 m ≠ 0) ∧
        ∃ Ψ : Building.Iso (α.restrict le_rfl (δ.δ 0).pos hS) (hp.bld.restrict le_rfl (δ.δ 0).pos hq.isPart), ∀ y, hp.bld.dom.incl hq.isPart.clopen (Ψ.φ.φ y) = e.φ.φ (α.dom.incl hS.clopen y) := by
  have hk := 𝓕.agrees_parO p'
  have hS' : hp.bld.data.IsPart (e.φ.φ '' S) m m := Building.isPart_image e hS
  obtain ⟨W, hW, hWV⟩ := exists_clopen_lift hk hS'.clopen
  obtain ⟨ζ, hζ, -, hζt⟩ := hS'.nontrivial m le_rfl le_rfl
  obtain ⟨l, h, hh, hr, hnext, hl, hh'⟩ := exists_range_of_part (β := β) (L := L) hk hp.dom hW ⟨ζ, hζ⟩ hWV hS'.node (fun ζ hζ => le_antisymm (hS'.floor_le ζ hζ) (hS'.floor_ge ζ hζ)) ((partBase Φ).Kept W)
  have hnt : ∃ y ∈ W, ¬ (partBase Φ).IsTrivialCyl y := by
    by_contra h1
    push Not at h1
    exact hζt ((trivial_iff_glued hk hp.isBuilding ha hW hS'.clopen hWV).2 h1 ζ hζ)
  let ξ := (readIso Φ).φ
  have hξ : ∀ s, ξ.φ s ∈ ξ.symm.φ ⁻¹' W ↔ s ∈ W := fun s => Iff.of_eq (congrArg (· ∈ W) (ξ.φ.symm_apply_apply s))
  have k1 : p.data.IsRange (ξ.symm.φ ⁻¹' W) l h := by
    have := isRange_pull ξ.symm hr
    rwa [partBase, BuildingData.pull_symm] at this
  obtain ⟨y, hy, hy0⟩ := hnt
  obtain ⟨i, i1, i2, i3⟩ := 𝒞.all _ _ _ hh k1 ⟨ξ.φ y, (hξ y).2 hy, fun h3 => hy0 ((isTrivialCyl_pull _ ξ y).2 h3)⟩ fun _ _ _ _ => trivial
  have hset : partSet Φ (𝒞.P i) = W := by
    ext s
    change ξ.φ s ∈ (𝒞.P i).W ↔ _
    rw [i1]
    exact hξ s
  have himg : e.φ.φ '' S = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1)) := by
    ext ζ
    constructor
    · intro hζ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact ⟨y, ⟨(hWV y hy).1 hζ, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact (hWV y hy2).2 hy1
  have hpart : hp.bld.data.IsPart (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') '' (partSet Φ (𝒞.P i) ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1))) (floorIndex p'.1.1 (𝒞.P i).l) (floorIndex p'.1.1 (𝒞.P i).h) := by
    rw [hset, i2, i3, hl, hh']
    exact (congrArg (fun T => hp.bld.data.IsPart T m m) himg).mp hS'
  have hq : IsPieceAt 𝓕 L β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p' :=
    ⟨hp.dom.2, by rw [hset, i2, i3]; exact hnext, hp.isBuilding, hp.value, hpart⟩
  refine ⟨i, fun hm x hx => ?_, i3.trans_le hh, hq, fun m' hm hm' h0 => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, ξ.φ y = x := ξ.φ.surjective x
    have h1 : y ∈ (partBase Φ).sphereMark := (((BuildingData.Agree.refl p.data).pullIso (readIso Φ).φ).sphereMark (α := p) (β := bld (partBase_isBuilding Φ)) y).1 hx
    rw [i1]
    refine (hξ y).2 ((hWV y ((mark_member hp ha).1 h1)).1 ?_)
    have h2 : 𝓕.prP p' y ∈ hp.bld.data.sphereMark := (mark_member hp ha).2.superset ⟨y, h1, rfl⟩
    rw [← e.sphereMark] at h2
    exact image_mono hm h2
  · have h3 := floorIndex_succ_of_eq h0
    have h4 : m ≤ floorIndex p'.1.1 m' := by rw [← hl, ← i2]; exact floorIndex_mono p'.1.1 hm
    have h5 : floorIndex p'.1.1 (m' + 1) ≤ m := by rw [← hh', ← i3]; exact floorIndex_mono p'.1.1 hm'
    omega
  · obtain ⟨g, hg⟩ := Building.exists_iso_isPart e hS hS' rfl
    obtain ⟨g', hg'⟩ := Building.exists_iso_restrict hp.bld hS' hq.isPart (by rw [hset]; exact himg) (by rw [i2, hl]) (by rw [i3, hh'])
    exact ⟨g.trans g', fun y => (hg' _).trans (hg y)⟩

/-- **A range of floors which is separated by no interface gives a part of the member with one floor.** Let `P` be a part of `p` with the floors `0, …, top`, which contains with a point of an interface also its partner. If `Ψ(p')` has one floor, then the points over `P` form a part, and all interfaces are glued. -/
theorem IsMember.isPieceAt (P : PartData p) (hl : P.l = 0) (hh : P.h = p.data.top) (hsat : ∀ x y, p.data.IsIface x y → (x ∈ P.W ↔ y ∈ P.W)) (hp : IsMember 𝓕 L β p') (ha : SameAreas (𝓕.agrees_parO p') H (partBase Φ).u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u) (ht : hp.bld.data.top = 0) :
    (∀ m, p'.1.1 m ≠ 0) ∧ IsPieceAt 𝓕 L β (partSet Φ P) P.l P.h p' := by
  have hk := 𝓕.agrees_parO p'
  have hB := partBase_isBuilding Φ
  have hR := isRange_partSet Φ P
  have ht' : floorIndex p'.1.1 (partBase Φ).top = 0 := ht
  have hne : ∀ m, p'.1.1 m ≠ 0 := fun m => (floorIndex_eq_iff (r := p'.1.1) (Nat.zero_le _)).1 ((floorIndex_zero _).trans ht'.symm) m (Nat.zero_le _) m.2
  -- the pairs of points do not leave the set
  have hi : ∀ x y, (partBase Φ).IsIface x y → (x ∈ partSet Φ P ↔ y ∈ partSet Φ P) := fun x y h => hsat _ _ ((isIface_pull (B := p.data) (e := (readIso Φ).φ) x y).1 h)
  have hn : ∀ z z', s(z, z') ∈ (NodedSurface.sigma X.Y).nodes → z ∈ partSet Φ P → z' ∈ partSet Φ P := fun z z' hz h1 => by
    rcases hB.floor_node z z' hz with h2 | h2 | h2
    · exact hR.node z z' ⟨hz, h2⟩ h1
    · exact (hi z z' h2).1 h1
    · exact (hi z' z h2).2 h1
  obtain ⟨V, hV, hVW⟩ := exists_clopen_image hk hR.clopen fun z z' hz _ => hn z z' hz
  have himg : V = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') '' (partSet Φ P ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1)) := by
    ext ζ
    constructor
    · intro hζ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact ⟨y, ⟨(hVW y hy).1 hζ, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact (hVW y hy2).2 hy1
  have hf : ∀ ζ : hp.bld.dom.S, hp.bld.data.floor ζ = 0 := fun ζ => Nat.le_zero.1 ((hp.bld.isBuilding.floor_le ζ).trans ht.le)
  have hpart : hp.bld.data.IsPart V 0 0 := by
    refine ⟨hV, fun ζ ζ' h h1 => ?_, le_rfl, fun _ _ => Nat.zero_le _, fun ζ _ => (hf ζ).le, fun ζ _ _ _ => hf ζ, fun ζ _ _ _ => hf ζ, fun i _ hi' => ?_⟩
    · obtain ⟨z, z', hz, h0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 h.1
      obtain ⟨h2, h3⟩ := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) hz h0
      exact (hVW z' (MultiDisks.core_subset_dom h3)).2 (hn z z' hz ((hVW z (MultiDisks.core_subset_dom h2)).1 h1))
    · obtain ⟨z, -, hz⟩ := P.y.isBuilding.nontrivial 0 (Nat.zero_le _)
      obtain ⟨y, hy⟩ : ∃ y, (readIso Φ).φ.φ y = P.ε z := (readIso Φ).φ.φ.surjective _
      have h1 : ¬ ∀ ζ ∈ V, hp.bld.data.IsTrivialCyl ζ := fun h2 => by
        have h3 := (trivial_iff_glued hk hp.isBuilding ha hR.clopen hV hVW).1 h2 y (show (readIso Φ).φ.φ y ∈ P.W from hy ▸ (P.drop.range.subset ⟨z, rfl⟩).1)
        exact hz ((P.drop.trivial z).2 (hy ▸ (isTrivialCyl_pull _ (readIso Φ).φ y).1 h3))
      push Not at h1
      obtain ⟨ζ, h2, h3⟩ := h1
      exact ⟨ζ, h2, (hf ζ).trans (Nat.le_zero.1 hi').symm, h3⟩
  have hh' : floorIndex p'.1.1 P.h = 0 := by rw [hh]; exact ht'
  refine ⟨hne, hp.dom.2, ⟨fun m hm => ?_, fun m _ _ _ => hne m⟩, hp.isBuilding, hp.value, ?_⟩
  · have h1 : (m : ℕ) < p.data.top := m.2
    omega
  · rw [hl, hh', floorIndex_zero]
    exact (congrArg (fun T => hp.bld.data.IsPart T 0 0) himg).mp hpart

end Member

/-! ## 4. The two theorems -/

/-- **One range of floors.** Let `P` be a part of `p` with the floors `0, …, top`, which contains with a point of an interface also its partner, with a chart, a neighbourhood and a test. For `x` near the centre: if `Ψ(x)` has one floor and `∂̄_J̃` vanishes on `Ψ(x)` at the depth `> ℓ₀` in the discs at the punctures and nodal points, and at the points of the trivial cylinders of the centre, then `Ψ(x)` has a part with one floor which is near `P` in the norm of the chart. -/
theorem partNear_of_holOff (hn : 2 ≤ n) (hp : p.CylHolomorphic) (c : PartChart Φ) (hl : c.P.l = 0) (hh : c.P.h = p.data.top) (hsat : ∀ x y, p.data.IsIface x y → (x ∈ c.P.W ↔ y ∈ c.P.W)) (ℓ₀ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, (X.glued x hx).data.top = 0 → ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down →
      ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) (X.glued x hx).cr.down →
      ∃ (S : Set (X.glued x hx).dom.S) (hS : (X.glued x hx).data.IsPart S 0 0), c.Near hx hS := by
  filter_upwards [exists_member_near hn hp (fun _ : Unit => c) ℓ₀] with x h hx ht h1 h2
  obtain ⟨R, F, 𝓕, N, L, p', hp', e, ha, h3⟩ := h hx h1 h2
  have ht' : hp'.bld.data.top = 0 := e.top.trans ht
  obtain ⟨h4, hq⟩ := hp'.isPieceAt c.P hl hh hsat ha ht'
  have h5 : floorIndex p'.1.1 (partBase Φ).top = 0 := ht'
  have hS := Building.isPart_image e.symm hq.isPart
  have e1 : floorIndex p'.1.1 c.P.l = 0 := by rw [hl]; exact floorIndex_zero _
  have e2 : floorIndex p'.1.1 c.P.h = 0 := by rw [hh]; exact h5
  obtain ⟨Ψ, hΨ⟩ := Building.exists_iso_isPart e hS hq.isPart (Building.image_image_symm e _)
  exact ⟨_, (h3 () hh.le hq (fun m _ _ => h4 m) hS Ψ hΨ).congr e1 e2⟩

/-- **All parts of a building near `p`**, for a cover by parts of `p` with charts, neighbourhoods and tests. For `x` near the centre: if `∂̄_J̃` vanishes on `Ψ(x)` at the depth `> ℓ₀` and at the points of the trivial cylinders of the centre, then every part `S` of `Ψ(x)` with one floor is near a part `P` of the cover, in the norm of the chart; if `S` contains the marked points of the sphere, then so does `P`.
Different parts `S` may have components in common. -/
theorem partsNear_of_holOff (hn : 2 ≤ n) (hp : p.CylHolomorphic) {a : BClass H} (𝒞 : PartCover Φ a) (ℓ₀ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down →
      ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) (X.glued x hx).cr.down →
      ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m), ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (𝒞.partChart i).Near hx hS := by
  have := 𝒞.fin
  filter_upwards [exists_member_near hn hp 𝒞.partChart ℓ₀] with x h hx h1 h2 S m hS
  obtain ⟨R, F, 𝓕, N, L, p', hp', e, ha, h3⟩ := h hx h1 h2
  obtain ⟨i, i1, i2, hq, hr, Ψ, hΨ⟩ := 𝒞.exists_index hp' ha e hS
  exact ⟨i, i1, h3 i i2 hq hr hS Ψ hΨ⟩

end Part

end SFT
