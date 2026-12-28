import SFT.Invariance.BlockInvariants
import SFT.Invariance.BlockProduct
import SFT.Invariance.BlockGlued
import SFT.Invariance.SplitProduct
import SFT.Perturbation.CoherentDiscsGlue

/-!
# The conditions on the data near a solution with one floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `γ` be a solution with one floor and a marked sphere for the key of a block.

* `isOpen_buildingClass_image`: a set of buildings which is open in the charts gives an open set of the space of buildings.
* `IsBlockNear`: the four properties of a building with one floor which are used: the parts `b_i ⊔ c` lie in the sets `U` of their keys, the value and the discs are those of the parts, and the fields of discs of the parts are natural near these parts.
* **`exists_nhds_isBlockNear`**: these hold near `γ`.
* **`IsBlockNear.discAlong`**: the discs of a part of a building, which contains the marked sphere, are the discs of the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **An invariant set of buildings which is open in the charts** gives an open set of the space of buildings. -/
theorem isOpen_buildingClass_image (R : CRRep δ) {W : Set (Building H 3 (δ.δ 0).δ)} (hW : IsLevelOpen W) : IsOpen (buildingClass δ '' W : Set (BldSpace δ)) ∧ ∀ α, buildingClass δ α ∈ buildingClass δ '' W ↔ α ∈ W := by
  constructor
  · have h1 := isOpen_image_g R ((isOpen_image_orb (a := R) hW).preimage R.S.A.X.continuous_π)
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨α, hα, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, R.S.A.X.π y = orb R α := ⟨_, rfl⟩
      exact ⟨y, ⟨α, hα, hy.symm⟩, (congrArg R.S.γ hy).trans (γ_orb R α)⟩
    · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
      exact ⟨α, hα, (γ_orb R α).symm.trans (congrArg R.S.γ hy)⟩
  · refine fun α => ⟨fun ⟨β, hβ, h⟩ => ?_, mem_image_of_mem _⟩
    exact hW.invariant _ _ (buildingClass_eq.1 h) hβ

/-! ## 1. The discs of a part -/

/-- A coordinate may be multiplied by a constant. -/
theorem Perturbation.CoordAt.exists_scale {X : NodedSurface} {x : X.S} (h : CoordAt X x) {c : ℂ} (hc : c ≠ 0) : ∃ h' : CoordAt X x, ∀ᶠ y in 𝓝 x, h'.1 y = c * h.1 y := by
  obtain ⟨φ, hφ, h1⟩ := h.2
  have hk : IsCoord fun z : ℂ => c * z := ⟨analyticAt_const.mul analyticAt_id, mul_zero c, by simpa using hc⟩
  exact ⟨CoordAt.ofIsCoord hφ hk, h1.mono fun y hy => by rw [hy]; rfl⟩

variable {X Y Z : NodedSurface} {ι : X.S → Y.S} {κ : Y.S → Z.S} {x : X.S}

/-- Classes of coordinates which are mapped by a composition and by its first map are mapped by the second map. -/
theorem Building.DiscAlong.of_comp (hι : IsOpenMap ι) {d : Perturbation.DiscAt X x} {d₁ : Perturbation.DiscAt Y (ι x)} {d₂ : Perturbation.DiscAt Z (κ (ι x))} (h₁ : DiscAlong ι x d d₁) (h₂ : DiscAlong (fun y => κ (ι y)) x d d₂) (hκ' : ContinuousAt (fun y => κ (ι y)) x) : DiscAlong κ (ι x) d₁ d₂ := by
  obtain ⟨k₁, l₁, a1, a2, a3⟩ := h₁
  obtain ⟨k₂, l₂, b1, b2, b3⟩ := h₂
  obtain ⟨c, hc, h1⟩ := DiscAt.mk_eq.1 (a1.symm.trans b1)
  obtain ⟨l, hl⟩ := Perturbation.CoordAt.exists_scale l₂ hc
  refine ⟨l₁, l, a2, b2.trans (DiscAt.mk_eq.2 ⟨c⁻¹, inv_ne_zero hc, hl.mono fun y hy => (inv_mul_cancel_left₀ hc _).symm.trans (congrArg (c⁻¹ * ·) hy.symm)⟩), hι.nhds_le x ?_⟩
  change ∀ᶠ y in 𝓝 x, l.1 (κ (ι y)) = l₁.1 (ι y)
  have h2 : ∀ᶠ y in 𝓝 x, l.1 (κ (ι y)) = c * l₂.1 (κ (ι y)) := hκ'.eventually hl
  filter_upwards [h2, a3, b3, h1] with y e1 e2 e3 e4
  rw [e1, e2, e4]
  exact congrArg (c * ·) e3

/-- Classes of coordinates may be mapped one after the other. -/
theorem Building.DiscAlong.trans {d : Perturbation.DiscAt X x} {d₁ : Perturbation.DiscAt Y (ι x)} {d₂ : Perturbation.DiscAt Z (κ (ι x))} (h₁ : DiscAlong ι x d d₁) (h₂ : DiscAlong κ (ι x) d₁ d₂) (hι : ContinuousAt ι x) (hκ : ContinuousAt κ (ι x)) : DiscAlong (fun y => κ (ι y)) x d d₂ := by
  obtain ⟨k₁, l₁, a1, a2, a3⟩ := h₁
  obtain ⟨k₂, l₂, b1, b2, b3⟩ := h₂
  obtain ⟨c, hc, h1⟩ := DiscAt.mk_eq.1 (a2.symm.trans b1)
  obtain ⟨l, hl⟩ := Perturbation.CoordAt.exists_scale l₂ hc
  refine ⟨k₁, l, a1, b2.trans (DiscAt.mk_eq.2 ⟨c⁻¹, inv_ne_zero hc, hl.mono fun y hy => (inv_mul_cancel_left₀ hc _).symm.trans (congrArg (c⁻¹ * ·) hy.symm)⟩), ?_⟩
  have h2 : ∀ᶠ y in 𝓝 x, l.1 (κ (ι y)) = c * l₂.1 (κ (ι y)) := hι.eventually (hκ.eventually hl)
  filter_upwards [h2, a3, hι.eventually b3, hι.eventually h1] with y e1 e2 e3 e4
  rw [e1, ← e2, e4]
  exact congrArg (c * ·) e3

/-- Natural fields of discs are mapped to each other by isomorphisms. -/
theorem Perturbation.Natural.discAlong {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hV : Natural V d) {α β : Building H 3 (δ.δ 0).δ} (hα : α ∈ V) (f : Building.Iso α β) {z : α.dom.S} (hz : z ∈ α.data.neg ∪ α.data.pos) :
    DiscAlong (fun y => f.φ.φ y) z (d α z) (d β (f.φ.φ z)) := by
  obtain ⟨h, hh⟩ := Quotient.exists_rep (d β (f.φ.φ z))
  refine ⟨CoordAt.pull f.φ h, h, ?_, hh.symm, Eventually.of_forall fun y => rfl⟩
  rw [← hV α β f hα z hz, ← hh]
  exact DiscAt.pull_mk f.φ h

theorem Building.DiscAlong.congr {ι' : X.S → Y.S} (h : ι' = ι) {d : Perturbation.DiscAt X x} {D : ∀ y, Perturbation.DiscAt Y y} (h1 : DiscAlong ι x d (D (ι x))) : DiscAlong ι' x d (D (ι' x)) := by
  subst h; exact h1

/-- The discs of a part which is everything. -/
theorem discAlong_univ {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hV : Natural V d) {β : Building H 3 (δ.δ 0).δ} {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : W = univ) (hβ : Building.part hp ∈ V) {z : (Building.part hp).dom.S} (hz : z ∈ (Building.part hp).data.neg ∪ (Building.part hp).data.pos) :
    DiscAlong (Building.partIncl hp) z (d (Building.part hp) z) (d β (Building.partIncl hp z)) := by
  obtain ⟨f, hf⟩ := exists_iso_part hp hW
  exact DiscAlong.congr (D := d β) (funext hf).symm (hV.discAlong hβ f hz)

/-! ## 2. The conditions at one building -/

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ}

/-- **The conditions on the data `D` of a block at one building with one floor**: the parts `b_i ⊔ c` lie in the sets `U` of their keys, the value and the discs are those of the parts, and the fields of discs of the parts are natural on sets which contain these parts. -/
structure IsBlockNear (𝒟 : Position × BClass H → ClassData δ) (D : ClassData δ) {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) : Prop where
  parts : PartsMem 𝒟 h ht
  value : IsBlockProductFor 𝒟 D.Λ h ht
  discs : IsBlockDiscsFor 𝒟 D.d h ht
  natural : ∀ i, i ≠ sphereIdx h → ∃ V, Natural V (𝒟 (.block, (comp h ht i).cls)).d ∧ comp h ht i ∈ V

/-- **The conditions hold near a solution with one floor.** -/
theorem exists_nhds_isBlockNear {γ : Building H 3 (δ.δ 0).δ} (h : γ.IsMarked) (ht : γ.data.top = 0) {D : ClassData δ} (hP : HasBlockProduct 𝒟 D) (hD : HasBlockDiscs 𝒟 D) (hs : (buildingClass δ γ, t) ∈ D.sols)
    (hg : letI := markedDataKeys δ; ∀ i, i ≠ sphereIdx h → IsGood R stdRho 𝒟 ((.block, (comp h ht i).cls) : Position × BClass H)) (hc : ∀ i, i ≠ sphereIdx h → (buildingClass δ (comp h ht i), t) ∈ (𝒟 (.block, (comp h ht i).cls)).sols) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ γ ∈ N ∧ ∀ (β : Building H 3 (δ.δ 0).δ) (h' : β.IsMarked) (ht' : β.data.top = 0), buildingClass δ β ∈ N → IsBlockNear 𝒟 D h' ht' := by
  classical
  let := markedDataKeys δ
  obtain ⟨W, w1, w2, w3⟩ := hP
  obtain ⟨V, v1, v2, v3⟩ := hD
  have hV : ∀ i : γ.dom.PieceIdx, ∃ V : Set (Building H 3 (δ.δ 0).δ), i ≠ sphereIdx h → IsDiscField V (𝒟 (.block, (comp h ht i).cls)).d ∧ comp h ht i ∈ V := fun i => by
    by_cases hi : i ≠ sphereIdx h
    · obtain ⟨V, a1, a2⟩ := (hg i hi).disc (Or.inl rfl)
      exact ⟨V, fun _ => ⟨a1, a2 _ ⟨_, hc i hi, rfl⟩⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose Vc hVc using hV
  obtain ⟨N, n1, n2, n3⟩ := exists_comp_near h ht (N := fun i => (𝒟 (.block, (comp h ht i).cls)).U ∩ buildingClass δ '' Vc i) fun i hi =>
    ⟨(hg i hi).isOpen_U.inter (isOpen_buildingClass_image R (hVc i hi).1.toIsLevelOpen).1, (hc i hi).1, mem_image_of_mem _ (hVc i hi).2⟩
  have hV1 := isOpen_buildingClass_image R v1.toIsLevelOpen
  refine ⟨N ∩ (W ∩ buildingClass δ '' V), n1.inter (w1.inter hV1.1), ⟨n2, w2 γ ⟨ht, _, hs, rfl⟩, mem_image_of_mem _ (v2 γ ⟨_, hs, rfl⟩ ht)⟩, fun β h' ht' hβ => ?_⟩
  obtain ⟨κ, k1, k2⟩ := n3 β h' ht' hβ.1
  have key : ∀ j, j ≠ sphereIdx h' → ∃ i, i ≠ sphereIdx h ∧ (comp h' ht' j).cls = (comp h ht i).cls ∧ buildingClass δ (comp h' ht' j) ∈ (𝒟 (.block, (comp h ht i).cls)).U ∩ buildingClass δ '' Vc i := fun j hj => by
    obtain ⟨i, rfl⟩ := κ.surjective j
    have hi : i ≠ sphereIdx h := fun h => hj (h ▸ k1)
    have h1 := k2 i hi
    exact ⟨i, hi, DataKeys.cls_eq _ _ ((DataKeys.mem_memSet _ _).1 ((hg i hi).sub_class ((hg i hi).sub h1.1))), h1⟩
  have hp : PartsMem 𝒟 h' ht' := fun j hj => by
    obtain ⟨i, -, h1, h2⟩ := key j hj
    rw [h1]; exact h2.1
  refine ⟨hp, w3 β h' ht' hβ.2.1 hp, v3 β ((hV1.2 β).1 hβ.2.2) h' ht' hp, fun j hj => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := key j hj
  rw [h1]
  exact ⟨Vc i, (hVc i hi).1.natural, ((isOpen_buildingClass_image R (hVc i hi).1.toIsLevelOpen).2 _).1 h2.2⟩

/-- **The discs of a part which contains the marked sphere are the discs of the building**, if both are given by the parts `b_i ⊔ c`. -/
theorem IsBlockNear.discAlong {β : Building H 3 (δ.δ 0).δ} {h : β.IsMarked} {ht : β.data.top = 0} {D D' : ClassData δ} (h₁ : IsBlockNear 𝒟 D h ht) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) (h' : (Building.part hp).IsMarked) (ht' : (Building.part hp).data.top = 0)
    (h₂ : IsBlockNear 𝒟 D' h' ht') {z : (Building.part hp).dom.S} (hz : z ∈ (Building.part hp).data.neg ∪ (Building.part hp).data.pos) : DiscAlong (Building.partIncl hp) z (D'.d (Building.part hp) z) (D.d β (Building.partIncl hp z)) := by
  have hA := agree_part hp
  have hB := agree_part (isPart_withSphere h' ht' ((Building.part hp).dom.pieceOf z))
  have hC := agree_part (isPart_withSphere h ht (β.dom.pieceOf (Building.partIncl hp z)))
  have hs := (nonempty_iso_comp_part h ht hp (node_of_isPart ht hp) hW h' ht' z).2
  have hi : (Building.part hp).dom.pieceOf z ≠ sphereIdx h' := fun h1 => h'.notMem_punct ((mem_sphereSet_iff h').2 h1) (hz.symm.imp Or.inl Or.inl)
  have h0 : (fun y => Building.partIncl hp (compIncl h' ht' ((Building.part hp).dom.pieceOf z) y)) '' univ = range (compIncl h ht (β.dom.pieceOf (Building.partIncl hp z))) := by
    rw [image_univ, range_comp' (Building.partIncl hp), range_compIncl, image_withSphere h ht hp hW h' z, range_compIncl]
  let g := isoOfAgree (hA.comp hB) hC (Building.Iso.refl β) h0
  have hg : ∀ y, compIncl h ht _ (g.φ.φ y) = Building.partIncl hp (compIncl h' ht' _ y) := isoOfAgree_apply (hA.comp hB) hC (Building.Iso.refl β) h0
  obtain ⟨x, hx⟩ := (range_compIncl h' ht' ((Building.part hp).dom.pieceOf z)).superset (Or.inl rfl)
  have hf : ∀ a b, ¬ (comp h' ht' ((Building.part hp).dom.pieceOf z)).data.IsIface a b := ((comp h' ht' _).isBuilding.isFlat (top_comp h' ht' _)).not_isIface
  have hx' : x ∈ (comp h' ht' ((Building.part hp).dom.pieceOf z)).data.neg ∪ (comp h' ht' ((Building.part hp).dom.pieceOf z)).data.pos := by
    rcases hz with h1 | h1
    · exact Or.inl (((hB.neg x).1 (show compIncl h' ht' _ x ∈ (Building.part hp).data.negAll by rw [hx]; exact Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
    · exact Or.inr (((hB.pos x).1 (show compIncl h' ht' _ x ∈ (Building.part hp).data.posAll by rw [hx]; exact Or.inl h1)).resolve_right fun ⟨w, hw⟩ => hf _ _ hw)
  have hgx : g.φ.φ x ∈ (comp h ht (β.dom.pieceOf (Building.partIncl hp z))).data.neg ∪ (comp h ht (β.dom.pieceOf (Building.partIncl hp z))).data.pos := hx'.imp (fun h => g.neg ▸ mem_image_of_mem _ h) fun h => g.pos ▸ mem_image_of_mem _ h
  obtain ⟨V, hV, hVx⟩ := h₂.natural _ hi
  have e1 := h₁.discs _ (fun h1 => hi (hs.2 h1)) _ hgx
  rw [cls_eq_of_iso g] at e1
  have e2 := (hV.discAlong hVx g hx').trans e1 g.φ.φ.continuous.continuousAt hC.emb.emb.continuous.continuousAt
  have e3 := DiscAlong.congr (D := D.d β) (ι' := fun y => Building.partIncl hp (compIncl h' ht' _ y)) (funext fun y => (hg y).symm) e2
  have e4 := DiscAlong.of_comp hB.emb.emb.isOpenMap (h₂.discs _ hi x hx') e3 (hA.emb.emb.continuous.comp hB.emb.emb.continuous).continuousAt
  have e : ∀ y, y = z → DiscAlong (Building.partIncl hp) y (D'.d (Building.part hp) y) (D.d β (Building.partIncl hp y)) → DiscAlong (Building.partIncl hp) z (D'.d (Building.part hp) z) (D.d β (Building.partIncl hp z)) := by rintro _ rfl h; exact h
  exact e _ hx e4

end SFT
