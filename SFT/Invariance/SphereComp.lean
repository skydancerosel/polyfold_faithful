import SFT.Invariance.SphereParts
import SFT.Building.InterleaveDomain
import SFT.Building.PartTransitionNat

/-!
# A building with a marked sphere is determined by its connected parts with the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

* `Building.exists_iso_of_agree`: isomorphisms of the parts of two buildings, with the same shifts of the `ℝ`-component on the floors, give an isomorphism of the buildings.
* **`Building.iso_of_comp`**: let `α = b₁ ⊔ … ⊔ b_k ⊔ c` and `β` be buildings with one floor and a marked sphere. Isomorphisms of the parts `b_i ⊔ c` of `α` with those of `β`, with one shift of the `ℝ`-component, give an isomorphism of `α` and `β`.
* `Building.comp_isHolomorphic`: the parts `b_i ⊔ c` of a holomorphic building are holomorphic.
* `Building.bInv_eq_sum`: the invariant of `α` without the sphere is the sum of those of the parts; **`Building.comp_key_lt`**: with at least two components besides the sphere the keys of the parts are smaller than the key of `α`, if they are not empty; `Building.comp_key_not_empty`: this holds for holomorphic buildings.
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

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-! ## 1. Isomorphisms from the parts -/

namespace Building

variable {k : ℕ} {δ' : OrbitsStar H → ℝ} {α β : Building H k δ'}

/-- **Isomorphisms of the parts give an isomorphism.** Let the domain of `α` be the disjoint union of parts `γ_j`, on the floors from `s_j`, without nodes between different parts, and `β` that of parts `γ'_j`. If the isomorphisms `f_j : γ_j ≅ γ'_j` shift the `ℝ`-component on the `i`-th floor of `α` by the same constant `c i`,
then they give an isomorphism `α ≅ β`. -/
theorem exists_iso_of_agree {ℐ : Type} {γ γ' : ℐ → Building H k δ'} {s : ℐ → ℕ} {Φ : ∀ j, (γ j).dom.S → α.dom.S} {Ψ : ∀ j, (γ' j).dom.S → β.dom.S} (hA : ∀ j, BuildingData.Agree (Φ j) (γ j).data α.data (s j)) (hA' : ∀ j, BuildingData.Agree (Ψ j) (γ' j).data β.data (s j))
    (hc : ∀ x, ∃ j z, Φ j z = x) (hc' : ∀ x, ∃ j z, Ψ j z = x) (hd : ∀ j j' z z', Φ j z = Φ j' z' → j = j') (hd' : ∀ j j' z z', Ψ j z = Ψ j' z' → j = j')
    (hn : ∀ x x', s(x, x') ∈ α.dom.nodes → ∃ j z z', Φ j z = x ∧ Φ j z' = x') (hn' : ∀ x x', s(x, x') ∈ β.dom.nodes → ∃ j z z', Ψ j z = x ∧ Ψ j z' = x')
    (f : ∀ j, Iso (γ j) (γ' j)) {c : ℕ → ℝ} (ha : ∀ j x, x ∉ (γ j).data.punct → (γ' j).data.a ((f j).φ.φ x) = (γ j).data.a x + c ((γ j).data.floor x + s j)) :
    ∃ e : Iso α β, ∀ j z, e.φ.φ (Φ j z) = Ψ j ((f j).φ.φ z) := by
  -- the parts of `β`, read on the domains of the parts of `α`
  have hB : ∀ j, BuildingData.Agree (fun z => Ψ j ((f j).φ.φ z)) ((γ' j).data.pull (f j).φ) β.data (s j) := fun j => (hA' j).pullIso (f j).φ
  have hr := fun j => (f j).rel
  obtain ⟨e, he⟩ := NodedSurface.IsEmb.exists_iso_of_parts (fun j => (hA j).emb) (fun j => (hB j).emb) hc
    (fun x => by obtain ⟨j, z, rfl⟩ := hc' x; obtain ⟨z, rfl⟩ := (f j).φ.surjective z; exact ⟨j, z, rfl⟩) hd (fun j j' z z' h => hd' _ _ _ _ h) hn
    (fun x x' h => by
      obtain ⟨j, z, z', rfl, rfl⟩ := hn' x x' h
      obtain ⟨z, rfl⟩ := (f j).φ.surjective z
      obtain ⟨z', rfl⟩ := (f j).φ.surjective z'
      exact ⟨j, z, z', rfl, rfl⟩)
    (fun j z z' => by rw [(hA j).nodes, (hB j).nodes])
  have hfl : ∀ x, β.data.floor (e.φ x) = α.data.floor x := fun x => by
    obtain ⟨j, z, rfl⟩ := hc x
    rw [he, (hB j).floor, (hA j).floor, (hr j).floor]
  have hif : ∀ x x', β.data.IsIface (e.φ x) (e.φ x') ↔ α.data.IsIface x x' := fun x x' => by
    rw [BuildingData.IsIface, BuildingData.IsIface, e.mem_nodes_iff, hfl, hfl]
  have hpA : ∀ x, e.φ x ∈ β.data.posAll ↔ x ∈ α.data.posAll := fun x => by
    obtain ⟨j, z, rfl⟩ := hc x
    rw [he, (hB j).pos, (hA j).pos, (hr j).posAll]
  have hnA : ∀ x, e.φ x ∈ β.data.negAll ↔ x ∈ α.data.negAll := fun x => by
    obtain ⟨j, z, rfl⟩ := hc x
    rw [he, (hB j).neg, (hA j).neg, (hr j).negAll]
  refine ⟨Iso.ofRel e ⟨?_, ?_, ?_, funext hfl, ?_, fun x hx => ?_, c, fun x hx => ?_⟩, he⟩
  · ext y
    change e.φ y ∈ β.data.neg ↔ _
    rw [mem_neg_iff, mem_neg_iff, hnA]
    refine and_congr_right fun _ => ⟨fun h z hz => h _ ((hif z y).2 hz), fun h z hz => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact h z ((hif z y).1 hz)
  · ext x
    change e.φ x ∈ β.data.mark ↔ _
    obtain ⟨j, z, rfl⟩ := hc x
    rw [he, (hB j).mark, (hA j).mark, (hr j).mark]
  · ext y
    change e.φ y ∈ β.data.pos ↔ _
    rw [mem_pos_iff, mem_pos_iff, hpA]
    refine and_congr_right fun _ => ⟨fun h z hz => h _ ((hif y z).2 hz), fun h z hz => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact h z ((hif y z).1 hz)
  · funext y y'
    change Prod.map (e.D y) (e.D y') ⁻¹' β.data.angle _ _ = α.data.angle y y'
    by_cases h : α.data.IsIface y y'
    · obtain ⟨j, z, z', rfl, rfl⟩ := hn y y' h.1
      have hT : ∀ z v, tm (γ j).dom β.dom (fun z => Ψ j ((f j).φ.φ z)) z v = e.D (Φ j z) (tm (γ j).dom α.dom (Φ j) z v) := fun z v => by
        have h2 := (NodedSurface.isEmb_iso e).tm_comp (hA j).emb z v
        rw [show (fun z => e.φ (Φ j z)) = fun z => Ψ j ((f j).φ.φ z) from funext (he j)] at h2
        exact h2
      have hs : ∀ z, Surjective (tm (γ j).dom α.dom (Φ j) z) := fun z => (hA j).emb.tm_surjective z
      ext ⟨v, v'⟩
      obtain ⟨v, rfl⟩ := hs z v
      obtain ⟨v', rfl⟩ := hs z' v'
      have h4 := iff_of_eq (congrArg (fun A => (v, v') ∈ A) (congrFun (congrFun (hr j).angle z) z'))
      have h5 := iff_of_eq (congrArg (fun A => (v, v') ∈ A) ((hA j).angle z z'))
      have h6 := iff_of_eq (congrArg (fun A => (v, v') ∈ A) ((hB j).angle z z'))
      refine Iff.trans ?_ (h6.symm.trans (h4.trans h5))
      change (e.D _ _, e.D _ _) ∈ β.data.angle (e.φ _) (e.φ _) ↔ (tm _ _ _ _ _, tm _ _ _ _ _) ∈ β.data.angle _ _
      rw [he, he, hT, hT]
    · rw [α.isBuilding.angle_empty _ _ h, β.isBuilding.angle_empty _ _ fun h1 => h ((hif _ _).1 h1)]
      rfl
  · change β.data.u (e.φ x) = α.data.u x
    obtain ⟨j, z, rfl⟩ := hc x
    rw [he, ← (hA j).u, ← (hA' j).u]
    exact (f j).comm_u _ fun h => hx (((hA j).punct z).2 h)
  · change β.data.a (e.φ x) = _
    obtain ⟨j, z, rfl⟩ := hc x
    rw [he, ← (hA j).a, ← (hA' j).a, ha j z fun h => hx (((hA j).punct z).2 h), (hA j).floor]

/-! ## 2. The parts of a building with one floor and a marked sphere -/

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

section Parts

variable {α β : Building H 3 (δ.δ 0).δ}

/-- An open and closed set which is closed under the nodes is a part, for a building with one floor and a marked sphere. -/
theorem IsMarked.isPart_of_isClopen (h : α.IsMarked) (ht : α.data.top = 0) {W : Set α.dom.S} (hW : IsClopen W) (hn : ∀ x y, s(x, y) ∈ α.dom.nodes → x ∈ W → y ∈ W) (hne : W.Nonempty) : α.data.IsPart W 0 0 := by
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((α.isBuilding.floor_le y).trans ht.le)
  refine ⟨hW, fun x y hxy hx => hn x y hxy.1 hx, le_rfl, fun _ _ => Nat.zero_le _, fun x _ => (hf x).le, fun z _ _ _ => hf z, fun z _ _ _ => hf z, fun j _ hj => ?_⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, (hf x).trans (Nat.le_zero.1 hj).symm, h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x⟩

/-- **The connected parts of a part** which is closed under all nodes are those of the building. -/
theorem pieceOf_partIncl_iff {W : Set α.dom.S} {l m : ℕ} (hp : α.data.IsPart W l m) (hn : ∀ x y, s(x, y) ∈ α.dom.nodes → x ∈ W → y ∈ W) (y y' : (Building.part hp).dom.S) :
    α.dom.pieceOf (partIncl hp y) = α.dom.pieceOf (partIncl hp y') ↔ (Building.part hp).dom.pieceOf y = (Building.part hp).dom.pieceOf y' := by
  have hA := agree_part hp
  have hr : range (partIncl hp) = W := α.dom.range_incl hp.clopen
  constructor
  · intro h
    let U : Set α.dom.S := partIncl hp '' {z | (Building.part hp).dom.pieceOf z = (Building.part hp).dom.pieceOf y}
    have hc : IsClopen {z | (Building.part hp).dom.pieceOf z = (Building.part hp).dom.pieceOf y} := (Building.part hp).dom.isClopen_piece _
    have hU : IsClopen U := ⟨(IsClosedEmbedding.mk hA.emb.emb.isEmbedding (hr.symm ▸ hp.clopen.1)).isClosedMap _ hc.1, hA.emb.emb.isOpenMap _ hc.2⟩
    obtain ⟨z, hz, hz'⟩ := NodedSurface.mem_of_pieceOf_eq (X := α.dom) hU (fun a b hab ha => by
      obtain ⟨z, hz, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hr.superset (hn _ _ hab (hr.subset ⟨z, rfl⟩))
      exact ⟨w, ((Building.part hp).dom.pieceOf_eq ((hA.nodes _ _).1 hab)).symm.trans hz, rfl⟩) h ⟨y, rfl, rfl⟩
    exact ((congrArg _ (hA.emb.injective hz')).symm.trans hz).symm
  · intro h
    have hU : IsClopen (partIncl hp ⁻¹' {z | α.dom.pieceOf z = α.dom.pieceOf (partIncl hp y)}) := (α.dom.isClopen_piece _).preimage hA.emb.emb.continuous
    exact (NodedSurface.mem_of_pieceOf_eq (X := (Building.part hp).dom) hU (fun a b hab ha => (α.dom.pieceOf_eq ((hA.nodes a b).2 hab)).symm.trans ha) h rfl).symm

theorem withSphere_node (h : α.IsMarked) (i : α.dom.PieceIdx) (x y : α.dom.S) (hxy : s(x, y) ∈ α.dom.nodes) (hx : x ∈ withSphere h i) : y ∈ withSphere h i := by
  have h1 : α.dom.pieceOf x = α.dom.pieceOf y := α.dom.pieceOf_eq hxy
  exact hx.imp (fun h2 => h1.symm.trans h2) fun h2 => h1.symm.trans h2

/-- The marked sphere of `b_i ⊔ c` is the marked sphere of `α`. -/
theorem pieceOf_comp_eq_sphereIdx (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) (y : (comp h ht i).dom.S) : (comp h ht i).dom.pieceOf y = sphereIdx (comp_isMarked h ht i) ↔ α.dom.pieceOf (compIncl h ht i y) = sphereIdx h := by
  obtain ⟨x, hx, -⟩ := (comp_isMarked h ht i).exists_sphere le_rfl (δ.δ 0).pos
  rw [← pieceOf_eq_sphereIdx _ hx, ← pieceOf_eq_sphereIdx h (((agree_part (isPart_withSphere h ht i)).sphereMark x).2 hx)]
  exact (pieceOf_partIncl_iff (isPart_withSphere h ht i) (withSphere_node h i) y x).symm

/-- **Isomorphisms map the marked sphere to the marked sphere.** -/
theorem pieceOf_iso_eq_sphereIdx (h : α.IsMarked) (h' : β.IsMarked) (f : Iso α β) (y : α.dom.S) : β.dom.pieceOf (f.φ.φ y) = sphereIdx h' ↔ α.dom.pieceOf y = sphereIdx h := by
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  rw [← pieceOf_eq_sphereIdx h hx, ← pieceOf_eq_sphereIdx h' (f.sphereMark ▸ mem_image_of_mem _ hx)]
  exact pieceOf_iso f.φ y x

/-- **The component `b_i`** as a part of `b_i ⊔ c`. -/
theorem isPart_own (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) : (comp h ht i).data.IsPart (compIncl h ht i ⁻¹' α.connSet i) 0 0 := by
  have hA := agree_part (isPart_withSphere h ht i)
  refine (comp_isMarked h ht i).isPart_of_isClopen (top_comp h ht i) ((α.isClopen_connSet i).preimage hA.emb.emb.continuous) (fun x y hxy hx => (α.dom.pieceOf_eq ((hA.nodes x y).2 hxy)).symm.trans hx) ?_
  obtain ⟨x, hx⟩ := α.exists_pieceOf i
  obtain ⟨y, rfl⟩ := (range_compIncl h ht i).superset (Or.inl hx)
  exact ⟨y, hx⟩

/-- **A building with one floor and a marked sphere is determined by its parts `b_i ⊔ c`.** Let `e` be a bijection of the connected parts of `α` and `β` which maps the sphere to the sphere, and let `f_i` be isomorphisms of the parts `b_i ⊔ c` of `α` with the parts `b_{e(i)} ⊔ c` of `β`, for `i = c` of the
marked spheres, which shift the `ℝ`-component by the same constant. Then `α ≅ β`. The isomorphisms `f_i` may be different on `c`. -/
theorem iso_of_comp (h : α.IsMarked) (ht : α.data.top = 0) (h' : β.IsMarked) (ht' : β.data.top = 0) (e : α.dom.PieceIdx ≃ β.dom.PieceIdx) (he : e (sphereIdx h) = sphereIdx h') (f : ∀ i, Iso (comp h ht i) (comp h' ht' (e i))) {c : ℝ}
    (hc : ∀ i x, x ∉ (comp h ht i).data.punct → (comp h' ht' (e i)).data.a ((f i).φ.φ x) = (comp h ht i).data.a x + c) :
    ∃ g : Iso α β, ∀ i x, α.dom.pieceOf (compIncl h ht i x) = i → g.φ.φ (compIncl h ht i x) = compIncl h' ht' (e i) ((f i).φ.φ x) := by
  -- `f_i` maps `b_i` onto `b_{e(i)}`
  have hf : ∀ i x, β.dom.pieceOf (compIncl h' ht' (e i) ((f i).φ.φ x)) = e i ↔ α.dom.pieceOf (compIncl h ht i x) = i := fun i x => by
    have h1 := (pieceOf_iso_eq_sphereIdx (comp_isMarked h ht i) (comp_isMarked h' ht' (e i)) (f i) x)
    rw [pieceOf_comp_eq_sphereIdx, pieceOf_comp_eq_sphereIdx] at h1
    have h2 : α.dom.pieceOf (compIncl h ht i x) = i ∨ α.dom.pieceOf (compIncl h ht i x) = sphereIdx h := (range_compIncl h ht i).subset ⟨x, rfl⟩
    have h3 : β.dom.pieceOf (compIncl h' ht' (e i) ((f i).φ.φ x)) = e i ∨ β.dom.pieceOf (compIncl h' ht' (e i) ((f i).φ.φ x)) = sphereIdx h' := (range_compIncl h' ht' (e i)).subset ⟨_, rfl⟩
    by_cases h0 : i = sphereIdx h
    · subst h0
      exact Iff.trans ⟨fun h4 => h4.trans he, fun h4 => h4.trans he.symm⟩ h1
    · have h0' : e i ≠ sphereIdx h' := fun h4 => h0 (e.injective (h4.trans he.symm))
      constructor
      · intro h4
        exact h2.resolve_right fun h5 => h0' (h4.symm.trans (h1.2 h5))
      · intro h4
        exact h3.resolve_right fun h5 => h0 (h4.symm.trans (h1.1 h5))
  have hA := fun i => (agree_part (isPart_withSphere h ht i)).comp (agree_part (isPart_own h ht i))
  have hA' := fun i => (agree_part (isPart_withSphere h' ht' (e i))).comp (agree_part (isPart_own h' ht' (e i)))
  have hr : ∀ i, range (partIncl (isPart_own h ht i)) = compIncl h ht i ⁻¹' α.connSet i := fun i => (comp h ht i).dom.range_incl _
  have hr' : ∀ i, range (partIncl (isPart_own h' ht' (e i))) = compIncl h' ht' (e i) ⁻¹' β.connSet (e i) := fun i => (comp h' ht' (e i)).dom.range_incl _
  have him : ∀ i, (fun y => (f i).φ.φ (partIncl (isPart_own h ht i) y)) '' univ = range (partIncl (isPart_own h' ht' (e i))) := fun i => by
    rw [image_univ, range_comp' (f i).φ.φ, hr, hr']
    ext z
    obtain ⟨x, rfl⟩ := (f i).φ.surjective z
    rw [(f i).φ.injective.mem_set_image]
    exact (hf i x).symm
  -- the parts
  have hP : ∀ i z, α.dom.pieceOf (compIncl h ht i (partIncl (isPart_own h ht i) z)) = i := fun i z => (hr i).subset ⟨z, rfl⟩
  have hP' : ∀ i z, β.dom.pieceOf (compIncl h' ht' (e i) (partIncl (isPart_own h' ht' (e i)) z)) = e i := fun i z => (hr' i).subset ⟨z, rfl⟩
  have hs : ∀ x, ∀ i, α.dom.pieceOf x = i → ∃ z, compIncl h ht i (partIncl (isPart_own h ht i) z) = x := fun x i hx => by
    obtain ⟨y, rfl⟩ := (range_compIncl h ht i).superset (Or.inl hx)
    obtain ⟨z, rfl⟩ := (hr i).superset hx
    exact ⟨z, rfl⟩
  have hs' : ∀ x, ∀ i, β.dom.pieceOf x = e i → ∃ z, compIncl h' ht' (e i) (partIncl (isPart_own h' ht' (e i)) z) = x := fun x i hx => by
    obtain ⟨y, rfl⟩ := (range_compIncl h' ht' (e i)).superset (Or.inl hx)
    obtain ⟨z, rfl⟩ := (hr' i).superset hx
    exact ⟨z, rfl⟩
  let g₀ := fun i => isoOfAgree (agree_part (isPart_own h ht i)) (agree_part (isPart_own h' ht' (e i))) (f i) (him i)
  have hg₀ : ∀ i y, partIncl (isPart_own h' ht' (e i)) ((g₀ i).φ.φ y) = (f i).φ.φ (partIncl (isPart_own h ht i) y) := fun i => isoOfAgree_apply _ _ (f i) (him i)
  obtain ⟨g, hg⟩ := exists_iso_of_agree (c := fun _ => c) hA hA' (fun x => ⟨_, hs x _ rfl⟩) (fun x => ⟨_, hs' x (e.symm (β.dom.pieceOf x)) (e.apply_symm_apply _).symm⟩)
    (fun i j z w hzw => (hP i z).symm.trans ((congrArg _ hzw).trans (hP j w))) (fun i j z w hzw => e.injective ((hP' i z).symm.trans ((congrArg _ hzw).trans (hP' j w))))
    (fun x x' hx => by
      obtain ⟨z, hz⟩ := hs x _ rfl
      obtain ⟨z', hz'⟩ := hs x' _ (α.dom.pieceOf_eq hx).symm
      exact ⟨_, z, z', hz, hz'⟩)
    (fun x x' hx => by
      have h1 : β.dom.pieceOf x = e (e.symm (β.dom.pieceOf x)) := (e.apply_symm_apply _).symm
      obtain ⟨z, hz⟩ := hs' x _ h1
      obtain ⟨z', hz'⟩ := hs' x' _ ((β.dom.pieceOf_eq hx).symm.trans h1)
      exact ⟨_, z, z', hz, hz'⟩) g₀ (fun i x hx => by
      have hB := agree_part (isPart_own h ht i)
      rw [(agree_part (isPart_own h' ht' (e i))).a, hg₀, hc i _ fun h1 => hx ((hB.punct x).1 h1), ← hB.a])
  refine ⟨g, fun i x hx => ?_⟩
  obtain ⟨z, rfl⟩ := (hr i).superset hx
  rw [hg, hg₀]

end Parts

/-! ## 3. Holomorphic buildings, and the order of the keys -/

section Keys

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The parts `b_i ⊔ c` of a holomorphic building are holomorphic.** -/
theorem comp_isHolomorphic (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) (hα : α.IsHolomorphic) : (comp h ht i).IsHolomorphic := (agree_part (isPart_withSphere h ht i)).isHolomorphic hα

/-- The invariant of a finite union of connected parts. -/
theorem slab_biUnion_connSet [DecidableEq α.dom.PieceIdx] (l m : ℕ) (A : Finset α.dom.PieceIdx) : α.data.slab (α.dom.pieceOf ⁻¹' (A : Set α.dom.PieceIdx)) l m = ∑ i ∈ A, α.data.slab (α.connSet i) l m := by
  have hB := α.isBuilding
  have hcl : ∀ A : Finset α.dom.PieceIdx, IsClopen (α.dom.pieceOf ⁻¹' (A : Set α.dom.PieceIdx)) := fun A => by
    have h1 : α.dom.pieceOf ⁻¹' (A : Set α.dom.PieceIdx) = ⋃ i ∈ A, α.connSet i := by ext x; simp [connSet]
    rw [h1]
    exact isClopen_biUnion_finset fun i _ => α.isClopen_connSet i
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.coe_empty, preimage_empty]
    exact hB.slab_empty l m
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, ← ih, ← hB.slab_union le_rfl (δ.δ 0).pos (α.isClopen_connSet i) (hcl A) (disjoint_left.2 fun x hx hx' => hi ((show α.dom.pieceOf x = i from hx) ▸ hx'))]
    refine congrArg (fun W => α.data.slab W l m) (ext fun x => ?_)
    simp [connSet]

/-- The invariant of the marked sphere of a building with one floor. -/
theorem slab_sphereIdx (h : α.IsMarked) (ht : α.data.top = 0) : α.data.slab (α.connSet (sphereIdx h)) 0 0 = sphereInv := by
  have hp : α.data.IsPart (α.connSet (sphereIdx h)) 0 0 := h.isPart_of_isClopen ht (α.isClopen_connSet _) (fun x y hxy hx => (α.dom.pieceOf_eq hxy).symm.trans hx) (α.exists_pieceOf _)
  rw [← connInv_sphereIdx h]
  have hB := α.isBuilding
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((α.isBuilding.floor_le y).trans ht.le)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine congrArg (fun A => labels (A ∩ α.connSet (sphereIdx h)) α.data.orbit) (ext fun x => ?_)
    exact (hB.mem_neg_iff (x := x)).symm
  · refine congrArg (fun A => labels (A ∩ α.connSet (sphereIdx h)) α.data.orbit) (ext fun x => ?_)
    refine Iff.trans ?_ (hB.mem_pos_iff (x := x)).symm
    exact and_congr_right fun _ => by rw [ht]; exact Iff.rfl

/-- **The invariant of `b_i ⊔ c` without the sphere** is that of `b_i`. -/
theorem bInv_comp (h : α.IsMarked) (ht : α.data.top = 0) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) : (comp h ht i).bInv = α.data.slab (α.connSet i) 0 0 := by
  refine (eq_bInv ?_).symm
  rw [← slab_sphereIdx h ht, ← α.isBuilding.slab_union le_rfl (δ.δ 0).pos (α.isClopen_connSet i) (α.isClopen_connSet _) (disjoint_left.2 fun x hx hx' => hi (hx.symm.trans hx'))]
  exact BuildingData.inv_restrict (isPart_withSphere h ht i) le_rfl (δ.δ 0).pos

open Classical in
/-- **The invariant of `α` without the sphere is the sum of those of the parts `b_i ⊔ c`.** -/
theorem bInv_eq_sum (h : α.IsMarked) (ht : α.data.top = 0) (A : Finset α.dom.PieceIdx) (hA : ∀ i, i ∈ A ↔ i ≠ sphereIdx h) : α.bInv = ∑ i ∈ A, (comp h ht i).bInv := by
  refine (eq_bInv ?_).symm
  have h1 := slab_biUnion_connSet (α := α) 0 0 (insert (sphereIdx h) A)
  have h2 : α.dom.pieceOf ⁻¹' ((insert (sphereIdx h) A : Finset _) : Set α.dom.PieceIdx) = univ := eq_univ_of_forall fun x => by
    rw [mem_preimage, Finset.mem_coe, Finset.mem_insert, hA]; exact Classical.em _
  have h3 : α.data.slab univ 0 α.data.top = α.inv := BuildingData.slab_univ α
  rw [ht] at h3
  rw [h2, h3, Finset.sum_insert fun h4 => (hA _).1 h4 rfl, slab_sphereIdx h ht, add_comm] at h1
  rw [h1]
  exact congrArg (· + sphereInv) (Finset.sum_congr rfl fun i hi => (bInv_comp h ht ((hA i).1 hi)).symm)

/-- **The heights of the parts add up** to at most the height of `α`, everything without the sphere. -/
theorem sum_maxHeight_comp_le (h : α.IsMarked) (ht : α.data.top = 0) (A : Finset α.dom.PieceIdx) (hA : ∀ i, i ∈ A ↔ i ≠ sphereIdx h) (hne : ∀ i, i ≠ sphereIdx h → maxHeight δ (comp h ht i).bInv ≠ 0) :
    ∑ i ∈ A, maxHeight δ (comp h ht i).bInv ≤ maxHeight δ α.bInv :=
  sum_maxHeight_le_of _ _ (fun i hi => hne i ((hA i).1 hi)) fun c hc => by
    have h1 := isRealized_sum A (fun i => (comp h ht i).bInv) c hc
    rw [← bInv_eq_sum h ht A hA] at h1
    exact h1.le_maxHeight

/-- If the key of `b_i ⊔ c` is not empty, then there are holomorphic buildings with the invariant of `b_i`. -/
theorem maxHeight_comp_ne_zero (h : α.IsMarked) (ht : α.data.top = 0) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) (hb : ¬ Position.Empty δ .block (comp h ht i).cls) : maxHeight δ (comp h ht i).bInv ≠ 0 := by
  have h1 : BlockCond δ (comp h ht i).bInv (comp h ht i).cls.numParts := by
    have h2 := hb
    simp only [Position.Empty, not_not, bInv_cls] at h2
    exact h2
  intro h0
  have h3 := h1.2
  rw [h0, zero_add, numParts_cls, card_type_eq] at h3
  have h4 : Nat.card (comp h ht i).dom.PieceIdx ≤ 1 := by exact_mod_cast h3
  refine absurd h4 (not_le.2 ?_)
  rw [Finite.one_lt_card_iff_nontrivial]
  obtain ⟨x, hx⟩ := α.exists_pieceOf i
  obtain ⟨y, rfl⟩ := (range_compIncl h ht i).superset (Or.inl hx)
  exact ⟨_, _, fun h5 => hi (hx.symm.trans ((pieceOf_comp_eq_sphereIdx h ht i y).1 h5))⟩

/-- **The keys of the parts `b_i ⊔ c` are smaller than that of `α`**, if `α` has at least two components besides the sphere, and the keys of the parts are not empty. -/
theorem comp_key_lt (hc : ModuliCompact δ) (h : α.IsMarked) (ht : α.data.top = 0) (hne : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls) {i j : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) (hj : j ≠ sphereIdx h) (hij : i ≠ j) :
    letI := markedDataKeys δ; DataKeys.Lt δ ((Position.block, (comp h ht i).cls) : Position × BClass H) (.block, α.cls) := by
  classical
  let _ : Fintype α.dom.PieceIdx := Fintype.ofFinite _
  have h0 := fun i hi => maxHeight_comp_ne_zero h ht hi (hne i hi)
  have h1 := sum_maxHeight_comp_le h ht (Finset.univ.filter (· ≠ sphereIdx h)) (fun i => by simp) h0
  have h2 : ∑ l ∈ {i, j}, maxHeight δ (comp h ht l).bInv ≤ ∑ l ∈ Finset.univ.filter (· ≠ sphereIdx h), maxHeight δ (comp h ht l).bInv :=
    Finset.sum_le_sum_of_subset fun l hl => by
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simpa using hi
      · rw [Finset.mem_singleton.1 hl]; simpa using hj
  rw [Finset.sum_pair hij] at h2
  have h3 := hc.maxHeight_lt_top α.bInv
  have h4 : maxHeight δ (comp h ht i).bInv < maxHeight δ α.bInv := by
    have h5 := h2.trans h1
    have h6 : maxHeight δ (comp h ht i).bInv < ⊤ := (le_self_add.trans h5).trans_lt h3
    exact ((ENat.add_one_le_iff h6.ne).1 (add_le_add le_rfl (Order.one_le_iff_ne_zero.2 (h0 j hj)))).trans_le h5
  change toLex (maxHeight δ (comp h ht i).cls.bInv + 1, 0) < toLex (maxHeight δ α.cls.bInv + 1, 0)
  rw [Prod.Lex.toLex_lt_toLex, bInv_cls, bInv_cls]
  exact Or.inl ((ENat.add_lt_add_iff_right ENat.one_ne_top).2 h4)

/-- For holomorphic buildings the keys of the parts are not empty. -/
theorem comp_key_not_empty (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx) (hα : α.IsHolomorphic) : ¬ Position.Empty δ .block (comp h ht i).cls := by
  simp only [Position.Empty, not_not, bInv_cls]
  exact (comp_isMarked h ht i).blockCond_of_top (comp_isHolomorphic h ht i hα) (top_comp h ht i)

end Keys

end Building

end SFT
