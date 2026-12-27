import SFT.Building.StackCut
import SFT.Building.FacesInvariants
import SFT.Building.CRSection

/-!
# The invariant of a stable building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4, 3.5 and 13; the space of stable buildings is divided into open and closed parts by numerical invariants, and the
invariants of a building of height two are determined by those of its floors.

* **`Building.inv α`** `= ((A, χ, m), N, P)`: the area `∫ u*ω`, the Euler characteristic of the smoothed punctured surface, the number of the marked points, and the periodic orbits at the free negative and positive punctures.
  `Building.inv_iso`: invariant under isomorphisms.
* `Invariants.comp`, `Invariants.cyl`: `t ∘ t'` for stacked buildings, and the invariant of a union of trivial cylinders. The sum `t + t'` belongs to the disjoint union.
* **`Building.inv_stack`**: `t(stack α β) = t(α) ∘ t(β)`, for every matching. **`Building.inv_lower_upper`**: `t(α) = t(lower part) ∘ t(upper part)`.
* `Building.euler_eq`: `χ = ∑ (2 - 2g_c) - #N - #P`, the sum over the connected pieces of the surface; so the type and the area determine `t`.
* `BuildingData.Agree.isHolomorphic_iff`, **`Building.isHolomorphic_stack`**, `Building.isHolomorphic_restrict`: stacks and parts of holomorphic buildings are holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The values -/

variable (H) in
/-- **The values of the invariant**: `((A, χ, m), N, P)`. The sum is taken entry by entry. -/
abbrev Invariants : Type := (ℝ × ℤ × ℕ) × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)

namespace Invariants

/-- `t ∘ t'`: the numbers are added, the negative orbits are those of `t`, the positive ones those of `t'`. It is used if the positive orbits of `t` are the negative orbits of `t'`. -/
def comp (t t' : Invariants H) : Invariants H := (t.1 + t'.1, t.2.1, t'.2.2)

/-- The invariant of trivial cylinders over the orbits `s`. -/
def cyl (s : Multiset (OrbitsStar H)) : Invariants H := (0, s, s)

theorem comp_assoc (t t' t'' : Invariants H) : comp (comp t t') t'' = comp t (comp t' t'') := by rw [comp, comp, comp, comp, add_assoc]

theorem cyl_add (s s' : Multiset (OrbitsStar H)) : cyl (s + s') = cyl s + cyl s' := Prod.ext (add_zero _).symm rfl

theorem comp_cyl (t : Invariants H) : comp t (cyl t.2.2) = t := Prod.ext (add_zero _) rfl

theorem cyl_comp (t : Invariants H) : comp (cyl t.2.1) t = t := Prod.ext (zero_add _) rfl

/-- **The sum as a composition**: first `t`, then `t'`, each with trivial cylinders. -/
theorem comp_add_cyl (t t' : Invariants H) : comp (t + cyl t'.2.1) (cyl t.2.2 + t') = t + t' := by
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  change (t.1 + 0) + (0 + t'.1) = t.1 + t'.1
  rw [add_zero, zero_add]

end Invariants

/-! ## 2. Labels of points, numbers of components -/

theorem labels_empty {S L : Type*} (f : S → L) : labels (∅ : Set S) f = 0 := by
  classical
  rw [labels, dif_pos finite_empty]; simp

theorem labels_singleton {S L : Type*} (x : S) (f : S → L) : labels {x} f = {f x} := by
  classical
  rw [labels, dif_pos (finite_singleton x), Finite.toFinset_singleton]; rfl

theorem labels_union {S L : Type*} {A A' : Set S} (hA : A.Finite) (hA' : A'.Finite) (h : Disjoint A A') (f : S → L) : labels (A ∪ A') f = labels A f + labels A' f := by
  classical
  rw [labels, labels, labels, dif_pos hA, dif_pos hA', dif_pos (hA.union hA'), ← Multiset.map_add]
  congr 1
  rw [Finite.toFinset_union hA hA', ← Finset.disjUnion_eq_union _ _ (Finite.disjoint_toFinset.2 h)]
  rfl

theorem mem_labels {S L : Type*} {A : Set S} (hA : A.Finite) {f : S → L} {o : L} : o ∈ labels A f ↔ ∃ x ∈ A, f x = o := by
  classical
  rw [labels, dif_pos hA, Multiset.mem_map]
  simp

theorem card_labels {S L : Type*} {A : Set S} (hA : A.Finite) (f : S → L) : Multiset.card (labels A f) = A.ncard := by
  classical
  rw [labels, dif_pos hA, Multiset.card_map, ncard_eq_toFinset_card _ hA]
  rfl

theorem card_fiber_labels {S L : Type*} [DecidableEq L] {A : Set S} (hA : A.Finite) [Fintype A] (f : S → L) (o : L) : Fintype.card {x : A // f x.1 = o} = (labels A f).count o := by
  classical
  rw [labels, dif_pos hA, Multiset.count_map, Fintype.card_subtype, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  change _ = (hA.toFinset.filter fun a => o = f a).card
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Embedding.coeFn_mk, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, Finite.mem_toFinset, eq_comm (a := o)]
  tauto

/-- **Two finite sets with the same labels are in bijection**, by a bijection which preserves the labels. -/
theorem exists_equiv_of_labels {S S' L : Type*} {A : Set S} {A' : Set S'} (hA : A.Finite) (hA' : A'.Finite) {f : S → L} {f' : S' → L} (h : labels A f = labels A' f') :
    ∃ e : A ≃ A', ∀ x, f x.1 = f' (e x).1 := by
  classical
  let _ := hA.fintype
  let _ := hA'.fintype
  have hc : ∀ o, Fintype.card {x : A // f x.1 = o} = Fintype.card {x : A' // f' x.1 = o} := fun o => by
    rw [card_fiber_labels hA f, card_fiber_labels hA' f', h]
  refine ⟨Equiv.ofFiberEquiv (f := fun x : A => f x.1) (g := fun x : A' => f' x.1) fun o => Fintype.equivOfCardEq (hc o), fun x => ?_⟩
  exact (Equiv.ofFiberEquiv_map (f := fun x : A => f x.1) (g := fun x : A' => f' x.1) _ x).symm

/-! ## 3. Embeddings -/

namespace BuildingData

variable {X Y : NodedSurface} {ι : Y.S → X.S} {C : BuildingData H Y} {B : BuildingData H X} {s : ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- `χ` in terms of the special points which are not marked. -/
theorem IsBuilding.partEuler_eq (hB : B.IsBuilding k δ) (W : Set X.S) : B.partEuler W = 2 * halfEuler W - ((B.special \ B.mark) ∩ W).ncard := by
  have h1 : (B.special \ B.mark) ∩ W = (X.nodalPts ∩ W) ∪ ((B.neg ∪ B.pos) ∩ W) := by
    ext x
    have e1 : x ∈ B.neg → x ∉ B.mark := fun h => disjoint_left.1 hB.neg_mark h
    have e2 : x ∈ B.pos → x ∉ B.mark := fun h h' => disjoint_left.1 hB.mark_pos h' h
    have e3 : x ∈ X.nodalPts → x ∉ B.mark := fun h h' => disjoint_left.1 hB.free_nodal (Or.inl (Or.inr h')) h
    simp only [special, mem_inter_iff, Set.mem_sdiff, mem_union]
    tauto
  have h2 : Disjoint (X.nodalPts ∩ W) ((B.neg ∪ B.pos) ∩ W) := by
    refine (hB.free_nodal.mono ?_ inter_subset_left).symm
    rintro x ⟨h | h, -⟩
    exacts [Or.inl (Or.inl h), Or.inr h]
  rw [h1, ncard_union_eq h2 (X.finite_nodalPts.subset inter_subset_left) ((hB.finite_neg.union hB.finite_pos).subset inter_subset_left), partEuler, NodedSurface.nodalEuler]
  push_cast; ring

namespace Agree

variable (h : Agree ι C B s)
include h

/-- The embedding on an open and closed set. -/
theorem halfEuler_eq {W : Set X.S} (hW : IsClopen W) (hr : W ⊆ range ι) : halfEuler (ι ⁻¹' W) = halfEuler W := by
  rcases isEmpty_or_nonempty Y.S with hye | hye
  · have hC0 : W = ∅ := eq_empty_of_forall_notMem fun x hx => by obtain ⟨y, -⟩ := hr hx; exact hye.elim y
    rw [hC0, preimage_empty, halfEuler, halfEuler]
    simp
  let e := h.emb.emb.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet W hW.2)
  have h1 : e.source = ι ⁻¹' W := by
    ext y
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source, mem_inter_iff, mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_univ, true_and]
    rfl
  have h2 : e.target = W := by
    ext x
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target, IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hr hx⟩⟩
  have h3 := SFT.halfEuler_eq e (h1 ▸ (hW.preimage h.emb.continuous).1) (h2 ▸ hW.1)
  rwa [h1, h2] at h3

/-- **The numbers of a part of the image.** -/
theorem partInv_eq [T2Space Q] (hB : B.IsBuilding k δ) (hC : C.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {W : Set X.S} (hW : IsClopen W) (hr : W ⊆ range ι) :
    C.partInv (ι ⁻¹' W) = B.partInv W := by
  have hn : ∀ (A : Set X.S) (A' : Set Y.S), (∀ y, ι y ∈ A ↔ y ∈ A') → (A' ∩ ι ⁻¹' W).ncard = (A ∩ W).ncard := fun A A' hA => by
    rw [← ncard_image_of_injective _ h.emb.injective]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hA y).2 h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ := hr h2
      exact ⟨y, ⟨(hA y).1 h1, h2⟩, rfl⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hu : C.u = fun y => B.u (ι y) := funext h.u
    change Y.surfaceIntegral ((ι ⁻¹' W).indicator (pullOm H.om C.u)) = _
    rw [hu]
    exact h.emb.surfaceIntegral_eq (hB.integrable hk hδ) (hu ▸ hC.integrable hk hδ) hW hr
  · change C.partEuler _ = B.partEuler _
    rw [hC.partEuler_eq, hB.partEuler_eq, h.halfEuler_eq hW hr, hn (B.special \ B.mark) (C.special \ C.mark) fun y => and_congr (h.special hB.floor_node y) (not_congr (h.mark y))]
  · exact hn _ _ h.mark

theorem mem_nodalPts (hB : B.IsBuilding k δ) {y : Y.S} (hy : y ∉ C.punct) (hn : y ∉ Y.nodalPts) : ι y ∉ B.punct ∧ ι y ∉ X.nodalPts := by
  have h1 : ι y ∉ B.punct := fun h' => hy ((h.punct y).1 h')
  refine ⟨h1, fun h' => hn ?_⟩
  obtain ⟨x, hx⟩ := hB.exists_isNode h1 h'
  obtain ⟨y', rfl⟩ := h.node_mem y x hx
  exact ⟨_, ((h.isNode_iff _ _).1 hx).1, Sym2.mem_mk_left _ _⟩

theorem notMem_of {y : Y.S} (hy : ι y ∉ B.punct) (hn : ι y ∉ X.nodalPts) : y ∉ C.punct ∧ y ∉ Y.nodalPts :=
  ⟨fun h' => hy ((h.punct y).2 h'), fun ⟨p, hp, hyp⟩ => by
    obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hyp
    exact hn ⟨_, (h.nodes y y').2 hp, Sym2.mem_mk_left _ _⟩⟩

theorem tmap_eq (hB : B.IsBuilding k δ) (hk : 3 ≤ k) {y : Y.S} (hy : ι y ∉ B.punct) (hn : ι y ∉ X.nodalPts) (v : E2) :
    Y.tmap (E := E) C.a C.u y v = X.tmap (E := E) B.a B.u (ι y) (tm Y X ι y v) := by
  have ha : C.a = fun y => B.a (ι y) := funext h.a
  have hu : C.u = fun y => B.u (ι y) := funext h.u
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (B.a ∘ ι) y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) B.a (ι y)).comp (tm Y X ι y) := mfderiv_comp y ((hB.contMDiffAt_a hk hy hn).mdifferentiableAt one_ne_zero) (h.emb.mdiff y)
  have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (B.u ∘ ι) y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u (ι y)).comp (tm Y X ι y) := mfderiv_comp y ((hB.contMDiffAt_u hk hy hn).mdifferentiableAt one_ne_zero) (h.emb.mdiff y)
  rw [ha, hu]
  exact Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L v) h1) (congrArg (fun L : E2 →L[ℝ] E => L v) h2)

end Agree

end BuildingData

/-! ## 4. The invariant -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α β : Building H k δ}

/-- **The invariant of a stable building**: area, Euler characteristic of the smoothed punctured surface, number of marked points, orbits at the free negative and at the free positive punctures. -/
def inv (α : Building H k δ) : Invariants H := (α.data.partInv univ, labels α.data.neg α.data.orbit, labels α.data.pos α.data.orbit)

/-- **Invariance under isomorphisms.** -/
theorem inv_iso [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.inv = α.inv :=
  Prod.ext (partInv_iso f hk hδ isClopen_univ).symm (congrArg (fun t => t.2.2) (type_iso f hk hδ hδ'))

/-- The orbits at the free punctures are periodic orbits, not the symbol for nodes. -/
theorem none_notMem_neg (α : Building H k δ) : none ∉ α.inv.2.1 := fun h => by
  obtain ⟨x, hx, h1⟩ := (mem_labels α.isBuilding.finite_neg).1 h
  exact (α.isBuilding.orbit_none x).1 h1 (Or.inr (Or.inl hx))

theorem none_notMem_pos (α : Building H k δ) : none ∉ α.inv.2.2 := fun h => by
  obtain ⟨x, hx, h1⟩ := (mem_labels α.isBuilding.finite_pos).1 h
  exact (α.isBuilding.orbit_none x).1 h1 (Or.inl (Or.inl hx))

/-- **`χ = ∑ (2 - 2g_c) - #N - #P`**: the Euler characteristic is determined by the type. -/
theorem euler_eq (α : Building H k δ) : α.inv.1.2.1 = (α.type.1.map fun g => 2 - 2 * g).sum - Multiset.card α.type.2.2.1 - Multiset.card α.type.2.2.2 := by
  classical
  let _ := Fintype.ofFinite α.dom.PieceIdx
  have h1 : α.dom.nodalEuler univ = (α.dom.genera.map fun g => 2 - 2 * g).sum := by
    rw [NodedSurface.genera_eq α.dom.pieceIso, Multiset.map_map]
    refine Eq.trans ?_ (NodedSurface.nodalEuler_sigma (Y := α.dom.piece))
    exact (NodedSurface.nodalEuler_iso α.dom.pieceIso isClopen_univ).symm
  change α.dom.nodalEuler univ - (((α.data.neg ∪ α.data.pos) ∩ univ).ncard : ℤ) = (α.dom.genera.map fun g => 2 - 2 * g).sum - (Multiset.card (labels α.data.neg _) : ℤ) - Multiset.card (labels α.data.pos _)
  rw [h1, card_labels α.isBuilding.finite_neg, card_labels α.isBuilding.finite_pos, inter_univ, ncard_union_eq α.isBuilding.neg_pos α.isBuilding.finite_neg α.isBuilding.finite_pos]
  push_cast; ring

section Stack

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- **The invariant of a stacked building is `t(α) ∘ t(β)`, for every matching.** -/
theorem inv_stack (M : Matching α β) : (stack hk hδ M).inv = α.inv.comp β.inv := by
  have hB := (stack hk hδ M).isBuilding
  have hl : IsClopen (range M.low) := M.isEmb_low.isClopen_range
  have hu : IsClopen (range M.upp) := M.isEmb_upp.isClopen_range
  have hd : Disjoint (range M.low) (range M.upp) := disjoint_left.2 (by rintro _ ⟨y, rfl⟩ ⟨y', h⟩; exact M.low_ne_upp _ _ h.symm)
  have hun : range M.low ∪ range M.upp = univ := eq_univ_of_forall fun x => (M.cases x).imp (fun ⟨y, h⟩ => ⟨y, h.symm⟩) fun ⟨y, h⟩ => ⟨y, h.symm⟩
  have h1 := M.agree_low.partInv_eq hB α.isBuilding hk hδ hl Subset.rfl
  have h2 := M.agree_upp.partInv_eq hB β.isBuilding hk hδ hu Subset.rfl
  rw [preimage_range] at h1 h2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change M.data.partInv univ = α.data.partInv univ + β.data.partInv univ
    rw [h1, h2, ← hun]
    exact Prod.ext (hB.partArea_union hk hδ hl hu hd) (Prod.ext (hB.partEuler_union hd) (hB.partMarks_union hd))
  · have h3 : M.data.neg = M.low '' α.data.neg := by
      ext x
      rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact (M.low_injective.mem_set_image).symm
      · exact ⟨fun h => h.elim, fun ⟨y', _, h⟩ => (M.low_ne_upp _ _ h).elim⟩
    change labels M.data.neg M.data.orbit = _
    rw [h3]
    exact labels_image M.low_injective.injOn fun _ _ => rfl
  · have h3 : M.data.pos = M.upp '' β.data.pos := by
      ext x
      rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨fun h => h.elim, fun ⟨y', _, h⟩ => (M.low_ne_upp _ _ h.symm).elim⟩
      · exact (M.upp_injective.mem_set_image).symm
    change labels M.data.pos M.data.orbit = _
    rw [h3]
    exact labels_image M.upp_injective.injOn fun _ _ => rfl

/-- The orbits on the two sides of a matching are the same. -/
theorem Matching.labels_eq (M : Matching α β) : α.inv.2.2 = β.inv.2.1 := by
  classical
  have h1 : labels (univ : Set α.data.pos) (fun z => α.data.orbit z.1) = labels α.data.pos α.data.orbit := by
    conv_rhs => rw [← Subtype.range_coe (s := α.data.pos), ← image_univ]
    exact (labels_image Subtype.val_injective.injOn fun _ _ => rfl).symm
  have h2 : labels (univ : Set β.data.neg) (fun z => β.data.orbit z.1) = labels β.data.neg β.data.orbit := by
    conv_rhs => rw [← Subtype.range_coe (s := β.data.neg), ← image_univ]
    exact (labels_image Subtype.val_injective.injOn fun _ _ => rfl).symm
  change labels α.data.pos α.data.orbit = labels β.data.neg β.data.orbit
  rw [← h1, ← h2, ← M.e.surjective.range_eq, ← image_univ]
  exact (labels_image M.e.injective.injOn fun z _ => (M.orbit z).symm).symm

include hk hδ in
/-- **Buildings whose orbits fit together can be stacked.** -/
theorem exists_matching_of_inv (hδ' : ∀ o, δ o < 2 * Real.pi) (h : α.inv.2.2 = β.inv.2.1) : Nonempty (Matching α β) := by
  obtain ⟨e, he⟩ := exists_equiv_of_labels α.isBuilding.finite_pos β.isBuilding.finite_neg h
  obtain ⟨M, -⟩ := exists_matching hk hδ hδ' e he
  exact ⟨M⟩

/-- **The invariant of a building is that of its lower part composed with that of its upper part.** -/
theorem inv_lower_upper (hδ' : ∀ o, δ o < 2 * Real.pi) {m : ℕ} (α : WithIface H k δ m) : α.1.inv = (lower hk hδ α).inv.comp (upper hk hδ α).inv := by
  rw [← inv_stack hk hδ (cutMatching hk hδ α)]
  exact inv_iso (stackCutIso hk hδ α) hk hδ hδ'

end Stack

end Building

/-! ## 5. Holomorphic buildings -/

section Holomorphic

variable [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

theorem _root_.SFT.BuildingData.Agree.holomorphicAt_iff {ι : α.dom.S → β.dom.S} {s : ℕ} (h : BuildingData.Agree ι α.data β.data s) {y : α.dom.S} (hy : ι y ∉ β.data.punct) (hn : ι y ∉ β.dom.nodalPts) :
    (∀ v, α.dom.tmap α.data.a α.data.u y (α.dom.j.J y v) = J.Jtilde (α.data.u y) (α.dom.tmap α.data.a α.data.u y v)) ↔
      ∀ v, β.dom.tmap β.data.a β.data.u (ι y) (β.dom.j.J (ι y) v) = J.Jtilde (β.data.u (ι y)) (β.dom.tmap β.data.a β.data.u (ι y) v) := by
  refine Iff.trans (forall_congr' fun v => ?_) (h.emb.tm_surjective y).forall.symm
  rw [h.tmap_eq β.isBuilding le_rfl hy hn, h.tmap_eq β.isBuilding le_rfl hy hn, h.emb.holo, h.u]

/-- **Parts of holomorphic buildings are holomorphic.** -/
theorem _root_.SFT.BuildingData.Agree.isHolomorphic {ι : α.dom.S → β.dom.S} {s : ℕ} (h : BuildingData.Agree ι α.data β.data s) (hβ : β.IsHolomorphic) : α.IsHolomorphic := fun y hy hn => by
  obtain ⟨h1, h2⟩ := h.mem_nodalPts β.isBuilding hy hn
  exact (h.holomorphicAt_iff h1 h2).2 (hβ _ h1 h2)

/-- A building covered by holomorphic buildings is holomorphic. -/
theorem isHolomorphic_of_cover (h : ∀ x : β.dom.S, ∃ (α : Building H 3 (δ.δ 0).δ) (ι : α.dom.S → β.dom.S) (s : ℕ), BuildingData.Agree ι α.data β.data s ∧ α.IsHolomorphic ∧ x ∈ range ι) :
    β.IsHolomorphic := fun x hx hn => by
  obtain ⟨α, ι, s, h1, h2, y, rfl⟩ := h x
  obtain ⟨h3, h4⟩ := h1.notMem_of hx hn
  exact (h1.holomorphicAt_iff hx hn).1 (h2 y h3 h4)

/-- **A stack of holomorphic buildings is holomorphic.** -/
theorem isHolomorphic_stack (M : Matching α β) (hα : α.IsHolomorphic) (hβ : β.IsHolomorphic) : (stack le_rfl (δ.δ 0).pos M).IsHolomorphic :=
  isHolomorphic_of_cover fun x => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨α, M.low, 0, M.agree_low, hα, y, rfl⟩
    · exact ⟨β, M.upp, _, M.agree_upp, hβ, y, rfl⟩

theorem isHolomorphic_restrict {W : Set α.dom.S} {l h : ℕ} (hp : α.data.IsPart W l h) (hα : α.IsHolomorphic) : (α.restrict le_rfl (δ.δ 0).pos hp).IsHolomorphic :=
  hp.agree.isHolomorphic (α := α.restrict le_rfl (δ.δ 0).pos hp) hα

end Building

end Holomorphic

end SFT
