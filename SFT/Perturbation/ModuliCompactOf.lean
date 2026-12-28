/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.ModuliParts
import SFT.Perturbation.ProductsCompactOf
import SFT.Building.CompactModuli

/-!
# Compactness for buildings with a disconnected domain

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Theorem 10.1 and Chapters 8 and 9.

The compactness theorem for connected buildings and the interleaving of limits give compactness for all types. Both hypotheses are proved for `2 ≤ n`: `sftCompactness` in `SFT/Compactness/CompactnessTheorem.lean` and `piecesInterleave` in `SFT/Building/InterleaveAssembly.lean`.

* `exists_piece_bounds`: near a building the number of the pieces on the floors is bounded, and only finitely many invariants occur for them;
* **`moduliCompact_of_connected`**: `ModuliCompactConnected δ → PiecesInterleave δ → ModuliCompact δ`;
* **`SFTCompactness.moduliCompact`**: `SFTCompactness δ → PiecesInterleave δ → ModuliCompact δ`, for `2 ≤ n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The pieces near a building -/

/-- An identification which respects the data near the punctures respects the labels. -/
theorem agreesAlong_labels {α β : Building H 3 (δ.δ 0).δ} {e : α.dom.Iso β.dom} {L : Set α.dom.S} (h : AgreesAlong e α.data β.data L) :
    labels β.data.neg β.data.orbit = labels α.data.neg α.data.orbit ∧ labels β.data.pos β.data.orbit = labels α.data.pos α.data.orbit := by
  constructor
  · have h1 : e.φ '' α.data.neg = β.data.neg := by rw [show α.data.neg = e.φ ⁻¹' β.data.neg from Set.ext fun x => (h.neg x).symm]; exact image_preimage_eq _ e.φ.surjective
    rw [← h1]; exact labels_image e.φ.injective.injOn fun x _ => h.orbit x
  · have h1 : e.φ '' α.data.pos = β.data.pos := by rw [show α.data.pos = e.φ ⁻¹' β.data.pos from Set.ext fun x => (h.pos x).symm]; exact image_preimage_eq _ e.φ.surjective
    rw [← h1]; exact labels_image e.φ.injective.injOn fun x _ => h.orbit x

/-- **The pieces near a building**: let the trivial cylinders of `p` be holomorphic. If the classes of `α_i` tend to the class of `p`, then the number of the pieces of `α_i` is at most that of `p`, and the invariants of the pieces lie in a finite set, eventually. -/
theorem exists_piece_bounds {p : Building H 3 (δ.δ 0).δ} (hcyl : p.CylHolomorphic) {ι : Type} {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop) {α : ι → Building H 3 (δ.δ 0).δ}
    (h : Tendsto (fun i => bldClass (α i)) l (𝓝 (bldClass p))) :
    ∃ F : Set (Invariants H), F.Finite ∧ ∀ᶠ i in l, Nat.card (α i).floorPieces ≤ Nat.card p.floorPieces ∧ ∀ c, ((α i).piece c).inv ∈ F := by
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  rw [show bldClass p = bldClass (X.glued X.center X.center_mem) from buildingClass_eq.2 ⟨Φ⟩] at h
  obtain ⟨r, hr, hiso⟩ := exists_params_of_tendsto hX hk h
  obtain ⟨𝒞, -⟩ := exists_partCover (Φ := Φ) p.cls hcyl (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ =>
    { m := fun _ => 0, C := fun _ j => j.elim0, V := fun _ j => j.elim0, compact := fun _ j => j.elim0, off := fun _ j => j.elim0, isOpen := fun _ j => j.elim0, mem := fun _ j => j.elim0 }
  have := 𝒞.fin
  refine ⟨range fun i => (𝒞.P i).y.inv, finite_range _, ?_⟩
  filter_upwards [hr.eventually (piecesVisiblyNear_numbers rfl hcyl hX 𝒞 0), hiso] with i h1 ⟨hx, ⟨f⟩⟩
  obtain ⟨j, h2, h3⟩ := h1 hx
  obtain ⟨κ, hκ, hκ'⟩ := Building.exists_piecesEquiv f
  constructor
  · rw [← Nat.card_eq_of_bijective κ hκ]
    choose g hg hg' using h3
    refine Nat.card_le_card_of_surjective g fun c => ?_
    obtain ⟨φ, -, hφ, -⟩ := (𝒞.P (j c)).piecesOfPart
    obtain ⟨y₀, -, hy₀⟩ := (𝒞.P (j c)).y.isBuilding.nontrivial 0 (Nat.zero_le _)
    obtain ⟨b, -⟩ := Building.exists_pieceSet hy₀
    exact ⟨φ b, (hg' (φ b) c (hφ.subset ⟨b, rfl⟩)).symm⟩
  · intro c'
    obtain ⟨c, rfl⟩ := hκ.2 c'
    obtain ⟨g, -⟩ := hκ' c
    obtain ⟨⟨⟨s, hs, e, -, he, -⟩, h4⟩, -⟩ := h2 c
    refine ⟨j c, ?_⟩
    rw [Building.inv_iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt]
    have h5 := agreesAlong_labels he
    have h6 : ((𝒞.Xc (j c)).glued s hs).type = (𝒞.P (j c)).y.type := by
      rw [ChartData.type_glued, ← ChartData.type_glued (𝒞.Xc (j c)).center_mem]
      exact Building.type_iso (𝒞.Φc (j c)) le_rfl (δ.δ 0).pos (δ.δ 0).lt
    refine Prod.ext h4.symm (Prod.ext ?_ ?_)
    · exact (congrArg (fun t => t.2.2.1) h6).symm.trans h5.1.symm
    · exact (congrArg (fun t => t.2.2.2) h6).symm.trans h5.2.symm

/-! ## 2. The pieces of a sequence -/

/-- A function which eventually has values in a finite set is constant for an ultrafilter. -/
theorem exists_eventually_eq' {ι T : Type*} (𝒰 : Ultrafilter ι) {F : Set T} (hF : F.Finite) {f : ι → T} (h : ∀ᶠ i in 𝒰, f i ∈ F) : ∃ t ∈ F, ∀ᶠ i in 𝒰, f i = t :=
  (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰) hF (s := fun t => {i | f i = t})).1 (mem_of_superset h fun i hi => mem_iUnion₂.2 ⟨f i, hi, rfl⟩)

theorem isHolomorphic_piece {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (c : α.floorPieces) : (α.piece c).IsHolomorphic := (α.agree_piece c).isHolomorphic hα

/-- A building with holomorphic pieces and holomorphic trivial cylinders is holomorphic. -/
theorem isHolomorphic_of_pieces {α : Building H 3 (δ.δ 0).δ} (h : α.CylHolomorphic) (hp : ∀ c, (α.piece c).IsHolomorphic) : α.IsHolomorphic := fun x hx hn v => by
  by_cases ht : α.data.IsTrivialCyl x
  · exact Building.holomorphicAt_of_crSection (h x ht) (fun h => h.elim hx hn) v
  · obtain ⟨c, hc⟩ := Building.exists_pieceSet ht
    obtain ⟨y, rfl⟩ : x ∈ range (α.pieceIncl c) := (α.dom.range_incl _).superset hc
    obtain ⟨h3, h4⟩ := (α.agree_piece c).notMem_of hx hn
    exact ((α.agree_piece c).holomorphicAt_iff hx hn).1 (hp c y h3 h4) v

/-- A piece on a floor lies in a part of the domain which is a union of connected parts, if one of its points does. -/
theorem pieceSet_subset {α : Building H 3 (δ.δ 0).δ} {c : α.floorPieces} {d : α.dom.PieceIdx} (h : Building.pieceBase c ∈ α.dom.pieceOf ⁻¹' {d}) : Building.pieceSet c ⊆ α.dom.pieceOf ⁻¹' {d} := fun x hx =>
  NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) (α.dom.isClopen_piece d) (fun a b hab ha => (α.dom.pieceOf_eq (mem_inner_nodes.1 hab).1).symm.trans ha) (Eq.symm hx) h

/-- The area is the sum of the areas of the connected parts. -/
theorem sum_partArea (α : Building H 3 (δ.δ 0).δ) {I : Type} [Fintype I] (e : I ≃ α.dom.PieceIdx) : α.inv.1.1 = ∑ j, α.data.partArea (α.dom.pieceOf ⁻¹' {e j}) := by
  classical
  have hB := α.isBuilding
  have hδ := (δ.δ 0).pos
  have hV := fun c => α.dom.isClopen_piece c
  have hsum : ∀ U : Finset I, IsClopen (⋃ c ∈ U, α.dom.pieceOf ⁻¹' {e c}) ∧ α.data.partArea (⋃ c ∈ U, α.dom.pieceOf ⁻¹' {e c}) = ∑ c ∈ U, α.data.partArea (α.dom.pieceOf ⁻¹' {e c}) := fun U => by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using isClopen_empty, ?_⟩
      have h := hB.partArea_union le_rfl hδ (V := ∅) (W := ∅) isClopen_empty isClopen_empty (empty_disjoint _)
      rw [union_empty] at h
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
      linarith
    | insert c U hcU ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hcU, ← ih.2]
      refine ⟨(hV _).union ih.1, hB.partArea_union le_rfl hδ (hV _) ih.1 (disjoint_left.2 fun x hx hx' => ?_)⟩
      obtain ⟨c', hc', h⟩ := mem_iUnion₂.1 hx'
      obtain rfl : c = c' := e.injective ((show α.dom.pieceOf x = e c from hx).symm.trans h)
      exact hcU hc'
  rw [← (hsum Finset.univ).2]
  refine congrArg α.data.partArea (eq_univ_of_forall fun x => mem_iUnion₂.2 ⟨e.symm (α.dom.pieceOf x), Finset.mem_univ _, ?_⟩).symm
  exact (e.apply_symm_apply _).symm

/-- **One connected part of a sequence**: let `D_i` be connected parts of the domains of holomorphic buildings `α_i` of a given type with bounded area. For an ultrafilter the area of `D_i` is constant, the number of the pieces in `D_i` is bounded, and their invariants lie in a finite set. -/
theorem exists_part_bounds (hc : ModuliCompactConnected δ) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {α : ℕ → Building H 3 (δ.δ 0).δ} {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} {A : ℝ}
    (hα : ∀ i, (α i).IsHolomorphic) (hτ : ∀ i, (α i).type = τ) (hA : ∀ i, (α i).inv.1.1 ≤ A) (d : ∀ i, (α i).dom.PieceIdx) :
    ∃ (F : Set (Invariants H)) (N : ℕ) (r : ℝ), F.Finite ∧ ∀ᶠ i in 𝒰, (α i).data.partArea ((α i).dom.pieceOf ⁻¹' {d i}) = r ∧ {c : (α i).floorPieces | Building.pieceBase c ∈ (α i).dom.pieceOf ⁻¹' {d i}}.ncard ≤ N ∧
      ∀ c : (α i).floorPieces, Building.pieceBase c ∈ (α i).dom.pieceOf ⁻¹' {d i} → ((α i).piece c).inv ∈ F := by
  classical
  let T : ℕ → Prop := fun i => ∃ x ∈ (α i).dom.pieceOf ⁻¹' {d i}, ¬ (α i).data.IsTrivialCyl x
  by_cases hT : ∀ᶠ i in 𝒰, T i
  swap
  · refine ⟨∅, 0, 0, finite_empty, (Ultrafilter.eventually_not.2 hT).mono fun i hi => ?_⟩
    have h1 : ∀ x ∈ (α i).dom.pieceOf ⁻¹' {d i}, (α i).data.IsTrivialCyl x := fun x hx => by
      by_contra h; exact hi ⟨x, hx, h⟩
    refine ⟨congrArg Prod.fst ((α i).isBuilding.partInv_trivial le_rfl (δ.δ 0).pos ((α i).dom.isClopen_piece _) h1), ?_, fun c hc => absurd (h1 _ hc) (Building.pieceBase_not c)⟩
    rw [show {c : (α i).floorPieces | Building.pieceBase c ∈ (α i).dom.pieceOf ⁻¹' {d i}} = ∅ from eq_empty_of_forall_notMem fun c hc => Building.pieceBase_not c (h1 _ hc), ncard_empty]
  have h1 : ∀ i, ∃ y : Building H 3 (δ.δ 0).δ, T i → y.IsHolomorphic ∧ y.type.1.card = 1 ∧ y.type ∈ partTypes τ ∧ y.inv.1.1 = (α i).data.partArea ((α i).dom.pieceOf ⁻¹' {d i}) ∧
      ∃ κ : y.floorPieces → (α i).floorPieces, Injective κ ∧ range κ = {c | Building.pieceSet c ⊆ (α i).dom.pieceOf ⁻¹' {d i}} ∧ ∀ b, ((α i).piece (κ b)).inv = (y.piece b).inv := fun i => by
    by_cases hi : T i
    swap
    · exact ⟨α i, fun h => absurd h hi⟩
    obtain ⟨P, h2, h3, h4, h5⟩ := exists_connectedPart (hα i) (d i) hi
    obtain ⟨κ, k1, k2, k3⟩ := P.piecesOfPart
    refine ⟨P.y, fun _ => ⟨h3, h4, hτ i ▸ mem_partTypes h4 h5, congrArg (fun t => t.1.1) h5, κ, k1, h2 ▸ k2, fun b => ?_⟩⟩
    obtain ⟨g, -⟩ := k3 b
    exact Building.inv_iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt
  choose y hy using h1
  obtain ⟨σ, -, hσ⟩ := exists_eventually_eq' 𝒰 (finite_partTypes τ) (hT.mono fun i hi => (hy i hi).2.2.1)
  obtain ⟨i₀, h2, h3⟩ := (hT.and hσ).exists
  have hσ1 : σ.1.card = 1 := h3 ▸ (hy i₀ h2).2.1
  have h4 : ∀ᶠ z in ((𝒰.map fun i => bldClass (y i) : Ultrafilter (BldSpace δ)) : Filter (BldSpace δ)), z ∈ {z : BldSpace δ | ∃ a : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = σ ∧ a.1.totalArea ≤ A} := by
    refine eventually_map.2 ((hT.and hσ).mono fun i hi => ⟨(y i, none), ((buildingClass_eq_iff none).2 ⟨Building.Iso.refl _⟩).symm, (hy i hi.1).1, hi.2, ?_⟩)
    rw [Building.totalArea_eq]
    refine ((hy i hi.1).2.2.2.1.trans_le ?_).trans (hA i)
    exact (α i).isBuilding.partArea_mono le_rfl (δ.δ 0).pos ((α i).dom.isClopen_piece _) isClopen_univ (subset_univ _)
  obtain ⟨z, ⟨a, rfl, ha, -⟩, hz⟩ := (hc σ A hσ1).ultrafilter_le_nhds _ (le_principal_iff.2 h4)
  have hz' : Tendsto (fun i => bldClass (y i)) 𝒰 (𝓝 ((buildingsData δ).gct.toGroupoidStr.π a)) := hz
  have h5 := hz'.eventually (eventually_profile a)
  rw [show (buildingsData δ).gct.toGroupoidStr.π a = bldClass a.1 from ((buildingClass_eq_iff a.2).2 ⟨Building.Iso.refl _⟩).symm] at hz'
  obtain ⟨F, hF, h6⟩ := exists_piece_bounds ha.cylHolomorphic (tendsto_id'.2 h𝒰) hz'
  refine ⟨F, Nat.card a.1.floorPieces, a.1.inv.1.1, hF, ?_⟩
  filter_upwards [hT, h5, h6] with i hi h7 ⟨h8, h9⟩
  obtain ⟨-, -, -, k0, κ, k1, k2, k3⟩ := hy i hi
  have h10 : ∀ c : (α i).floorPieces, Building.pieceBase c ∈ (α i).dom.pieceOf ⁻¹' {d i} → c ∈ range κ := fun c hc => k2.superset (pieceSet_subset hc)
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · rw [← k0]
    exact congrArg (fun t => t.1.1) (h7 (y i, none) ((buildingClass_eq_iff none).2 ⟨Building.Iso.refl _⟩).symm).2.1
  · refine (ncard_le_ncard h10 (toFinite _)).trans ?_
    rw [← image_univ, ncard_image_of_injective _ k1, ncard_univ]
    exact h8
  · obtain ⟨b, rfl⟩ := h10 c hc
    rw [k3]; exact h9 b

/-- **The pieces of a sequence** of holomorphic buildings of a given type with bounded area: for an ultrafilter the area is constant, the number of the pieces is bounded, and their invariants lie in a finite set. -/
theorem exists_seq_bounds (hc : ModuliCompactConnected δ) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {α : ℕ → Building H 3 (δ.δ 0).δ} {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} {A : ℝ}
    (hα : ∀ i, (α i).IsHolomorphic) (hτ : ∀ i, (α i).type = τ) (hA : ∀ i, (α i).inv.1.1 ≤ A) :
    ∃ (F : Set (Invariants H)) (N : ℕ) (r : ℝ), F.Finite ∧ ∀ᶠ i in 𝒰, (α i).inv.1.1 = r ∧ Fintype.card (α i).floorPieces ≤ N ∧ ∀ c, ((α i).piece c).inv ∈ F := by
  classical
  have h1 : ∀ i, Nonempty (Fin (Multiset.card τ.1) ≃ (α i).dom.PieceIdx) := fun i =>
    ⟨(Finite.equivFinOfCardEq (by rw [← Building.genera_card, ← hτ i]; rfl)).symm⟩
  let e := fun i => (h1 i).some
  choose F N r hF h2 using fun j => exists_part_bounds hc h𝒰 hα hτ hA fun i => e i j
  refine ⟨⋃ j, F j, ∑ j, N j, ∑ j, r j, finite_iUnion hF, ?_⟩
  filter_upwards [eventually_all.2 h2] with i h3
  have h4 : ∀ c : (α i).floorPieces, Building.pieceBase c ∈ (α i).dom.pieceOf ⁻¹' {e i ((e i).symm ((α i).dom.pieceOf (Building.pieceBase c)))} := fun c => ((e i).apply_symm_apply _).symm
  refine ⟨(sum_partArea (α i) (e i)).trans (Finset.sum_congr rfl fun j _ => (h3 j).1), ?_, fun c => mem_iUnion.2 ⟨_, (h3 _).2.2 c (h4 c)⟩⟩
  have h5 : (Finset.univ : Finset (α i).floorPieces) ⊆ Finset.univ.biUnion fun j => {c : (α i).floorPieces | Building.pieceBase c ∈ (α i).dom.pieceOf ⁻¹' {e i j}}.toFinset := fun c _ =>
    Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, mem_toFinset.2 (h4 c)⟩
  refine (Finset.card_le_card h5).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
  rw [← ncard_eq_toFinset_card']
  exact (h3 j).2.1

/-! ## 3. Compactness for all types -/

/-- The invariants of the pieces, as a multiset. -/
def pieceInvs (α : Building H 3 (δ.δ 0).δ) : Multiset (Invariants H) := (Finset.univ : Finset α.floorPieces).val.map fun c => (α.piece c).inv

/-- For the pieces the invariant determines the class. -/
theorem cls_piece_of_inv {α β : Building H 3 (δ.δ 0).δ} {c : α.floorPieces} {c' : β.floorPieces} (h : (α.piece c).inv = (β.piece c').inv) : (α.piece c).cls = (β.piece c').cls := by
  have h1 : ∀ {γ : Building H 3 (δ.δ 0).δ} (b : γ.floorPieces), (γ.piece b).cls = Invariants.class H (γ.piece b).inv := fun {γ} b => by
    obtain ⟨y₀, -, -⟩ := (γ.piece b).isBuilding.nontrivial 0 (Nat.zero_le _)
    exact (γ.piece b).class_eq y₀ fun x => Building.pieceOf_eq_of_isConn (Building.cls_pieceBuilding_isConn b) x y₀
  rw [h1, h1, h]

/-- **Compactness for all types from compactness for connected buildings** and the interleaving of limits. -/
theorem moduliCompact_of_connected (hc : ModuliCompactConnected δ) (hI : PiecesInterleave δ) : ModuliCompact δ := by
  classical
  intro τ A
  have : TopologicalSpace.MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  let _ := TopologicalSpace.metrizableSpaceMetric (BldSpace δ)
  refine IsSeqCompact.isCompact (X := BldSpace δ) fun z hz => ?_
  choose a ha hα hτ hA using hz
  have hz' : ∀ i, bldClass (a i).1 = z i := fun i => ((buildingClass_eq_iff (a i).2).2 ⟨Building.Iso.refl _⟩).trans (ha i)
  obtain ⟨F, N, r, hF, h1⟩ := exists_seq_bounds hc Nat.hyperfilter_le_atTop hα hτ fun i => (a i).1.totalArea_eq.symm.trans_le (hA i)
  obtain ⟨m, -, hm⟩ := exists_eventually_eq' (hyperfilter ℕ) (finite_multisets hF N) (f := fun i => pieceInvs (a i).1) (h1.mono fun i hi =>
    ⟨fun b hb => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb; exact hi.2.2 c, by rw [pieceInvs, Multiset.card_map]; exact hi.2.1⟩)
  obtain ⟨φ, hφ, hφm⟩ := Filter.extraction_of_frequently_atTop ((h1.and hm).frequently.filter_mono Nat.hyperfilter_le_atTop)
  let α := fun i => (a (φ i)).1
  let K := (α 0).floorPieces
  have h2 : ∀ i, ∃ e : K ≃ (α i).floorPieces, ∀ c, ((α 0).piece c).inv = ((α i).piece (e c)).inv := fun i => exists_equiv_of_map ((hφm 0).2.trans (hφm i).2.symm)
  choose e he using h2
  -- the limits of the pieces
  have h3 : ∀ c, ∃ y : Building H 3 (δ.δ 0).δ, y.IsHolomorphic ∧ Tendsto (fun i => bldClass ((α i).piece (e i c))) (hyperfilter ℕ) (𝓝 (bldClass y)) := fun c => by
    have h4 : ∀ᶠ z in (((hyperfilter ℕ).map fun i => bldClass ((α i).piece (e i c)) : Ultrafilter (BldSpace δ)) : Filter (BldSpace δ)), z ∈ {z : BldSpace δ | ∃ a : (buildings δ).Obj,
        (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = ((α 0).piece c).type ∧ a.1.totalArea ≤ ((α 0).piece c).inv.1.1} :=
      eventually_map.2 (Eventually.of_forall fun i => ⟨((α i).piece (e i c), none), ((buildingClass_eq_iff none).2 ⟨Building.Iso.refl _⟩).symm, isHolomorphic_piece (hα _) _, congrArg Prod.fst (cls_piece_of_inv (he i c)).symm,
        (Building.totalArea_eq _).trans_le (congrArg (fun t => t.1.1) (he i c)).ge⟩)
    obtain ⟨z, ⟨b, rfl, hb, -⟩, hzl⟩ := (hc _ _ (Building.cls_pieceBuilding_isConn c)).ultrafilter_le_nhds _ (le_principal_iff.2 h4)
    refine ⟨b.1, hb, ?_⟩
    rw [show bldClass b.1 = (buildingsData δ).gct.toGroupoidStr.π b from (buildingClass_eq_iff b.2).2 ⟨Building.Iso.refl _⟩]
    exact hzl
  choose y hy hyl using h3
  obtain ⟨p, p1, p2, p3, -, p5⟩ := hI (hyperfilter ℕ) Nat.hyperfilter_le_atTop (τ, r) α (fun i => (hα _).cylHolomorphic) (fun i => Prod.ext (hτ _) (hφm i).1.1) K e y (fun c => (hy c).cylHolomorphic) hyl
  have hp : p.IsHolomorphic := isHolomorphic_of_pieces p2 fun d => by
    obtain ⟨c, b', h4⟩ := p5 d
    obtain ⟨f⟩ := buildingClass_eq.1 h4
    have h5 := isHolomorphic_piece (hy c) b'
    rw [← Building.cr_eq_zero_iff] at h5 ⊢
    rw [← Building.actCLE_cr f.symm, h5, map_zero]
  have hql : Tendsto (fun i => z (φ i)) (hyperfilter ℕ) (𝓝 (bldClass p)) := p1.congr fun i => hz' (φ i)
  obtain ⟨ψ, hψ, hψl⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq (hql.mapClusterPt.mono Nat.hyperfilter_le_atTop)
  refine ⟨bldClass p, ⟨(p, none), ((buildingClass_eq_iff none).2 ⟨Building.Iso.refl _⟩).symm, hp, congrArg Prod.fst p3, ?_⟩, φ ∘ ψ, hφ.comp hψ, hψl⟩
  rw [Building.totalArea_eq, show p.inv.1.1 = r from congrArg Prod.snd p3, ← (hφm 0).1.1, ← Building.totalArea_eq]
  exact hA _

/-- **Compactness in symplectic field theory**, for connected buildings, and the interleaving of limits give the compactness of the spaces of holomorphic buildings of all types. -/
theorem _root_.SFT.SFTCompactness.moduliCompact (hn : 2 ≤ n) (h : SFTCompactness δ) (hI : PiecesInterleave δ) : ModuliCompact δ := moduliCompact_of_connected (h.moduliCompactConnected hn) hI

end SFT
