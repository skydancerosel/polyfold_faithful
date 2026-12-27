import SFT.Building.FacesArea
import SFT.Building.FacesEuler
import SFT.Building.BuildingInvariants

/-!
# The invariants of the floors below and above an interface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3, Definitions 3.1, 3.2, 3.9 and Theorem 3.12.

Let `B` be a stable building and `W` an open and closed subset of its domain, for example the floors `≤ m`.

* `BuildingData.partArea B W = ∫_W u*ω`, `BuildingData.partEuler B W`: the Euler characteristic of `W` with the punctures and nodal points removed, which is that of the smoothed punctured surface; `BuildingData.partMarks B W`: the
  number of the marked points in `W`. `BuildingData.partInv`: the three numbers.
* **`BuildingData.cut B m`**: the invariants of the floors `≤ m` and those of the floors `> m`. `Building.cut_iso`: invariant under isomorphisms.
* **`BuildingData.IsBuilding.cut_injective`**: the invariants for two different interfaces of one stable building are different: the area of the floors between them is `≥ 0`, and if it is `0`, then the number
  `-χ + #(marked points)` of these floors is `≥ 1`. The marked points are needed: a component of area `0` may be a cylinder with a marked point, and then `χ = 0`.
* **`ChartData.cut_glued`**: let `p` be a parameter near the centre of a chart with `r_m = 0`; then the interface of `Ψ(p)` which arises from the interface `m` of the building at the centre has the same invariants.
* `ChartData.exists_zero_mem`: there are such parameters with `r_l > 0` for all `l ≠ m`, arbitrarily near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The invariants of a part -/

namespace BuildingData

variable {X : NodedSurface} (B : BuildingData H X)

/-- `∫_W u*ω`. -/
def partArea (W : Set X.S) : ℝ := X.surfaceIntegral (W.indicator (pullOm H.om B.u))

/-- **The Euler characteristic of `W`** with the nodal points and the free punctures removed. -/
def partEuler (W : Set X.S) : ℤ := X.nodalEuler W - ((B.neg ∪ B.pos) ∩ W).ncard

/-- The number of the marked points in `W`. -/
def partMarks (W : Set X.S) : ℕ := (B.mark ∩ W).ncard

/-- Area, Euler characteristic, number of marked points. -/
def partInv (W : Set X.S) : ℝ × ℤ × ℕ := (B.partArea W, B.partEuler W, B.partMarks W)

/-- The floors `≤ m`. -/
def below (m : ℕ) : Set X.S := {x | B.floor x ≤ m}

/-- **The invariants of the floors below and above the interface `m`**, which joins the floors `m` and `m + 1`. -/
def cut (m : ℕ) : (ℝ × ℤ × ℕ) × (ℝ × ℤ × ℕ) := (B.partInv (B.below m), B.partInv (B.below m)ᶜ)

variable {B} {κ : ℕ} {δ : OrbitsStar H → ℝ}

theorem IsBuilding.isClopen_below (hB : B.IsBuilding κ δ) (m : ℕ) : IsClopen (B.below m) :=
  ⟨⟨hB.floor_const {i | i ≤ m}ᶜ⟩, hB.floor_const {i | i ≤ m}⟩

/-- The area is additive. -/
theorem IsBuilding.partArea_union [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {V W : Set X.S} (hV : IsClopen V) (hW : IsClopen W)
    (h : Disjoint V W) : B.partArea (V ∪ W) = B.partArea V + B.partArea W := by
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty X.S := ⟨x₀⟩
  have h1 : SurfIntegrable X.conn (pullOm H.om B.u) := hB.integrable hκ hδ hne
  have h2 : SurfIntegrable X.conn (V.indicator (pullOm H.om B.u)) := SurfIntegrable.indicator (X := X.conn) h1 hV
  have h3 : SurfIntegrable X.conn (W.indicator (pullOm H.om B.u)) := SurfIntegrable.indicator (X := X.conn) h1 hW
  have h4 : ∀ y, (V ∪ W).indicator (pullOm H.om B.u) y = V.indicator (pullOm H.om B.u) y + W.indicator (pullOm H.om B.u) y := fun y => ?_
  · exact (congrArg X.conn.surfaceIntegral (funext h4)).trans (surfaceIntegral_add (X := X.conn) h2 h3)
  by_cases hy : y ∈ V
  · have hy' : y ∉ W := disjoint_left.1 h hy
    rw [indicator_of_mem (show y ∈ V ∪ W from Or.inl hy), indicator_of_mem hy, indicator_of_notMem hy', add_zero]
  · by_cases hy' : y ∈ W
    · rw [indicator_of_mem (show y ∈ V ∪ W from Or.inr hy'), indicator_of_notMem hy, indicator_of_mem hy', zero_add]
    · rw [indicator_of_notMem (show y ∉ V ∪ W from fun h => h.elim hy hy'), indicator_of_notMem hy, indicator_of_notMem hy', add_zero]

/-- **The area of a part is `≥ 0`**, and it is `0` only if all its components have area `0`. -/
theorem IsBuilding.partArea_nonneg [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {V : Set X.S} (hV : IsClopen V) :
    0 ≤ B.partArea V ∧ (B.partArea V = 0 → ∀ y ∈ V, B.area y = 0) := by
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty X.S := ⟨x₀⟩
  obtain ⟨s, -, s2, s3⟩ := sum_components (hB.integrable hκ hδ hne) hV
  have h2 : B.partArea V = ∑ y ∈ s, B.area y := s3
  refine ⟨h2 ▸ Finset.sum_nonneg fun y _ => hB.area_nonneg y, fun h0 y hy => ?_⟩
  rw [h2, Finset.sum_eq_zero_iff_of_nonneg fun y _ => hB.area_nonneg y] at h0
  obtain ⟨w, ⟨hw, hyw⟩, -⟩ := s2 y hy
  rw [area, connectedComponent_eq hyw |>.symm]
  exact h0 w hw

end BuildingData

/-- The number of the points of a finite set in an open and closed set is the sum over the components. -/
theorem ncard_inter_eq_sum {S : Type} [TopologicalSpace S] [Finite (ConnectedComponents S)] {P : Set S} (hP : P.Finite) {V : Set S} (hV : IsClopen V) :
    ((P ∩ V).ncard : ℤ) = ∑ᶠ C ∈ {C : ConnectedComponents S | (C.out : S) ∈ V}, ((P ∩ connectedComponent (C.out : S)).ncard : ℤ) := by
  classical
  let _ := Fintype.ofFinite (ConnectedComponents S)
  have hcomp : ∀ (C : ConnectedComponents S) (y), y ∈ connectedComponent (C.out : S) ↔ ConnectedComponents.mk y = C := fun C y => by
    rw [← ConnectedComponents.coe_eq_coe']
    exact ⟨fun h => h.trans (mk_out C), fun h => h.trans (mk_out C).symm⟩
  have hf : (P ∩ V).Finite := hP.subset inter_subset_left
  set t : Finset (ConnectedComponents S) := Finset.univ.filter fun C => (C.out : S) ∈ V with ht
  have h1 : ∀ y ∈ hf.toFinset, ConnectedComponents.mk y ∈ t := fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, component_subset hV (hf.mem_toFinset.1 hy).2 (out_mem_component y)⟩
  rw [ncard_eq_toFinset_card _ hf, Finset.card_eq_sum_card_fiberwise h1, Nat.cast_sum,
    show {C : ConnectedComponents S | (C.out : S) ∈ V} = (t : Set (ConnectedComponents S)) from by ext C; simp [ht], finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [← ncard_coe_finset]
  congr 2
  ext y
  simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff, hcomp]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  exact component_subset hV (Finset.mem_filter.1 hC).2 ((hcomp C y).2 h.2)

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {κ : ℕ} {δ : OrbitsStar H → ℝ}

/-- `2g - 2 + #(special points)` for the component of `x`. -/
def stabNumber (B : BuildingData H X) (x : X.S) : ℤ := -2 * compWeight x + (B.special ∩ connectedComponent x).ncard

/-- **`-χ + #(marked points)` of a part** is the sum of the numbers `2g - 2 + #(special points)` of its components. -/
theorem IsBuilding.sum_stabNumber (hB : B.IsBuilding κ δ) {V : Set X.S} (hV : IsClopen V) :
    - B.partEuler V + B.partMarks V = ∑ᶠ C ∈ {C : ConnectedComponents X.S | (C.out : X.S) ∈ V}, B.stabNumber (C.out : X.S) := by
  have : Finite (ConnectedComponents X.S) := finite_components
  have h1 : (B.special ∩ V).ncard = ((B.neg ∪ B.pos) ∩ V).ncard + (B.mark ∩ V).ncard + (X.nodalPts ∩ V).ncard := by
    have f1 := hB.finite_neg; have f2 := hB.finite_mark; have f3 := hB.finite_pos
    have e : B.special ∩ V = (((B.neg ∪ B.pos) ∩ V) ∪ (B.mark ∩ V)) ∪ (X.nodalPts ∩ V) := by
      ext y; simp only [special, mem_inter_iff, mem_union]; tauto
    have d1 : Disjoint ((B.neg ∪ B.pos) ∩ V) (B.mark ∩ V) :=
      (disjoint_union_left.2 ⟨hB.neg_mark, hB.mark_pos.symm⟩).mono inter_subset_left inter_subset_left
    have d2 : Disjoint (((B.neg ∪ B.pos) ∩ V) ∪ (B.mark ∩ V)) (X.nodalPts ∩ V) := by
      refine hB.free_nodal.mono ?_ inter_subset_left
      rintro y (⟨h | h, -⟩ | ⟨h, -⟩)
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
    rw [e, ncard_union_eq d2 (((f1.union f3).subset inter_subset_left).union (f2.subset inter_subset_left)) (X.finite_nodalPts.subset inter_subset_left),
      ncard_union_eq d1 ((f1.union f3).subset inter_subset_left) (f2.subset inter_subset_left)]
  have h2 := ncard_inter_eq_sum hB.finite_special hV
  have hs : ({C : ConnectedComponents X.S | (C.out : X.S) ∈ V}).Finite := toFinite _
  simp only [stabNumber]
  have h3 : ∑ᶠ C ∈ {C : ConnectedComponents X.S | (C.out : X.S) ∈ V}, (-2 * compWeight (C.out : X.S) : ℤ) = -2 * halfEuler V := (mul_finsum_mem _ _).symm
  rw [finsum_mem_add_distrib hs, ← h2, h3, h1, partEuler, partMarks, nodalEuler]
  push_cast; ring

/-- The number `2g - 2 + #(special points)` is `0` for a trivial cylinder and `≥ 1` for a stable component. -/
theorem IsBuilding.stabNumber_nonneg (hB : B.IsBuilding κ δ) {x : X.S} (h0 : B.area x = 0) : 0 ≤ B.stabNumber x ∧ (¬ B.IsTrivialCyl x → 1 ≤ B.stabNumber x) := by
  have h1 : ¬ B.IsTrivialCyl x → 1 ≤ B.stabNumber x := fun ht =>
    one_le_of_not_isUnstableFor (P := B.special) hB.finite_special fun hu => absurd h0 (hB.stable x ht hu).ne'
  refine ⟨?_, h1⟩
  by_cases ht : B.IsTrivialCyl x
  · obtain ⟨hs, z, -, z', -, hne, hsp, -⟩ := ht
    rw [stabNumber, compWeight_of_simplyConnected hs, hsp, ncard_pair hne]
    norm_num
  · exact zero_le_one.trans (h1 ht)

/-- **A part of area `0` which contains a component that is not a trivial cylinder has `-χ + #(marked points) ≥ 1`.** -/
theorem IsBuilding.one_le_of_partArea_eq_zero [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {V : Set X.S} (hV : IsClopen V) (h0 : B.partArea V = 0)
    {x : X.S} (hx : x ∈ V) (ht : ¬ B.IsTrivialCyl x) : 1 ≤ - B.partEuler V + B.partMarks V := by
  classical
  have : Finite (ConnectedComponents X.S) := finite_components
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have ha := (hB.partArea_nonneg hκ hδ hV).2 h0
  rw [hB.sum_stabNumber hV]
  set t : Finset (ConnectedComponents X.S) := Finset.univ.filter fun C => (C.out : X.S) ∈ V with ht'
  rw [show {C : ConnectedComponents X.S | (C.out : X.S) ∈ V} = (t : Set (ConnectedComponents X.S)) from by ext C; simp [ht'], finsum_mem_coe_finset]
  have hxV : ((ConnectedComponents.mk x).out : X.S) ∈ V := component_subset hV hx (out_mem_component x)
  have hxt : ¬ B.IsTrivialCyl ((ConnectedComponents.mk x).out : X.S) := fun h =>
    ht (h.of_mem ((connectedComponent_eq (out_mem_component x)) ▸ mem_connectedComponent))
  refine ((hB.stabNumber_nonneg (ha _ hxV)).2 hxt).trans ?_
  exact Finset.single_le_sum (f := fun C : ConnectedComponents X.S => B.stabNumber (C.out : X.S)) (fun C hC => (hB.stabNumber_nonneg (ha _ (Finset.mem_filter.1 hC).2)).1)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxV⟩)

theorem IsBuilding.partEuler_union (hB : B.IsBuilding κ δ) {V W : Set X.S} (h : Disjoint V W) : B.partEuler (V ∪ W) = B.partEuler V + B.partEuler W := by
  have h1 : ((B.neg ∪ B.pos) ∩ (V ∪ W)).ncard = ((B.neg ∪ B.pos) ∩ V).ncard + ((B.neg ∪ B.pos) ∩ W).ncard := by
    rw [inter_union_distrib_left]
    exact ncard_union_eq (h.mono inter_subset_right inter_subset_right) ((hB.finite_neg.union hB.finite_pos).subset inter_subset_left)
      ((hB.finite_neg.union hB.finite_pos).subset inter_subset_left)
  rw [partEuler, partEuler, partEuler, X.nodalEuler_union h, h1]
  push_cast; ring

theorem IsBuilding.partMarks_union (hB : B.IsBuilding κ δ) {V W : Set X.S} (h : Disjoint V W) : B.partMarks (V ∪ W) = B.partMarks V + B.partMarks W := by
  rw [partMarks, inter_union_distrib_left]
  exact ncard_union_eq (h.mono inter_subset_right inter_subset_right) (hB.finite_mark.subset inter_subset_left) (hB.finite_mark.subset inter_subset_left)

/-- The invariants of the lower floors are different for different interfaces. -/
theorem IsBuilding.partInv_below_ne [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {m m' : ℕ} (h : m < m') (h' : m' ≤ B.top) :
    B.partInv (B.below m) ≠ B.partInv (B.below m') := by
  intro he
  set V : Set X.S := B.below m' ∩ (B.below m)ᶜ with hV
  have hVc : IsClopen V := (hB.isClopen_below m').inter (hB.isClopen_below m).compl
  have hd : Disjoint (B.below m) V := disjoint_compl_right.mono_right inter_subset_right
  have hu : B.below m' = B.below m ∪ V := by
    ext y
    simp only [hV, below, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    omega
  obtain ⟨x, hx, ht⟩ := hB.nontrivial m' h'
  have hxV : x ∈ V := ⟨hx.le, by simp only [below, mem_compl_iff, mem_ofPred_eq]; omega⟩
  have e1 := congrArg Prod.fst he
  have e2 := congrArg (fun p => p.2.1) he
  have e3 := congrArg (fun p => p.2.2) he
  simp only [partInv] at e1 e2 e3
  rw [hu, hB.partArea_union hκ hδ (hB.isClopen_below m) hVc hd] at e1
  rw [hu, hB.partEuler_union hd] at e2
  rw [hu, hB.partMarks_union hd] at e3
  have h4 := hB.one_le_of_partArea_eq_zero hκ hδ hVc (by linarith) hxV ht
  omega

/-- **Different interfaces of a stable building have different invariants.** -/
theorem IsBuilding.cut_injective [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) : Injective fun m : Fin B.top => B.cut m := by
  intro m m' h
  have h1 : B.partInv (B.below m) = B.partInv (B.below m') := congrArg Prod.fst h
  rcases lt_trichotomy (m : ℕ) m' with h2 | h2 | h2
  · exact absurd h1 (hB.partInv_below_ne hκ hδ h2 m'.2.le)
  · exact Fin.ext h2
  · exact absurd h1.symm (hB.partInv_below_ne hκ hδ h2 m.2.le)

end BuildingData

/-! ## 2. Isomorphisms -/

/-- The integral over an open and closed set is invariant under isomorphisms (compare `surfaceIntegral_comp_iso`). -/
theorem surfaceIntegral_clopen_iso {om : Form E Q 2} {X Y : NodedSurface} (e : X.Iso Y) {v : Y.S → Q} (hY : Y.Integrable (pullOm om v)) (hX : X.Integrable (pullOm om fun y => v (e.φ y)))
    {C : Set Y.S} (hC : IsClopen C) : X.surfaceIntegral ((e.φ ⁻¹' C).indicator (pullOm om fun y => v (e.φ y))) = Y.surfaceIntegral (C.indicator (pullOm om v)) := by
  rcases isEmpty_or_nonempty X.S with hxe | hxe
  · have hye : IsEmpty Y.S := ⟨fun y => hxe.elim (e.φ.symm y)⟩
    exact (X.surfaceIntegral_of_isEmpty hxe _).trans (Y.surfaceIntegral_of_isEmpty hye _).symm
  have hye : Nonempty Y.S := hxe.map e.φ
  have hC' : IsClopen (e.φ ⁻¹' C) := hC.preimage e.φ.continuous
  have key : ∀ y : X.S, (e.φ ⁻¹' C).indicator (pullOm om fun y => v (e.φ y)) y = (C.indicator (pullOm om v) (e.φ y)).bilinearComp (e.D y) (e.D y) := fun y => by
    by_cases hy : e.φ y ∈ C
    · rw [indicator_of_mem (show y ∈ e.φ ⁻¹' C from hy), indicator_of_mem hy]
      exact pullOm_comp_iso e v y
    · rw [indicator_of_notMem (show y ∉ e.φ ⁻¹' C from hy), indicator_of_notMem hy]
      rfl
  refine PartialBihol.surfaceIntegral_eq (X := X.conn) (Y := Y.conn)
    (PartialBihol.ofDiffeo (X := X.conn) (Y := Y.conn) e.φ fun x w => congrArg (fun L : E2 →L[ℝ] E2 => L w) (e.holo x))
    (fun y a => ?_) (SurfIntegrable.indicator (X := Y.conn) (hY hye) hC) (fun y a => ?_)
    (SurfIntegrable.indicator (X := X.conn) (hX hxe) hC') (fun y _ => ?_) (fun y hy => (hy (mem_univ y)).elim)
    (K := univ) isClosed_univ (subset_univ _) fun y hy => (hy (mem_univ y)).elim
  · exact indicator_self (fun y a => pullOm_self a) _ y a
  · exact indicator_self (fun y a => pullOm_self a) _ y a
  · exact key y

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α α' : Building H k δ}

/-- The invariants of a part are invariant under isomorphisms. -/
theorem partInv_iso [T2Space Q] (f : Building.Iso α α') (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {W : Set α'.dom.S} (hW : IsClopen W) :
    α.data.partInv (f.φ.φ ⁻¹' W) = α'.data.partInv W := by
  have hi : Injective f.φ.φ := f.φ.injective
  have key : ∀ (A : Set α.dom.S), (f.φ.φ '' A ∩ W).ncard = (A ∩ f.φ.φ ⁻¹' W).ncard := fun A => by
    rw [← image_inter_preimage, ncard_image_of_injective _ hi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (surfaceIntegral_clopen_iso f.φ (α'.isBuilding.integrable hk hδ) ((α'.isBuilding.pull f.φ hk hδ).integrable hk hδ) hW)
    refine surfaceIntegral_congr α.isBuilding.finite_punct fun y hy => ?_
    have h : pullOm H.om α.data.u y = pullOm H.om (fun y => α'.data.u (f.φ.φ y)) y := by
      refine pullOm_congr ?_
      filter_upwards [α.isBuilding.finite_punct.isClosed.isOpen_compl.mem_nhds hy] with z hz using (f.comm_u z hz).symm
    by_cases hyW : f.φ.φ y ∈ W
    · exact (indicator_of_mem (show y ∈ f.φ.φ ⁻¹' W from hyW) _).trans (h.trans (indicator_of_mem (show y ∈ f.φ.φ ⁻¹' W from hyW) _).symm)
    · exact (indicator_of_notMem (show y ∉ f.φ.φ ⁻¹' W from hyW) _).trans (indicator_of_notMem (show y ∉ f.φ.φ ⁻¹' W from hyW) _).symm
  · change α.dom.nodalEuler _ - _ = α'.dom.nodalEuler _ - _
    rw [nodalEuler_iso f.φ hW, ← f.neg, ← f.pos, ← image_union, key]
  · change (α.data.mark ∩ _).ncard = (α'.data.mark ∩ _).ncard
    rw [← f.mark, key]

/-- **The invariants of the floors below and above an interface are invariant under isomorphisms.** -/
theorem cut_iso [T2Space Q] (f : Building.Iso α α') (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (m : ℕ) : α'.data.cut m = α.data.cut m := by
  have h : f.φ.φ ⁻¹' α'.data.below m = α.data.below m := by
    ext x
    simp only [BuildingData.below, mem_preimage, mem_ofPred_eq, f.floor]
  have hW := α'.isBuilding.isClopen_below m
  rw [BuildingData.cut, BuildingData.cut, ← h, partInv_iso f hk hδ hW, ← preimage_compl, partInv_iso f hk hδ hW.compl]

end Building

/-! ## 3. The glued buildings of a chart -/

namespace ChartData

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-- The invariants of a part `W'` of `Ψ(p)` are those of the part `W` of the building at the centre from which it is glued. -/
theorem partInv_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) {W : Set (NodedSurface.sigma X.Y).S} (hW : IsClopen W)
    {W' : Set (glued p hp).dom.S} (hW' : IsClopen W') (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), pr p y ∈ W' ↔ y ∈ W)
    (hn : ∀ z z', s(z, z') ∈ (NodedSurface.sigma X.Y).nodes → (gluePar p.1).at' z ≠ 0 → (z ∈ W ↔ z' ∈ W)) : (glued p hp).data.partInv W' = X.B.partInv W := by
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi := MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)
  have key : ∀ A : Set (NodedSurface.sigma X.Y).S, A ⊆ X.B.neg ∪ X.B.mark ∪ X.B.pos → (pr p '' A ∩ W').ncard = (A ∩ W).ncard := fun A hA => by
    have h1 : pr p '' A ∩ W' = pr p '' (A ∩ W) := by
      ext ζ
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h2⟩
        exact ⟨y, ⟨hy, (h y (MultiDisks.core_subset_dom (hc (hA hy)))).1 h2⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h2⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (h y (MultiDisks.core_subset_dom (hc (hA hy)))).2 h2⟩
    rw [h1]
    exact (hi.mono fun y hy => hc (hA hy.1)).ncard_image
  refine Prod.ext (ha W' W hW' hW h) (Prod.ext ?_ ?_)
  · change nodalEuler _ W' - (((pr p '' X.B.neg) ∪ (pr p '' X.B.pos)) ∩ W').ncard = _
    rw [← image_union, key _ (union_subset (fun y hy => Or.inl (Or.inl hy)) fun y hy => Or.inr hy)]
    exact congrArg (· - (((X.B.neg ∪ X.B.pos) ∩ W).ncard : ℤ)) (nodalEuler_glued (X.𝓕.agrees_parO p) hW hW' h hn)
  · exact key _ fun y hy => Or.inl (Or.inr hy)

/-- **The invariants at an interface which is not glued.** If `r_m = 0`, then the interface of `Ψ(p)` which arises from the interface `m` of the building at the centre has the same invariants. -/
theorem cut_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) {m : Fin X.B.top} (hm : p.1.1 m = 0) :
    (glued p hp).data.cut (floorIndex p.1.1 m) = X.B.cut m := by
  have hS := isShape_withAngles X.𝓕.𝔅 (hB := X.hB) p.1.2.2
  have hA := admissible_withAngles (𝔅 := X.𝓕.𝔅) (mem_glueDom hp)
  have h1 : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), (glued p hp).data.floor (pr p y) = floorIndex p.1.1 (X.B.floor y) := fun y hy =>
    hS.glue_floor (X.𝓕.agrees_parO p) hA hy
  have h2 : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), pr p y ∈ (glued p hp).data.below (floorIndex p.1.1 m) ↔ y ∈ X.B.below m := fun y hy => by
    change (glued p hp).data.floor (pr p y) ≤ _ ↔ X.B.floor y ≤ m
    rw [h1 y hy]
    refine ⟨fun h => ?_, fun h => floorIndex_mono _ h⟩
    by_contra h3
    have h4 := floorIndex_mono p.1.1 (show (m : ℕ) + 1 ≤ X.B.floor y by omega)
    rw [floorIndex_succ_of_eq hm] at h4
    omega
  have h3 : ∀ z z', s(z, z') ∈ (NodedSurface.sigma X.Y).nodes → (gluePar p.1).at' z ≠ 0 → (z ∈ X.B.below m ↔ z' ∈ X.B.below m) := fun z z' h h0 => by
    have hz : ∀ w w', X.B.IsIface w w' → (gluePar p.1).at' w ≠ 0 → (w ∈ X.B.below m ↔ w' ∈ X.B.below m) := fun w w' hw h4 => by
      have h5 : X.B.floor w ≠ m := fun h5 => h4 ((hA.iface w w' hw m h5.symm).2 hm)
      have h6 := hw.2
      simp only [BuildingData.below, mem_ofPred_eq]
      omega
    rcases X.hB.floor_node z z' h with h4 | h4 | h4
    · simp only [BuildingData.below, mem_ofPred_eq, h4]
    · exact hz z z' h4 h0
    · exact (hz z' z h4 (by rwa [← (gluePar p.1).at_eq_of_mem_nodes h])).symm
  have hW := X.hB.isClopen_below m
  have hW' := (glued p hp).isBuilding.isClopen_below (floorIndex p.1.1 m)
  exact Prod.ext (partInv_glued hp ha hW hW' h2 h3)
    (partInv_glued hp ha hW.compl hW'.compl (fun y hy => not_congr (h2 y hy)) fun z z' h h0 => not_congr (h3 z z' h h0))

variable (X) in
/-- **`O` contains points with `r_m = 0` and `r_l > 0` for `l ≠ m`**, arbitrarily close to the centre. -/
theorem exists_zero_mem (m : Fin X.B.top) {W : Set (X.Sp 0)} (hW : W ∈ 𝓝 X.center) : ∃ p ∈ X.O, p ∈ W ∧ p.1.1 m = 0 ∧ ∀ l ≠ m, 0 < p.1.1 l := by
  classical
  let ρ := X.retr
  have h1 : X.center ∈ ρ.U := ρ.retract_subset X.center_mem
  have h2 : ρ X.center = X.center := ρ.apply_eq_self_of_mem_retract X.center_mem
  have h3 : ∀ᶠ p in 𝓝[ρ.U] X.center, ρ p ∈ W := (ρ.isScSmooth.isSc1.isSc0.continuousOn_base _ h1).eventually (by rw [h2]; exact hW)
  obtain ⟨V, hV, h4⟩ := ρ.relOpen.relOpen
  let r : ℝ → Fin X.B.top → ℝ := fun s l => if l = m then 0 else s
  have hr : Continuous r := continuous_pi fun l => by
    by_cases h : l = m
    · simp only [r, if_pos h, continuous_const]
    · simp only [r, if_neg h]; exact continuous_id
  have hr0 : r 0 = 0 := funext fun l => by by_cases h : l = m <;> simp [r, h]
  have hc : Continuous fun s : ℝ => (((r s, 0, X.v₀), 0) : X.Sp 0) := (hr.prodMk continuous_const).prodMk continuous_const
  have h5 : ∀ᶠ p in 𝓝 X.center, (∀ m, 0 ≤ p.1.1 m) → p ∈ ρ.U ∧ ρ p ∈ W := by
    filter_upwards [eventually_nhdsWithin_iff.1 h3, hV.mem_nhds (h4 ▸ h1 : X.center ∈ V ∩ _).1] with p a1 a2 a3
    have a4 : p ∈ ρ.U := h4.symm ▸ ⟨a2, a3⟩
    exact ⟨a4, a1 a4⟩
  have h6 : Tendsto (fun s : ℝ => (((r s, 0, X.v₀), 0) : X.Sp 0)) (𝓝 0) (𝓝 X.center) := by
    have := hc.tendsto 0
    rw [hr0] at this
    exact this
  obtain ⟨s, h7, hs⟩ := (((h6.eventually h5).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hs' : (0 : ℝ) < s := hs
  obtain ⟨h8, h9⟩ := h7 fun l => by by_cases h : l = m <;> simp [r, h, hs'.le]
  have h10 : (ρ (((r s, 0, X.v₀), 0) : X.Sp 0)).1.1 = r s := rfl
  exact ⟨_, ρ.apply_mem_retract h8, h9, by rw [h10]; exact if_pos rfl, fun l hl => by rw [h10]; exact hs'.trans_eq (if_neg hl).symm⟩

end ChartData

end SFT
