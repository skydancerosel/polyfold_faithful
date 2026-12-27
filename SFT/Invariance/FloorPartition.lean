import SFT.Invariance.MarkedValue
import SFT.Invariance.MarkedBlock
import SFT.Perturbation.ProductPositionFaceExists
import SFT.Perturbation.JoinedBuildings
import SFT.Perturbation.DecompositionValue
import SFT.Hamiltonian.BoundaryAt

/-!
# The partition into whole floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

For a face of a space of solutions with two floors the floors are shifted separately, and each floor is one factor, also if it is not connected. This is described by the partition with one part for each floor.

* **`Building.floorPartition α`**: the part `i` consists of the components of the floor `i` which are not trivial cylinders. It is a definition and not an instance: where no partition is named, the connected pieces are meant.
* `Building.carriesParts_floor`, `Building.invariantParts_floor`: isomorphisms carry its parts to parts.
* `Building.exists_pieces_floorBlock`: the connected pieces of the floor `i` as a building are the connected pieces of `α` on this floor, with the same restrictions of forms.
* `blockWeight`: the function `Λ₀` below the floor `s`, `Λ` on this floor, `Λ₁` above it. **`isProductAt_floor`**: the product formula with a block and the product formulas for the other floors give the product formula for the partition into floors.
* **`FaceSetup.exists_floorPart`**: for the buildings near the centre of a chart with the same interfaces the images of the floors are the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

/-! ## 1. The partition -/

/-- **The partition into whole floors**: the part `i` consists of the components of the floor `i` which are not trivial cylinders. It is not an instance. -/
@[reducible] def floorPartition (α : Building H 3 (δ.δ 0).δ) : α.Partition where
  idx := Fin (α.data.top + 1)
  base i := (α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)).choose
  set i := α.floorPart i
  base_mem i := (α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)).choose_spec
  isPart i := by
    rw [(α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)).choose_spec.1]
    exact α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)
  disjoint h := disjoint_left.2 fun _ hx hx' => h (Fin.ext (hx.1.symm.trans hx'.1))
  not_cyl hx := hx.2
  exists_mem {x} hx := ⟨⟨α.data.floor x, Nat.lt_succ_iff.2 (α.isBuilding.floor_le x)⟩, rfl, hx⟩

variable {α β γ : Building H 3 (δ.δ 0).δ}

/-- The floor of the part `i` is `i`. -/
theorem floor_base_floor (i : Fin (α.data.top + 1)) : α.data.floor (α.floorPartition.base i) = i.1 := (α.isBuilding.nontrivial i (Nat.lt_succ_iff.1 i.2)).choose_spec.1

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **Isomorphisms carry floors to floors.** -/
theorem carriesParts_floor (f : Iso α β) : @Iso.CarriesParts _ _ _ _ _ _ _ _ _ _ _ _ _ _ α.floorPartition β.floorPartition f := fun (i : Fin (α.data.top + 1)) =>
  ⟨⟨i.1, i.2.trans_le (Nat.succ_le_succ f.top_le)⟩, fun y => by
    change (β.data.floor (f.φ.φ y) = _ ∧ ¬ β.data.IsTrivialCyl (f.φ.φ y)) ↔ (α.data.floor y = _ ∧ ¬ α.data.IsTrivialCyl y)
    rw [f.floor, isTrivialCyl_iso f]⟩

theorem invariantParts_floor (α : Building H 3 (δ.δ 0).δ) : @InvariantParts _ _ _ _ _ _ _ _ _ _ _ _ α α.floorPartition :=
  @InvariantParts.mk _ _ _ _ _ _ _ _ _ _ _ _ α α.floorPartition fun f => carriesParts_floor f

/-! ## 2. The pieces of a floor -/

/-- Forms on isomorphic buildings which correspond to each other have the same class. -/
theorem formClass_eq_of_eval (f : Iso α β) {e : α.Forms} {e' : β.Forms} (h : ∀ y v, e'.eval (f.φ.φ y) (f.φ.D y v) = e.eval y v) : formClass α e = formClass β e' := by
  rw [← formClass_iso f]
  congr 1
  refine Building.Forms.ext_eval fun x v => ?_
  obtain ⟨y, rfl⟩ := f.φ.surjective x
  rw [← f.φ.D_apply_symm y v, h]
  exact f.act_apply_φ _ y _

/-- **The connected pieces of the floor `i` are the connected pieces of `α` on this floor**, with the same restrictions of forms. -/
theorem exists_pieces_floorBlock {i : ℕ} (hi : i ≤ α.data.top) : ∃ φ : (α.floorBlock hi).floorPieces → α.floorPieces, Injective φ ∧ (∀ p, (∃ q, φ q = p) ↔ pieceFloor p = i) ∧
    ∀ q, buildingClass δ ((α.floorBlock hi).piece q) = buildingClass δ (α.piece (φ q)) ∧ ∀ e : α.Forms, formClass ((α.floorBlock hi).piece q) ((α.floorBlock hi).resForm q (resPart (α.isPart_floorPart hi) e)) = formClass (α.piece (φ q)) (α.resForm (φ q) e) := by
  set w := α.floorBlock hi
  have hA := agree_part (α.isPart_floorPart hi)
  have ht : w.data.top = 0 := top_floorBlock hi
  have hr : ∀ q : w.floorPieces, range (w.pieceIncl q) = pieceSet q := fun q => w.dom.range_incl _
  have h0 : ∀ q : w.floorPieces, BuildingData.Agree (fun y => partIncl (α.isPart_floorPart hi) (w.pieceIncl q y)) (w.piece q).data α.data i := fun q => by
    have h2 : pieceFloor q = 0 := Nat.le_zero.1 ((w.isBuilding.floor_le (pieceBase q)).trans ht.le)
    have h3 := hA.comp (w.agree_piece q)
    rwa [h2, zero_add] at h3
  have h1 : ∀ q : w.floorPieces, ∃ p : α.floorPieces, pieceFloor p = i ∧ pieceSet p = range fun y => partIncl (α.isPart_floorPart hi) (w.pieceIncl q y) := fun q => by
    obtain ⟨p, h4, h5, -⟩ := exists_piece_of_agree (h0 q) (top_pieceBuilding _ _ q) (isConn_iff.1 (cls_pieceBuilding_isConn q)) le_rfl (δ.δ 0).pos
    exact ⟨p, h4, h5⟩
  choose φ h2 h3 using h1
  have huniq : ∀ {β : Building H 3 (δ.δ 0).δ} {p q : β.floorPieces} {x : β.dom.S}, x ∈ pieceSet p → x ∈ pieceSet q → p = q := fun {β p q x} hp hq => by
    by_contra h
    exact disjoint_left.1 (pieceSet_disjoint h) hp hq
  refine ⟨φ, fun q q' hqq => ?_, fun p => ⟨fun ⟨q, hq⟩ => hq ▸ h2 q, fun hp => ?_⟩, fun q => ?_⟩
  · have h5 := pieceBase_mem_pieceSet q
    obtain ⟨y, hy⟩ := (hr q).symm.subset h5
    have h6 : partIncl (α.isPart_floorPart hi) (pieceBase q) ∈ pieceSet (φ q') := by
      rw [← hqq, h3]; exact ⟨y, congrArg _ hy⟩
    rw [h3] at h6
    obtain ⟨y', hy'⟩ := h6
    refine huniq h5 ?_
    rw [← hA.emb.injective hy', ← hr]; exact ⟨y', rfl⟩
  · have h5 := pieceBase_mem_pieceSet p
    have h7 : pieceBase p ∈ α.floorPart i := ⟨hp, pieceBase_not p⟩
    obtain ⟨y, hy⟩ : pieceBase p ∈ range (partIncl (α.isPart_floorPart hi)) := (α.dom.range_incl _).symm.subset h7
    obtain ⟨q, hq⟩ := exists_pieceSet (not_isTrivialCyl_floorBlock hi y)
    refine ⟨q, huniq (x := pieceBase p) ?_ h5⟩
    obtain ⟨z, hz⟩ := (hr q).symm.subset hq
    rw [h3]; exact ⟨z, (congrArg _ hz).trans hy⟩
  · have h4 : BuildingData.Agree (α.pieceIncl (φ q)) (α.piece (φ q)).data α.data i := h2 q ▸ α.agree_piece (φ q)
    have h5 : range (α.pieceIncl (φ q)) = pieceSet (φ q) := α.dom.range_incl _
    have h6 : (fun y => (Iso.refl α).φ.φ (partIncl (α.isPart_floorPart hi) (w.pieceIncl q y))) '' univ = range (α.pieceIncl (φ q)) := by rw [image_univ, h5, h3]; rfl
    let g : Iso (w.piece q) (α.piece (φ q)) := isoOfAgree (h0 q) h4 (Iso.refl α) h6
    have hg : ∀ y, α.pieceIncl (φ q) (g.φ.φ y) = partIncl (α.isPart_floorPart hi) (w.pieceIncl q y) := isoOfAgree_apply (h0 q) h4 (Iso.refl α) h6
    refine ⟨buildingClass_eq.2 ⟨g⟩, fun e => formClass_eq_of_eval g fun y v => ?_⟩
    have hD : g.φ.D y v = v := by
      have a1 := tm_comp (X := (w.piece q).dom) (Y := (α.piece (φ q)).dom) (Z := α.dom) (g := α.pieceIncl (φ q)) (f := g.φ.φ) (x := y) ((α.agree_piece (φ q)).emb.mdiff _) (g.φ.φ.contMDiff.mdifferentiableAt (by simp)) v
      have a2 := tm_comp (X := (w.piece q).dom) (Y := w.dom) (Z := α.dom) (g := partIncl (α.isPart_floorPart hi)) (f := w.pieceIncl q) (x := y) (hA.emb.mdiff _) ((w.agree_piece q).emb.mdiff _) v
      have a3 : (fun y => α.pieceIncl (φ q) (g.φ.φ y)) = fun y => partIncl (α.isPart_floorPart hi) (w.pieceIncl q y) := funext hg
      have a4 : tm (α.piece (φ q)).dom α.dom (α.pieceIncl (φ q)) (g.φ.φ y) (g.φ.D y v) = g.φ.D y v := congrArg (fun L : E2 →L[ℝ] E2 => L (g.φ.D y v)) (NodedSurface.tm_incl α.dom (isPart_pieceSet (φ q)).clopen (g.φ.φ y))
      have a5 : tm (w.piece q).dom w.dom (w.pieceIncl q) y v = v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl w.dom (isPart_pieceSet q).clopen y)
      have a6 : tm w.dom α.dom (partIncl (α.isPart_floorPart hi)) (w.pieceIncl q y) v = v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom (α.isPart_floorPart hi).clopen (w.pieceIncl q y))
      rw [a3] at a1
      rw [a5, a6] at a2
      exact a4.symm.trans (a1.symm.trans a2)
    rw [resForm_eval, resForm_eval, resPart_eval, hD]
    exact congrArg (fun z => e.eval z v) (hg y)

/-- A part does not depend on how its floors are written. -/
theorem formClass_part_congr {W : Set α.dom.S} {l h l' h' : ℕ} (hl : l = l') (hh : h = h') (hp : α.data.IsPart W l h) (hp' : α.data.IsPart W l' h') (e : α.Forms) :
    buildingClass δ (part hp) = buildingClass δ (part hp') ∧ formClass (part hp) (resPart hp e) = formClass (part hp') (resPart hp' e) := by
  subst hl hh
  exact ⟨rfl, rfl⟩

end Building

/-! ## 3. The product formula -/

section Product

open Building

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- The function on the floor `i`: `Λ₀` below the floor `s`, `Λ₁` above it, and `Λ` on the floor `s`. -/
def blockWeight (Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0) (s i : ℕ) : FormSpace δ → ℚ≥0 := if i = s then Λ else if i < s then Λ₀ else Λ₁

variable {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

theorem blockWeight_self (s : ℕ) : blockWeight Λ₀ Λ₁ Λ s s = Λ := if_pos rfl

theorem blockWeight_lt {s i : ℕ} (h : i < s) : blockWeight Λ₀ Λ₁ Λ s i = Λ₀ := (if_neg h.ne).trans (if_pos h)

theorem blockWeight_gt {s i : ℕ} (h : s < i) : blockWeight Λ₀ Λ₁ Λ s i = Λ₁ := (if_neg h.ne').trans (if_neg h.not_gt)

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The product formula for the floors.** If the product formula with a block holds at `(α, e)`, and the product formula for the connected pieces holds for each of the other floors as a building of height one, then the value is the product over the floors: `Λ` for the floor of the marked points, `Λ₀` for the floors below it and `Λ₁` for the floors above it. -/
theorem isProductAt_floor {x : ℚ≥0} {e : α.Forms} (h : IsBlockProductAt x Λ₀ Λ₁ Λ e)
    (hfl : ∀ i (hi : i ≤ α.data.top), i ≠ α.sphereFloor → ∀ e' : (α.floorBlock hi).Forms, IsProductAt (blockWeight Λ₀ Λ₁ Λ α.sphereFloor i (formClass (α.floorBlock hi) e')) (fun _ => blockWeight Λ₀ Λ₁ Λ α.sphereFloor i) e') :
    @IsProductAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ α α.floorPartition x (fun i : Fin (α.data.top + 1) => blockWeight Λ₀ Λ₁ Λ α.sphereFloor i.1) e := by
  classical
  let W := blockWeight Λ₀ Λ₁ Λ α.sphereFloor
  let g : α.floorPieces → ℚ≥0 := fun p => W (pieceFloor p) (formClass (α.piece p) (α.resForm p e))
  let G : Fin (α.data.top + 1) → ℚ≥0 := fun i => W i (formClass (α.floorBlock (Nat.lt_succ_iff.1 i.2)) (resPart (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e))
  let s : Fin (α.data.top + 1) := ⟨α.sphereFloor, Nat.lt_succ_iff.2 α.sphereFloor_le⟩
  have hG : ∀ i, i ≠ s → G i = ∏ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p = i), g p := fun i hi => by
    have h1 := hfl i (Nat.lt_succ_iff.1 i.2) (fun h => hi (Fin.ext h)) (resPart (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e)
    have hvan : VanishesOnCyl (resPart (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e) := fun y hy => absurd hy (not_isTrivialCyl_floorBlock (Nat.lt_succ_iff.1 i.2) y)
    rw [IsProductAt, if_pos hvan] at h1
    obtain ⟨φ, h2, h3, h4⟩ := α.exists_pieces_floorBlock (Nat.lt_succ_iff.1 i.2)
    refine h1.trans ?_
    refine Finset.prod_bij (fun q _ => φ q) (fun q _ => ?_) (fun q _ q' _ hq => h2 hq) (fun p hp => ?_) fun q _ => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h3 _).1 ⟨q, rfl⟩⟩
    · obtain ⟨q, hq⟩ := (h3 p).2 (Finset.mem_filter.1 hp).2
      exact ⟨q, Finset.mem_univ _, hq⟩
    · rw [(h4 q).2 e]
      change _ = W (pieceFloor (φ q)) _
      rw [(h3 (φ q)).1 ⟨q, rfl⟩]
  have key : ∏ i, G i = Λ (formClass α.block (α.resBlock e)) * (∏ p : {p : α.floorPieces // pieceFloor p < α.sphereFloor}, Λ₀ (formClass (α.piece p.1) (α.resForm p.1 e))) *
        ∏ p : {p : α.floorPieces // α.sphereFloor < pieceFloor p}, Λ₁ (formClass (α.piece p.1) (α.resForm p.1 e)) := by
    have h1 : (∏ p : {p : α.floorPieces // pieceFloor p < α.sphereFloor}, Λ₀ (formClass (α.piece p.1) (α.resForm p.1 e))) = ∏ p ∈ Finset.univ.filter (fun p : α.floorPieces => pieceFloor p < α.sphereFloor), g p :=
      (Finset.prod_congr rfl fun p _ => (congrFun (blockWeight_lt p.2) _).symm).trans (Finset.prod_subtype _ (fun p => by simp) g).symm
    have h2 : (∏ p : {p : α.floorPieces // α.sphereFloor < pieceFloor p}, Λ₁ (formClass (α.piece p.1) (α.resForm p.1 e))) = ∏ p ∈ Finset.univ.filter (fun p : α.floorPieces => α.sphereFloor < pieceFloor p), g p :=
      (Finset.prod_congr rfl fun p _ => (congrFun (blockWeight_gt p.2) _).symm).trans (Finset.prod_subtype _ (fun p => by simp) g).symm
    have h3 : G s = Λ (formClass α.block (α.resBlock e)) := congrFun (blockWeight_self α.sphereFloor) _
    rw [h1, h2, mul_assoc, ← Finset.prod_union (Finset.disjoint_filter.2 fun p _ h4 h5 => h4.not_gt h5), ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), h3]
    congr 1
    rw [Finset.prod_congr rfl fun i hi => hG i (Finset.ne_of_mem_erase hi)]
    have h4 : ∀ p : α.floorPieces, pieceFloor p < α.data.top + 1 := fun p => Nat.lt_succ_iff.2 (α.isBuilding.floor_le _)
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ.filter (fun p : α.floorPieces => pieceFloor p < α.sphereFloor) ∪ Finset.univ.filter (fun p : α.floorPieces => α.sphereFloor < pieceFloor p)) (t := Finset.univ.erase s) (g := fun p => (⟨pieceFloor p, h4 p⟩ : Fin (α.data.top + 1)))]
    · refine Finset.prod_congr rfl fun i hi => Finset.prod_congr ?_ fun _ _ => rfl
      have h5 : (i : ℕ) ≠ α.sphereFloor := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
      have h5 : pieceFloor p = α.sphereFloor := congrArg Fin.val h
      omega
  unfold IsBlockProductAt at h
  unfold IsProductAt
  rw [h, ← key]
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun i _ => ?_) rfl
  exact congrArg (W i) (formClass_part_congr (floor_base_floor i) (floor_base_floor i) (α.floorPartition.isPart i) (α.isPart_floorPart (Nat.lt_succ_iff.1 i.2)) e).2.symm

end Product

/-! ## 4. The floors near the centre of a chart -/

section Near

open ChartData Building StrongPolyfoldBundle

variable [CompactSpace Q] [HasProperEmbedding E Q] {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type}

namespace FaceSetup

variable (F : FaceSetup a x 𝒥) {p : F.X.Sp 0} (hp : p ∈ F.X.O) (hr : ∀ m, p.1.1 m = 0)

include hr in
/-- For `r = 0` the floors do not change. -/
theorem floor_pr {y : (NodedSurface.sigma F.Y).S} (hy : y ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1)) : (F.X.glued p hp).data.floor (ChartData.pr (X := F.X) p y) = F.B.floor y := by
  have h1 : (F.X.glued p hp).data.floor (ChartData.pr (X := F.X) p y) = floorIndex p.1.1 (F.B.floor y) := glueBuilding_floor _ (ChartData.mem_glueDom hp) hy
  have h2 : p.1.1 = 0 := funext hr
  rw [h2] at h1
  exact h1.trans (floorIndex_const_zero (F.hB.floor_le y))

include hr in
/-- **The floors near the centre.** Let the parts of the system be the floors of the building at the centre. Then their images in a building near the centre with `r = 0` are the floors of this building. -/
theorem exists_floorPart (e : 𝒥 → (bld F.hB).floorPartition.idx) (he : ∀ b, range (F.𝔓.e b) = (bld F.hB).floorPartition.set (e b)) (ha : SameAreas (F.D.𝓕.agrees_parO p) H F.B.u (F.X.glued p hp).data.u) (b : 𝒥) :
    ∃ c : (F.X.glued p hp).floorPartition.idx, (F.X.glued p hp).floorPartition.set c = ChartData.pr (X := F.X) p '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1)) := by
  have ht : (F.X.glued p hp).data.top = F.B.top := by
    have h1 : (F.X.glued p hp).data.top = floorIndex p.1.1 F.B.top := rfl
    have h2 : p.1.1 = 0 := funext hr
    rw [h2] at h1
    exact h1.trans (floorIndex_const_zero le_rfl)
  let i : Fin (F.B.top + 1) := e b
  refine ⟨(⟨i, by rw [ht]; exact i.2⟩ : Fin ((F.X.glued p hp).data.top + 1)), ?_⟩
  refine Eq.trans ?_ (congrArg (fun A => ChartData.pr (X := F.X) p '' (A ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1))) (he b)).symm
  ext ζ
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep (F.D.𝓕.agrees_parO p) ζ
    exact ⟨y, ⟨⟨(F.floor_pr hp hr hy).symm.trans h1, fun h3 => h2 (ChartData.trivial_pr (X := F.X) hp ha hr h3)⟩, hy⟩, rfl⟩
  · rintro ⟨y, ⟨⟨h1, h2⟩, hy⟩, rfl⟩
    exact ⟨(F.floor_pr hp hr hy).trans h1, fun h3 => h2 (ChartData.trivial_of_pr (X := F.X) hp ha hy h3)⟩

end FaceSetup

end Near

end SFT
