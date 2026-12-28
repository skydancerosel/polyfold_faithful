import SFT.Perturbation.ProductPositionTrivAt
import SFT.Building.StandardCylinders
import SFT.Invariance.MarkedPart

/-!
# Compatible charts at a building and at unions of its components

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9.2, 9.3 and 11.2, §18.3.

Let the pieces of a building `B` with one floor form a system `𝔓` (`PieceSystem`). A *union* is a building with one floor which is embedded in `B`, and whose image is a union of pieces. Two unions may have pieces in common.

* `PreChart.IsRelInv`: the anchors, the additional points and the types of the data at `B` are invariant under `PieceSystem.Rel`; `PieceSystem.exists_relInv`: such data exist.
* `PieceSystem.Union`: the unions of pieces; `PieceSystem.Union.isAdapted`: data which are invariant under `Rel` are adapted to every union, if the pieces are connected.
* **`PieceSystem.exists_unionParts`**: for a finite family of unions there are data for a chart at `B` together with data at all unions which are their restrictions (`PreChart.Part`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

variable [T2Space Q] {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type}

/-! ## 1. Invariant data -/

/-- **The anchors, the points and the types are invariant under `Rel`**, and there are anchors on every piece. -/
structure PreChart.IsRelInv {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} (D : PreChart δ B hB L R) (𝔓 : PieceSystem hB 𝒥) : Prop where
  anchor : ∀ b, ∃ y, 𝔓.e b y ∈ D.A.Υ (𝔓.i b)
  inv_anchor : ∀ x y, 𝔓.Rel x y → ∀ i j : Fin (B.top + 1), x ∈ D.A.Υ i → B.floor y = j → y ∈ D.A.Υ j
  inv_pts : ∀ x y, 𝔓.Rel x y → x ∈ D.P → y ∈ D.P
  inv_type : ∀ x y, 𝔓.Rel x y → D.K.type y = D.K.type x

namespace PieceSystem

variable (𝔓 : PieceSystem hB 𝒥)

/-- **Data which are invariant under `Rel` exist**, with a natural family and small discs. The data are those of `PieceSystem.exists_adapted`. -/
theorem exists_relInv [CompactSpace Q] [Finite 𝒥] {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ), D.𝓕.IsNat ρ ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (D.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      D.IsRelInv 𝔓 := by
  classical
  obtain ⟨N, L, hL⟩ := exists_baseLoops_orbit hB
  obtain ⟨R⟩ := nonempty_targetProj L
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  -- anchors
  have h1 : ∀ b, ∃ y, y ∉ (𝔓.C b).special := fun b => by
    obtain ⟨y₀, -⟩ := (𝔓.hC b).nontrivial 0 (Nat.zero_le _)
    have := (NodedSurface.sigma (𝔓.Y' b)).neBot_nhdsNE y₀
    exact ((infinite_of_mem_nhds y₀ univ_mem).sdiff (𝔓.hC b).finite_special).nonempty.imp fun y hy => hy.2
  choose y₀ hy₀ using h1
  have hf : ∀ i : Fin (B.top + 1), {x | B.floor x = i ∧ ∃ b, 𝔓.Rel (𝔓.e b (y₀ b)) x}.Finite := fun i =>
    (finite_iUnion fun b => 𝔓.finite_rel (𝔓.e b (y₀ b))).subset fun x hx => mem_iUnion.2 hx.2
  have hAs : ∀ {x b}, 𝔓.Rel (𝔓.e b (y₀ b)) x → ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun {x b} h =>
    ⟨fun h2 => (𝔓.not_cyl b (y₀ b)).2 ((𝔓.isTrivialCyl_iff h).1 h2), fun h2 => hy₀ b (((𝔓.hR b).special _).1 ((𝔓.special_iff h).1 h2))⟩
  let A : Anchors B :=
    { Υ := fun i => (hf i).toFinset
      nonempty := fun i => by
        obtain ⟨x, hx, hnt⟩ := hB.nontrivial i (Nat.lt_succ_iff.1 i.2)
        obtain ⟨b, y, rfl⟩ := 𝔓.cover x hnt
        exact ⟨𝔓.e b (y₀ b), (hf i).mem_toFinset.2 ⟨(𝔓.floor b _).trans ((𝔓.floor b y).symm.trans hx), b, 𝔓.rel_refl _⟩⟩
      floor := fun i x hx => ((hf i).mem_toFinset.1 hx).1
      off := fun i x hx h => (hAs ((hf i).mem_toFinset.1 hx).2.choose_spec).2 (BuildingData.punct_subset_special h) }
  have hAm : ∀ i x, x ∈ A.Υ i ↔ B.floor x = i ∧ ∃ b, 𝔓.Rel (𝔓.e b (y₀ b)) x := fun i x => (hf i).mem_toFinset
  have hA2 : ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special := fun i x hx => hAs ((hAm i x).1 hx).2.choose_spec
  have hAr : ∀ {x y}, 𝔓.Rel x y → (∃ i, x ∈ A.Υ i) → ∃ i, y ∈ A.Υ i := fun {x y} h ⟨i, hi⟩ => by
    obtain ⟨-, b, hb⟩ := (hAm i x).1 hi
    exact ⟨⟨B.floor y, Nat.lt_succ_of_le (hB.floor_le y)⟩, (hAm _ _).2 ⟨rfl, b, 𝔓.rel_trans hb h⟩⟩
  -- points
  obtain ⟨P₀, hP₀, hst⟩ := hB.exists_stabilizing le_rfl (δ.δ 0).pos (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  have hs₀ : ∀ z ∈ P₀, z ∉ B.special := fun z hz => (hP₀ z hz).2.elim (fun h => h.not_special) fun h => h.not_special
  have hPf : {x | ∃ z ∈ P₀, 𝔓.Rel z x}.Finite := (P₀.finite_toSet.biUnion fun z _ => 𝔓.finite_rel z).subset fun x ⟨z, hz, h⟩ => mem_iUnion₂.2 ⟨z, hz, h⟩
  let P : Finset (NodedSurface.sigma Y).S := hPf.toFinset
  have hPm : ∀ x, x ∈ P ↔ ∃ z ∈ P₀, 𝔓.Rel z x := fun x => hPf.mem_toFinset
  have hPr : ∀ {x y}, 𝔓.Rel x y → x ∈ P → y ∈ P := fun {x y} h hx => by
    obtain ⟨z, hz, h2⟩ := (hPm x).1 hx
    exact (hPm y).2 ⟨z, hz, 𝔓.rel_trans h2 h⟩
  have hsub : (P₀ : Set (NodedSurface.sigma Y).S) ⊆ P := fun z hz => (hPm z).2 ⟨z, hz, 𝔓.rel_refl z⟩
  have hPs : ∀ z ∈ P, z ∉ B.special := fun z hz h => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact hs₀ w hw ((𝔓.special_iff h2).1 h)
  have hPA : ∀ z ∈ P, ∀ i, z ∉ A.Υ i := fun z hz i h => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    exact (hP₀ w hw).1 (mem_iUnion.2 (hAr (𝔓.rel_symm h2) ⟨i, h⟩))
  -- types
  obtain ⟨x₀, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty (ConstraintType (E := E) L.emb R.toFun) := nonempty_constraintType H (B.u x₀) hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range
  obtain ⟨type, ht1, ht2⟩ := 𝔓.exists_types A (φ := L.emb) (ℛ := R.toFun)
  have hD : ∀ z ∈ P₀, ∃ D : ConstraintType (E := E) L.emb R.toFun, ConstraintAt A hB D z := fun z hz => by
    rcases (hP₀ z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range T
      exact ⟨.ofFirst T C, hT, fun _ => ⟨h.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ R.smooth R.isOpen_nhd R.range_subset R.apply_emb R.mem_range T
      exact ⟨.ofSecond T C (B.a z - anchorMean A (flo hB z) (flo hB z).2), hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]),
        fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩
  have hat : ∀ z ∈ P, ConstraintAt A hB (type z) z := fun z hz => by
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    rw [ht1 w z h2]
    exact 𝔓.constraintAt h2 (fun h => hs₀ w hw (BuildingData.punct_subset_special h)) (ht2 w (hs₀ w hw) (hD w hw))
  -- the family
  have hst' : ∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ (P : Set (NodedSurface.sigma Y).S)) x := fun x hx =>
    hst x (hx.anti (union_subset_union_right _ hsub) (hB.finite_special.union P.finite_toSet))
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) hst'
  obtain ⟨𝓕, ρ, hsp, hsm⟩ := exists_nat_buildingFamily hB P.finite_toSet (disjoint_left.2 fun z hz => hPs z hz) h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  have hinv : ∀ (f : Building.Iso (bld hB) (bld hB)) (S : Set (NodedSurface.sigma Y).S), S.Finite → (∀ y ∈ S, f.φ.φ y ∈ S) → f.φ.φ '' S = S := fun f S hS h =>
    Set.eq_of_subset_of_ncard_le (image_subset_iff.2 h) (ncard_image_of_injective _ f.φ.φ.injective).ge hS
  have hAi : ∀ (f : Building.Iso (bld hB) (bld hB)) i, f.φ.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i := fun f i => hinv f _ (A.Υ i).finite_toSet fun y hy => by
    obtain ⟨h2, b, h3⟩ := (hAm i y).1 hy
    exact (hAm i _).2 ⟨(f.floor y).trans h2, b, 𝔓.rel_trans h3 (.inl ⟨f, rfl⟩)⟩
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A hAi P (fun f z hz => hPr (.inl ⟨f, rfl⟩) hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (hPs z hz)) hPA type (fun f z _ => ht1 _ _ (.inl ⟨f, rfl⟩)) hat (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  have hPi : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => hinv f _ P.finite_toSet fun y hy => hPr (.inl ⟨f, rfl⟩) hy
  have hKP : (K.pts : Set (NodedSurface.sigma Y).S) = P := by rw [k1]
  refine ⟨N, L, R, {
      A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := hv₀, split := hsp.split, pts_eq := hKP, hP := hPi, hL := hL, anchor_spec := hA2, stable := h5,
      con := fun z hz => ?_, hK := k4, center_dom := k5, center_kap := k6 }, ρ, hsp, hsm, ⟨fun b => ⟨y₀ b, ?_⟩, fun x y h i j hx hy => ?_, fun x y h hx => hPr h hx, fun x y h => ?_⟩⟩
  · rw [k1] at hz
    refine ⟨hPs z hz, hPA z hz, by rw [k2]; exact hat z hz, fun hl => ?_⟩
    rw [k2] at hl
    obtain ⟨w, hw, h2⟩ := (hPm z).1 hz
    have hnc : ¬ B.IsTrivialCyl w := fun h => ((hat z hz).first hl).1 ((𝔓.isTrivialCyl_iff h2).2 h)
    have hv := (hP₀ w hw).2.resolve_right fun h => hnc h.cyl
    exact 𝔓.isVisible h2 (hs₀ w hw) ⟨hv.off_circles, hv.off_values⟩
  · exact (hAm _ _).2 ⟨𝔓.floor b _, b, 𝔓.rel_refl _⟩
  · obtain ⟨-, b', h3⟩ := (hAm _ _).1 hx
    exact (hAm _ _).2 ⟨hy, b', 𝔓.rel_trans h3 h⟩
  · change K.type _ = K.type _
    rw [k2]; exact ht1 _ _ h

/-! ## 2. Unions of pieces -/

/-- **A union of pieces**: a building `C` with one floor, embedded in `B` by `e`; if a piece meets the image, then it lies in the image. -/
structure Union where
  I₁ : Type
  fin : Fintype I₁
  Y₁ : I₁ → NodalSurface 0
  C : BuildingData H (NodedSurface.sigma Y₁)
  hC : C.IsBuilding 3 (δ.δ 0).δ
  e : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S
  hR : C.IsRestr B e
  i : Fin (B.top + 1)
  agree : BuildingData.Agree e C B i
  part : B.IsPart (range e) i i
  top : C.top = 0
  not_cyl : ∀ y, ¬ C.IsTrivialCyl y ∧ ¬ B.IsTrivialCyl (e y)
  pair : ∀ y y', C.IsIface y y' → (e y).1 = (e y').1
  sat : ∀ b y z, 𝔓.e b y = e z → range (𝔓.e b) ⊆ range e

attribute [instance] Union.fin

namespace Union

variable {𝔓} (W : 𝔓.Union)

theorem floor (y : (NodedSurface.sigma W.Y₁).S) : B.floor (W.e y) = W.i := by
  rw [W.agree.floor, Nat.le_zero.1 ((W.hC.floor_le y).trans W.top.le), zero_add]

/-- **The pieces are embedded in the unions.** -/
theorem exists_agree (b : 𝒥) {y : (NodedSurface.sigma (𝔓.Y' b)).S} {z : (NodedSurface.sigma W.Y₁).S} (h : 𝔓.e b y = W.e z) : ∃ κ : (NodedSurface.sigma (𝔓.Y' b)).S → (NodedSurface.sigma W.Y₁).S, (∀ y, W.e (κ y) = 𝔓.e b y) ∧ BuildingData.Agree κ (𝔓.C b) W.C 0 := by
  choose κ hκ using fun y => W.sat b _ _ h ⟨y, rfl⟩
  exact ⟨κ, hκ, W.agree.factor (𝔓.agree b) hκ (W.hC.isFlat W.top) ((𝔓.hC b).isFlat (𝔓.top b))⟩

end Union

/-- The image of a connected building with one floor in a building with one floor is a connected part. -/
theorem _root_.SFT.range_eq_connected {X₁ X₂ : NodedSurface} {C₁ : BuildingData H X₁} {C₂ : BuildingData H X₂} {κ : X₁.S → X₂.S} (h : BuildingData.Agree κ C₁ C₂ 0) (hf : ∀ y, C₂.floor y = 0) (hc : ∀ y y', X₁.pieceOf y = X₁.pieceOf y') (y : X₁.S) :
    range κ = {x | X₂.pieceOf x = X₂.pieceOf (κ y)} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, rfl⟩
    exact (NodedSurface.mem_of_pieceOf_eq (X := X₁) (U := κ ⁻¹' {x | X₂.pieceOf x = X₂.pieceOf (κ y)}) ((X₂.isClopen_piece _).preimage h.emb.emb.continuous) (fun a b hab ha => (X₂.pieceOf_eq ((h.nodes a b).2 hab)).symm.trans ha) (hc y z) rfl)
  · refine NodedSurface.mem_of_pieceOf_eq (X := X₂) h.emb.isClopen_range (fun a b hab ha => ?_) (Eq.symm hx) ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := ha
    exact h.node_mem z b ⟨hab, by rw [hf, hf]⟩

/-- **Data which are invariant under `Rel` are adapted to every union of pieces**, if the pieces are connected. -/
theorem Union.isAdapted {𝔓 : PieceSystem hB 𝒥} (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} (hD : D.IsRelInv 𝔓) (W : 𝔓.Union) :
    D.IsAdapted W.hC W.e W.i := by
  have hf : ∀ y, W.C.floor y = 0 := fun y => Nat.le_zero.1 ((W.hC.floor_le y).trans W.top.le)
  -- automorphisms of the union carry points to corresponding points
  have key : ∀ (f : Building.Iso (bld W.hC) (bld W.hC)) y, 𝔓.Rel (W.e y) (W.e (f.φ.φ y)) := fun f y => by
    obtain ⟨b, z, hz⟩ := 𝔓.cover _ (W.not_cyl y).2
    obtain ⟨b', z', hz'⟩ := 𝔓.cover _ (W.not_cyl (f.φ.φ y)).2
    obtain ⟨κ, h1, h2⟩ := W.exists_agree b hz
    obtain ⟨κ', h1', h2'⟩ := W.exists_agree b' hz'
    have e1 : κ z = y := W.agree.emb.injective ((h1 z).trans hz)
    have e2 : κ' z' = f.φ.φ y := W.agree.emb.injective ((h1' z').trans hz')
    have hr : (fun w => f.φ.φ (κ w)) '' univ = range κ' := by
      rw [image_univ, range_comp' f.φ.φ, range_eq_connected h2 hf (hconn b) z, range_eq_connected h2' hf (hconn b') z', e1, e2]
      ext w
      obtain ⟨w, rfl⟩ := f.φ.surjective w
      rw [f.φ.injective.mem_set_image]
      exact (Building.pieceOf_iso f.φ w y).symm
    refine .inr ⟨b, b', Building.isoOfAgree (α₁ := bld (𝔓.hC b)) (α₂ := bld (𝔓.hC b')) h2 h2' f hr, z, hz, ?_⟩
    rw [← h1', Building.isoOfAgree_apply (α₁ := bld (𝔓.hC b)) (α₂ := bld (𝔓.hC b')) h2 h2' f hr z, e1]
  have hi : ∀ b y z, 𝔓.e b y = W.e z → 𝔓.i b = W.i := fun b y z h => Fin.ext ((𝔓.floor b y).symm.trans ((congrArg B.floor h).trans (W.floor z)))
  refine ⟨W.top, W.floor, W.not_cyl, W.pair, ?_, fun f y hy => hD.inv_anchor _ _ (key f y) _ _ hy (W.floor _), fun f y hy => hD.inv_pts _ _ (key f y) hy, fun f y _ => hD.inv_type _ _ (key f y)⟩
  obtain ⟨y₀, -⟩ := W.hC.nontrivial 0 (Nat.zero_le _)
  obtain ⟨b, z, hz⟩ := 𝔓.cover _ (W.not_cyl y₀).2
  obtain ⟨y, hy⟩ := hD.anchor b
  obtain ⟨w, hw⟩ := W.sat b _ _ hz ⟨y, rfl⟩
  exact ⟨w, by rw [hw, ← hi b z y₀ hz]; exact hy⟩

/-! ## 3. Compatible charts -/

/-- **Compatible charts at a building and at unions of its pieces**, with constant areas of the parts near the centres of all charts. The data `D` at the building are the same for all unions of the family. -/
theorem exists_unionParts_areas [CompactSpace Q] [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥) (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') {𝒦 : Type} [Finite 𝒦] (W : 𝒦 → 𝔓.Union)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (𝔮 : ∀ k, D.Part (W k).hC (W k).e),
      D.𝓕.IsNat ρ ∧ Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ ∀ k, Nonempty ((𝔮 k).D'.Dom hβ) ∧ ∀ S' : (𝔮 k).D'.Dom hβ, ((𝔮 k).D'.chart S').AreaNear := by
  obtain ⟨V₀, hV₀, h1⟩ := PreChart.exists_dom hB
  obtain ⟨V₁, hV₁, ha⟩ := exists_areas_near hB
  choose V' hV' h1' using fun k => PreChart.exists_dom (W k).hC
  choose V₂ hV₂ ha' using fun k => exists_areas_near (W k).hC
  let U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => (V₀ z ∩ V₁ z) ∩ {x | ∀ k y, (W k).e y = z → x ∈ (W k).e '' (V' k y ∩ V₂ k y)}
  have hU : ∀ z, U z ∈ 𝓝 z := fun z => by
    refine inter_mem (inter_mem (hV₀ z) (hV₁ z)) (eventually_all.2 fun k => ?_)
    by_cases h : ∃ y, (W k).e y = z
    · obtain ⟨y, rfl⟩ := h
      filter_upwards [(W k).hR.emb.emb.isOpenMap.image_mem_nhds (inter_mem (hV' k y) (hV₂ k y))] with x hx y' hy'
      rw [(W k).hR.emb.injective hy']
      exact hx
    · exact Eventually.of_forall fun x y hy => absurd ⟨y, hy⟩ h
  obtain ⟨N, L, R, D, ρ, h2, h3, h4⟩ := 𝔓.exists_relInv hU
  choose D' hD' using fun k => D.exists_restr h2 (W k).hR (W k).agree ((W k).isAdapted hconn h4) D.hL
  have hsm : ∀ k, ∀ y ∈ (W k).C.punct ∪ (NodedSurface.sigma (W k).Y₁).nodalPts, ((D' k).𝓕.𝔅.chart y).symm '' closedBall 0 1 ⊆ V' k y ∩ V₂ k y := by
    rintro k y hy _ ⟨w, hw, rfl⟩
    have h5 := (hD' k).disc y hy w hw
    obtain ⟨x, hx, h6⟩ := (h3 _ ((W k).hR.mem_ends (W k).hC hy) ⟨w, hw, rfl⟩).2 k y rfl
    exact (W k).hR.emb.injective (h6.trans h5.symm) ▸ hx
  refine ⟨N, L, R, D, ρ, fun k => ⟨(W k).hR, (W k).i, (W k).agree, (W k).part, (W k).top, fun y => ((W k).not_cyl y).2, D' k, hD' k, (hD' k).par.choose, (hD' k).par.choose_spec.choose, (hD' k).par.choose_spec.choose_spec.choose, (hD' k).par.choose_spec.choose_spec.choose_spec⟩, h2,
    h1 D (fun z hz => (h3 z hz).trans fun x hx => hx.1.1) hβ, fun S => ?_, fun k => ⟨h1' k (D' k) (fun y hy x hx => (hsm k y hy hx).1) hβ, fun S' => ?_⟩⟩
  · refine (ha D.𝓕 (fun z hz => (h3 z hz).trans fun x hx => hx.1.2) L hβ D.h₀).mono fun p hp hpO => ?_
    exact hp (ChartData.isMember (X := D.chart S) hpO)
  · refine (ha' k (D' k).𝓕 (fun y hy x hx => (hsm k y hy hx).2) _ hβ (D' k).h₀).mono fun p hp hpO => ?_
    exact hp (ChartData.isMember (X := (D' k).chart S') hpO)

/-- **Compatible charts at a building and at unions of its pieces**, with constant areas of the parts near the centre. The data `D` at the building are the same for all unions of the family. -/
theorem exists_unionParts [CompactSpace Q] [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥) (hconn : ∀ b y y', (NodedSurface.sigma (𝔓.Y' b)).pieceOf y = (NodedSurface.sigma (𝔓.Y' b)).pieceOf y') {𝒦 : Type} [Finite 𝒦] (W : 𝒦 → 𝔓.Union)
    {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (𝔮 : ∀ k, D.Part (W k).hC (W k).e),
      D.𝓕.IsNat ρ ∧ Nonempty (D.Dom hβ) ∧ (∀ S : D.Dom hβ, (D.chart S).AreaNear) ∧ ∀ k, Nonempty ((𝔮 k).D'.Dom hβ) := by
  obtain ⟨N, L, R, D, ρ, 𝔮, h1, h2, h3, h4⟩ := 𝔓.exists_unionParts_areas hconn W hβ
  exact ⟨N, L, R, D, ρ, 𝔮, h1, h2, h3, fun k => (h4 k).1⟩

end PieceSystem

end SFT
