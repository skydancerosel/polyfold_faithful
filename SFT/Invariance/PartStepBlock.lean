import SFT.Invariance.PartStep
import SFT.Invariance.BlockNear
import SFT.Invariance.BlockSolNear

/-!
# The collar formula at the parts of the members near a product of solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `p` be a product of solutions for the key `(block, b)`, and let `P` be a part of `p` which contains the marked sphere and has an earlier key. The data of the keys of `P.y` and of its pieces satisfy the conditions of the recursion.

* `exists_nhds_isBlockNear_of_sols`: the conditions at a solution with one floor for an earlier key hold near this solution.
* `StepAt`: the statement of `exists_partStep`, for one scale `σ`.
* **`exists_blockStep`**: `StepAt` holds for `P` with the data of the recursion, for all large `σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

attribute [local instance] markedDataKeys

/-! ## 1. Near a solution with one floor -/

/-- If a part of a building with a marked sphere has a marked sphere, then it contains the marked points of the sphere. -/
theorem Building.IsMarked.mark_subset_part {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (h' : (Building.part hp).IsMarked) : β.data.sphereMark ⊆ W := by
  have hA := agree_part hp
  have hr : range (Building.partIncl hp) = W := β.dom.range_incl hp.clopen
  have h1 : Building.partIncl hp '' (Building.part hp).data.sphereMark ⊆ β.data.sphereMark := by rintro _ ⟨x, hx, rfl⟩; exact (hA.sphereMark x).2 hx
  have h2 : (Building.partIncl hp '' (Building.part hp).data.sphereMark).ncard = 3 := by rw [ncard_image_of_injective _ hA.emb.injective]; exact h'.marks
  have h3 := eq_of_subset_of_ncard_le h1 (by rw [h2, h.marks]) (β.isBuilding.finite_mark.subset BuildingData.sphereMark_subset)
  rw [← h3]
  exact (image_subset_range _ _).trans hr.subset

/-- The key of the block of a building, by the piece. -/
theorem key_none' (y : Building H 3 (δ.δ 0).δ) (b : BClass H) : letI := y.blockPartition; (markedDataKeys δ).key ((.block, b) : Position × BClass H) y (none : y.blockPartition.idx) = (.block, (y.piece (none : y.blockPartition.idx)).cls) :=
  Prod.ext (show Position.of y.sphereFloor (y.data.floor (y.blockPartition.base none)) = .block from Position.of_eq_block.2 floor_base_none) rfl

section Main

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ} (hc : ModuliCompact δ) {b : BClass H} (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b)
include hc h𝒟 hinv

/-- **The conditions near a solution with one floor** for an earlier key. -/
theorem exists_nhds_isBlockNear_of_sols {γ : Building H 3 (δ.δ 0).δ} (h : γ.IsMarked) (ht : γ.data.top = 0) (hlt : DataKeys.Lt δ ((.block, γ.cls) : Position × BClass H) (.block, b)) (hs : (buildingClass δ γ, t) ∈ (𝒟 (.block, γ.cls)).sols) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ γ ∈ N ∧ ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β ∈ N → ∃ (h' : β.IsMarked) (ht' : β.data.top = 0), IsBlockNear 𝒟 (𝒟 (.block, γ.cls)) h' ht' := by
  have h0 := h𝒟.notMem_empty (b := ((.block, γ.cls) : Position × BClass H)) ⟨_, hs.1⟩
  have hB := hinv _ h0 hlt
  have hcs := hB.sols.comp_mem h ht hs
  have hne : ∀ i, i ≠ sphereIdx h → ¬ DataKeys.IsEmpty (δ := δ) ((.block, (comp h ht i).cls) : Position × BClass H) := fun i hi => h𝒟.notMem_empty ⟨_, (hcs i hi).1⟩
  obtain ⟨N, n1, n2, n3⟩ := exists_nhds_isBlockNear h ht hB.product hB.discs hs (fun i hi => h𝒟.2 _ (hne i hi) (by
    rcases comp_key_eq_or_lt hc h ht hne hi with h1 | h1
    · rw [h1]; exact hlt
    · exact h1.trans hlt)) hcs
  have hpl : γ.IsPlain := ⟨ht, h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht⟩
  refine ⟨N ∩ (markedSet δ ∩ plainSet δ), n1.inter (isClopen_markedSet.isOpen.inter isOpen_plainSet), ⟨n2, mem_markedSet.2 h, mem_plainSet.2 hpl⟩, fun β hβ => ?_⟩
  exact ⟨mem_markedSet.1 hβ.2.1, (mem_plainSet.1 hβ.2.2).top, n3 β _ _ hβ.1⟩

end Main

/-! ## 2. The parts of the members of a chart at a piece -/

/-- The parts over `T` of the members near the centre lie in a given neighbourhood of the part of the centre. -/
theorem CompCharts.eventually_part_mem {γ γ' : Building H 3 (δ.δ 0).δ} (U : CompCharts γ) {T : Set U.I} (hT : T.Nonempty) (Ψ : Building.Iso γ' ((U.XT T hT).glued (U.XT T hT).center (U.XT T hT).center_mem)) {O : Set (BldSpace δ)} (hO : IsOpen O) (h : buildingClass δ γ' ∈ O) :
    ∀ᶠ q in 𝓝 U.X.center, ∀ (hq : q ∈ U.X.O) (hW : (U.X.glued q hq).data.IsPart {ζ | ζ.1 ∈ T} 0 0), buildingClass δ (Building.part hW) ∈ O := by
  obtain ⟨Θ, -⟩ := (U.XT T hT).exists_isoCenter
  filter_upwards [U.eventually_member hT ((U.fullT T hT).eventually_class_mem hO ((buildingClass_eq.2 ⟨Ψ.trans Θ.symm⟩ : buildingClass δ γ' = _) ▸ h))] with q hq hqO hW
  obtain ⟨q', h1, P, hW', Ψ', -⟩ := hq hqO
  exact (buildingClass_eq.2 ⟨Ψ'⟩ : buildingClass δ (Building.part hW) = _) ▸ h1 P.hq

/-- The members near the centre lie in a given neighbourhood of the centre. -/
theorem CompCharts.eventually_mem {γ : Building H 3 (δ.δ 0).δ} (U : CompCharts γ) {O : Set (BldSpace δ)} (hO : IsOpen O) (h : buildingClass δ γ ∈ O) : ∀ᶠ q in 𝓝 U.X.center, ∀ hq : q ∈ U.X.O, buildingClass δ (U.X.glued q hq) ∈ O := by
  obtain ⟨Θ, -⟩ := U.X.exists_isoCenter
  exact U.full.eventually_class_mem hO ((buildingClass_eq.2 ⟨U.Φ.trans Θ.symm⟩ : buildingClass δ γ = _) ▸ h)

/-! ## 3. The step -/

section Step

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {P : PartData p} [P.y.Partition] {f : P.y.floorPieces → p.floorPieces} (hf : P.PieceOver f) (U : ∀ b, CompCharts (p.piece b))
  {X Y : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem))

/-- If the piece `f(k)` lies in `P`, then the part over `T_k` is everything. -/
theorem PartData.PieceOver.T_eq_univ {k : P.y.floorPieces} (h : P.over (f k) = univ) {q : (U (f k)).X.Sp 0} (hq : q ∈ (U (f k)).X.O) : ({ζ | ζ.1 ∈ hf.T U k} : Set ((U (f k)).X.glued q hq).dom.S) = univ :=
  eq_univ_of_forall fun ζ => by
    obtain ⟨y, -, rfl⟩ := ChartData.exists_pr (X := (U (f k)).X) q ζ
    exact ⟨y, rfl, h ▸ mem_univ _⟩

/-- **The collar formula at the parts over `P`**, for one scale `σ`: the statement of `exists_partStep`. -/
def StepAt (db : p.floorPieces → DiscFam δ) (d' : P.y.floorPieces → DiscFam δ) (Λ' : P.y.floorPieces → FormSpace δ → ℚ≥0) (Λ : FormSpace δ → ℚ≥0) (O : Set (BldSpace δ)) (σ : ℝ) : Prop :=
    ∃ Ub : ∀ b, Set ((U b).X.Sp 0), (∀ b, Ub b ∈ 𝓝 (U b).X.center) ∧ ∃ 𝒩₂ : PieceTest (Xb := fun b => (U b).X) Φ fun b => (U b).Φ, ∀ᶠ L in atTop, ∀ ℓ : ℝ, ∃ U₁ ∈ 𝓝 Y.center, ∃ (𝒩₁ : PartTest Φ P Ψ) (ℓ₁ : ℝ), ∀ ℓ' ≥ ℓ₁, ∀ᶠ x in 𝓝 X.center,
      ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (hS : (X.glued x hx).data.IsPart S 0 0) (r : Y.Sp 0) (hr : r ∈ Y.O) (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom), r ∈ U₁ → IsVisibleAlong Φ P Ψ 𝒩₁ ℓ' hx hS hr e →
        buildingClass δ (Building.part hS) ∈ O → ∀ (hα : (X.glued x hx).IsPlain) (q : ∀ b, (U b).X.Sp 0) (hq : ∀ b, q b ∈ (U b).X.O) (hβ : ∀ b, ((U b).X.glued (q b) (hq b)).IsPlain) (D : Decomposition stdRho L db (fun b => (U b).X.glued (q b) (hq b)) (X.glued x hx))
          (hD : D.IsExact fun b => normDiscs (U b).X (db b) σ (q b) (hq b)) (hL : 0 < L), (∀ b, q b ∈ Ub b) → D.IsNearId Φ (fun b => (U b).Φ) 𝒩₂ (Building.Iso.refl _) (fun _ => Building.Iso.refl _) → (∀ y ∈ D.shallow (L + 4), D.Θ y ∉ hiddenT x ℓ) →
            (∀ b, ∀ s ∈ MultiDisks.dom (U b).X.𝓕.𝔅.𝒟 (gluePar (q b).1), (⟨b, (U b).X.pr (q b) s⟩ : Σ b, ((U b).X.glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) → (D.Θ ⟨b, (U b).X.pr (q b) s⟩ ∈ S ↔ ptAt (fun b => (U b).Φ) b s ∈ P.W)) →
              ∃ (P' : D.PartOf S f fun k => {ζ | ζ.1 ∈ hf.T U k}) (hd : P'.Discs d'), ∀ θ : (Building.part hS).Forms, (P'.restr hβ isStraightening_stdRho hα hd hD hL).IsCollarValue Λ' θ (Λ (formClass (Building.part hS) θ))

end Step

section Main

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ} (hc : ModuliCompact δ) {b : BClass H} (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b)
  {p : Building H 3 (δ.δ 0).δ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H))
include hc h𝒟 hinv hp

set_option maxHeartbeats 1600000 in
/-- **The collar formula at the parts over `P`**, for the data of the recursion. The map `f` carries the pieces of `P.y` to the pieces of `p`; the piece `c` is the block of `P.y`. -/
theorem exists_blockStep (P : PartData p) (hP : p.data.sphereMark ⊆ P.W) (hy : P.y.IsMarked) (hlt : DataKeys.Lt δ ((.block, P.y.cls) : Position × BClass H) (.block, b)) {X Y : ChartData δ} (hY : Y.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)) :
    letI := p.blockPartition; letI := P.y.blockPartition
    ∀ U : ∀ b, CompCharts (p.piece b), ∃ (f : P.y.floorPieces → p.floorPieces) (hf : P.PieceOver f) (d' : P.y.floorPieces → DiscFam δ) (Λ' : P.y.floorPieces → FormSpace δ → ℚ≥0) (c : P.y.floorPieces), f c = none ∧ (∀ k, f k ≠ none → P.over (f k) = univ) ∧
      (∀ k, f k ≠ none → Λ' k = (𝒟 ((markedDataKeys δ).key ((.block, b) : Position × BClass H) p (f k))).Λ) ∧
      (∀ᶠ q in 𝓝 (U (f c)).X.center, ∀ (hq : q ∈ (U (f c)).X.O) (hW : ((U (f c)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U c} 0 0) (h' : (Building.part hW).IsMarked), IsBlockProductFor 𝒟 (Λ' c) h' (Nat.sub_self _)) ∧
      ∀ᶠ σ in atTop, StepAt hf U Φ Ψ (fun b' => (𝒟 ((markedDataKeys δ).key ((.block, b) : Position × BClass H) p b')).d) d' Λ' (𝒟 (.block, P.y.cls)).Λ (𝒟 (.block, P.y.cls)).U σ := by
  let _ := p.blockPartition
  let _ := P.y.blockPartition
  intro U
  obtain ⟨k1, -, k3, k4⟩ := mem_prodSols.1 hp
  have hm : p.IsMarked := k1.1 rfl
  obtain ⟨f, hf, f0, fpos, f1⟩ := P.exists_pieceOver hm hP hy
  -- the data at `P.y`
  obtain ⟨hE, hs⟩ := key_of_partData hc h𝒟 (fun b' h1 h2 => (hinv b' h1 h2).sols) hp P hP hy
  have hs := hs hlt
  have hg := h𝒟.2 _ hE hlt
  have hM : (markedDataKeys δ).Mem ((.block, P.y.cls) : Position × BClass H) P.y := ⟨fun _ => hy, rfl⟩
  have hcyl := cylHolomorphic_of_mem_sols hg hs
  let κ : P.y.floorPieces → Position × BClass H := fun k => (markedDataKeys δ).key ((.block, P.y.cls) : Position × BClass H) P.y k
  have hps : ∀ k, (buildingClass δ (P.y.piece k), t) ∈ (𝒟 (κ k)).sols := by
    rcases top_eq_zero_or_mem_prodSols hg hs with ⟨h1, h2⟩ | h1
    · intro k
      obtain ⟨h3, g, -⟩ := (markedDataKeys δ).piece_iso _ P.y hM h1 h2 k
      rw [show κ k = _ from h3, show buildingClass δ (P.y.piece k) = buildingClass δ P.y from buildingClass_eq.2 ⟨g⟩]
      exact hs
    · exact (mem_prodSols.1 h1).2.2.2
  have hne : ∀ k, ¬ (markedDataKeys δ).IsEmpty (κ k) := fun k => h𝒟.notMem_empty ⟨_, (hps k).1⟩
  have hltk : ∀ k, DataKeys.Lt δ (κ k) (.block, b) := fun k => by
    rcases (markedDataKeys δ).key_lt _ P.y hM ((markedDataKeys δ).ht_lt_top hc _) hne k with h5 | ⟨-, -, h5⟩
    · exact DataKeys.Lt.trans h5 hlt
    · rw [show κ k = _ from h5]; exact hlt
  have hgk : ∀ k, IsGood R stdRho 𝒟 (κ k) := fun k => h𝒟.2 _ (hne k) (hltk k)
  choose V' hV' hV'' using fun k => (hgk k).disc ((markedDataKeys δ).free_key _ P.y hM k)
  have hV2 : ∀ k, P.y.piece k ∈ V' k := fun k => hV'' k _ ⟨_, hps k, rfl⟩
  have hcollar := isCollarAt_part hg (Or.inl rfl) hM hcyl hps
  obtain ⟨Ψc, hΨ⟩ := hf.exists_pieceIso U
  -- the data at `p`
  let κp : p.floorPieces → Position × BClass H := fun k => (markedDataKeys δ).key ((.block, b) : Position × BClass H) p k
  have hgp : ∀ k, IsGood R stdRho 𝒟 (κp k) := fun k => (h𝒟.isGood_piece hc hp k).2.2
  choose Vp hVp hVp' using fun k => (hgp k).disc ((markedDataKeys δ).free_key _ p k1 k)
  have hVp2 : ∀ k, p.piece k ∈ Vp k := fun k => hVp' k _ ⟨_, k4 k, rfl⟩
  have hκ : ∀ k, k ≠ none → κ k = κp (f k) := fun k hk => by
    obtain ⟨g, -⟩ := hf.exists_iso k
    obtain ⟨g', -⟩ := exists_iso_part (hf.isPart k) (f1 k hk).2.1
    exact Prod.ext (fpos k) (cls_eq_of_iso (g.trans g')).symm
  have hfn : ∀ k, f k ≠ none → k ≠ none := fun k h1 h2 => h1 (h2 ▸ f0)
  -- the blocks
  have hκ0 : κ none = (.block, (P.y.piece (none : P.y.blockPartition.idx)).cls) := key_none' P.y _
  have hκp0 : κp (f none) = (.block, (p.piece (f none)).cls) := (show ∀ b', b' = none → κp b' = (.block, (p.piece b').cls) by rintro _ rfl; exact key_none' p _) _ f0
  have m1 : (P.y.piece (none : P.y.blockPartition.idx)).IsMarked := ((markedDataKeys δ).mem_key _ P.y hM none).1 (congrArg Prod.fst hκ0)
  have m2 : (p.piece (f none)).IsMarked := ((markedDataKeys δ).mem_key _ p k1 (f none)).1 (congrArg Prod.fst hκp0)
  obtain ⟨N₁, a1, a2, a3⟩ := exists_nhds_isBlockNear_of_sols hc h𝒟 hinv m1 (Building.isPlain_piece _).top (hκ0 ▸ hltk none) (hκ0 ▸ hps none)
  have e1 : DataKeys.Lt δ (κp (f none)) (.block, b) := (h𝒟.isGood_piece hc hp (f none)).2.1
  have e2 : (buildingClass δ (p.piece (f none)), t) ∈ (𝒟 (κp (f none))).sols := k4 (f none)
  rw [hκp0] at e1 e2
  obtain ⟨N₂, b1, b2, b3⟩ := exists_nhds_isBlockNear_of_sols hc h𝒟 hinv m2 (Building.isPlain_piece _).top e1 e2
  have hVo := fun k => isOpen_buildingClass_image R (hV' k).toIsLevelOpen
  have key : ∀ k, ∀ᶠ q in 𝓝 (U (f k)).X.center, ∀ (hq : q ∈ (U (f k)).X.O) (hW : ((U (f k)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0), Building.part hW ∈ V' k := fun k => by
    filter_upwards [(U (f k)).eventually_part_mem (hf.T_nonempty U k) (Ψc k) (hVo k).1 (mem_image_of_mem _ (hV2 k))] with q h hq hW using ((hVo k).2 _).1 (h hq hW)
  have key1 := (U (f none)).eventually_part_mem (hf.T_nonempty U none) (Ψc none) a1 a2
  have hdb : ∀ k, ∀ᶠ q in 𝓝 (U (f k)).X.center, ∀ (hq : q ∈ (U (f k)).X.O) (hW : ((U (f k)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0), Building.part hW ∈ V' k ∧
      ∀ z ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos, DiscAlong (Building.partIncl hW) z ((𝒟 (κ k)).d (Building.part hW) z) ((𝒟 (κp (f k))).d ((U (f k)).X.glued q hq) (Building.partIncl hW z)) := fun k => by
    by_cases hk : k = none
    · subst hk
      filter_upwards [key none, key1, (U (f none)).eventually_mem b1 b2] with q h1 h2 h3 hq hW
      obtain ⟨u1, u2, u3⟩ := a3 _ (h2 hq hW)
      obtain ⟨w1, w2, w3⟩ := b3 _ (h3 hq)
      refine ⟨h1 hq hW, ?_⟩
      rw [hκ0, hκp0]
      exact fun z hz => w3.discAlong hW (w1.mark_subset_part hW u1) u1 u2 u3 hz
    · filter_upwards [key k] with q h1 hq hW
      rw [← hκ k hk]
      exact ⟨h1 hq hW, fun z hz => discAlong_univ (hV' k).natural hW (hf.T_eq_univ U (f1 k hk).2.1 hq) (h1 hq hW) hz⟩
  refine ⟨f, hf, fun k => (𝒟 (κ k)).d, fun k => (𝒟 (κ k)).Λ, none, f0, fun k hk => (f1 k (hfn k hk)).2.1, fun k hk => congrArg (fun a => (𝒟 a).Λ) (hκ k (hfn k hk)), ?_, ?_⟩
  · filter_upwards [key1] with q h1 hq hW h'
    obtain ⟨u1, u2, u3⟩ := a3 _ (h1 hq hW)
    rw [show (𝒟 (κ none)).Λ = _ from congrArg (fun a => (𝒟 a).Λ) hκ0]
    exact u3.value
  · obtain ⟨Θ, -⟩ := Y.exists_isoCenter
    filter_upwards [eventually_valueAt (Φ := Ψ) (Φb := Ψc) hV' hV2 (uniqueNearId P.y _) hcollar hY fun k => (U (f k)).fullT _ _, eventually_ge_atTop 0,
      eventually_all.2 fun b' => eventually_isRatio (U b').X (hVp b') ((hVp b').invariant _ _ ⟨(U b').Φ⟩ (hVp2 b'))] with σ h1 h2 h3
    exact exists_partStep hf U hΨ hy hY (fun k => (hV' k).natural) hdb h2 h3 h1 ((hg.blind (Or.inl rfl)).exists_depth hg.sub_class hY (cls_eq_of_iso Ψ))

end Main

end SFT
