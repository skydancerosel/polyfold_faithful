import SFT.Perturbation.CollarExistsNest
import SFT.Perturbation.DecompositionForward
import SFT.Perturbation.InductionOneFloor
import SFT.Perturbation.DecompositionEquiv
import SFT.Perturbation.PlainNear
import SFT.Perturbation.UniqueSurfaces
import SFT.Building.BuildingLimitsGlue

/-!
# The collar formula does not depend on the charts at the pieces, the scale and the depth

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

* `HasStraightCollar X d Λ`: the collar formula at a building with one floor, for one piece; `EndBlind.exists_oneFloor` gives it for the functors of the induction.
* `exists_core_of_compact`: a compact part of the core of the chart lies in the core of the decompositions of large depth.
* **`exists_refined`**: an exact decomposition near the identity for charts `X'_b` at the pieces, with a large scale `σ'` and a large depth `L'`, gives one for the charts `X_b`, the scale `σ` and the depth `L`, near the identity and with the same values of the collar formula.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Compact parts of the core -/

/-- A point of the core is determined by its image. -/
theorem eq_of_pr_eq {X : ChartData δ} {q : X.Sp 0} {s y : (NodedSurface.sigma X.Y).S} (hs : s ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar q.1)) (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1)) (h : X.pr q s = X.pr q y) : s = y := by
  obtain ⟨c, s⟩ := s
  obtain ⟨c', y⟩ := y
  obtain rfl : c = c' := congrArg Sigma.fst h
  exact congrArg (Sigma.mk c) (GlueSeq.core_inj (𝔅 := X.𝓕.𝔅) hs hy (sigma_mk_injective (β := fun c => (X.𝓕.𝔅.𝒟 c).Glued (gluePar q.1 c)) h))

/-- **A compact part `C` of the core of the chart lies in the core of the decompositions**, if the depth `L` is large. -/
theorem exists_core_of_compact {X : ChartData δ} {ρ : EndStraightening H} {d : DiscFam δ} {V : Set (Building H 3 (δ.δ 0).δ)} (hd : IsDiscField V d) (hV : X.glued X.center X.center_mem ∈ V) :
    ∀ᶠ σ : ℝ in atTop, ∀ C, Core X C → ∃ N ∈ 𝓝 X.center, ∀ᶠ L : ℝ in atTop, ∀ q ∈ N, ∀ (hq : q ∈ X.O) (α : Building H 3 (δ.δ 0).δ) (D : Decomposition ρ L (fun _ : Unit => d) (fun _ => X.glued q hq) α), D.IsExact (fun _ => normDiscs X d σ q hq) →
      ∀ y ∈ C, y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) ∧ X.pr q y ∈ D.core () := by
  filter_upwards [exists_deep_of_notMem_core (ρ := ρ) hd hV] with σ ⟨N, hN, h⟩ C hC
  have b2 : X.B.neg ∪ X.B.pos ⊆ X.B.punct := fun z hz => hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  obtain ⟨ℓ, hℓ⟩ := exists_discPart_disjoint (X := X.Srf) (X.hB.finite_punct.subset b2) (fun z _ => isHolChart_discs X z) hC.1.isClosed fun z hz h => hC.2 z h (Or.inl (b2 hz))
  refine ⟨_, inter_mem hN (CenterFam.visible_center (A := X.toFam) hC), ?_⟩
  filter_upwards [h ℓ] with L h1 q hq hqO α D hD y hy
  have h2 := (hq.2 y hy).1
  refine ⟨h2, ?_⟩
  by_contra h3
  obtain ⟨s, -, s2, s3, s4⟩ := h1 q hq.1 hqO α D hD _ h3
  exact hℓ y hy (eq_of_pr_eq s4 h2 s3 ▸ s2)

/-! ## 2. The charts at the pieces -/

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The collar formula at a building with one floor**, for one piece: the statement of `EndBlind.exists_oneFloor`, for a chart `X`, a field of discs `d` and a function `Λ`. -/
def HasStraightCollar (X : ChartData δ) (d : DiscFam δ) (Λ : FormSpace δ → ℚ≥0) : Prop :=
  ∀ᶠ σ in atTop, ∀ (ℓ : ℝ), ∀ U ∈ 𝓝 X.center, ∀ᶠ L in atTop, ∀ᶠ q in 𝓝 X.center, ∀ hq : q ∈ X.O, ∃ (q' : X.Sp 0) (hq' : q' ∈ X.O), q' ∈ U ∧ AgreesToDepth X.𝓕.𝔅.chart ℓ ⟨q, hq⟩ ⟨q', hq'⟩ ∧
    ∃ D' : Decomposition stdRho L (fun _ : Unit => d) (fun _ => X.glued q' hq') (X.glued q hq), D'.IsExact (fun _ => normDiscs X d σ q' hq') ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), D'.Θ ⟨(), X.pr q' y⟩ = X.pr q y) ∧
      ∀ e : (X.glued q hq).Forms, D'.IsCollarValue (fun _ => Λ) e (Λ (formClass (X.glued q hq) e))

/-- Members of a chart at a connected piece have one floor and no trivial cylinders. For a part which is not connected this holds near the centre (`ChartData.IsFull.eventually_isPlain`). -/
theorem isPlain_member {p : Building H 3 (δ.δ 0).δ} {b : p.floorPieces} {Y : ChartData δ} (Ψ : Building.Iso (p.piece b) (Y.glued Y.center Y.center_mem)) {q : Y.Sp 0} (hq : q ∈ Y.O) : (Y.glued q hq).IsPlain :=
  (ChartData.isPlain_of_iso (by rw [cls_eq_of_iso Ψ]; exact Building.cls_pieceBuilding_isConn b) (Ψ.top.trans (Building.top_pieceBuilding _ _ b)) hq (Building.Iso.refl _)).1

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ}
  (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

/-- **Other charts at the pieces, another scale and another depth.** Let `Λ_b` satisfy the collar formula at the pieces `b` for one piece (`HasStraightCollar`). For given charts `X_b` at the pieces, large `σ`, neighbourhoods `U_b`, a test `𝒩` and large `L`: if `X'_b` are any charts at the pieces, and `σ'`, then `L'` are large, then an exact decomposition of `α ≅ Ψ(x)` into
members of the `X'_b` near the centres, with the scale `σ'` and the depth `L'` and near the identity for a suitable test, gives one into members of the `X_b` in `U_b`, with the scale `σ` and the depth `L`, near the identity for `𝒩`, and the collar formula has the same values.
The new decomposition is near the identity also for a test `𝒩₂` which is chosen after `L`, at the points of depth `< L + 4`. -/
theorem exists_refined_late (hXb : ∀ b, (Xb b).IsFull) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) {Λb : p.floorPieces → FormSpace δ → ℚ≥0} (hS : ∀ b, HasStraightCollar (Xb b) (db b) (Λb b)) :
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∀ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)) (𝒩₂ : PieceTest Φ Φb), ∀ᶠ σ' in atTop,
        ∃ U' : ∀ b, Set ((Xb' b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb' b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb', ∀ᶠ L' in atTop,
          ∀ (x : X.Sp 0) (hx : x ∈ X.O) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b)))
            (D' : Decomposition stdRho L' db β' α), (∀ b, q' b ∈ U' b) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ' (q' b) (hq' b))) → D'.IsNearId Φ Φb' 𝒩' Ψ₀ Ψ' →
              ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O), (∀ b, q b ∈ U b) ∧ ∃ D : Decomposition stdRho L db (fun b => (Xb b).glued (q b) (hq b)) α, D.IsExact (fun b => normDiscs (Xb b) (db b) σ (q b) (hq b)) ∧
                D.IsNearId Φ Φb 𝒩 Ψ₀ (fun _ => Building.Iso.refl _) ∧
                (∀ b i, ∀ y ∈ 𝒩₂.C b i, y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) → (⟨b, (Xb b).pr (q b) y⟩ : Σ b, ((Xb b).glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) → ∃ s ∈ 𝒩₂.V b i, Ψ₀.φ.φ (D.Θ ⟨b, (Xb b).pr (q b) y⟩) = X.pr x s) ∧
                ∀ (e : α.Forms) (v : ℚ≥0), D'.IsCollarValue Λb e v → D.IsCollarValue Λb e v := by
  classical
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  have hfin : ∀ b, Finite (Xb b).freePts := fun b => (Xb b).finite_freePts.to_subtype
  -- the ratios of the coordinates
  choose ℓ U₁ hU₁ hR using fun b => fun z : (Xb b).freePts => exists_coord_ratio (hd b) (hV' b) z.2
  have hℓ : ∃ ℓ₀, ∀ b z, ℓ b z ≤ ℓ₀ := by
    obtain ⟨M, hM⟩ := (finite_range fun i : Σ b, (Xb b).freePts => ℓ i.1 i.2).bddAbove
    exact ⟨M, fun b z => hM ⟨⟨b, z⟩, rfl⟩⟩
  obtain ⟨ℓ₀, hℓ⟩ := hℓ
  filter_upwards [eventually_all.2 hS, eventually_all.2 fun b => exists_core_of_compact (ρ := stdRho) (hd b) (hV' b)] with σ h1 h2 U hU 𝒩
  have hC : ∀ b, Core (Xb b) (⋃ i, 𝒩.C b i) := fun b => ⟨isCompact_iUnion fun i => 𝒩.compact b i, fun y hy => let ⟨i, hi⟩ := mem_iUnion.1 hy; 𝒩.off b i y hi⟩
  choose N hN h3 using fun b => h2 b _ (hC b)
  have hW : ∀ b, U b ∩ (N b ∩ ⋂ z, U₁ b z) ∈ 𝓝 (Xb b).center := fun b => inter_mem (hU b) (inter_mem (hN b) (iInter_mem.2 fun z => hU₁ b z))
  filter_upwards [eventually_all.2 fun b => h1 b ℓ₀ _ (hW b), eventually_all.2 h3, eventually_gt_atTop 0] with L h4 h5 hL Xb' Φb' 𝒩₂
  -- the transitions
  let Φ₀ : ∀ b, Building.Iso ((Xb' b).toFam.glued (Xb' b).toFam.center (Xb' b).toFam.center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem) := fun b => (Φb' b).symm.trans (Φb b)
  let C : ∀ b, FamChange (Xb' b).toFam (Xb b) (Xb b).center_mem (Φ₀ b) := fun b => (FamChange.nonempty _ (Φ₀ b)).some
  choose a m ha hR using fun b z => hR b z (C b)
  have hσ' : ∀ᶠ σ' : ℝ in atTop, ∀ i : Σ b, (Xb b).freePts, 1 ≤ a i.1 i.2 * Real.exp (σ' - σ) := eventually_all.2 fun i =>
    ((Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-σ) tendsto_id)).const_mul_atTop (ha i.1 i.2)).eventually_ge_atTop 1
  filter_upwards [hσ'] with σ' hσ'
  -- the test
  have h0 : ∀ b y₀ y s, (Φ₀ b).φ.φ ((Xb' b).toFam.pr (Xb' b).toFam.center y₀) = (Xb b).pr (Xb b).center y → pieceRel Φ Φb' b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (Φb' b).φ.symm.φ ((Xb' b).pr (Xb' b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  obtain ⟨𝒩', h6⟩ := FamChange.exists_pullTest C (R := pieceRel Φ Φb') (fun b V hV => isOpen_famRel (A := fun b => (Xb' b).toFam) Φ Φb' b V hV) (R' := pieceRel Φ Φb) h0 𝒩
  obtain ⟨𝒩'', h6'⟩ := FamChange.exists_pullTest C (R := pieceRel Φ Φb') (fun b V hV => isOpen_famRel (A := fun b => (Xb' b).toFam) Φ Φb' b V hV) (R' := pieceRel Φ Φb) h0 𝒩₂
  have h7 : ∀ b, ∀ᶠ x in 𝓝 (Xb' b).center, x ∈ (Xb' b).toFam.O → ∀ hq : (C b).f x ∈ (Xb b).O, _ := fun b => eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually (h4 b))
  have h8 : ∀ b, ∀ᶠ x in 𝓝 (Xb' b).center, x ∈ (Xb' b).toFam.O → ∀ (hq : (C b).f x ∈ (Xb b).O) {γ : Building H 3 (δ.δ 0).δ}, Building.Iso γ ((Xb b).glued _ hq) → γ.IsPlain := fun b =>
    eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually ((hXb b).eventually_isPlain ((Building.isPlain_piece b).iso (Φb b))))
  refine ⟨_, fun b => (C b).eventually_iso.and ((h6 b).and ((h7 b).and ((eventually_all.2 (hR b)).and ((h6' b).and (h8 b))))), NearTest.union 𝒩' 𝒩'', ?_⟩
  have hL' : ∀ᶠ L' : ℝ in atTop, ∀ i : Σ b, (Xb b).freePts, m i.1 i.2 * Real.exp (σ' - σ) ≤ Real.exp (2 * Real.pi * (L' - L)) := eventually_all.2 fun i =>
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-L) tendsto_id).const_mul_atTop Real.two_pi_pos)).eventually_ge_atTop _
  filter_upwards [hL', eventually_ge_atTop (L + 2)] with L' hL' hLL x hx α Ψ₀ q' hq' β' Ψ' D' hq'U hD' hN'
  have hq'F : ∀ b, q' b ∈ (Xb' b).toFam.O := fun b => (mem_toFam (hq' b)).choose
  choose hq₁ F hF using fun b => ((hq'U b).1 (hq'F b)).2.2
  choose q'' hq'' g1 g2 S g3 g4 g5 using fun b => (hq'U b).2.2.1 (hq'F b) (hq₁ b)
  obtain ⟨D, k1, k2, k4, k3⟩ := exists_nested hL hLL D' Ψ' hD' F (fun b => (hq'U b).2.2.2.2.2 (hq'F b) (hq₁ b) (Building.Iso.refl _)) S g3 g4 fun b z hz x hxz h' hh' h hh => by
    obtain ⟨κ, c1, c2, c3⟩ := (hq'U b).2.2.2.1 ⟨z, hz⟩ (hq' b) (hq'F b) (hq₁ b) (F b) (hF b) (q'' b) (mem_iInter.1 (g1 b).2.2 ⟨z, hz⟩) (hq'' b) ((g2 b).anti (hℓ b _)) σ σ' x hxz h' hh' h hh
    exact ⟨κ, (hσ' ⟨b, z, hz⟩).trans c1, c2.trans (hL' ⟨b, z, hz⟩), c3⟩
  refine ⟨q'', hq'', fun b => (g1 b).1, D, k1, fun b i y hy => ?_, fun b i y hy hyd hys => ?_, fun e v => k3 Λb e v fun b eb => g5 b eb⟩
  · obtain ⟨j, y₁, e1, e2, e3⟩ := (hq'U b).2.1 (hq'F b) (hq₁ b) (F b) (hF b) i y hy
    obtain ⟨s, e4, e5⟩ := hN'.left b j y₁ e1
    obtain ⟨f1, f2⟩ := h5 b (q'' b) (g1 b).2.1 (hq'' b) _ (S b) (g3 b) y (mem_iUnion.2 ⟨i, hy⟩)
    refine ⟨s, e3 e4, ?_⟩
    have e6 := k2 b y f1 (core_shallow (by linarith) f2)
    refine (congrArg Ψ₀.φ.φ (e6.trans ?_)).trans e5
    exact congrArg (fun z => D'.Θ ⟨b, (Ψ' b).φ.symm.φ z⟩) e2
  · obtain ⟨j, y₁, e1, e2, e3⟩ := (hq'U b).2.2.2.2.1 (hq'F b) (hq₁ b) (F b) (hF b) i y hy
    obtain ⟨s, e4, e5⟩ := hN'.right b j y₁ e1
    refine ⟨s, e3 e4, ?_⟩
    refine (congrArg Ψ₀.φ.φ ((k2 b y hyd ((k4 _ b _).1 hys)).trans ?_)).trans e5
    exact congrArg (fun z => D'.Θ ⟨b, (Ψ' b).φ.symm.φ z⟩) e2

/-- **Other charts at the pieces, another scale and another depth.** Let `Λ_b` satisfy the collar formula at the pieces `b` for one piece (`HasStraightCollar`). For given charts `X_b` at the pieces, large `σ`, neighbourhoods `U_b`, a test `𝒩` and large `L`: if `X'_b` are any charts at the pieces, and `σ'`, then `L'` are large, then an exact decomposition of `α ≅ Ψ(x)` into
members of the `X'_b` near the centres, with the scale `σ'` and the depth `L'` and near the identity for a suitable test, gives one into members of the `X_b` in `U_b`, with the scale `σ` and the depth `L`, near the identity for `𝒩`, and the collar formula has the same values. -/
theorem exists_refined (hXb : ∀ b, (Xb b).IsFull) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) {Λb : p.floorPieces → FormSpace δ → ℚ≥0} (hS : ∀ b, HasStraightCollar (Xb b) (db b) (Λb b)) :
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∀ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)), ∀ᶠ σ' in atTop,
        ∃ U' : ∀ b, Set ((Xb' b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb' b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb', ∀ᶠ L' in atTop,
          ∀ (x : X.Sp 0) (hx : x ∈ X.O) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b)))
            (D' : Decomposition stdRho L' db β' α), (∀ b, q' b ∈ U' b) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ' (q' b) (hq' b))) → D'.IsNearId Φ Φb' 𝒩' Ψ₀ Ψ' →
              ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O), (∀ b, q b ∈ U b) ∧ ∃ D : Decomposition stdRho L db (fun b => (Xb b).glued (q b) (hq b)) α, D.IsExact (fun b => normDiscs (Xb b) (db b) σ (q b) (hq b)) ∧
                D.IsNearId Φ Φb 𝒩 Ψ₀ (fun _ => Building.Iso.refl _) ∧ ∀ (e : α.Forms) (v : ℚ≥0), D'.IsCollarValue Λb e v → D.IsCollarValue Λb e v := by
  filter_upwards [exists_refined_late Φ Φb hXb hd hV hS] with σ h U hU 𝒩
  filter_upwards [h U hU 𝒩] with L h Xb' Φb'
  filter_upwards [h Xb' Φb' (NearTest.empty _ _ _ _)] with σ' ⟨U', h1, 𝒩', h2⟩
  refine ⟨U', h1, 𝒩', ?_⟩
  filter_upwards [h2] with L' h2 x hx α Ψ₀ q' hq' β' Ψ' D' a1 a2 a3
  obtain ⟨q, hq, b1, D, b2, b3, -, b4⟩ := h2 x hx α Ψ₀ q' hq' β' Ψ' D' a1 a2 a3
  exact ⟨q, hq, b1, D, b2, b3, b4⟩

end SFT.Perturbation
