import SFT.Invariance.VisibleAlong
import SFT.Perturbation.CollarExistsVisible

/-!
# The pieces do not reach the trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.

The statement of `CollarExistsVisible.lean` with the larger sets `hiddenT x ℓ` instead of `hidden x ℓ`.

* `notMem_hiddenT_nodal`: the necks at the nodes of the pieces do not enter these sets.
* **`exists_visibleT`**: there are decompositions near the identity whose points of depth `< L + 4` come from points of small depth on the pieces of the centre.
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

/-! ## 1. Points which do not lie deep in a neck -/

theorem isClosed_trivialCyl (X : ChartData δ) : IsClosed {y | X.B.IsTrivialCyl y} := by
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with y' hy' h
  exact hy ((X.B.isTrivialCyl_congr (connectedComponent_eq hy')).2 h)

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-- The trivial cylinders lie in `punctSet`. -/
theorem mem_punctSet_of_trivial {t : ℝ} {s : (NodedSurface.sigma X.Y).S} (h : X.B.IsTrivialCyl s) : s ∈ punctSet Φ Φb t fun _ => True := by
  obtain ⟨z₁, a1, z₂, a2, a3, -⟩ := BuildingData.IsTrivialCyl.exists_punct X.hB h
  exact Or.inl ⟨h, z₁, Or.inl a1, a3, trivial⟩

variable {ρ : EndStraightening H} {L σ ε₀ : ℝ} {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The necks of `β_b` at the nodes of the piece do not enter the sets `hiddenT`**, if one point of them, on the circle of radius `½`, is mapped to a point off the punctures. -/
theorem notMem_hiddenT_nodal {D : Decomposition ρ L db β α} {Ψ₀ : Building.Iso α (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (hr : D.HasRatio Ψ σ) (hσ : 0 ≤ σ)
    (hL0 : 0 < L) (hL : Real.exp (-2 * Real.pi * (L + 4)) < 1 / 25000) (hD : D.IsExact N) (hN : IsNearCentre Φ Φb σ ε₀ x hx) (hT : IsThin (T := (X.glued x hx).dom.S) (fun i e => X.pr x '' thinSet Φ Φb σ i e) (fun y => Ψ₀.φ.φ (D.Θ y)) (endPt Ψ) (baseRad σ))
    {b : p.floorPieces} {z : Ends (Xb b).B} (hz : z.1 ∈ (NodedSurface.sigma (Xb b).Y).nodalPts) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) (hd₀ : ((Xb b).𝓕.𝔅.chart z.1).symm w₀ ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1))
    (hs : ∃ s ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, s ∉ punctSet Φ Φb (baseRad σ * 5 ^ 3) (fun _ => True) ∧ Ψ₀.φ.φ (D.Θ (pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w₀))) = X.pr x s)
    {ℓ : ℝ} (hℓ : Real.exp (-2 * Real.pi * ℓ) < ε₀) {y : (NodedSurface.sigma (Xb b).Y).S} (hy : y ∈ (Xb b).𝓕.𝔅.ends.D z) (hyd : y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1)) : Ψ₀.φ.φ (D.Θ (pieceAt Ψ b y)) ∉ hiddenT x ℓ := by
  intro hdeep
  have : Finite p.floorPieces := inferInstance
  have hfin : Finite (Ends X.B) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).to_subtype
  have hND := hr.neckData hσ hL hD Ψ₀
  have hG := isEndGluing_proj (𝔅 := X.𝓕.𝔅) X.hB (X.𝓕.agrees_parO x) (gluePart_univ (gluePar x.1))
  rw [image_proj_univ (X.𝓕.agrees_parO x)] at hG
  -- the connected set
  set c : ℂ := (gluePar (q b).1).at' z.1 with hc
  let A : Set ℂ := {w | ‖w‖ < 1 ∧ (c ≠ 0 → ‖c‖ < ‖w‖)}
  have hA : IsPreconnected A := by
    by_cases h0 : c = 0
    · have : A = ball 0 1 := Set.ext fun w => ⟨fun h => mem_ball_zero_iff.2 h.1, fun h => ⟨mem_ball_zero_iff.1 h, fun h1 => absurd h0 h1⟩⟩
      rw [this]; exact (convex_ball _ _).isPreconnected
    · have : A = {w | ‖c‖ < ‖w‖ ∧ ‖w‖ < 1} := Set.ext fun w => ⟨fun h => ⟨h.2 h0, h.1⟩, fun h => ⟨h.2, fun _ => h.1⟩⟩
      rw [this]; exact isPreconnected_annulus (norm_nonneg _)
  have hdomD : ∀ w, ‖w‖ < 1 → ((Xb b).𝓕.𝔅.chart z.1).symm w ∈ (Xb b).𝓕.𝔅.ends.D z := fun w hw => mem_ends_symm.2 ⟨w, hw, rfl⟩
  have hdq := dom_ends (𝔅 := (Xb b).𝓕.𝔅) (Xb b).hB (gluePart_univ (gluePar (q b).1))
  rw [univ_inter] at hdq
  have hAdom : ∀ w, ‖w‖ < 1 → (((Xb b).𝓕.𝔅.chart z.1).symm w ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) ↔ w ∈ A) := fun w hw => by
    rw [← hdq]
    constructor
    · intro h
      refine ⟨hw, fun h0 => ?_⟩
      have h1 := h.2 z ⟨hz, h0, mem_univ _⟩ h0 (hdomD w hw)
      rwa [one_mul, ends_h_symm _ hw.le] at h1
    · intro h
      refine ⟨mem_univ _, fun e he h0 hpe => ?_⟩
      obtain rfl := (isDiscs_ends (𝔅 := (Xb b).𝓕.𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj e trivial z trivial _ hpe (hdomD w hw)
      rw [one_mul, ends_h_symm _ hw.le]; exact h.2 h0
  let g : ℂ → (X.glued x hx).dom.S := fun w => Ψ₀.φ.φ (D.Θ (pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w)))
  have hnD : ∀ w ∈ A, (∀ (e : chartEnds Xb) (ζ : ℂ), ‖ζ‖ < 1 → pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w) ≠ endPt Ψ e ζ) ∧ ∀ e ∈ freeEnds β, pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w) ∉ (endDiscs D.φ).D e := fun w hw =>
    node_notMem_disc hr hz (hdomD w hw.1) ((hAdom w hw.1).2 hw)
  have hsh : ∀ w ∈ A, pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w) ∈ D.shallow (L + 4) := fun w hw e he h => absurd h ((hnD w hw).2 e he)
  have hgc : ContinuousOn g A := fun w hw => by
    have h1 : ContinuousAt ((Xb b).𝓕.𝔅.chart z.1).symm w := ((Xb b).𝓕.𝔅.chart z.1).continuousAt_symm (((Xb b).𝓕.𝔅.isHolChart z.2).2 (mem_closedBall_zero_iff.2 hw.1.le))
    have h2 := MultiDisks.continuousAt_proj ((Xb b).𝓕.agrees_parO (q b)) ((hAdom w hw.1).2 hw)
    have h3 := (D.map_nhds_dom (hD.shallow_dom hL0 (hsh w hw))).le
    have h4 : ContinuousAt (fun y => pieceAt Ψ b y) (((Xb b).𝓕.𝔅.chart z.1).symm w) := (continuous_sigmaMk (σ := fun b => (β b).dom.S)).continuousAt.comp ((Ψ b).φ.symm.φ.continuous.continuousAt.comp h2)
    have h5 : ContinuousAt (fun w => pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w)) w := ContinuousAt.comp (g := fun y => pieceAt Ψ b y) h4 h1
    have h6 : ContinuousAt (fun w => D.Θ (pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w))) w := ContinuousAt.comp (g := D.Θ) h3 h5
    exact (Ψ₀.φ.φ.continuous.continuousAt.comp h6).continuousWithinAt
  have hM : IsPreconnected (g '' A) := hA.image g hgc
  -- it does not meet the thin sets
  have hV : ∀ e, Disjoint (g '' A) (X.pr x '' thinSet Φ Φb σ 3 e) := fun e => by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨ζ, h2, h3, h4⟩ := hND.shell hT (i := 2) le_rfl e _ h
    have h5 : baseRad σ ≤ ‖ζ‖ := by
      have := baseRad_pos σ
      nlinarith
    have hrd : pieceAt Ψ b (((Xb b).𝓕.𝔅.chart z.1).symm w) ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ := ⟨mem_univ _, fun e' he' _ h' => absurd h' ((hnD w hw).2 e' (D.ends he'))⟩
    have h6 := hND.eq_of_shell h3.le h5 hrd h4.symm
    exact (hnD w hw).1 e ζ (h3.trans (hND.rad_lt_one (by norm_num))) h6
  -- a hidden point
  obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hy
  have hwA := (hAdom w hw).1 hyd
  have hdX := dom_ends (𝔅 := X.𝓕.𝔅) X.hB (gluePart_univ (gluePar x.1))
  rw [univ_inter] at hdX
  obtain ⟨s', h1, h2⟩ := exists_shallow hG hN.sep.ε_pos (fun e he => hN.small e he) (g w)
  have h3 : s' ∈ punctSet Φ Φb (baseRad σ * 5 ^ 3) (fun _ => True) := (hdeep s' (shallow_dom h1) h2).elim (mem_punctSet_of_discPart hN.sep hℓ) mem_punctSet_of_trivial
  have h4 := hN.subset (P := fun _ => True) ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ hM hV ⟨s', h1, h3, by rw [show X.pr x s' = g w from h2]; exact mem_image_of_mem g hwA⟩
  obtain ⟨s, h5, h6, h7⟩ := hs
  exact h6 (h4 s h5 (h7 ▸ mem_image_of_mem g ((hAdom w₀ hw₀).1 hd₀)))

variable {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {Λb : p.floorPieces → FormSpace δ → ℚ≥0}

/-- **Decompositions near the identity whose points of depth `< L + 4` come from the pieces of the centre**: `exists_visible` for the sets `hiddenT x ℓ`, which contain also the points of the trivial cylinders of the centre. -/
theorem exists_visibleT (hX : X.AreaNear) (hXb : ∀ b, (Xb b).IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) (hS : ∀ b, HasStraightCollar (Xb b) (db b) (Λb b))
    (hE : NearExact Φ Φb db) : ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ ℓ : ℝ, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O), (∀ b, q b ∈ U b) ∧ ∃ D : Decomposition stdRho L db (fun b => (Xb b).glued (q b) (hq b)) (X.glued x hx), D.IsExact (fun b => normDiscs (Xb b) (db b) σ (q b) (hq b)) ∧
        D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) (fun _ => Building.Iso.refl _) ∧ ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ hiddenT x ℓ := by
  classical
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  filter_upwards [exists_refined_late Φ Φb hXb hd hV hS, exists_nearCentre hX Φ Φb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0] with σ h1 ⟨ε₀, h2⟩ h3 hσ U hU 𝒩
  have hsep := (h2.self_of_nhds X.center_mem).sep
  obtain ⟨𝒩₁, hthin⟩ := exists_thin (ρ := stdRho) (Φ := Φ) (Φb := Φb) hσ
  -- the points `y_i` at the nodes, with the coordinate `½`
  let ι : Type := Σ b, {z : Ends (Xb b).B // z.1 ∈ (NodedSurface.sigma (Xb b).Y).nodalPts}
  have hι : Finite ι := by
    have : ∀ b, Finite (Ends (Xb b).B) := fun b => ((Xb b).hB.finite_punct.union (NodedSurface.sigma (Xb b).Y).finite_nodalPts).to_subtype
    infer_instance
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  let yi : ∀ i : ι, (NodedSurface.sigma (Xb i.1).Y).S := fun i => ((Xb i.1).𝓕.𝔅.chart i.2.1.1).symm (1 / 2)
  have hyD : ∀ i : ι, yi i ∈ (Xb i.1).𝓕.𝔅.ends.D i.2.1 := fun i => mem_ends_symm.2 ⟨_, hhalf, rfl⟩
  have hyn : ∀ i : ι, yi i ∉ (Xb i.1).B.punct ∪ (NodedSurface.sigma (Xb i.1).Y).nodalPts := fun i h => by
    have a1 : yi i ∈ (Xb i.1).𝓕.𝔅.ends.D ⟨yi i, h⟩ := mem_ends_symm.2 ⟨0, by rw [norm_zero]; exact one_pos, chart_symm_zero_of h⟩
    have a2 := (isDiscs_ends (𝔅 := (Xb i.1).𝓕.𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj _ trivial _ trivial _ a1 (hyD i)
    have a3 : yi i = i.2.1.1 := congrArg Subtype.val a2
    have a4 : (Xb i.1).𝓕.𝔅.ends.h i.2.1 (yi i) = 1 / 2 := ends_h_symm _ hhalf.le
    have a5 : (Xb i.1).𝓕.𝔅.ends.h i.2.1 i.2.1.1 = 0 := by
      have h5 := ends_h_symm (𝔅 := (Xb i.1).𝓕.𝔅) i.2.1 (w := 0) (by rw [norm_zero]; exact zero_le_one)
      rwa [chart_symm_zero_of i.2.1.2] at h5
    rw [a3, a5] at a4
    norm_num at a4
  have hG : ∀ i : ι, ∃ T : Set (NodedSurface.sigma X.Y).S, IsCompact T ∧ placeOf Φ Φb ⟨i.1, yi i⟩ ∈ interior T ∧ T ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ (punctSet Φ Φb (baseRad σ * 5 ^ 3) (fun _ => True) ∪ punctRim Φ Φb (baseRad σ * 5 ^ 3))ᶜ := fun i => by
    obtain ⟨T, t1, t2, t3⟩ := exists_compact_subset (((X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl).inter (isClosed_punctSet (Φ := Φ) (Φb := Φb) (P := fun _ => True) hsep.t_pos hsep.t_lt).isOpen_compl)
      (show placeOf Φ Φb ⟨i.1, yi i⟩ ∈ _ from ⟨placeOf_notMem Φ Φb (hyn i), node_notMem_punctSet hsep.t_lt i.2.2 (hyD i)⟩)
    exact ⟨T, t1, t2, t3⟩
  choose T t1 t2 t3 using hG
  obtain ⟨𝒩₂, h𝒩₂⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : ι => {(⟨i.1, yi i⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S)}) (fun i => interior (T i)) (fun i => isCompact_singleton) (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hyn i) (fun i => isOpen_interior)
    (fun i y hy s hs => by rw [mem_singleton_iff.1 hy] at hs; rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact t2 i)
  have hUi : ∀ b, U b ∩ ({q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q} ∩ {q | ∀ z : {z : Ends (Xb b).B // z.1 ∈ (NodedSurface.sigma (Xb b).Y).nodalPts}, yi ⟨b, z⟩ ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1)}) ∈ 𝓝 (Xb b).center := fun b => by
    have : Finite (Ends (Xb b).B) := ((Xb b).hB.finite_punct.union (NodedSurface.sigma (Xb b).Y).finite_nodalPts).to_subtype
    refine inter_mem (hU b) (inter_mem (h3 b) (eventually_all.2 fun z => ?_))
    exact (CenterFam.visible_center (A := (Xb b).toFam) (K := {yi ⟨b, z⟩}) ⟨isCompact_singleton, fun y hy => by rw [mem_singleton_iff.1 hy]; exact hyn ⟨b, z⟩⟩).mono fun q hq => (hq _ rfl).1
  have hexp : Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * L)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  filter_upwards [h1 _ hUi (NearTest.union (NearTest.union 𝒩 𝒩₁) 𝒩₂), eventually_gt_atTop 0, (hexp.comp (tendsto_atTop_add_const_right _ 4 tendsto_id)).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num)] with L h1 hL0 hL
  have hL : Real.exp (-2 * Real.pi * (L + 4)) < 1 / 25000 := hL
  -- the test chosen after `L`
  set η : ℝ := Real.exp (-2 * Real.pi * (L + 4)) / (4 * Real.exp σ) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 4 * Real.exp σ * η = Real.exp (-2 * Real.pi * (L + 4)) := by rw [hη]; field_simp
  have hK : IsCompact (⋃ b, (fun y => placeOf Φ Φb ⟨b, y⟩) '' outer (Xb b) η) := isCompact_iUnion fun b => (core_outer Φb b hη0).1.image ((isOpenEmbedding_placeOf Φ Φb).continuous.comp continuous_sigmaMk)
  obtain ⟨T₂, s1, s2, s3⟩ := exists_compact_between hK ((X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl.inter (isClosed_trivialCyl X).isOpen_compl) (by
    refine iUnion_subset fun b => ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨placeOf_notMem Φ Φb ((core_outer Φb b hη0).2 y hy), placeOf_not_trivial Φ Φb _⟩)
  let 𝒩₃ : PieceTest Φ Φb := ⟨fun _ => 1, fun b _ => outer (Xb b) η, fun _ _ => interior T₂, fun b _ => (core_outer Φb b hη0).1, fun b _ => (core_outer Φb b hη0).2, fun _ _ => isOpen_interior, fun b _ y hy s hs => by
    rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact s2 (mem_iUnion.2 ⟨b, y, hy, rfl⟩)⟩
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_discPart_disjoint (X := X.Srf) X.hB.finite_punct (fun z _ => isHolChart_discs X z) (K := T₂) s1.isClosed fun z hz h => (s3 h).1 (Or.inl hz)
  obtain ⟨ℓ₁, hℓ₁⟩ := (hexp.eventually_lt_const hsep.ε_pos).exists
  -- a decomposition with a larger depth
  obtain ⟨σ', ⟨U', u1, 𝒩', h4⟩, h5⟩ := ((h1 Xb Φb 𝒩₃).and hE).exists
  obtain ⟨L', h4, h5⟩ := (h4.and (h5 U' u1 𝒩')).exists
  refine ⟨max ℓ₁ ℓ₂, ?_⟩
  filter_upwards [hthin, h2, h5, CenterFam.visible_center (A := X.toFam) (K := T₂) ⟨s1, fun y hy => (s3 hy).1⟩, eventually_all.2 fun i => eventually_shallow (K := T i) ⟨t1 i, fun y hy => (t3 i hy).1⟩ hsep.ε_pos] with x k1 k2 k3 k4 k5 hx
  obtain ⟨q', hq', β', Ψ', a1, D', a2, a3⟩ := k3 hx
  obtain ⟨q, hq, b1, D, b2, b3, b4, -⟩ := h4 x hx _ (Building.Iso.refl _) q' hq' β' Ψ' D' a1 a2 a3
  refine ⟨q, hq, fun b => (b1 b).1, D, b2, b3.left.left, ?_⟩
  -- the ratios
  have b5 : D.IsExact (fun b => pullDiscs (Building.Iso.refl ((Xb b).glued (q b) (hq b))) (normDiscs (Xb b) (db b) σ (q b) (hq b))) := b2.mono fun b x _ h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  have hr : D.HasRatio (fun b => Building.Iso.refl ((Xb b).glued (q b) (hq b))) σ := fun e _ hw => Decomposition.exists_ratio_end b5 (fun b => (b1 b).2.1) e hw
  have hND := hr.neckData hσ hL b2 (Building.Iso.refl _)
  rintro ⟨b, y⟩ hy
  obtain ⟨y, hyd, rfl⟩ : ∃ y' ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1), (Xb b).pr (q b) y' = y := ChartData.exists_pr _ y
  by_cases hyo : y ∈ outer (Xb b) η
  · -- a point of the test
    obtain ⟨s, c1, c2⟩ := b4 b 0 y hyo hyd hy
    intro hdeep
    rcases hdeep s (k4 s (interior_subset c1)).1 c2.symm with h | h
    · exact hℓ₂ s (interior_subset c1) (discPart_anti _ _ (le_max_right ℓ₁ ℓ₂) h)
    · exact (s3 (interior_subset c1)).2 h
  · have hyo : (∃ z : Ends (Xb b).B, z.1 ∈ (NodedSurface.sigma (Xb b).Y).nodalPts ∧ y ∈ ((Xb b).𝓕.𝔅.chart z.1).source ∧ ‖(Xb b).𝓕.𝔅.chart z.1 y‖ < 1 / 2) ∨
        ∃ z, ∃ hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos, y ∈ ((Xb b).𝓕.𝔅.free z hz).source ∧ ‖(Xb b).𝓕.𝔅.free z hz y‖ < η := by
      by_contra h
      push Not at h
      exact hyo ⟨fun z hz h' => (h.1 z hz h'.1).not_gt h'.2, fun z hz h' => (h.2 z hz h'.1).not_gt h'.2⟩
    rcases hyo with ⟨z, hz, c1, c2⟩ | ⟨z, hz, c1, c2⟩
    · -- a point in a neck at a node
      let i : ι := ⟨b, z, hz⟩
      obtain ⟨s, c3, c4⟩ := h𝒩₂ (fun y V => ∃ s ∈ V, (Building.Iso.refl (X.glued x hx)).φ.φ (D.Θ ⟨y.1, (Building.Iso.refl ((Xb y.1).glued (q y.1) (hq y.1))).φ.symm.φ ((Xb y.1).pr (q y.1) y.2)⟩) = X.pr x s) b3.right i _ rfl
      refine fun hdeep => notMem_hiddenT_nodal (Ψ₀ := Building.Iso.refl _) hr hσ hL0 hL b2 (k2 hx) (k1 hx L _ (Building.Iso.refl _) q hq _ (fun _ => Building.Iso.refl _) db D b3.left.right) hz hhalf ((b1 b).2.2 ⟨z, hz⟩)
        ⟨s, k5 i (interior_subset c3), fun h => (t3 i (interior_subset c3)).2 (Or.inl h), c4⟩ hℓ₁ ⟨c1, c2.trans (by norm_num)⟩ hyd (hiddenT_anti x (le_max_left ℓ₁ ℓ₂) hdeep)
    · -- the points near a free puncture have larger depth
      exfalso
      let e : chartEnds Xb := ⟨⟨b, z⟩, hz⟩
      have c3 : (⟨b, (Xb b).pr (q b) y⟩ : Σ b, ((Xb b).glued (q b) (hq b)).dom.S) = endPt (fun b => Building.Iso.refl ((Xb b).glued (q b) (hq b))) e ((Xb b).𝓕.𝔅.free z hz y) := by
        change _ = (⟨b, (Xb b).pr (q b) (((Xb b).𝓕.𝔅.free z hz).symm _)⟩ : Σ b, ((Xb b).glued (q b) (hq b)).dom.S)
        rw [((Xb b).𝓕.𝔅.free z hz).left_inv c1]
      have c4 : 4 * Real.exp σ * ‖(Xb b).𝓕.𝔅.free z hz y‖ < Real.exp (-2 * Real.pi * (L + 4)) := by
        rw [← hη1]; exact mul_lt_mul_of_pos_left c2 (by positivity)
      obtain ⟨c5, -, c6⟩ := hND.coord e (c4.trans (hL.trans (by norm_num)))
      have c7 := hy _ (endAt_mem _ e) (c3 ▸ c5)
      rw [c3] at c7
      have := Real.exp_pos (-2 * Real.pi * (L + 4))
      linarith

end SFT.Perturbation
