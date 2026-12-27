import SFT.Perturbation.CollarExistsPush
import SFT.Perturbation.CollarExistsMove

/-!
# The support of the forms on the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 13; blueprint for the consistent perturbations, D1.4.

A form on a piece which vanishes near the free punctures and near the nodes has its support in a compact part of the core of the chart at the piece, and this part does not depend on the scale and the depth of the decomposition.

* `mem_depthLE`: the points off the discs of depth `ℓ₀` of the chart have depth `≤ ℓ₀ + 1` in the decomposition.
* `exists_rep_of_ne_zero`: the points at which such a form is not `0` have a representative in the compact part.
* `exists_supportTest`: a test which sends the compact parts of the pieces into one compact part `T` of the building, disjoint from the punctures, the nodes and the trivial cylinders.
* **`sum_eval_eq_zero`**: for a decomposition near the identity the sum of the push-forwards vanishes off `T`.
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

section Rep

variable [CompactSpace Q] {X : ChartData δ}

/-- The points of a small disc at a free puncture are the points `h_z⁻¹(ζ)`. -/
theorem exists_free_symm {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ discPart (X := X.Srf) X.𝓕.𝔅.chart X.freePts ℓ) : ∃ z, ∃ hz : z ∈ X.B.neg ∪ X.B.pos, ∃ ζ : ℂ, ‖ζ‖ < Real.exp (-2 * Real.pi * ℓ) ∧ ‖ζ‖ < 1 ∧ (X.𝓕.𝔅.free z hz).symm ζ = y := by
  obtain ⟨z, hz, h1, h2⟩ := hy
  rw [BuildingDisks.chart_free hz] at h1 h2
  exact ⟨z, hz, _, h2, h2.trans_le (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])), (X.𝓕.𝔅.free z hz).left_inv h1⟩

/-- **A form which vanishes on `W` and at the depth `ℓ₀`** is not `0` only at points with a representative off `W` and off the discs. -/
theorem exists_rep_of_ne_zero {q : X.Sp 0} {hq : q ∈ X.O} {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) {W : Set X.Srf.S} {η : (X.glued q hq).mu δ 0} (h1 : VanishesOn (p := ⟨q, hq⟩) (discPart X.𝓕.𝔅.chart X.freePts ℓ₀) η) (h2 : VanishesOn (p := ⟨q, hq⟩) W η)
    {ζ : (X.glued q hq).dom.S} (h : η.1 ζ ≠ 0) : ∃ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1), X.pr q y = ζ ∧ y ∈ (W ∪ discPart (X := X.Srf) X.𝓕.𝔅.chart X.freePts ℓ₀)ᶜ := by
  by_contra hcon
  push Not at hcon
  refine h (h2 ζ fun y hy hyz => ?_)
  by_contra hW
  have h3 : y ∈ discPart (X := X.Srf) X.𝓕.𝔅.chart X.freePts ℓ₀ := (not_not.1 (hcon y hy hyz)).resolve_left hW
  refine h (h1 ζ fun y' hy' hyz' => ?_)
  obtain ⟨z, hz, w, -, h4, h5⟩ := exists_free_symm hℓ h3
  rwa [← eq_of_pr_eq (free_symm_dom hz h4.le q) hy' ((congrArg _ h5).trans (hyz.trans hyz'.symm)), h5]

end Rep

section Place

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}
  {ρ : EndStraightening H} {L σ : ℝ} {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

/-- The compact part of the chart at a piece. -/
theorem core_support [CompactSpace Q] (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (b : p.floorPieces) {W : Set (Xb b).Srf.S} (hW : IsOpen W) (hN : (Xb b).Srf.nodalPts ⊆ W) (ℓ₀ : ℝ) :
    Core (Xb b) (W ∪ discPart (X := (Xb b).Srf) (Xb b).𝓕.𝔅.chart (Xb b).freePts ℓ₀)ᶜ := by
  refine ⟨((hW.union (isOpen_discPart _ _ _)).isClosed_compl).isCompact, fun y hy h => hy ?_⟩
  rcases h with (h | h) | h
  · rw [posAll_eq Φb b] at h
    exact Or.inr ⟨y, Or.inr h, (isDiscs_chart (Xb b) y (Or.inr h)).1, by rw [(isDiscs_chart (Xb b) y (Or.inr h)).2.1, norm_zero]; exact Real.exp_pos _⟩
  · rw [negAll_eq Φb b] at h
    exact Or.inr ⟨y, Or.inl h, (isDiscs_chart (Xb b) y (Or.inl h)).1, by rw [(isDiscs_chart (Xb b) y (Or.inl h)).2.1, norm_zero]; exact Real.exp_pos _⟩
  · exact Or.inl (hN h)

/-- **The depth in the decomposition and the depth in the chart.** -/
theorem mem_depthLE {D : Decomposition ρ L db β α} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} (hr : D.HasRatio Ψ σ) (hσ : 0 ≤ σ) {b : p.floorPieces} {ℓ₀ : ℝ} {y : (NodedSurface.sigma (Xb b).Y).S}
    (hy : y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1)) (hyd : y ∉ discPart (X := (Xb b).Srf) (Xb b).𝓕.𝔅.chart (Xb b).freePts ℓ₀) : (Ψ b).φ.symm.φ ((Xb b).pr (q b) y) ∈ D.depthLE (ℓ₀ + 1) b := by
  intro e he hD
  obtain ⟨e', rfl⟩ := exists_endAt Ψ he
  obtain ⟨y', h2, h3, h4⟩ := exists_of_mem_endDiscs hD
  obtain ⟨ζ, h5, h6, h7, -⟩ := hr e' _ h4
  have h8 : pieceAt Ψ b y = endPt Ψ e' ζ := h2.trans (Eq.trans (congrArg (fun y => (⟨e'.1.1, y⟩ : Σ b, (β b).dom.S)) ((D.φ (endAt Ψ e')).left_inv h3).symm) h6)
  obtain ⟨⟨b', z⟩, hz⟩ := e'
  have hz : z ∈ (Xb b').B.neg ∪ (Xb b').B.pos := hz
  obtain rfl : b = b' := congrArg Sigma.fst h8
  have h9 : (Xb b).pr (q b) y = (Xb b).pr (q b) (((Xb b).𝓕.𝔅.free z hz).symm ζ) := (Ψ b).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj h8).2)
  have h10 := eq_of_pr_eq (free_symm_dom hz h5.le (q b)) hy h9.symm
  have h11 : Real.exp (-2 * Real.pi * ℓ₀) ≤ ‖ζ‖ := by
    by_contra hlt
    push Not at hlt
    have ht : ζ ∈ ((Xb b).𝓕.𝔅.free z hz).target := (Xb b).𝓕.𝔅.free_target z hz (mem_closedBall_zero_iff.2 h5.le)
    refine hyd ⟨z, hz, ?_, ?_⟩
    · rw [BuildingDisks.chart_free hz, ← h10]; exact ((Xb b).𝓕.𝔅.free z hz).map_target ht
    · rw [BuildingDisks.chart_free hz, ← h10, ((Xb b).𝓕.𝔅.free z hz).right_inv ht]; exact hlt
  have h12 : ‖(endDiscs D.φ).h (endAt Ψ ⟨⟨b, z⟩, hz⟩) ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩‖ = ‖D.φ (endAt Ψ ⟨⟨b, z⟩, hz⟩) y'‖ := by
    rw [show (⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩ : Σ b, (β b).dom.S) = ⟨_, y'⟩ from h2]; exact congrArg norm (endDiscs_h D.φ _ _)
  rw [h12]
  have h13 : (1 : ℝ) ≤ Real.exp σ := Real.one_le_exp hσ
  have h14 : Real.exp (-2 * Real.pi * (ℓ₀ + 1)) ≤ Real.exp (-2 * Real.pi * ℓ₀) * (1 / 2) := by
    rw [show -2 * Real.pi * (ℓ₀ + 1) = -2 * Real.pi * ℓ₀ + -2 * Real.pi by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h15 : Real.exp (-2 * Real.pi) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h16 : Real.exp (-1) ≤ 1 / 2 := by have := Real.exp_neg_one_lt_d9; linarith
    exact h15.trans h16
  nlinarith [norm_nonneg ζ]

/-- **A test for the support**: it sends the compact parts `K_b` of the pieces into the interior of one compact part `T` of `X`, disjoint from the trivial cylinders. -/
theorem exists_supportTest (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {K : ∀ b, Set (NodedSurface.sigma (Xb b).Y).S} (hK : ∀ b, Core (Xb b) (K b)) :
    ∃ (𝒩 : PieceTest Φ Φb) (T : Set (NodedSurface.sigma X.Y).S), Core X T ∧ (∀ y ∈ T, ¬ X.B.IsTrivialCyl y) ∧ ∀ {ρ : EndStraightening H} {L : ℝ} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β α) {x : X.Sp 0} {hx : x ∈ X.O} (Ψ₀ : Building.Iso α (X.glued x hx))
      {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → ∀ b, ∀ y ∈ K b, ∃ s ∈ T, Ψ₀.φ.φ (D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩) = X.pr x s := by
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hcl : IsClosed {y | X.B.IsTrivialCyl y} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with y' hy' h
    exact hy ((X.B.isTrivialCyl_congr (connectedComponent_eq hy')).2 h)
  have h1 : ∀ b, ∃ T : Set (NodedSurface.sigma X.Y).S, IsCompact T ∧ (fun y => placeOf Φ Φb ⟨b, y⟩) '' K b ⊆ interior T ∧ T ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ ∩ {y | X.B.IsTrivialCyl y}ᶜ := fun b => by
    refine exists_compact_between ((hK b).1.image ((isOpenEmbedding_placeOf Φ Φb).continuous.comp continuous_sigmaMk)) ((X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl.inter hcl.isOpen_compl) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨placeOf_notMem Φ Φb ((hK b).2 y hy), placeOf_not_trivial Φ Φb _⟩
  choose T t1 t2 t3 using h1
  refine ⟨⟨fun _ => 1, fun b _ => K b, fun b _ => interior (T b), fun b _ => (hK b).1, fun b _ => (hK b).2, fun _ _ => isOpen_interior, fun b _ y hy s hs => by rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact t2 b ⟨y, hy, rfl⟩⟩, ⋃ b, T b, ⟨isCompact_iUnion t1, fun y hy => ?_⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨b, hy⟩ := mem_iUnion.1 hy
    exact (t3 b hy).1
  · obtain ⟨b, hy⟩ := mem_iUnion.1 hy
    exact (t3 b hy).2
  · intro ρ L d β α D x hx Ψ₀ q hq Ψ h b y hy
    obtain ⟨s, h1, h2⟩ := h b 0 y hy
    exact ⟨s, mem_iUnion.2 ⟨b, interior_subset h1⟩, h2⟩

variable [HasProperEmbedding E Q]

/-- **The sum of the push-forwards vanishes off `T`.** -/
theorem sum_eval_eq_zero {D : Decomposition ρ L db β (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {K : ∀ b, Set (NodedSurface.sigma (Xb b).Y).S} {T : Set (NodedSurface.sigma X.Y).S}
    (hT : ∀ b, ∀ y ∈ K b, ∃ s ∈ T, D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩ = X.pr x s) {ℓ : ℝ} {η : ∀ b, (β b).Forms} {θ : p.floorPieces → (X.glued x hx).Forms} (hθ : ∀ b, D.IsPushForm b ℓ (η b) (θ b))
    (hη : ∀ b y v, (η b).eval y v ≠ 0 → ∃ y' ∈ K b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y') = y) {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (hD : D.IsExact N) (hL : 0 < L)
    {ζ : (X.glued x hx).dom.S} (hζ : ∀ s ∈ T, X.pr x s ≠ ζ) (v : E2) : (∑ b, θ b).eval ζ v = 0 := by
  rw [eval_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : ∃ y ∈ D.core b, D.Θ ⟨b, y⟩ = ζ
  · obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨w, rfl⟩ := (hD.isLocalHolIso hL (core_shallow (by linarith) hy)).tm_surjective v
    obtain ⟨c, hc⟩ := (hθ b).mul y hy
    rw [hc w]
    by_contra h1
    obtain ⟨y', h2, h3⟩ := hη b y w fun h => h1 (by rw [h, smul_zero])
    obtain ⟨s, h4, h5⟩ := hT b y' h2
    exact hζ s h4 (h5.symm.trans (by rw [h3]))
  · push Not at h
    exact (hθ b).off ζ h v

end Place

end SFT.Perturbation
