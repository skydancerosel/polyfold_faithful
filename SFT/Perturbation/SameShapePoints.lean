import SFT.Perturbation.SameShapeImage

/-!
# The additional points of a decomposition near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

At an additional point `z` of a chart `X_b` the map of every member satisfies `h_z(u) = 0`, with the function `h_z` of a submanifold of codimension two, and `d(h_z ∘ u)` is bijective at the centre.

* `eventually_injOn_snd`: a map of class `C¹` with injective derivative in the second variable is injective in this variable near a point, uniformly in the first variable.
* **`exists_nhds_zero`**: near the place of `z` the function `h_z ∘ u` has at most one zero, for all members of `X` near the centre.
* `constraint_eq_zero`: the members of `X_b` satisfy the constraint.
* **`exists_pointTest`**: the images of the additional points are the same for all decompositions near the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData BuildingFamily

/-! ## 1. Injectivity in one variable -/

/-- **Injectivity in the second variable**, near a point and uniformly in the first variable. -/
theorem eventually_injOn_snd {P W V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : P × W → V} {p₀ : P} {w₀ : W}
    (hF : ContDiffAt ℝ 1 F (p₀, w₀)) (hi : Injective (fderiv ℝ (fun w => F (p₀, w)) w₀)) : ∃ O ∈ 𝓝 w₀, ∀ᶠ p in 𝓝 p₀, InjOn (fun w => F (p, w)) O := by
  have h1 := hF.hasStrictFDerivAt one_ne_zero
  set F' := fderiv ℝ F (p₀, w₀) with hF'
  have h2 : fderiv ℝ (fun w => F (p₀, w)) w₀ = F'.comp (ContinuousLinearMap.inr ℝ P W) := by
    have a1 : HasFDerivAt (fun w : W => (p₀, w)) (ContinuousLinearMap.inr ℝ P W) w₀ := (hasFDerivAt_const p₀ w₀).prodMk (hasFDerivAt_id w₀)
    exact (h1.hasFDerivAt.comp w₀ a1).fderiv
  rw [h2] at hi
  obtain ⟨K, hK, h3⟩ := (F'.comp (ContinuousLinearMap.inr ℝ P W)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hi)
  have hK' : (0 : ℝ) < K := hK
  have h4 := h1.isLittleO.def (c := (K : ℝ)⁻¹ / 2) (by positivity)
  rw [nhds_prod_eq, nhds_prod_eq] at h4
  obtain ⟨u, hu, hu'⟩ := mem_prod_self_iff.1 h4
  obtain ⟨A, hA, O, hO, h5⟩ := mem_prod_iff.1 hu
  refine ⟨O, hO, mem_of_superset hA fun p hp w hw w' hw' h => ?_⟩
  have h6 := hu' (mk_mem_prod (h5 (mk_mem_prod hp hw)) (h5 (mk_mem_prod hp hw')))
  have h7 : ‖F (p, w) - F (p, w') - F' ((p, w) - (p, w'))‖ ≤ (K : ℝ)⁻¹ / 2 * ‖((p, w) - (p, w') : P × W)‖ := h6
  have h8 : ((p, w) - (p, w') : P × W) = (0, w - w') := by rw [Prod.mk_sub_mk, sub_self]
  have h9 : F (p, w) = F (p, w') := h
  rw [h8, h9, sub_self, zero_sub, norm_neg, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h7
  have h10 := h3.le_mul_dist w w'
  have h11 : dist ((F'.comp (ContinuousLinearMap.inr ℝ P W)).toLinearMap w) ((F'.comp (ContinuousLinearMap.inr ℝ P W)).toLinearMap w') = ‖F' (0, w - w')‖ := by
    rw [dist_eq_norm, ← map_sub]; rfl
  rw [h11, dist_eq_norm] at h10
  have h12 : (K : ℝ) * ‖F' (0, w - w')‖ ≤ K * ((K : ℝ)⁻¹ / 2 * ‖w - w'‖) := mul_le_mul_of_nonneg_left h7 hK'.le
  have h13 : (K : ℝ) * ((K : ℝ)⁻¹ / 2 * ‖w - w'‖) = ‖w - w'‖ / 2 := by field_simp
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 2. The map near the centre -/

/-- **The map of the building** on compact sets of the core, in terms of `ũ`. -/
theorem eventually_emb (X : ChartData δ) {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) : ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ y ∈ K,
    y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ X.L.emb ((X.glued x hx).data.u (X.pr x y)) = (uOf x y).2 := by
  filter_upwards [visible_center (X := X) hK] with x h hx y hy
  obtain ⟨h1, h2⟩ := h hx y hy
  refine ⟨h1, (emb_glued hx h1 fun h3 => hK.2 y hy (Or.inl h3)).trans ?_⟩
  have h3 : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO x) x.1 (X.pr x y) = repVal X.𝓕.𝔅 X.L X.β x.1 y := glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO x) X.hβ x.1 h1
  have h4 := (congrArg Prod.snd h3).trans (congrArg Prod.snd h2)
  exact h4

/-- **The members of a chart satisfy the constraints of the first kind.** -/
theorem constraint_eq_zero (X : ChartData δ) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.P) : ∀ᶠ q : X.Sp 0 in 𝓝 X.center, ∀ hq : q ∈ X.O, z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) ∧ (X.K.type z).H.h ((X.glued q hq).data.u (X.pr q z)) = 0 := by
  have hzK : z ∈ X.K.pts := Finset.mem_coe.1 (X.pts_eq.symm.subset hz)
  have h0 : Core X {z} := ⟨isCompact_singleton, fun y hy h => (X.con z hzK).1 (by
    rw [mem_singleton_iff.1 hy] at h
    exact union_subset BuildingData.punct_subset_special subset_union_right h)⟩
  filter_upwards [eventually_emb X h0] with q h hq
  obtain ⟨h1, h2⟩ := h hq z rfl
  refine ⟨h1, ?_⟩
  obtain ⟨-, -, h3, -, h4⟩ := (mem_O_iff.1 hq).1
  have h5 := X.K.sat_kap (L := X.L) (hB := X.hB) h3
  rw [h4] at h5
  obtain ⟨h6, h7, -⟩ := h5 z hzK
  have h8 : (mapOf δ X.𝓕.𝔅 X.L X.hB q.1.2.2 z).2 = X.L.emb ((X.glued q hq).data.u (X.pr q z)) := h2.symm
  rw [h8] at h6 h7
  rw [← ((X.K.type z).C.pr_emb _ h6).2]
  exact h7

section Place

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

theorem contMDiff_placeOf (b : p.floorPieces) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => placeOf Φ Φb ⟨b, y⟩) := by
  obtain ⟨Ξ, h⟩ := exists_centreIso Φb b
  have h2 : (fun y => placeOf Φ Φb ⟨b, y⟩) = fun y => (readIso Φ).φ.symm.φ (p.pieceIncl b (Ξ.φ.φ y)) := funext fun y => congrArg _ (h y)
  rw [h2]
  exact (readIso Φ).φ.symm.φ.contMDiff.comp ((p.agree_piece b).emb.smooth.comp Ξ.φ.φ.contMDiff)

theorem u_placeOf (b : p.floorPieces) {y : (NodedSurface.sigma (Xb b).Y).S} (hy : y ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) : X.B.u (placeOf Φ Φb ⟨b, y⟩) = (Xb b).B.u y := by
  obtain ⟨Ξ, h⟩ := exists_centreIso Φb b
  have h1 : p.data.u ((readIso Φ).φ.φ (placeOf Φ Φb ⟨b, y⟩)) = X.B.u (placeOf Φ Φb ⟨b, y⟩) := (readIso Φ).comm_u _ fun h => placeOf_notMem Φ Φb hy (Or.inl h)
  have h2 : (p.piece b).data.u (Ξ.φ.φ y) = (Xb b).B.u y := Ξ.comm_u _ fun h => hy (Or.inl h)
  rw [← h1, ← h2, readIso_placeOf, h, (p.agree_piece b).u]

/-! ## 3. Zeros of the constraint -/

variable [CompactSpace Q]

/-- **At most one zero** of `h ∘ u` near the place of `z`, for the members near the centre, if `d(h ∘ u)` is injective at the centre. -/
theorem exists_nhds_zero {d : ℕ} {f : Q → RN d} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN d) ∞ f) (b : p.floorPieces) {z : (NodedSurface.sigma (Xb b).Y).S} (hz : z ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts)
    (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN d) (fun y => f ((Xb b).B.u y)) z)) :
    ∃ V : Set (NodedSurface.sigma X.Y).S, IsOpen V ∧ placeOf Φ Φb ⟨b, z⟩ ∈ V ∧ ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ∀ hx : x ∈ X.O, ∀ s ∈ V, ∀ s' ∈ V,
      (s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) ∧ (f ((X.glued x hx).data.u (X.pr x s)) = f ((X.glued x hx).data.u (X.pr x s')) → s = s') := by
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_extension (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion : IsProperEmbedding E X.L.emb) hf
  obtain ⟨K, hK, hKi, hKs⟩ := exists_compact_subset (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed.isOpen_compl (placeOf_notMem Φ Φb hz)
  have hcore : Core X K := ⟨hK, fun y hy => hKs hy⟩
  set φ := chartAt E2 z with hφ
  have hzφ : z ∈ φ.source := mem_chart_source E2 z
  have hw : φ z ∈ φ.target := φ.map_source hzφ
  have e0 : φ.symm (φ z) = z := φ.left_inv hzφ
  let F : X.Sp 0 × E2 → RN d := fun a => G (uOf a.1 (placeOf Φ Φb ⟨b, φ.symm a.2⟩)).2
  -- `F` is of class `C¹`
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ.symm (φ z) := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := z)).contMDiffAt (φ.open_target.mem_nhds hw)
  have hF : ContDiffAt ℝ 1 F (X.center, φ z) := by
    have a1 : ContMDiffAt 𝓘(ℝ, X.Sp 0 × E2) 𝓘(ℝ, E2) 1 (fun a : X.Sp 0 × E2 => placeOf Φ Φb ⟨b, φ.symm a.2⟩) (X.center, φ z) := by
      have b1 : ContMDiffAt 𝓘(ℝ, X.Sp 0 × E2) 𝓘(ℝ, E2) 1 (fun a : X.Sp 0 × E2 => a.2) (X.center, φ z) := contDiffAt_snd.contMDiffAt
      have b2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun w => placeOf Φ Φb ⟨b, φ.symm w⟩) (φ z) :=
        (((contMDiff_placeOf Φ Φb b).contMDiffAt (x := φ.symm (φ z))).comp (φ z) hs).of_le (by exact_mod_cast le_top)
      exact ContMDiffAt.comp (g := fun w => placeOf Φ Φb ⟨b, φ.symm w⟩) (X.center, φ z) b2 b1
    have a2 : ContMDiffAt 𝓘(ℝ, X.Sp 0 × E2) (𝓘(ℝ, X.Sp 0).prod 𝓘(ℝ, E2)) 1 (fun a : X.Sp 0 × E2 => (a.1, placeOf Φ Φb ⟨b, φ.symm a.2⟩)) (X.center, φ z) :=
      ContMDiffAt.prodMk contDiffAt_fst.contMDiffAt a1
    have a3 := (Change.isFam_uOf X hcore X.center_mem).map _ (interior_subset hKi)
    have a3' : ContMDiffAt (𝓘(ℝ, X.Sp 0).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN X.N) 1 (fun q : X.Sp 0 × (NodedSurface.sigma X.Y).S => uOf q.1 q.2) (X.center, placeOf Φ Φb ⟨b, φ.symm (φ z)⟩) := by
      rw [e0]; exact a3
    have a4 : ContDiffAt ℝ 1 (fun a : X.Sp 0 × E2 => uOf a.1 (placeOf Φ Φb ⟨b, φ.symm a.2⟩)) (X.center, φ z) := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (X.center, φ z) a3' a2)
    exact (hG.contDiffAt.of_le (by exact_mod_cast le_top)).comp _ a4.snd
  -- the derivative at the centre
  have hFc : (fun w => F (X.center, w)) =ᶠ[𝓝 (φ z)] fun w => f ((Xb b).B.u (φ.symm w)) := by
    have a1 : ∀ᶠ y in 𝓝 (φ.symm (φ z)), y ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts := by
      rw [e0]; exact ((Xb b).hB.finite_punct.union (NodedSurface.sigma (Xb b).Y).finite_nodalPts).isClosed.isOpen_compl.mem_nhds hz
    filter_upwards [(φ.continuousAt_symm hw).eventually a1] with w h1
    have h2 : (uOf X.center (placeOf Φ Φb ⟨b, φ.symm w⟩)).2 = X.L.emb (X.B.u (placeOf Φ Φb ⟨b, φ.symm w⟩)) := congrArg Prod.snd (X.h₀.1 _ fun h => placeOf_notMem Φ Φb h1 (Or.inl h))
    change G (uOf X.center (placeOf Φ Φb ⟨b, φ.symm w⟩)).2 = _
    rw [h2, hGf, u_placeOf Φ Φb b h1]
  have hiF : Injective (fderiv ℝ (fun w => F (X.center, w)) (φ z)) := by
    rw [hFc.fderiv_eq]
    have a1 := (mdifferentiableAt_of_mfderiv_injective hi).mfderiv
    rw [a1] at hi
    have a2 : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, RN d) z fun y => f ((Xb b).B.u y)) (range 𝓘(ℝ, E2)) (extChartAt 𝓘(ℝ, E2) z z) = fderiv ℝ (fun w => f ((Xb b).B.u (φ.symm w))) (φ z) := by
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
      rfl
    exact a2 ▸ hi
  obtain ⟨O, hO, h1⟩ := eventually_injOn_snd hF hiF
  obtain ⟨O', hO', hOo, hOz⟩ := _root_.mem_nhds_iff.1 (inter_mem hO (φ.open_target.mem_nhds hw))
  refine ⟨interior K ∩ (fun y => placeOf Φ Φb ⟨b, y⟩) '' (φ.symm '' O'), isOpen_interior.inter ?_, ⟨hKi, z, ⟨φ z, hOz, e0⟩, rfl⟩, ?_⟩
  · have a1 : IsOpen (φ.symm '' O') := φ.isOpen_image_symm_of_subset_target hOo (hO'.trans inter_subset_right)
    have a2 := (isOpenEmbedding_placeOf Φ Φb).isOpenMap _ (isOpenMap_sigmaMk (σ := fun b => (NodedSurface.sigma (Xb b).Y).S) (i := b) _ a1)
    rwa [image_image] at a2
  · filter_upwards [h1, eventually_emb X hcore] with x h2 h3 hx
    rintro _ ⟨k1, _, ⟨w, hw1, rfl⟩, rfl⟩ _ ⟨k2, _, ⟨w', hw2, rfl⟩, rfl⟩
    refine ⟨⟨(h3 hx _ (interior_subset k1)).1, hcore.2 _ (interior_subset k1)⟩, fun h4 => ?_⟩
    have key : ∀ w, placeOf Φ Φb ⟨b, φ.symm w⟩ ∈ interior K → F (x, w) = f ((X.glued x hx).data.u (X.pr x (placeOf Φ Φb ⟨b, φ.symm w⟩))) := fun w h => by
      rw [← hGf, (h3 hx _ (interior_subset h)).2]
    have h5 : w = w' := h2 (hO' hw1).1 (hO' hw2).1 ((key w k1).trans (h4.trans (key w' k2).symm))
    rw [h5]

/-- The projection of a point in the domain which is not a puncture is not a puncture. -/
theorem pr_notMem_punct {X : ChartData δ} {x : X.Sp 0} (hx : x ∈ X.O) {s : (NodedSurface.sigma X.Y).S} (hd : s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (hs : s ∉ X.B.punct) : X.pr x s ∉ (X.glued x hx).data.punct := fun h => by
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (punct_glued (hp := hx)).subset h
  exact hs (eq_of_pr_eq_punct (Or.inl h1) h2 hd h3 ▸ h1)

variable {ρ : EndStraightening H} {Φ Φb}

/-- The additional points do not lie in the discs of the decomposition. -/
theorem pieceAt_notMem_disc {L σ : ℝ} {α : Building H 3 (δ.δ 0).δ} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {db : p.floorPieces → DiscFam δ}
    {D : Decomposition ρ L db β α} (hr : D.HasRatio Ψ σ) {b : p.floorPieces} {z : (NodedSurface.sigma (Xb b).Y).S} (hz : z ∈ (Xb b).P) (hd : z ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1)) :
    ∀ e ∈ freeEnds β, pieceAt Ψ b z ∉ (endDiscs D.φ).D e := by
  intro e he h
  obtain ⟨e, rfl⟩ := exists_endAt Ψ he
  obtain ⟨y, h1, h2, h3⟩ := exists_of_mem_endDiscs h
  obtain ⟨ζ, h4, h5, -⟩ := hr e _ h3
  have h6 : (⟨e.1.1, (D.φ (endAt Ψ e)).symm (D.φ (endAt Ψ e) y)⟩ : Σ b, (β b).dom.S) = ⟨e.1.1, y⟩ := congrArg (Sigma.mk _) ((D.φ (endAt Ψ e)).left_inv h2)
  have h7 : pieceAt Ψ b z = endPt Ψ e ζ := h1.trans (h6.symm.trans h5)
  obtain ⟨⟨b', w⟩, hw⟩ := e
  obtain rfl : b = b' := congrArg Sigma.fst h7
  have hw : w ∈ (Xb b).B.neg ∪ (Xb b).B.pos := hw
  have h8 : (Xb b).pr (q b) z = (Xb b).pr (q b) (((Xb b).𝓕.𝔅.free w hw).symm ζ) := (Ψ b).φ.symm.φ.injective (eq_of_heq (Sigma.mk.inj h7).2)
  have h9 : ((Xb b).𝓕.𝔅.free w hw).symm ζ = z := MultiDisks.eq_of_proj_eq _ (free_symm_dom hw h4.le (q b)) hd h8.symm
  have h10 : z ∈ (Xb b).K.pts := Finset.mem_coe.1 ((Xb b).pts_eq.symm.subset hz)
  refine (Xb b).𝓕.notMem_disc (x := w) (Or.inl (hw.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))) (Or.inr hz) ((Xb b).con z h10).1 ?_
  rw [BuildingDisks.chart_free hw]
  exact ⟨ζ, mem_closedBall_zero_iff.2 h4.le, h9⟩

/-- **The images of the additional points** are the same for all decompositions near the identity. -/
theorem exists_pointTest (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (b : p.floorPieces), ∀ z ∈ (Xb b).P, ∃ t : (X.glued x hx).dom.S,
      ∀ (L σ : ℝ) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ)
        (D : Decomposition ρ L db β α), (∀ b, q b ∈ U b) → D.HasRatio Ψ σ → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → Ψ₀.φ.φ (D.Θ (pieceAt Ψ b z)) = t := by
  have hPf : ∀ b, ((Xb b).P).Finite := fun b => (Xb b).pts_eq ▸ (Xb b).K.pts.finite_toSet
  have hfin : ∀ b, Finite (Xb b).P := fun b => (hPf b).to_subtype
  let ι := Σ b, (Xb b).P
  let pt : ι → Σ b, (NodedSurface.sigma (Xb b).Y).S := fun i => ⟨i.1, i.2.1⟩
  have hK : ∀ i : ι, i.2.1 ∈ (Xb i.1).K.pts := fun i => Finset.mem_coe.1 ((Xb i.1).pts_eq.symm.subset i.2.2)
  have hoff : ∀ i : ι, i.2.1 ∉ (Xb i.1).B.punct ∪ (NodedSurface.sigma (Xb i.1).Y).nodalPts := fun i h => ((Xb i.1).con _ (hK i)).1 (union_subset BuildingData.punct_subset_special subset_union_right h)
  have hlev : ∀ i : ι, ((Xb i.1).K.type i.2.1).lev = none := fun i => by
    rcases h : ((Xb i.1).K.type i.2.1).lev with _ | r
    · rfl
    · have h1 := (((Xb i.1).con _ (hK i)).2.2.1.second r h).1
      obtain ⟨Ξ, -⟩ := exists_centreIso Φb i.1
      exact absurd ((Building.isTrivialCyl_iso Ξ i.2.1).2 h1) (Building.not_isTrivialCyl_piece i.1 _)
  have h1 : ∀ i : ι, _ := fun i => exists_nhds_zero Φ Φb ((Xb i.1).K.type i.2.1).H.smooth i.1 (hoff i) (((Xb i.1).con _ (hK i)).2.2.1.first (hlev i)).2.1
  choose V hVo hVm hV using h1
  obtain ⟨𝒩, h𝒩⟩ := exists_nearTest (Z := fun b => NodedSurface.sigma (Xb b).Y) (S := NodedSurface.sigma X.Y) (N := fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) (r := pieceRel Φ Φb)
    (fun i : ι => {pt i}) V (fun i => isCompact_singleton) (fun i y hy => by rw [mem_singleton_iff.1 hy]; exact hoff i) hVo
    (fun i y hy s hs => by
      rw [mem_singleton_iff.1 hy] at hs
      rw [(pieceRel_iff Φ Φb _ _ _).1 hs]; exact hVm i)
  refine ⟨fun b => {q | ∀ z : (Xb b).P, ∀ hq : q ∈ (Xb b).O, z.1 ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1) ∧ ((Xb b).K.type z).H.h (((Xb b).glued q hq).data.u ((Xb b).pr q z)) = 0}, fun b => eventually_all.2 fun z => constraint_eq_zero (Xb b) z.2, 𝒩, ?_⟩
  filter_upwards [eventually_all.2 hV] with x h2 hx b z hz
  let i : ι := ⟨b, z, hz⟩
  let f := ((Xb b).K.type z).H.h
  -- the image is a zero in `V`
  have key : ∀ (L σ : ℝ) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (db : p.floorPieces → DiscFam δ)
      (D : Decomposition ρ L db β α), (∀ b, ∀ z : (Xb b).P, ∀ hq : q b ∈ (Xb b).O, z.1 ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) ∧ ((Xb b).K.type z).H.h (((Xb b).glued (q b) hq).data.u ((Xb b).pr (q b) z)) = 0) → D.HasRatio Ψ σ → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ →
        ∃ s ∈ V i, Ψ₀.φ.φ (D.Θ (pieceAt Ψ b z)) = X.pr x s ∧ f ((X.glued x hx).data.u (X.pr x s)) = 0 := by
    intro L σ α Ψ₀ q hq β Ψ db D hqU hr hD
    obtain ⟨s, h4, h5⟩ := h𝒩 (fun y V => ∃ s ∈ V, Ψ₀.φ.φ (D.Θ ⟨y.1, (Ψ y.1).φ.symm.φ ((Xb y.1).pr (q y.1) y.2)⟩) = X.pr x s) hD i _ rfl
    have h5 : Ψ₀.φ.φ (D.Θ (pieceAt Ψ b z)) = X.pr x s := h5
    refine ⟨s, h4, h5, ?_⟩
    obtain ⟨a1, a2⟩ := hqU b ⟨z, hz⟩ (hq b)
    have a3 : (Ψ b).φ.φ (pieceAt Ψ b z).2 = (Xb b).pr (q b) z := apply_pieceAt Ψ b z
    have a4 : (pieceAt Ψ b z).2 ∉ (β b).data.punct := fun h => pr_notMem_punct (hq b) a1 (fun h => hoff i (Or.inl h)) (a3 ▸ ((Ψ b).mem_punct _).2 h)
    have a5 := (D.map b (pieceAt Ψ b z).2 a4 fun e he => pieceAt_notMem_disc hr hz a1 e he).1
    have a6 := (Ψ b).comm_u _ a4
    rw [a3] at a6
    obtain ⟨⟨b1, b2⟩, -⟩ := h2 i hx s h4 s h4
    have a7 : D.Θ (pieceAt Ψ b z) ∉ α.data.punct := fun h => pr_notMem_punct hx b1 (fun h => b2 (Or.inl h)) (h5 ▸ (Ψ₀.mem_punct _).2 h)
    have a8 := Ψ₀.comm_u _ a7
    rw [h5] at a8
    have a9 : (X.glued x hx).data.u (X.pr x s) = ((Xb b).glued (q b) (hq b)).data.u ((Xb b).pr (q b) z) := a8.trans (a5.symm.trans a6.symm)
    rw [a9]
    exact a2
  by_cases h3 : ∃ s ∈ V i, f ((X.glued x hx).data.u (X.pr x s)) = 0
  · obtain ⟨s, h4, h5⟩ := h3
    refine ⟨X.pr x s, fun L σ α Ψ₀ q hq β Ψ db D hqU hr hD => ?_⟩
    obtain ⟨s', h6, h7, h8⟩ := key L σ α Ψ₀ q hq β Ψ db D (fun b => hqU b) hr hD
    rw [h7, (h2 i hx s' h6 s h4).2 (h8.trans h5.symm)]
  · refine ⟨X.pr x (placeOf Φ Φb ⟨b, z⟩), fun L σ α Ψ₀ q hq β Ψ db D hqU hr hD => ?_⟩
    obtain ⟨s', h6, -, h8⟩ := key L σ α Ψ₀ q hq β Ψ db D (fun b => hqU b) hr hD
    exact absurd ⟨s', h6, h8⟩ h3

end Place

end SFT
