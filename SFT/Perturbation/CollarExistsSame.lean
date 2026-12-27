import SFT.Perturbation.OneFloorNear
import SFT.Perturbation.CollarExistsSupport
import SFT.Perturbation.ProductPositionPiece

/-!
# Decompositions of buildings which agree to a given depth

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 13; blueprint for the consistent perturbations, D1.4.

Two points `x`, `x'` of the chart at `p` for which the buildings `Ψ(x)`, `Ψ(x')` have the same domain and agree up to a large depth have the same pieces: the straightened buildings do not see the maps at large depth.

* `eventually_injOn_pr`: near the centre `y ↦ [y]` is injective on compact parts of the core.
* `exists_idTest`: isomorphisms of the pieces which are compatible with decompositions near the identity come from the identity of the central building.
* `sameForm_of_isCoreForm`: the forms on two buildings with the same restrictions to the pieces.
* **`exists_same`**: the parameters of the pieces of `Ψ(x)` and `Ψ(x')` are equal, and forms with the same restrictions to the pieces are the same.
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

/-! ## 1. The projections on compact parts of the core -/

theorem eventually_injOn_pr {X : ChartData δ} {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) : ∀ᶠ x : X.Sp 0 in 𝓝 X.center, K ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ InjOn (X.pr x) K := by
  have hfin : Finite (Ends X.B) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).to_subtype
  have h8 : ∀ e : Ends X.B, ∃ η > 0, ∀ y ∈ X.𝓕.𝔅.ends.D e, y ∈ K → η ≤ ‖X.𝓕.𝔅.ends.h e y‖ := fun e => by
    have a3 := X.𝓕.𝔅.isHolChart e.2
    have a4 : (X.𝓕.𝔅.chart e.1).symm 0 = e.1 := chart_symm_zero_of e.2
    have a5 : ContinuousAt (X.𝓕.𝔅.chart e.1).symm 0 := (X.𝓕.𝔅.chart e.1).continuousAt_symm (a3.2 (mem_closedBall_zero_iff.2 (by rw [norm_zero]; exact zero_le_one)))
    have a6 := a5.eventually (hK.1.isClosed.isOpen_compl.mem_nhds (by rw [a4]; exact fun h => hK.2 _ h e.2))
    obtain ⟨η, hη, a7⟩ := Metric.eventually_nhds_iff_ball.1 a6
    refine ⟨η, hη, fun y hy hyK => not_lt.1 fun a8 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hy
    rw [ends_h_symm _ hw.le] at a8
    exact a7 w (mem_ball_zero_iff.2 a8) hyK
  choose η hη h9 using h8
  obtain ⟨ε, hε, hεη⟩ : ∃ ε > 0, ∀ e, ε ≤ η e := by
    have := Fintype.ofFinite (Ends X.B)
    by_cases hne : Nonempty (Ends X.B)
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty η, (Finset.lt_inf'_iff _).2 fun e _ => hη e, fun e => Finset.inf'_le _ (Finset.mem_univ e)⟩
    · exact ⟨1, one_pos, fun e => absurd ⟨e⟩ hne⟩
  filter_upwards [eventually_shallow hK hε] with x h
  refine ⟨fun y hy => shallow_dom (h hy), fun y hy y' hy' e => ?_⟩
  have hG := isEndGluing_proj (𝔅 := X.𝓕.𝔅) X.hB (X.𝓕.agrees_parO x) (gluePart_univ (gluePar x.1))
  rcases (hG.eq_iff y (h hy).1 y' (h hy').1).1 e with h2 | ⟨e, he, h0, ⟨h2, -⟩, ⟨h3, -⟩, h4⟩
  · exact h2
  · have h5 := (h hy).2 e he h0 h2
    rw [← h4, norm_mul, mul_comm] at h5
    exact absurd (lt_of_mul_lt_mul_right h5 (norm_nonneg _)) (not_lt.2 ((hεη _).trans (h9 _ y' h3 hy')))

/-! ## 2. Isomorphisms near the identity -/

/-- An automorphism which is not the identity moves a point which is no puncture and no node. -/
theorem exists_moved {X : ChartData δ} (f : X.Aut) (hf : f ≠ Building.Iso.refl _) : ∃ y : (NodedSurface.sigma X.Y).S, f.φ.φ y ≠ y ∧ y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
  have h1 : ∃ y : (NodedSurface.sigma X.Y).S, f.φ.φ y ≠ y := by
    by_contra h
    push Not at h
    exact hf (Building.Iso.ext (by ext y; exact h y))
  obtain ⟨y, hy⟩ := h1
  have h2 : ∀ᶠ y' in 𝓝 y, f.φ.φ y' ≠ y' := (isOpen_ne_fun f.φ.φ.continuous continuous_id).mem_nhds hy
  have := neBot_nhdsNE_surface (X := NodedSurface.sigma X.Y) y
  have h3 : ∀ᶠ y' in 𝓝[≠] y, y' ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
    have h4 := ((X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).diff (t := {y})).isClosed.isOpen_compl.mem_nhds (x := y) fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with y' h5 h6 h7
    exact h5 ⟨h7, h6⟩
  obtain ⟨y', h5, h6⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h3).exists
  exact ⟨y', h5, h6⟩

section Place

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)}

/-- **Isomorphisms of the pieces which commute with the decompositions**: if the decompositions of `Ψ(x)`, `Ψ(x')` are near the identity, the isomorphisms are the identities. -/
theorem exists_idTest [CompactSpace Q] (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hXb : ∀ b, (Xb b).IsFull) :
    ∃ (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L₀ : ℝ), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ W ∈ 𝓝 X.center, ∀ x ∈ W, ∀ x' ∈ W, ∀ (hx : x ∈ X.O) (hx' : x' ∈ X.O) (e : (X.glued x hx).dom.Iso (X.glued x' hx').dom), (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), e.φ (X.pr x y) = X.pr x' y) →
      ∀ {L L' σ : ℝ} {ρ ρ' : EndStraightening H} {d d' : p.floorPieces → DiscFam δ} {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L d β (X.glued x hx)) (D' : Decomposition ρ' L' d' β' (X.glued x' hx')) {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}
        (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))) (G : ∀ b, Building.Iso (β b) (β' b)), (∀ b, ∀ y ∈ D.core b, D'.Θ ⟨b, (G b).φ.φ y⟩ = e.φ (D.Θ ⟨b, y⟩)) → D.HasRatio Ψ σ → 0 ≤ σ → L₀ ≤ L →
          (∀ b, q b ∈ U b) → D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ → D'.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ' →
            ∀ b, q' b = q b ∧ ∀ y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1), (Ψ' b).φ.φ ((G b).φ.φ ((Ψ b).φ.symm.φ ((Xb b).pr (q b) y))) = (Xb b).pr (q' b) y := by
  classical
  have fA : ∀ b, Fintype (Xb b).Aut := fun b => Fintype.ofFinite _
  let I := Σ b, {f : (Xb b).Aut // f ≠ Building.Iso.refl _}
  have : Fintype I := inferInstance
  choose m m1 m2 using fun i : I => exists_moved i.2.1 i.2.2
  have m3 : ∀ i : I, i.2.1.φ.φ (m i) ∉ (Xb i.1).B.punct ∪ (NodedSurface.sigma (Xb i.1).Y).nodalPts := fun i h => m2 i (h.imp (i.2.1.mem_punct _).1 (i.2.1.nodal_iff _).1)
  let P : (Σ b, (NodedSurface.sigma (Xb b).Y).S) → (NodedSurface.sigma X.Y).S := placeOf Φ Φb
  have hne : ∀ i : I, P ⟨i.1, m i⟩ ≠ P ⟨i.1, i.2.1.φ.φ (m i)⟩ := fun i h => m1 i (eq_of_heq (Sigma.mk.inj (placeOf_injective Φ Φb h)).2).symm
  -- compact neighbourhoods of the places
  have key : ∀ i : I, ∃ A B : Set (NodedSurface.sigma X.Y).S, Core X A ∧ Core X B ∧ P ⟨i.1, m i⟩ ∈ interior A ∧ P ⟨i.1, i.2.1.φ.φ (m i)⟩ ∈ interior B ∧ Disjoint A B := fun i => by
    obtain ⟨A, B, hA, hB, hPA, hPB, hAB⟩ := t2_separation (hne i)
    have hO := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
    obtain ⟨A', a1, a2, a3⟩ := exists_compact_subset (hA.inter hO) ⟨hPA, placeOf_notMem Φ Φb (m2 i)⟩
    obtain ⟨B', b1, b2, b3⟩ := exists_compact_subset (hB.inter hO) ⟨hPB, placeOf_notMem Φ Φb (m3 i)⟩
    exact ⟨A', B', ⟨a1, fun y hy => (a3 hy).2⟩, ⟨b1, fun y hy => (b3 hy).2⟩, a2, b2, hAB.mono (fun y hy => (a3 hy).1) fun y hy => (b3 hy).1⟩
  choose A B hA hB hPA hPB hAB using key
  -- the test
  let ε : ∀ b, Fin (Fintype.card {f : (Xb b).Aut // f ≠ Building.Iso.refl _} + Fintype.card {f : (Xb b).Aut // f ≠ Building.Iso.refl _}) ≃ {f : (Xb b).Aut // f ≠ Building.Iso.refl _} ⊕ {f : (Xb b).Aut // f ≠ Building.Iso.refl _} := fun b =>
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm)
  let pt : ∀ b, {f : (Xb b).Aut // f ≠ Building.Iso.refl _} ⊕ {f : (Xb b).Aut // f ≠ Building.Iso.refl _} → (NodedSurface.sigma (Xb b).Y).S := fun b => Sum.elim (fun f => m ⟨b, f⟩) fun f => f.1.φ.φ (m ⟨b, f⟩)
  let nb : ∀ b, {f : (Xb b).Aut // f ≠ Building.Iso.refl _} ⊕ {f : (Xb b).Aut // f ≠ Building.Iso.refl _} → Set (NodedSurface.sigma X.Y).S := fun b => Sum.elim (fun f => interior (A ⟨b, f⟩)) fun f => interior (B ⟨b, f⟩)
  have hpt : ∀ b s, pt b s ∉ (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts := by
    rintro b (f | f)
    exacts [m2 ⟨b, f⟩, m3 ⟨b, f⟩]
  have hnb : ∀ b s, P ⟨b, pt b s⟩ ∈ nb b s := by
    rintro b (f | f)
    exacts [hPA ⟨b, f⟩, hPB ⟨b, f⟩]
  let 𝒩 : PieceTest Φ Φb := ⟨_, fun b i => {pt b (ε b i)}, fun b i => nb b (ε b i), fun _ _ => isCompact_singleton, fun b i y hy => by rw [mem_singleton_iff.1 hy]; exact hpt b _,
    fun b i => by rcases ε b i with f | f <;> exact isOpen_interior, fun b i y hy s hs => by rw [(pieceRel_iff Φ Φb _ _ _).1 hs, mem_singleton_iff.1 hy]; exact hnb b _⟩
  have hnear : ∀ {L : ℝ} {ρ : EndStraightening H} {d : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} (D : Decomposition ρ L d β (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))),
      D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ → ∀ b s, ∃ t ∈ nb b s, D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) (pt b s))⟩ = X.pr x t := fun D q hq Ψ h b s => by
    obtain ⟨t, h1, h2⟩ := h b ((ε b).symm s) (pt b s) (by change _ ∈ ({pt b (ε b ((ε b).symm s))} : Set _); rw [Equiv.apply_symm_apply]; rfl)
    refine ⟨t, ?_, h2⟩
    have h1 : t ∈ nb b (ε b ((ε b).symm s)) := h1
    rwa [Equiv.apply_symm_apply] at h1
  -- the depth of the points
  have hdepth : ∀ i : I, ∃ ℓ : ℝ, m i ∉ discPart (X := (Xb i.1).Srf) (Xb i.1).𝓕.𝔅.chart (Xb i.1).freePts ℓ := fun i => by
    have b2 : (Xb i.1).freePts ⊆ (Xb i.1).B.punct := fun z hz => hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
    obtain ⟨ℓ, hℓ⟩ := exists_discPart_disjoint (X := (Xb i.1).Srf) (K := {m i}) ((Xb i.1).hB.finite_punct.subset b2) (fun z _ => isHolChart_discs (Xb i.1) z) isClosed_singleton fun z hz h => m2 i (Or.inl (by rw [← mem_singleton_iff.1 h]; exact b2 hz))
    exact ⟨ℓ, hℓ _ rfl⟩
  choose ℓ hℓ using hdepth
  obtain ⟨M, hM⟩ := (Set.finite_range ℓ).bddAbove
  have hU : ∀ b, ∀ᶠ q : (Xb b).Sp 0 in 𝓝 (Xb b).center, ∀ f : {f : (Xb b).Aut // f ≠ Building.Iso.refl _}, m ⟨b, f⟩ ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar q.1) := fun b => eventually_all.2 fun f => by
    have h1 : Core (Xb b) {m ⟨b, f⟩} := ⟨isCompact_singleton, fun y hy => by rw [mem_singleton_iff.1 hy]; exact m2 ⟨b, f⟩⟩
    exact (eventually_injOn_pr h1).mono fun q h => h.1 rfl
  have hW : ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ∀ i : I, A i ∪ B i ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ InjOn (X.pr x) (A i ∪ B i) := eventually_all.2 fun i =>
    eventually_injOn_pr ⟨(hA i).1.union (hB i).1, fun y hy => hy.elim ((hA i).2 y) ((hB i).2 y)⟩
  refine ⟨_, 𝒩, M + 1, hU, _, hW, fun x hxW x' hxW' hx hx' e he L L' σ ρ ρ' d d' β β' D D' q q' hq hq' Ψ Ψ' G hG hr hσ hL hqU hN hN' b => ?_⟩
  obtain ⟨f, f1, f2⟩ := hXb b (q b) (q' b) (hq b) (hq' b) (((Ψ b).symm.trans (G b)).trans (Ψ' b))
  have f2 : ∀ y ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1), (Ψ' b).φ.φ ((G b).φ.φ ((Ψ b).φ.symm.φ ((Xb b).pr (q b) y))) = (Xb b).pr (q' b) (f.φ.φ y) := f2
  by_cases hf : f = Building.Iso.refl _
  · subst hf
    exact ⟨f1.trans (act_refl _), f2⟩
  exfalso
  set i : I := ⟨b, f, hf⟩ with hi
  have c1 : m i ∈ MultiDisks.dom (Xb b).𝓕.𝔅.𝒟 (gluePar (q b).1) := hqU b ⟨f, hf⟩
  have c2 : (Ψ b).φ.symm.φ ((Xb b).pr (q b) (m i)) ∈ D.core b := D.depthLE_mono (by linarith [hM (mem_range_self i)]) b (mem_depthLE (ℓ₀ := ℓ i) hr hσ c1 (hℓ i))
  obtain ⟨s, s1, s2⟩ := hnear D Ψ hN b (.inl ⟨f, hf⟩)
  obtain ⟨t, t1, t2⟩ := hnear D' Ψ' hN' b (.inr ⟨f, hf⟩)
  have c3 := hG b _ c2
  have s2 : D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) (m i))⟩ = X.pr x s := s2
  have t2 : D'.Θ ⟨b, (Ψ' b).φ.symm.φ ((Xb b).pr (q' b) (f.φ.φ (m i)))⟩ = X.pr x' t := t2
  have s1 : s ∈ A i := interior_subset s1
  have t1 : t ∈ B i := interior_subset t1
  rw [s2, he s ((hxW i).1 (Or.inl s1))] at c3
  have c4 : (G b).φ.φ ((Ψ b).φ.symm.φ ((Xb b).pr (q b) (m i))) = (Ψ' b).φ.symm.φ ((Xb b).pr (q' b) (f.φ.φ (m i))) := by
    rw [← f2 _ c1]; exact ((Ψ' b).φ.symm_φ_apply _).symm
  rw [c4, t2] at c3
  exact disjoint_left.1 (hAB i) s1 ((hxW' i).2 (Or.inr t1) (Or.inl s1) c3 ▸ t1)

/-! ## 3. Forms with the same restrictions to the pieces -/

variable [HasProperEmbedding E Q]

/-- **Forms with the same restrictions to the pieces** are the same along `e`, if `Θ' = e ∘ Θ`. -/
theorem sameForm_of_isCoreForm {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α α' : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d β α'} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)}
    (hD : D.IsExact N) (hL : 0 < L) {e : α.dom.Iso α'.dom} (hΘ : ∀ y, D'.Θ y = e.φ (D.Θ y)) (hc : ∀ b, D'.core b = D.core b) {θ : α.Forms} {θ' : α'.Forms} {η : ∀ b, (β b).Forms} (h : D.IsCoreForm θ η) (h' : D'.IsCoreForm θ' η) (ζ : α.dom.S) (v : E2) :
    θ'.eval (e.φ ζ) (e.D ζ v) = θ.eval ζ v := by
  by_cases hx : ∃ b, ∃ y ∈ D.core b, D.Θ ⟨b, y⟩ = ζ
  · obtain ⟨b, y, hy, rfl⟩ := hx
    have h1 := hD.isLocalHolIso hL (core_shallow (by linarith) hy)
    obtain ⟨w, rfl⟩ := h1.tm_surjective v
    rw [← h.core b y hy w, h'.core b y (by rw [hc]; exact hy) w]
    have h2 : (fun y => D'.Θ ⟨b, y⟩) = fun y => e.φ (D.Θ ⟨b, y⟩) := funext fun y => hΘ _
    have h3 : tm (β b).dom α'.dom (fun y => D'.Θ ⟨b, y⟩) y w = tm α.dom α'.dom e.φ (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y w) := by
      rw [h2]; exact tm_comp (e.φ.contMDiff.mdifferentiableAt (by simp)) h1.mdifferentiableAt w
    rw [h3, hΘ]; rfl
  · push Not at hx
    rw [h.off ζ hx, h'.off (e.φ ζ) fun b y hy h1 => hx b y (by rw [← hc]; exact hy) (e.φ.injective ((hΘ _).symm.trans h1))]

/-- The punctures are hidden at every depth. -/
theorem punct_subset_hidden {x : X.Sp 0} (hx : x ∈ X.O) (ℓ : ℝ) : (X.glued x hx).data.punct ⊆ hidden x ℓ := by
  rw [punct_glued hx]
  rintro _ ⟨z, ⟨hz, hzd⟩, rfl⟩ y hy h
  rw [← eq_of_pr_eq_punct (Or.inl hz) hzd hy h.symm]
  have h1 := X.isHolChart_discs z
  exact ⟨z, hz, h1.1, by rw [h1.2.1, norm_zero]; exact Real.exp_pos _⟩

theorem actCLE_symm {α α' : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α') (e : α.Forms) : f.symm.actCLE (f.actCLE e) = e := by
  rw [← Building.Iso.actCLE_trans, show f.trans f.symm = Building.Iso.refl α from Building.Iso.ext (by ext x; exact f.φ.symm_φ_apply x), Building.Iso.actCLE_refl]

/-- An isomorphism `[y] ↦ [y]` between members with the same parameter. -/
theorem actCLE_same {Y : ChartData δ} {r r' : Y.Sp 0} (hr : r ∈ Y.O) (hr' : r' ∈ Y.O) (h : r' = r) {F : Building.Iso (Y.glued r hr) (Y.glued r' hr')} (hF : ∀ y ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1), F.φ.φ (Y.pr r y) = Y.pr r' y)
    (ξ : ∀ (r : Y.Sp 0) (hr : r ∈ Y.O), (Y.glued r hr).Forms) : F.actCLE (ξ r hr) = ξ r' hr' := by
  subst h
  rw [show F = Building.Iso.refl _ from Building.Iso.ext (by
    ext ζ
    obtain ⟨y, hy, rfl⟩ := ChartData.exists_pr r' ζ
    exact hF y hy), Building.Iso.actCLE_refl]

/-! ## 4. Buildings which agree to a given depth -/

variable [CompactSpace Q]

/-- **The pieces of buildings which agree to a large depth.** For large `σ`, suitable `U_b` and `𝒩` and all large `L` there is a depth `ℓ` with the following property for all `x`, `x'` near the centre. If `Ψ(x)` and `Ψ(x')` agree up to the depth `ℓ` at the punctures of the centre, then two exact decompositions near the identity
have pieces with the same parameters, and two forms on `Ψ(x)`, `Ψ(x')` with the same restrictions to the pieces are the same. -/
theorem exists_same (hX : X.AreaNear) (hXf : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hU : UniqueNearId p db) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b)
    {Λb : p.floorPieces → FormSpace δ → ℚ≥0} (hS : ∀ b, HasStraightCollar (Xb b) (db b) (Λb b)) (hE : NearExact Φ Φb db) :
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ ℓ : ℝ, ∃ W ∈ 𝓝 X.center, ∀ x ∈ W, ∀ x' ∈ W, ∀ (hx : x ∈ X.O) (hx' : x' ∈ X.O), AgreesToDepthNeck X.𝓕.𝔅.chart ℓ ⟨x, hx⟩ ⟨x', hx'⟩ →
      ∀ {β β' : p.floorPieces → Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β (X.glued x hx)) (D' : Decomposition stdRho L db β' (X.glued x' hx')) {q q' : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} {hq' : ∀ b, q' b ∈ (Xb b).O}
        (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))), (∀ b, q b ∈ U b) → (∀ b, q' b ∈ U b) →
          D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb b) (db b) σ (q' b) (hq' b))) → D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ → D'.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ' →
            ∀ (ξ : ∀ b (r : (Xb b).Sp 0) (hr : r ∈ (Xb b).O), ((Xb b).glued r hr).Forms) (θ : (X.glued x hx).Forms) (θ' : (X.glued x' hx').Forms), D.IsCoreForm θ (fun b => (Ψ b).symm.actCLE (ξ b (q b) (hq b))) → D'.IsCoreForm θ' (fun b => (Ψ' b).symm.actCLE (ξ b (q' b) (hq' b))) →
              SameForm (p := ⟨x, hx⟩) (p' := ⟨x', hx'⟩) θ.down θ'.down := by
  classical
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  obtain ⟨U₁, 𝒩₁, L₀, u1, W₁, w1, hid⟩ := exists_idTest Φ Φb hXb
  filter_upwards [hU V hd hV X Xb Φ Φb hXf hXb, exists_visible hX hXb Φ Φb hd hV hS hE, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0, exists_oneFloorTest isStraightening_stdRho Φ Φb hXb] with σ ⟨U₂, u2, 𝒩₂, h2⟩ h3 h4 hσ ⟨U₄, u4, _, 𝒩₄, h5⟩
  let U : ∀ b, Set ((Xb b).Sp 0) := fun b => (U₁ b ∩ U₂ b) ∩ ({q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q} ∩ U₄ b)
  have hUn : ∀ b, U b ∈ 𝓝 (Xb b).center := fun b => inter_mem (inter_mem (u1 b) (u2 b)) (inter_mem (h4 b) (u4 b))
  obtain ⟨𝒩₃, T, hT, hTV, hsh⟩ := exists_shrink ((𝒩₁.union 𝒩₂).union 𝒩₄)
  refine ⟨U, hUn, 𝒩₁.union 𝒩₂, ?_⟩
  filter_upwards [h2, h3 U hUn 𝒩₃, eventually_gt_atTop 0, eventually_ge_atTop L₀] with L h2 ⟨ℓ, h3⟩ hL hL₀
  have hA : ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ∀ hx : x ∈ X.O, SameAreas (X.𝓕.agrees_parO x) H X.B.u (X.glued x hx).data.u := hX
  refine ⟨ℓ, _, inter_mem w1 (h2.and (h3.and (hA.and ((eventually_injOn_pr hT).and h5)))), ?_⟩
  rintro x ⟨g1, g2, g3, g4, g5, g6⟩ x' ⟨g1', g2', g3', g4', g5', -⟩ hx hx' ⟨a1, e, a2, a3⟩ β β' D D' q q' hq hq' Ψ Ψ' hqU hqU' hD hD' hN hN' ξ θ θ' hθ hθ'
  -- the visible decomposition of `Ψ(x)`, and the same one of `Ψ(x')`
  obtain ⟨r, hr, r1, D₀, d1, d2, d3⟩ := g3 hx
  have hcyl := trivial_iff_of_agreesOff hx hx' (g4 hx) (g4' hx') a1 a2
  have d1' : D₀.IsExact (fun b => pullDiscs (Building.Iso.refl ((Xb b).glued (r b) (hr b))) (normDiscs (Xb b) (db b) σ (r b) (hr b))) := d1.mono fun b x _ h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  have hfl : D₀.OneFloor := g6 hx L hL _ (Building.Iso.refl _) r hr _ (fun b => Building.Iso.refl _) db D₀ _ (fun b => (r1 b).2.2) (fun e w hw => exists_ratio_end d1' (fun b => (r1 b).2.1) e hw) d1' (hsh D₀ _ _ d2).right
  obtain ⟨D₁, e1, e2, e3⟩ := exists_along d1 hL isStraightening_stdRho hfl a3 hcyl (punct_subset_hidden hx ℓ) d3
  have n1 : D₁.IsNearId Φ Φb 𝒩₃ (x := x') (hx := hx') (Building.Iso.refl _) fun b => Building.Iso.refl ((Xb b).glued (r b) (hr b)) := fun b i y hy => by
    obtain ⟨s, s1, s2⟩ := d2 b i y hy
    refine ⟨s, s1, ?_⟩
    have s2 : D₀.Θ ⟨b, (Xb b).pr (r b) y⟩ = X.pr x s := s2
    change D₁.Θ ⟨b, (Xb b).pr (r b) y⟩ = X.pr x' s
    rw [e2, s2]; exact a2 s (g5.1 (hTV b i s1))
  have e1' : D₁.IsExact (fun b => pullDiscs (Building.Iso.refl ((Xb b).glued (r b) (hr b))) (normDiscs (Xb b) (db b) σ (r b) (hr b))) := e1.mono fun b x _ h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  -- the comparison
  obtain ⟨T₀⟩ := g2 hx _ (Building.Iso.refl _) q hq β Ψ D _ (Building.Iso.refl _) r hr _ (fun b => Building.Iso.refl _) D₀ (fun b => (hqU b).1.2) (fun b => (r1 b).1.2) hD d1' hN.right (hsh D₀ _ _ d2).left.right
  obtain ⟨T₁⟩ := g2' hx' _ (Building.Iso.refl _) r hr _ (fun b => Building.Iso.refl _) D₁ _ (Building.Iso.refl _) q' hq' β' Ψ' D' (fun b => (r1 b).1.2) (fun b => (hqU' b).1.2) e1' hD' (hsh D₁ _ _ n1).left.right hN'.right
  have hrat : D.HasRatio Ψ σ := fun e w hw => exists_ratio_end hD (fun b => (hqU b).2.1) e hw
  have hG : ∀ b, ∀ y ∈ D.core b, D'.Θ ⟨b, ((T₀.Φ b).trans (T₁.Φ b)).φ.φ y⟩ = e.φ (D.Θ ⟨b, y⟩) := fun b y hy => by
    have k1 : D₀.Θ ⟨b, (T₀.Φ b).φ.φ y⟩ = D.Θ ⟨b, y⟩ := (T₀.comp b y hy).self_of_nhds
    have k2 : D'.Θ ⟨b, (T₁.Φ b).φ.φ ((T₀.Φ b).φ.φ y)⟩ = D₁.Θ ⟨b, (T₀.Φ b).φ.φ y⟩ := (T₁.comp b _ (by rw [e3]; exact (T₀.core b y).2 hy)).self_of_nhds
    exact k2.trans ((e2 _).trans (congrArg e.φ k1))
  have hidb := hid x g1 x' g1' hx hx' e a2 D D' Ψ Ψ' (fun b => (T₀.Φ b).trans (T₁.Φ b)) hG hrat hσ hL₀ (fun b => (hqU b).1.1) hN.left hN'.left
  -- the forms on the pieces
  have hform : ∀ b, ((T₀.Φ b).trans (T₁.Φ b)).actCLE ((Ψ b).symm.actCLE (ξ b (q b) (hq b))) = (Ψ' b).symm.actCLE (ξ b (q' b) (hq' b)) := fun b => by
    have k3 := actCLE_same (hq b) (hq' b) (hidb b).1 (F := ((Ψ b).symm.trans ((T₀.Φ b).trans (T₁.Φ b))).trans (Ψ' b)) (hidb b).2 (ξ b)
    rw [← k3]
    simp only [Building.Iso.actCLE_trans, actCLE_symm]
  have h0 : ∀ {α : Building H 3 (δ.δ 0).δ} (θ : α.Forms), ((Building.Iso.refl α).trans (Building.Iso.refl α).symm).actCLE θ = θ := fun {α} θ => by
    rw [show (Building.Iso.refl α).trans (Building.Iso.refl α).symm = Building.Iso.refl α from Building.Iso.ext (by ext x; rfl), Building.Iso.actCLE_refl]
  have h0' : ∀ {α : Building H 3 (δ.δ 0).δ} (θ : α.Forms), ((Building.Iso.refl α).trans (Building.Iso.refl α).symm).symm.actCLE θ = θ := fun {α} θ => by
    rw [show ((Building.Iso.refl α).trans (Building.Iso.refl α).symm).symm = Building.Iso.refl α from Building.Iso.ext (by ext x; rfl), Building.Iso.actCLE_refl]
  have m1 := T₀.isCoreForm (hD.mdifferentiableAt hL.le) hθ
  have m2 := T₁.symm.isCoreForm (hD'.mdifferentiableAt hL.le) hθ'
  rw [h0] at m1
  rw [h0'] at m2
  have m3 : (fun b => (T₁.symm.Φ b).actCLE ((Ψ' b).symm.actCLE (ξ b (q' b) (hq' b)))) = fun b => (T₀.Φ b).actCLE ((Ψ b).symm.actCLE (ξ b (q b) (hq b))) := funext fun b => by
    rw [← hform b, Building.Iso.actCLE_trans]; exact actCLE_symm _ _
  rw [m3] at m2
  intro e' he' ζ v
  obtain rfl : e' = e := NodedSurface.Iso.ext fun ζ => by
    obtain ⟨y, hy, rfl⟩ := ChartData.exists_pr x ζ
    exact (he' y hy).trans (a2 y hy).symm
  exact sameForm_of_isCoreForm d1 hL e2 e3 m1 m2 ζ v

end Place

end SFT.Perturbation
