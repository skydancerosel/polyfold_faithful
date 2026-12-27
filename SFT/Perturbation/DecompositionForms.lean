import SFT.Perturbation.DecompositionNested
import SFT.Perturbation.FormsLocalPull

/-!
# Forms with support in the cores of a decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

* `Decomposition.shallow M`: the points of the pieces of depth `< M` in the discs at the free punctures. For `M ≤ L + 4` the map `Θ` is defined, holomorphic and injective there (`shallow_dom`, `shallow_injOn`, `isLocalHolIso`), and for `M ≤ L + 1` it carries the maps of `β_b` to that of `α` (`map_shallow`).
* **`Decomposition.exists_isCoreForm_iff`**: for an exact decomposition into buildings without interfaces, forms `e_b = e|_b` with `IsCoreForm` exist if and only if `e` vanishes off the images of the cores.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {K : Type}
  {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}

theorem neBot_nhdsNE_surface {X : NodedSurface} (x : X.S) : NeBot (𝓝[≠] x) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have h2 : Tendsto φ.symm (𝓝[≠] (φ x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt_symm (φ.map_source hφ.1)).tendsto
      rw [φ.left_inv hφ.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds (φ.map_source hφ.1))] with w h1 h2 h3
      exact h1 ((φ.right_inv h2).symm.trans (congrArg φ h3))
  exact h2.neBot

/-- **At a puncture `|a|` is unbounded.** -/
theorem Building.tendsto_abs_a (α : Building H 3 (δ.δ 0).δ) {z : α.dom.S} (hz : z ∈ α.data.punct) : Tendsto (fun y => |α.data.a y|) (𝓝[≠] z) atTop := by
  have hB := α.isBuilding
  have hc : ∀ᶠ y in 𝓝[≠] z, ContinuousAt α.data.a y ∧ ContinuousAt α.data.u y := (hB.eventually_punct z).mono fun y hy => hB.continuousAt hy.1
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 fun h => (hB.orbit_none z).1 h hz
  have hδ := ((δ.δ 0).pos (some P)).le
  rcases hz with hz | hz
  · have h := tendsto_atTop_of_hasEnd (Or.inl rfl) le_rfl hδ (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2) (hB.end_pos z hz P hP)
    exact tendsto_atTop_mono (fun y => by rw [one_mul]; exact le_abs_self _) h
  · have h := tendsto_atTop_of_hasEnd (Or.inr rfl) le_rfl hδ (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2) (hB.end_neg z hz P hP)
    exact tendsto_atTop_mono (fun y => by rw [neg_one_mul]; exact neg_le_abs _) h

namespace Decomposition

variable (D : Decomposition ρ L d β α)

/-! ## 1. Points of small depth -/

/-- The points of depth `< M` in the discs at the free punctures. -/
def shallow (M : ℝ) : Set (Σ b, (β b).dom.S) := {p | ∀ e ∈ freeEnds β, p ∈ (endDiscs D.φ).D e → Real.exp (-2 * Real.pi * M) < ‖(endDiscs D.φ).h e p‖}

variable {D} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)}

theorem shallow_mono {M M' : ℝ} (h : M ≤ M') : D.shallow M ⊆ D.shallow M' := fun _ hp e he hpe => (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans_lt (hp e he hpe)

theorem core_shallow {M : ℝ} (hM : L < M) {b : K} {y : (β b).dom.S} (hy : y ∈ D.core b) : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow M := fun e he hp => (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])).trans_le (hy e he hp)

theorem isOpen_shallow [Finite K] {M : ℝ} (hM : 0 < M) : IsOpen (D.shallow M) := by
  have hf : (freeEnds β).Finite := by
    have : freeEnds β ⊆ ⋃ b, Sigma.mk b '' ((β b).data.neg ∪ (β b).data.pos) := fun e he => mem_iUnion.2 ⟨e.1, e.2, he, rfl⟩
    exact (finite_iUnion fun b => ((β b).isBuilding.finite_neg.union (β b).isBuilding.finite_pos).image _).subset this
  have e : D.shallow M = ⋂ e ∈ freeEnds β, {p | p ∈ (endDiscs D.φ).D e ∧ ‖(endDiscs D.φ).h e p‖ ≤ Real.exp (-2 * Real.pi * M)}ᶜ := by
    ext p
    simp only [shallow, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_and, not_le]
  rw [e]
  exact hf.isOpen_biInter fun e he => ((isTop_endDiscs D.discs).isClosed e he _ (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))).isOpen_compl

/-- The core is closed: near a point off the core there are no points of the core. -/
theorem isClosed_core [Finite K] (b : K) : IsClosed (D.core b) := by
  have hf : (freeEnds β).Finite := by
    have : freeEnds β ⊆ ⋃ b, Sigma.mk b '' ((β b).data.neg ∪ (β b).data.pos) := fun e he => mem_iUnion.2 ⟨e.1, e.2, he, rfl⟩
    exact (finite_iUnion fun b => ((β b).isBuilding.finite_neg.union (β b).isBuilding.finite_pos).image _).subset this
  have e : D.core b = ⋂ e ∈ freeEnds β, Sigma.mk b ⁻¹' {p | p ∈ (endDiscs D.φ).D e ∧ ‖(endDiscs D.φ).h e p‖ < Real.exp (-2 * Real.pi * L)}ᶜ := by
    ext p
    simp only [core, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, not_and, not_lt]
  rw [e]
  refine isClosed_biInter fun e he => IsClosed.preimage continuous_sigmaMk (IsOpen.isClosed_compl ?_)
  have hT := isTop_endDiscs D.discs
  exact (hT.cont e he).norm.isOpen_inter_preimage (hT.isOpen e he) isOpen_Iio

namespace IsExact

variable (hD : D.IsExact N) (hL : 0 < L)
include hD hL

theorem long_aux {e : Σ b, (β b).dom.S} (he : e ∈ D.𝔓.A) : ‖D.𝔓.c e‖ < D.r * Real.exp (-2 * Real.pi * (L + 4)) ∧ ‖D.𝔓.c e‖ < Real.exp (-2 * Real.pi * (L + 4)) * Real.exp (-2 * Real.pi * (L + 4)) := by
  have h1 := hD.long e he
  have h2 : Real.exp (-2 * Real.pi * (L + 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h3 := D.r_pos
  have h4 := D.r_lt
  have h5 := Real.exp_pos (-2 * Real.pi * (L + 4))
  have h6 : D.r * Real.exp (-2 * Real.pi * (L + 4)) ≤ Real.exp (-2 * Real.pi * (L + 4)) := mul_le_of_le_one_left h5.le h4.le
  rw [pow_two] at h1
  exact ⟨h1.trans_le (mul_le_of_le_one_left (by positivity) (h6.trans h2)), h1.trans_le (mul_le_mul h6 h6 (by positivity) h5.le)⟩

theorem shallow_dom : D.shallow (L + 4) ⊆ D.𝔓.dom (endDiscs D.φ) D.r univ := fun _ hp =>
  ⟨mem_univ _, fun e he _ hpe => (hD.long_aux hL he).1.trans (mul_lt_mul_of_pos_left (hp e (D.ends he) hpe) D.r_pos)⟩

/-- **`Θ` is injective on the points of small depth**: the necks are longer. -/
theorem shallow_injOn : InjOn D.Θ (D.shallow (L + 4)) := fun p hp q hq h => by
  rcases (D.gluing.eq_iff p (hD.shallow_dom hL hp) q (hD.shallow_dom hL hq)).1 h with h1 | ⟨e, he, -, ⟨h1, -⟩, ⟨h2, -⟩, h3⟩
  · exact h1
  · exfalso
    have h4 := mul_lt_mul'' (hp e (D.ends he) h1) (hq _ (D.ends (D.gluing.pairs.mem e he)) h2) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← norm_mul, h3] at h4
    exact lt_asymm h4 (hD.long_aux hL he).2

theorem isLocalHolIso [Finite K] {b : K} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4)) : IsLocalHolIso (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y := by
  have h1 : Sigma.mk b ⁻¹' D.shallow (L + 4) ∈ 𝓝 y := ((isOpen_shallow (by linarith)).preimage continuous_sigmaMk).mem_nhds hy
  refine ⟨?_, _, h1, fun z hz w hw h => ?_⟩
  · filter_upwards [h1] with z hz using D.hol b z (hD.shallow_dom hL hz)
  · exact eq_of_heq (Sigma.mk.inj (hD.shallow_injOn hL hz hw h)).2

omit hD in
/-- **The maps at the points of small depth.** -/
theorem _root_.SFT.Decomposition.map_shallow (hρ : IsStraightening ρ) {b : K} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1)) (hp : y ∉ (β b).data.punct) :
    (β b).data.u y = α.data.u (D.Θ ⟨b, y⟩) ∧ (β b).data.a y = α.data.a (D.Θ ⟨b, y⟩) + D.c b := by
  by_cases h : ∃ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e
  · obtain ⟨e, he, h1⟩ := h
    obtain ⟨x, h2, h3, h4⟩ := exists_of_mem_endDiscs h1
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h2
    obtain rfl := eq_of_heq h2
    obtain ⟨hφ, -⟩ := D.isDisc e he
    have h5 : D.φ e y ≠ 0 := fun h0 => by
      have h6 : y = e.2 := (D.φ e).injOn h3 hφ.1 (h0.trans hφ.2.1.symm)
      exact hp (h6 ▸ he.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
    obtain ⟨z, hz, -⟩ := exists_expPolar_eq h5
    have h6 : (β e.1).dom.polar (D.φ e) z = y := by rw [NodedSurface.polar, hz, (D.φ e).left_inv h3]
    have h7 := hy e he h1
    rw [endDiscs_h, ← hz, GWMemoir.norm_expPolar] at h7
    rw [← hz, GWMemoir.norm_expPolar] at h4
    have h8 : 0 < z.1 := by have := Real.exp_lt_one_iff.1 h4; nlinarith [Real.pi_pos]
    have h9 : z.1 ≤ L + 1 := by have := Real.exp_lt_exp.1 h7; nlinarith [Real.pi_pos]
    have h10 := D.map_end e he z.1 z.2 h8
    rw [hρ.of_le _ _ _ _ _ h9] at h10
    obtain ⟨h11, h12⟩ := Prod.mk.inj h10
    rw [← h6]
    exact ⟨h12, h11⟩
  · exact D.map b y hp fun e he h1 => h ⟨e, he, h1⟩

/-- **Points which are not punctures go to points which are not punctures.** -/
theorem notMem_punct [Finite K] (hρ : IsStraightening ρ) {b : K} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1)) (hp : y ∉ (β b).data.punct) : D.Θ ⟨b, y⟩ ∉ α.data.punct := by
  intro h
  have h1 := hD.isLocalHolIso hL (shallow_mono (by linarith) hy)
  obtain ⟨V, hV, hi⟩ := h1.inj
  have h2 : Tendsto (fun y => D.Θ ⟨b, y⟩) (𝓝[≠] y) (𝓝[≠] (D.Θ ⟨b, y⟩)) := tendsto_nhdsWithin_iff.2 ⟨h1.mdifferentiableAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hV] with z h3 h4 h5
    exact h3 (hi h4 (mem_of_mem_nhds hV) h5)⟩
  have h3 := (α.tendsto_abs_a h).comp h2
  have h4 : Tendsto (fun z => |(β b).data.a z - D.c b|) (𝓝[≠] y) (𝓝 |(β b).data.a y - D.c b|) := (((β b).isBuilding.continuousAt hp).1.sub continuousAt_const).abs.tendsto.mono_left nhdsWithin_le_nhds
  have := neBot_nhdsNE_surface y
  refine not_tendsto_nhds_of_tendsto_atTop (h3.congr' ?_) _ h4
  filter_upwards [nhdsWithin_le_nhds (((isOpen_shallow (D := D) (M := L + 1) (by linarith)).preimage (continuous_sigmaMk (i := b))).mem_nhds hy), nhdsWithin_le_nhds ((β b).isBuilding.eventually_nhds hp)] with z h5 h6
  change |α.data.a (D.Θ ⟨b, z⟩)| = _
  rw [(map_shallow hL hρ h5 h6.1).2, add_sub_cancel_right]

end IsExact

/-! ## 2. Forms -/

variable [HasProperEmbedding E Q]

/-- **The forms `e|_b` exist if and only if `e` vanishes off the images of the cores.** -/
theorem IsExact.exists_isCoreForm_iff [Finite K] (hD : D.IsExact N) (hL : 0 < L) (hρ : IsStraightening ρ) (hi : ∀ b x x', ¬ (β b).data.IsIface x x') {e : α.Forms} :
    (∃ eb, D.IsCoreForm e eb) ↔ ∀ x, (∀ b, ∀ y ∈ D.core b, D.Θ ⟨b, y⟩ ≠ x) → ∀ v, e.eval x v = 0 := by
  classical
  refine ⟨fun ⟨eb, h⟩ => h.off, fun h0 => ?_⟩
  -- the form which is the pull-back on the core and `0` off the core
  let f : ∀ b, (β b).dom.S → E2 →L[ℝ] ℝ × E := fun b y => if y ∈ D.core b then e.down.1 (D.Θ ⟨b, y⟩) ∘L tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y else 0
  -- at the points of small depth it is the pull-back
  have hf : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → f b y = e.down.1 (D.Θ ⟨b, y⟩) ∘L tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y := fun b y hy => by
    by_cases hc : y ∈ D.core b
    · exact if_pos hc
    · refine (if_neg hc).trans (ContinuousLinearMap.ext fun v => (h0 _ (fun b' y' hy' h1 => hc ?_) _).symm)
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj (hD.shallow_injOn hL (core_shallow (by linarith) hy') hy h1)
      exact eq_of_heq h2 ▸ hy'
  have hpts : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1) → y ∉ (β b).data.punct → (D.Θ ⟨b, y⟩ ∈ (α.ends δ).pts ↔ y ∈ ((β b).ends δ).pts) := fun b y hy hp => by
    have hq := hD.notMem_punct hL hρ hy hp
    rw [Building.mem_pts_ends, Building.mem_pts_ends, or_iff_right hq, or_iff_right hp]
    constructor
    · rintro ⟨s, hs, hs'⟩
      induction s using Sym2.inductionOn with | _ x x' =>
      -- a node which is no interface comes from a node
      have key : ∀ x', s(D.Θ ⟨b, y⟩, x') ∈ α.dom.nodes → y ∈ (β b).dom.nodalPts := fun x' hx => by
        have h1 : α.data.IsNode (D.Θ ⟨b, y⟩) x' := ⟨hx, (α.isBuilding.floor_node _ _ hx).resolve_right fun h => h.elim (fun h => hq (Or.inl (Or.inr ⟨_, h⟩))) fun h => hq (Or.inr (Or.inr ⟨_, h⟩))⟩
        obtain ⟨b', z, z', h2, h3, -⟩ := hD.exists_node _ _ h1
        have h4 : (⟨b', z⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := fun e he hp' => by
          -- nodal points lie in no disc
          exfalso
          obtain ⟨w, h5, -⟩ := exists_of_mem_endDiscs hp'
          obtain ⟨rfl, h5⟩ := Sigma.mk.inj h5
          obtain rfl := eq_of_heq h5
          have h6 := hD.clean e he z (Or.inr ⟨_, h2, Sym2.mem_mk_left _ _⟩) hp'
          exact disjoint_left.1 (β e.1).isBuilding.free_nodal (he.elim (fun h => Or.inl (Or.inl h)) Or.inr) (h6 ▸ ⟨_, h2, Sym2.mem_mk_left _ _⟩)
        obtain ⟨rfl, h7⟩ := Sigma.mk.inj (hD.shallow_injOn hL h4 (shallow_mono (by linarith) hy) h3)
        exact eq_of_heq h7 ▸ ⟨_, h2, Sym2.mem_mk_left _ _⟩
      rcases Sym2.mem_iff.1 hs' with h1 | h1
      · exact key x' (h1 ▸ hs)
      · exact key x (h1 ▸ Sym2.eq_swap ▸ hs)
    · rintro ⟨s, hs, hs'⟩
      induction s using Sym2.inductionOn with | _ x x' =>
      rcases Sym2.mem_iff.1 hs' with rfl | rfl
      · exact ⟨_, hD.node b _ _ hs, Sym2.mem_mk_left _ _⟩
      · exact ⟨_, hD.node b _ _ hs, Sym2.mem_mk_right _ _⟩
  -- a point of small depth is no free puncture
  have hfree : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1) → y ∉ (β b).data.punct := fun b y hy hp => by
    have h1 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := by
      rcases hp with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
      · exact Or.inr h
      · exact absurd h (hi _ _ _)
      · exact Or.inl h
      · exact absurd h (hi _ _ _)
    obtain ⟨hφ, -⟩ := D.isDisc _ h1
    have h2 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D ⟨b, y⟩ := mem_endDiscs.2 ⟨hφ.1, by rw [hφ.2.1, norm_zero]; exact one_pos⟩
    have h3 := hy _ h1 h2
    rw [endDiscs_h, hφ.2.1, norm_zero] at h3
    exact lt_asymm h3 (Real.exp_pos _)
  have hmem : ∀ b, f b ∈ (β b).mu δ 0 := fun b => by
    refine mem_along_of_local e.down.2 (fun y hy => ?_) fun y => ?_
    · by_cases hs : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1)
      · rw [hf b y (shallow_mono (by linarith) hs), e.down.2.1.zero _ ((hpts b y hs (hfree b y hs)).2 hy), ContinuousLinearMap.zero_comp]
      · exact if_neg fun hc => hs (core_shallow (by linarith) hc)
    · by_cases hs : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1)
      · have hn : Sigma.mk b ⁻¹' D.shallow (L + 1) ∈ 𝓝 y := ((isOpen_shallow (by linarith)).preimage continuous_sigmaMk).mem_nhds hs
        refine Or.inr ⟨fun y => D.Θ ⟨b, y⟩, hD.isLocalHolIso hL (shallow_mono (by linarith) hs), hpts b y hs (hfree b y hs), fun _ => ?_, ?_, ?_⟩
        · rw [Building.ends_w, Building.ends_w, (α.isBuilding.orbit_none _).2 (hD.notMem_punct hL hρ hs (hfree b y hs)), ((β b).isBuilding.orbit_none _).2 (hfree b y hs)]
        · filter_upwards [hn] with z hz _ using (map_shallow hL hρ hz (hfree b z hz)).1
        · filter_upwards [hn] with z hz using hf b z (shallow_mono (by linarith) hz)
      · refine Or.inl ?_
        filter_upwards [(isClosed_core b).isOpen_compl.mem_nhds fun hc => hs (core_shallow (by linarith) hc)] with z hz using if_neg hz
  refine ⟨fun b => Building.Forms.up _ ⟨f b, hmem b⟩, fun b y hy v => ?_, fun b y hy v => ?_, h0⟩
  · change f b y v = _
    rw [show f b y = _ from if_pos hy]; rfl
  · change f b y v = 0
    rw [show f b y = 0 from if_neg hy]; rfl

end Decomposition

end SFT
