import SFT.Building.AreaTarget

/-!
# Deformations near finitely many periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1: the homotopies in the definition of a trivial cylinder. Let `Q` be a
compact manifold (compactness is used for an embedding into a Euclidean space only).

* **`exists_deform`**: a neighbourhood of finitely many embedded loops, equal or disjoint, is deformed onto their union; the points of the
  loops stay fixed.
* **`exists_shortHomotopy`**: maps which are close are homotopic, by a homotopy given by a continuous map near the diagonal of
  `Q × Q`; where one of the maps has values in a given compact set, the homotopy stays in a given neighbourhood of it.
* **`exists_orbitHomotopy`**: such a homotopy which moreover accumulates on a periodic orbit where both maps converge to it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] in
theorem mem_loopSet_empty {Γ : Set (EmbeddedLoop E Q)} {q : Q} : q ∈ loopSet Γ ∅ ↔ ∃ γ ∈ Γ, q ∈ range γ.1 := by
  simp only [loopSet, union_empty, mem_iUnion, exists_prop]

/-- `r` deforms the neighbourhood `W` of the loops onto the loops, and fixes them. -/
structure IsDeform (Γ : Set (EmbeddedLoop E Q)) (W : Set Q) (r : ℝ → Q → Q) : Prop where
  isOpen : IsOpen W
  subset : loopSet Γ ∅ ⊆ W
  cont : ContinuousOn (uncurry r) (Icc 0 1 ×ˢ W)
  zero : ∀ q, r 0 q = q
  one : ∀ q ∈ W, r 1 q ∈ loopSet Γ ∅
  fix : ∀ q ∈ loopSet Γ ∅, ∀ s, r s q = q

/-- **The deformation onto the loops.** -/
theorem exists_deform [Nonempty Q] {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hd : LoopsApart E Γ) :
    ∃ (W : Set Q) (r : ℝ → Q → Q), IsDeform Γ W r := by
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hE
  obtain ⟨hA, ρ, U, c1, c2, c3, c4, -, c6⟩ := HasCollar.image_loopSet hE hΓ hd finite_empty
  let G : ℝ → Q → EuclideanSpace ℝ (Fin m) := fun s q => (1 - s) • e q + s • ρ (e q)
  have hGK : ∀ q ∈ loopSet Γ ∅, ∀ s, G s q = e q := fun q hq s => by
    simp only [G, c4 _ ⟨q, hq, rfl⟩, ← add_smul, sub_add_cancel, one_smul]
  let W₀ : Set Q := {q | e q ∈ U ∧ ∀ s ∈ Icc (0 : ℝ) 1, G s q ∈ O}
  have hKW : loopSet Γ ∅ ⊆ interior W₀ := fun q hq => mem_interior_iff_mem_nhds.2 (by
    have hU : e q ∈ U := c2 ⟨q, hq, rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ (a1 q)
    have h1 : Tendsto (fun q' => ρ (e q')) (𝓝 q) (𝓝 (e q)) := by
      have h2 : ContinuousAt (fun q' => ρ (e q')) q :=
        (c3.continuousOn.continuousAt (c1.mem_nhds hU)).comp he.continuous.continuousAt
      have h3 := h2.tendsto
      rwa [c4 _ ⟨q, hq, rfl⟩] at h3
    filter_upwards [he.continuous.continuousAt.preimage_mem_nhds (c1.mem_nhds hU),
      he.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε), h1 (ball_mem_nhds _ hε)] with q' b1 b2 b3
    exact ⟨b1, fun s hs => hb ((convex_ball _ _) b2 b3 (by linarith [hs.2]) hs.1 (by ring))⟩)
  refine ⟨interior W₀, fun s q => if s = 0 then q else π (G s q), isOpen_interior, hKW, ?_, fun q => if_pos rfl, fun q hq => ?_,
    fun q hq s => ?_⟩
  · have hG0 : ∀ q, π (G 0 q) = q := fun q => by simp only [G, sub_zero, one_smul, zero_smul, add_zero, a2]
    have h1 : ContinuousOn (fun p : ℝ × Q => π (G p.1 p.2)) (Icc 0 1 ×ˢ interior W₀) := by
      have h2 : ContinuousOn (fun p : ℝ × Q => ρ (e p.2)) (Icc 0 1 ×ˢ interior W₀) :=
        c3.continuousOn.comp (he.continuous.comp continuous_snd).continuousOn fun p hp => (interior_subset hp.2).1
      have h3 : ContinuousOn (fun p : ℝ × Q => G p.1 p.2) (Icc 0 1 ×ˢ interior W₀) :=
        (((continuous_const.sub continuous_fst).smul (he.continuous.comp continuous_snd)).continuousOn).add
          (continuous_fst.continuousOn.smul h2)
      exact a3.continuousOn.comp h3 fun p hp => (interior_subset hp.2).2 _ hp.1
    refine h1.congr fun p _ => ?_
    by_cases h : p.1 = 0
    · simp only [uncurry, h, if_true, hG0]
    · simp only [uncurry, h, if_false]
  · simp only [one_ne_zero, if_false, G, sub_self, zero_smul, one_smul, zero_add]
    obtain ⟨q', hq', h⟩ := c6 (interior_subset hq).1
    rw [← h, a2]; exact hq'
  · by_cases h : s = 0
    · simp only [h, if_true]
    · simp only [h, if_false, hGK q hq, a2]

variable (E) in
include E in
/-- **Short homotopies.** -/
theorem exists_shortHomotopy [Nonempty Q] {A W : Set Q} (hA : IsClosed A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (𝒰 : Set (Q × Q)) (G : ℝ → Q → Q → Q), IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧
      ContinuousOn (fun p : ℝ × Q × Q => G p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ 𝒰) ∧ (∀ q q', G 0 q q' = q) ∧ (∀ q q', G 1 q q' = q') ∧
      ∀ q q', (q, q') ∈ 𝒰 → q ∈ A → ∀ s ∈ Icc (0 : ℝ) 1, G s q q' ∈ W := by
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  have hE : IsProperEmbedding E e := IsProperEmbedding.of_compactSpace he he'.injective he''
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hE
  let G : ℝ → Q → Q → EuclideanSpace ℝ (Fin m) := fun s q q' => (1 - s) • e q + s • e q'
  let 𝒰₀ : Set (Q × Q) := {p | ∀ s ∈ Icc (0 : ℝ) 1, G s p.1 p.2 ∈ O ∧ (p.1 ∈ A → π (G s p.1 p.2) ∈ W)}
  have hdiag : ∀ q, (q, q) ∈ interior 𝒰₀ := fun q => mem_interior_iff_mem_nhds.2 (by
    -- a ball in which `π` has values in `W` if `q ∈ A`
    have h1 : ∀ᶠ y in 𝓝 (e q), y ∈ O ∧ (q ∈ A → π y ∈ W) := by
      refine Filter.Eventually.and (hO.mem_nhds (a1 q)) ?_
      by_cases hq : q ∈ A
      · have h2 : Tendsto π (𝓝 (e q)) (𝓝 (π (e q))) := (a3.continuousOn.continuousAt (hO.mem_nhds (a1 q))).tendsto
        rw [a2] at h2
        filter_upwards [h2.eventually (hW.mem_nhds (hAW hq))] with y hy _ using hy
      · exact Eventually.of_forall fun y h => absurd h hq
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h2 : ∀ᶠ p : Q × Q in 𝓝 (q, q), p.1 ∈ A → q ∈ A := by
      by_cases hq : q ∈ A
      · exact Eventually.of_forall fun _ _ => hq
      · filter_upwards [continuousAt_fst.preimage_mem_nhds (hA.isOpen_compl.mem_nhds hq)] with p hp h using absurd h hp
    have h3 : ∀ᶠ p : Q × Q in 𝓝 (q, q), e p.1 ∈ ball (e q) ε :=
      (he.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
    have h4 : ∀ᶠ p : Q × Q in 𝓝 (q, q), e p.2 ∈ ball (e q) ε :=
      (he.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
    filter_upwards [h2, h3, h4] with p b2 b3 b4 s hs
    have h5 := hb _ ((convex_ball _ _) b3 b4 (by linarith [hs.2]) hs.1 (by ring) : G s p.1 p.2 ∈ ball (e q) ε)
    exact ⟨h5.1, fun h => h5.2 (b2 h)⟩)
  refine ⟨interior 𝒰₀, fun s q q' => π (G s q q'), isOpen_interior, hdiag, ?_, fun q q' => ?_, fun q q' => ?_, fun q q' h hq s hs =>
    (interior_subset h s hs).2 hq⟩
  · refine a3.continuousOn.comp (Continuous.continuousOn ?_) fun p hp => (interior_subset hp.2 _ hp.1).1
    have := he.continuous
    fun_prop
  · simp only [G, sub_zero, one_smul, zero_smul, add_zero, a2]
  · simp only [G, sub_self, one_smul, zero_smul, zero_add, a2]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] in
/-- A connected set of points of the loops lies in one loop. -/
theorem subset_range_of_isPreconnected {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hd : LoopsApart E Γ) {S : Set Q}
    (hS : IsPreconnected S) (hSΓ : S ⊆ loopSet Γ ∅) {γ : EmbeddedLoop E Q} (hγ : γ ∈ Γ) {q : Q} (hq : q ∈ S) (hqγ : q ∈ range γ.1) :
    S ⊆ range γ.1 := by
  have hcl : ∀ γ : EmbeddedLoop E Q, IsClosed (range γ.1) := fun γ => (isCompact_range γ.2.continuous).isClosed
  let T : Set Q := ⋃ γ' ∈ {γ' ∈ Γ | Disjoint (range γ.1) (range γ'.1)}, range γ'.1
  have hT : IsClosed T := (hΓ.subset (sep_subset _ _)).isClosed_biUnion fun γ' _ => hcl γ'
  have h1 : Disjoint (range γ.1) T := by
    simp only [T, disjoint_iUnion_right]; exact fun γ' h => h.2
  have h2 : S ⊆ range γ.1 ∪ T := fun y hy => by
    obtain ⟨γ', hγ', hy'⟩ := mem_loopSet_empty.1 (hSΓ hy)
    rcases hd γ hγ γ' hγ' with h | h
    · exact Or.inl (h ▸ hy')
    · exact Or.inr (mem_iUnion₂.2 ⟨γ', ⟨hγ', h⟩, hy'⟩)
  by_contra hcon
  obtain ⟨y, hy, hy'⟩ := not_subset.1 hcon
  obtain ⟨w, -, h3, h4⟩ := isPreconnected_closed_iff.1 hS _ _ (hcl γ) hT h2 ⟨q, hq, hqγ⟩ ⟨y, hy, (h2 hy).resolve_left hy'⟩
  exact disjoint_left.1 h1 h3 h4

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] in
/-- Near a point of the loops the deformation stays in a given neighbourhood. -/
theorem IsDeform.eventually_mem {Γ : Set (EmbeddedLoop E Q)} {W : Set Q} {r : ℝ → Q → Q} (h : IsDeform Γ W r) {q : Q}
    (hq : q ∈ loopSet Γ ∅) {U : Set Q} (hU : IsOpen U) (hqU : q ∈ U) : ∀ᶠ q' in 𝓝 q, ∀ s ∈ Icc (0 : ℝ) 1, r s q' ∈ U := by
  have h1 : ∀ᶠ q' in 𝓝 q, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 → r s q' ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h2 := (h.cont (s, q) ⟨hs, h.subset hq⟩).eventually (hU.mem_nhds (show r s q ∈ U by rw [h.fix q hq s]; exact hqU))
    rw [eventually_nhdsWithin_iff] at h2
    have h3 : Tendsto (Prod.swap : Q × ℝ → ℝ × Q) (𝓝 (q, s)) (𝓝 (s, q)) := continuous_swap.continuousAt
    have h4 : ∀ᶠ p : Q × ℝ in 𝓝 (q, s), p.1 ∈ W := continuousAt_fst.preimage_mem_nhds (h.isOpen.mem_nhds (h.subset hq))
    filter_upwards [h3.eventually h2, h4] with p a1 a2 a3 using a1 ⟨a3, a2⟩
  exact h1.mono fun _ h2 s hs => h2 s hs hs

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] in
theorem isClosed_loopSet_empty {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) : IsClosed (loopSet Γ ∅) := by
  rw [loopSet, union_empty]
  exact hΓ.isClosed_biUnion fun γ _ => (isCompact_range γ.2.continuous).isClosed

/-- **Short homotopies which respect the loops**: if `q` and `q'` are close to a loop, the homotopy between them is close to it. -/
theorem exists_orbitHomotopy [Nonempty Q] {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hd : LoopsApart E Γ) :
    ∃ (𝒰 : Set (Q × Q)) (K : ℝ → Q → Q → Q), IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧
      ContinuousOn (fun p : ℝ × Q × Q => K p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ 𝒰) ∧ (∀ q q', K 0 q q' = q) ∧ (∀ q q', K 1 q q' = q') ∧
      ∀ γ ∈ Γ, ∀ U, IsOpen U → range γ.1 ⊆ U → ∃ V, IsOpen V ∧ range γ.1 ⊆ V ∧
        ∀ q q', (q, q') ∈ 𝒰 → q ∈ V → q' ∈ V → ∀ s ∈ Icc (0 : ℝ) 1, K s q q' ∈ U := by
  obtain ⟨W, r, hr⟩ := exists_deform hΓ hd
  have hL := isClosed_loopSet_empty hΓ
  obtain ⟨V₀, hV₀, b1, b2⟩ := normal_exists_closure_subset hL hr.isOpen hr.subset
  obtain ⟨V₁, hV₁, b3, b4⟩ := normal_exists_closure_subset hL hV₀ b1
  obtain ⟨m, m0, m1, m2⟩ := exists_continuous_zero_one_of_isClosed hV₀.isClosed_compl (isClosed_closure (s := V₁))
    (disjoint_compl_left_iff_subset.2 b4)
  obtain ⟨𝒰, G, hU, hdiag, hGc, hG0, hG1, hGW⟩ := exists_shortHomotopy E (isClosed_closure (s := V₀)) hr.isOpen b2
  let b : ℝ → ℝ := fun s => min 1 (min (3 * s) (3 * (1 - s)))
  let c : ℝ → ℝ := fun s => max 0 (min 1 (3 * s - 1))
  have hbc : Continuous b := by fun_prop
  have hcc : Continuous c := by fun_prop
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_min zero_le_one (le_min (by linarith [hs.1]) (by linarith [hs.2])), min_le_left _ _⟩
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmb : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, m q * b s ∈ Icc (0 : ℝ) 1 := fun q s hs =>
    ⟨mul_nonneg (m2 q).1 (hb s hs).1, mul_le_one₀ (m2 q).2 (hb s hs).1 (hb s hs).2⟩
  have hc0 : c 0 = 0 := by norm_num [c]
  have hc1 : c 1 = 1 := by norm_num [c]
  have hb0 : b 0 = 0 := by norm_num [b]
  have hb1 : b 1 = 0 := by norm_num [b]
  refine ⟨𝒰, fun s q q' => r (m q * b s) (G (c s) q q'), hU, hdiag, ?_, fun q q' => ?_, fun q q' => ?_, ?_⟩
  · have hG' : ContinuousOn (fun p : ℝ × Q × Q => G (c p.1) p.2.1 p.2.2) (Icc 0 1 ×ˢ 𝒰) :=
      hGc.comp (f := fun p : ℝ × Q × Q => (c p.1, p.2)) (by fun_prop) fun p hp => ⟨hc _, hp.2⟩
    rintro ⟨s, q, q'⟩ ⟨hs, hq⟩
    by_cases hqA : q ∈ closure V₀
    · have h1 : G (c s) q q' ∈ W := hGW q q' hq hqA _ (hc s)
      have h2 := hr.cont (m q * b s, G (c s) q q') ⟨hmb q s hs, h1⟩
      refine Tendsto.comp (g := uncurry r) (y := 𝓝[Icc 0 1 ×ˢ W] (m q * b s, G (c s) q q'))
        (f := fun p : ℝ × Q × Q => (m p.2.1 * b p.1, G (c p.1) p.2.1 p.2.2)) h2 ?_
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.prodMk_nhds ?_ (hG' _ ⟨hs, hq⟩), ?_⟩
      · exact (show Continuous fun p : ℝ × Q × Q => m p.2.1 * b p.1 by fun_prop).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin, (hG' _ ⟨hs, hq⟩).eventually (hr.isOpen.mem_nhds h1)] with p hp hp' using
          ⟨hmb _ _ hp.1, hp'⟩
    · refine (hG' _ ⟨hs, hq⟩).congr_of_eventuallyEq ?_ ?_
      · have h1 : ∀ᶠ p : ℝ × Q × Q in 𝓝 (s, q, q'), p.2.1 ∈ (closure V₀)ᶜ :=
          (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hqA)
        filter_upwards [nhdsWithin_le_nhds h1] with p hp
        have h2 : m p.2.1 = 0 := m0 fun h => hp (subset_closure h)
        simp only [h2, zero_mul, hr.zero]
      · have h2 : m q = 0 := m0 fun h => hqA (subset_closure h)
        simp only [h2, zero_mul, hr.zero]
  · simp only [hb0, hc0, mul_zero, hr.zero, hG0]
  · simp only [hb1, hc1, mul_zero, hr.zero, hG1]
  · intro γ hγ U hUo hγU
    have hγL : range γ.1 ⊆ loopSet Γ ∅ := fun q hq => mem_loopSet_empty.2 ⟨γ, hγ, hq⟩
    -- the other loops
    let T : Set Q := ⋃ γ' ∈ {γ' ∈ Γ | Disjoint (range γ.1) (range γ'.1)}, range γ'.1
    have hT : IsClosed T := (hΓ.subset (sep_subset _ _)).isClosed_biUnion fun γ' _ => (isCompact_range γ'.2.continuous).isClosed
    have hγT : range γ.1 ⊆ Tᶜ := fun q hq hqT => by
      obtain ⟨γ', h, hq'⟩ := mem_iUnion₂.1 hqT
      exact disjoint_left.1 h.2 hq hq'
    let V : Set Q := interior {q | q ∈ V₁ ∧ ∀ s ∈ Icc (0 : ℝ) 1, r s q ∈ U ∩ Tᶜ}
    refine ⟨V, isOpen_interior, fun q hq => mem_interior_iff_mem_nhds.2 ?_, fun q q' hqq hq hq' s hs => ?_⟩
    · filter_upwards [hV₁.mem_nhds (b3 (hγL hq)), hr.eventually_mem (hγL hq) (hUo.inter hT.isOpen_compl) ⟨hγU hq, hγT hq⟩]
        with q' h1 h2 using ⟨h1, h2⟩
    replace hq := interior_subset hq
    replace hq' := interior_subset hq'
    change r (m q * b s) (G (c s) q q') ∈ U
    rcases le_total s (1 / 3) with h1 | h1
    · have : c s = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [this, hG0]; exact (hq.2 _ (hmb q s hs)).1
    rcases le_total (2 / 3) s with h2 | h2
    · have : c s = 1 := by
        have h3 : min 1 (3 * s - 1) = 1 := min_eq_left (by linarith)
        simp only [c, h3]; norm_num
      rw [this, hG1]; exact (hq'.2 _ (hmb q s hs)).1
    -- the middle part is a path in the loops
    have hb' : ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), b s = 1 := fun s hs => min_eq_left (le_min (by linarith [hs.1]) (by linarith [hs.2]))
    have hmq : m q = 1 := m1 (subset_closure hq.1)
    have hqA : q ∈ closure V₀ := subset_closure (b4 (subset_closure hq.1))
    have hS : IsPreconnected ((fun s => r 1 (G (c s) q q')) '' Icc (1 / 3) (2 / 3)) := by
      refine isPreconnected_Icc.image _ ?_
      have h3 : ContinuousOn (fun s => G (c s) q q') (Icc (1 / 3) (2 / 3)) :=
        hGc.comp (f := fun s : ℝ => (c s, q, q')) (by fun_prop) fun s _ => ⟨hc s, hqq⟩
      exact hr.cont.comp (f := fun s => ((1 : ℝ), G (c s) q q')) (continuousOn_const.prodMk h3) fun s _ =>
        ⟨⟨zero_le_one, le_rfl⟩, hGW q q' hqq hqA _ (hc s)⟩
    have hS' : (fun s => r 1 (G (c s) q q')) '' Icc (1 / 3) (2 / 3) ⊆ loopSet Γ ∅ := by
      rintro _ ⟨s, -, rfl⟩; exact hr.one _ (hGW q q' hqq hqA _ (hc s))
    have hc3 : c (1 / 3) = 0 := by norm_num [c]
    have h4 : r 1 q ∈ range γ.1 := by
      obtain ⟨γ', hγ', h5⟩ := mem_loopSet_empty.1 (hr.one q (b2 hqA))
      rcases hd γ hγ γ' hγ' with h6 | h6
      · rw [h6]; exact h5
      · exact absurd (mem_iUnion₂.2 ⟨γ', ⟨hγ', h6⟩, h5⟩) (hq.2 1 ⟨zero_le_one, le_rfl⟩).2
    have h5 := subset_range_of_isPreconnected hΓ hd hS hS' hγ (q := r 1 q)
      ⟨1 / 3, ⟨le_rfl, by norm_num⟩, by simp only [hc3, hG0]⟩ h4 ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [hmq, hb' s ⟨h1, h2⟩, one_mul]
    exact hγU h5

end SFT
