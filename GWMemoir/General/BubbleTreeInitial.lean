import GWMemoir.General.BubbleTreeCentres
import GWMemoir.General.BubbleTreeLimit

/-!
# The first state of a bubble tree

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Proposition 4.9 and Remark 4.10 (p. 104).  `U_n` are `J`-holomorphic maps of bounded energy on
surfaces `Y_n` which are glued from a nodal surface `S` with structures `k_n → j` and parameters `c_n → 0`.

* `AttachDisk.exists_limit`, **`GluedSeq.exists_local_limit`**: the limits on discs; the disc about a given
  point does not depend on the subsequence.
* `exists_subseq_finset`: common subsequences.
* **`GluedSeq.exists_limit_map`**: a subsequence converges with all derivatives, off the nodal points and
  a finite set, to a `J`-holomorphic map `V` on `S`.
* `AttachDisk.exists_extend`: points of small mass can be dropped.
* **`GluedSeq.exists_state`**: a subsequence has a state of a bubble tree, if the components of `S` are
  stable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-! ## 1. Limits on discs -/

/-- Annuli with inner radii converging to `0` exhaust the punctured disc. -/
lemma exhausts_annulus {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Exhausts (fun k => annulus (a k) b) (ball 0 b \ {0}) := by
  refine ⟨fun _ => isOpen_annulus _ _, fun K hK hKc => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
  have h0 : 0 < ‖z₀‖ := norm_pos_iff.2 (hK hz₀).2
  filter_upwards [ha.eventually_lt_const h0] with k hk z hz
  exact ⟨hk.trans_le (hmin hz), by simpa using (hK hz).1⟩

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞}

/-- **The limit on a disc** on which the structures do not vary: a subsequence converges off a finite set to
a map which is holomorphic on the whole disc. -/
theorem AttachDisk.exists_limit [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) {D : GluedSeq Y} (hU : IsHolSeq om J U C) {x : D.X.S}
    {ψ : OpenPartialHomeomorph D.X.S ℂ} (h : AttachDisk D.𝒟 x ψ)
    (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀) :
    ∃ (φ : ℕ → ℕ) (F : Finset ℂ) (v : ℂ → Q), StrictMono φ ∧ IsJHol J v (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ∉ F → ψ.symm z ∉ nodalPts D.X ∧
        SmoothConvAt E2 E atTop (fun n => D.pull U (φ₀ (φ n))) (fun q => v (ψ q)) (ψ.symm z) := by
  classical
  have key : ∀ n, IsJHol J (fun z => D.pull U (φ₀ n) (ψ.symm z)) (annulus ‖parAt x (D.c (φ₀ n))‖ 1) ∧
      energy om J (fun z => D.pull U (φ₀ n) (ψ.symm z)) (annulus ‖parAt x (D.c (φ₀ n))‖ 1) ≤ C := fun n =>
    h.hol_pull hU (hk _) (isOpen_annulus _ _) (fun z hz => by simpa using hz.2) fun z hz => Or.inl hz.1
  have ha : Tendsto (fun n => ‖parAt x (D.c (φ₀ n))‖) atTop (𝓝 0) := by
    simpa using ((tendsto_parAt D x).comp hφ₀.tendsto_atTop).norm
  have hO : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hD := exhausts_annulus (b := 1) ha
  obtain ⟨φ, F, v, μ, hφ, -, hv, hconv, -, hvC⟩ := exists_limit_masses hJ hε hO hD (fun n => (key n).1)
    hU.ne_top fun n => (key n).2
  obtain ⟨x₀, -, hx₀⟩ := removable_singularity (om := om) hJ one_pos hv (ne_top_of_le_ne_top hU.ne_top hvC)
  refine ⟨φ, insert 0 F, update v 0 x₀, hφ, hx₀, fun z hz hzF => ?_⟩
  rw [Finset.mem_insert, not_or] at hzF
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
  have hzt : z ∈ ψ.target := h.target (ball_subset_closedBall hz)
  refine ⟨h.notMem_nodalPts (mem_unit_disc _ hz1) (h.symm_ne hz1 hzF.1), ?_⟩
  have hD' := hD.comp hφ.tendsto_atTop
  have h1 : SmoothConvAt ℂ E atTop (fun n z => D.pull U (φ₀ (φ n)) (ψ.symm z)) v z := by
    refine hconv.smoothConvAt ⟨⟨hz, hzF.1⟩, by simpa using hzF.2⟩ ?_ ?_
    · filter_upwards [hD'.eventually_nhds hO ⟨hz, hzF.1⟩] with p hp
      exact (key (φ p.1)).1.smooth.contMDiffAt ((isOpen_annulus _ _).mem_nhds hp)
    · filter_upwards [hO.mem_nhds ⟨hz, hzF.1⟩] with y hy
      exact hv.smooth.contMDiffAt (hO.mem_nhds hy)
  refine smoothConvAt_of_chart h.hol (ψ.map_target hzt) ?_
  rw [ψ.right_inv hzt]
  refine h1.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [ψ.open_target.mem_nhds hzt, isOpen_ne.mem_nhds hzF.1] with w h2 h3
  rw [ψ.right_inv h2, update_of_ne h3]

/-- **Limits near a given point**: the disc does not depend on the subsequence. -/
theorem GluedSeq.exists_local_limit [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (D : GluedSeq Y) (hU : IsHolSeq om J U C) (p : D.X.S) :
    ∃ χ : OpenPartialHomeomorph D.X.S ℂ, P1soHolChart D.X χ ∧ p ∈ χ.source ∧ χ p = 0 ∧
      closedBall 0 1 ⊆ χ.target ∧ ∀ φ₀ : ℕ → ℕ, StrictMono φ₀ →
        ∃ (φ : ℕ → ℕ) (F : Finset ℂ) (v : ℂ → Q), StrictMono φ ∧ IsJHol J v (ball 0 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, z ∉ F → χ.symm z ∉ nodalPts D.X ∧
            SmoothConvAt E2 E atTop (fun n => D.pull U (φ₀ (φ n))) (fun q => v (χ q)) (χ.symm z) := by
  classical
  by_cases hp : p ∈ nodalPts D.X
  · have h : AttachDisk D.𝒟 p (D.𝒟.chart ⟨p, hp⟩) := attachDisk_nodal ⟨p, hp⟩
    refine ⟨_, h.hol, h.mem, h.zero, h.target, fun φ₀ hφ₀ => h.exists_limit hJ hε hU (fun n q hq => ?_) hφ₀⟩
    rw [h.norm_image] at hq
    exact D.agrees n ⟨p, hp⟩ q hq
  · obtain ⟨N, 𝒟', c', k', ag, iso, cl, kl, Ψ, h1, -, h3, h4⟩ := D.exists_prepared (E := E) (Q := Q) {p}
      (by simpa using hp)
    have hpp := Finset.mem_singleton_self p
    have h := h1 p hpp
    refine ⟨Ψ p, h.hol, h.mem, h.zero, h.target, fun φ₀ hφ₀ => ?_⟩
    have a1 : ∀ n, N ≤ φ₀ (n + N) := fun n => (Nat.le_add_left N n).trans (hφ₀.id_le _)
    set φ₁ : ℕ → ℕ := fun n => φ₀ (n + N) - N with hφ₁
    have a2 : StrictMono φ₁ := fun a b hab =>
      Nat.sub_lt_sub_right (a1 a) (hφ₀ (Nat.add_lt_add_right hab N))
    have hU' : IsHolSeq om J (Y := fun n => Y (n + N)) (fun n => U (n + N)) C := hU.comp (· + N)
    obtain ⟨φ, F, v, hφ, hv, h5⟩ := AttachDisk.exists_limit hJ hε
      (D := glued_mk 𝒟' c' k' ag iso cl kl) hU' h (h3 p hpp) a2
    refine ⟨fun n => φ n + N, F, v, fun a b hab => Nat.add_lt_add_right (hφ hab) N, hv, fun z hz hzF => ?_⟩
    obtain ⟨h6, h7⟩ := h5 z hz hzF
    refine ⟨h6, ?_⟩
    have h8 := (h4 U _ _ (a2.comp hφ).tendsto_atTop _ h6).1 h7
    have a3 : ∀ n, φ₁ (φ n) + N = φ₀ (φ n + N) := fun n => Nat.sub_add_cancel (a1 _)
    simpa only [comp_apply, a3] using h8

/-! ## 2. The limit off a finite set -/

/-- A property of subsequences which holds, for each of finitely many indices, after passing to a
subsequence, holds for all indices for a common subsequence. -/
lemma exists_subseq_finset {ι : Type*} (t : Finset ι) (P : ι → (ℕ → ℕ) → Prop)
    (hP : ∀ i (φ ψ : ℕ → ℕ), StrictMono φ → StrictMono ψ → P i φ → P i (φ ∘ ψ))
    (h : ∀ i ∈ t, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ t, P i φ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a t _ ih =>
    obtain ⟨φ, hφ, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ψ, hψ, h2⟩ := h a (Finset.mem_insert_self _ _) φ hφ
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h2
    · exact hP i φ ψ hφ hψ (h1 i hi)

/-- **The limit map off a finite set.** -/
theorem GluedSeq.exists_limit_map [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (D : GluedSeq Y) (hU : IsHolSeq om J U C) :
    ∃ (φ : ℕ → ℕ) (V : D.X.S → Q) (A : Finset D.X.S), StrictMono φ ∧ IsJHolMap J D.X V ∧
      (∀ p ∈ A, p ∉ nodalPts D.X) ∧ ∀ q, q ∉ A → q ∉ nodalPts D.X →
        SmoothConvAt E2 E atTop (fun n => D.pull U (φ n)) V q := by
  classical
  choose χ h1 h2 h3 h4 h5 using fun p => D.exists_local_limit hJ hε hU p
  set W : D.X.S → Set D.X.S := fun p => (χ p).source ∩ χ p ⁻¹' ball 0 1 with hW
  have hWo : ∀ p, IsOpen (W p) := fun p => (χ p).isOpen_inter_preimage isOpen_ball
  have hWp : ∀ p, p ∈ W p := fun p => ⟨h2 p, by rw [mem_preimage, h3]; exact mem_ball_self one_pos⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo fun p _ => mem_iUnion.2 ⟨p, hWp p⟩
  set P : D.X.S → (ℕ → ℕ) → Prop := fun p φ => ∃ (F : Finset ℂ) (v : ℂ → Q), IsJHol J v (ball 0 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, z ∉ F → (χ p).symm z ∉ nodalPts D.X ∧
      SmoothConvAt E2 E atTop (fun n => D.pull U (φ n)) (fun q => v (χ p q)) ((χ p).symm z) with hPdef
  obtain ⟨φ, hφ, hP⟩ := exists_subseq_finset t P
    (fun p φ ψ _ hψ ⟨F, v, a1, a2⟩ => ⟨F, v, a1, fun z hz hzF =>
      ⟨(a2 z hz hzF).1, (a2 z hz hzF).2.comp_index hψ.tendsto_atTop⟩⟩)
    fun p _ φ hφ => by
      obtain ⟨ψ, F, v, hψ, a1, a2⟩ := h5 p φ hφ
      exact ⟨ψ, hψ, F, v, a1, a2⟩
  have hP' : ∀ p, ∃ (F : Finset ℂ) (v : ℂ → Q), p ∈ t → IsJHol J v (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ∉ F → (χ p).symm z ∉ nodalPts D.X ∧
        SmoothConvAt E2 E atTop (fun n => D.pull U (φ n)) (fun q => v (χ p q)) ((χ p).symm z) := fun p => by
    by_cases hp : p ∈ t
    · obtain ⟨F, v, a1⟩ := hP p hp
      exact ⟨F, v, fun _ => a1⟩
    · exact ⟨∅, fun _ => D.pull U 0 p, fun h => absurd h hp⟩
  choose F v hvc using hP'
  have hv := fun p hp => (hvc p hp).1
  have hconv := fun p hp => (hvc p hp).2
  -- the finite set
  set B : Finset D.X.S := t.biUnion fun p => (F p).image (χ p).symm with hB
  have hconv' : ∀ p ∈ t, ∀ q ∈ W p, q ∉ B → q ∉ nodalPts D.X ∧
      SmoothConvAt E2 E atTop (fun n => D.pull U (φ n)) (fun q => v p (χ p q)) q := fun p hp q hq hqB => by
    have h6 := hconv p hp (χ p q) hq.2 fun h => hqB (Finset.mem_biUnion.2 ⟨p, hp,
      Finset.mem_image.2 ⟨_, h, (χ p).left_inv hq.1⟩⟩)
    rwa [(χ p).left_inv hq.1] at h6
  have hcont : ∀ p ∈ t, ∀ q ∈ W p, ContinuousAt (fun q => v p (χ p q)) q := fun p hp q hq =>
    ContinuousAt.comp ((hv p hp).smooth.contMDiffAt (isOpen_ball.mem_nhds hq.2)).continuousAt
      ((χ p).continuousAt hq.1)
  have hagree : ∀ p ∈ t, ∀ p' ∈ t, ∀ q ∈ W p, q ∈ W p' → v p (χ p q) = v p' (χ p' q) := by
    intro p hp p' hp' q hq hq'
    have := neBot_punctured (X := D.X) q
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] q)
      ((hcont p hp q hq).tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont p' hp' q hq').tendsto.mono_left nhdsWithin_le_nhds) ?_
    have h7 : ∀ᶠ y in 𝓝[≠] q, y ∉ B := by
      have h8 : IsClosed ((B.erase q : Finset D.X.S) : Set D.X.S) := (B.erase q).finite_toSet.isClosed
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h8.isOpen_compl.mem_nhds (x := q) (by simp))]
        with y a1 a2 a3
      exact a2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨a1, a3⟩))
    filter_upwards [h7, nhdsWithin_le_nhds ((hWo p).mem_nhds hq), nhdsWithin_le_nhds ((hWo p').mem_nhds hq')]
      with y a1 a2 a3
    have c0 : Tendsto (fun n : ℕ => (n, y)) atTop (atTop ×ˢ 𝓝 y) := tendsto_id.prodMk tendsto_const_nhds
    exact tendsto_nhds_unique ((hconv' p hp y a2 a1).2.tendsto.comp c0)
      ((hconv' p' hp' y a3 a1).2.tendsto.comp c0)
  have hcov : ∀ q, ∃ p, p ∈ t ∧ q ∈ W p := fun q => by
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q))
    exact ⟨p, hp, hq⟩
  choose τ hτ hτW using hcov
  set V : D.X.S → Q := fun q => v (τ q) (χ (τ q) q) with hV
  have hVe : ∀ p ∈ t, ∀ q ∈ W p, V q = v p (χ p q) := fun p hp q hq =>
    hagree _ (hτ q) _ hp q (hτW q) hq
  refine ⟨φ, V, B.filter fun q => q ∉ nodalPts D.X, hφ, isJHolMap_of_local fun p => ?_,
    fun p hp => (Finset.mem_filter.1 hp).2, fun q hq hqn => ?_⟩
  · refine ⟨χ (τ p), h1 _, (hτW p).1, ball 0 1, isOpen_ball, (hτW p).2,
      ball_subset_closedBall.trans (h4 _), (hv _ (hτ p)).congr isOpen_ball fun z hz => ?_⟩
    have a1 : z ∈ (χ (τ p)).target := h4 _ (ball_subset_closedBall hz)
    have a2 := hVe _ (hτ p) ((χ (τ p)).symm z)
      ⟨(χ (τ p)).map_target a1, by rw [mem_preimage, (χ (τ p)).right_inv a1]; exact hz⟩
    rw [a2, (χ (τ p)).right_inv a1]
  · have hqB : q ∉ B := fun h => hq (Finset.mem_filter.2 ⟨h, hqn⟩)
    refine (hconv' _ (hτ q) q (hτW q) hqB).2.congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [(hWo _).mem_nhds (hτW q)] with y hy using hVe _ (hτ q) y hy

/-! ## 3. The first state of a bubble tree -/

/-- Adding special points does not make a component less stable. -/
lemma UnstableWith.of_empty {X : NodalSurface m} {P : Set X.S} (hP : P.Finite) {x : X.S}
    (h : UnstableWith X P x) : X.IsUnstableComponent x := by
  have h1 : X.special ∩ connectedComponent x ⊆ (X.special ∪ P) ∩ connectedComponent x :=
    inter_subset_inter_left _ subset_union_left
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, (ncard_le_ncard h1 (((finite_special X).union hP).inter_of_left _)).trans b⟩
  · exact Or.inr ⟨a, subset_eq_empty h1 b⟩

/-- **Points of small mass can be dropped.** -/
lemma AttachDisk.exists_extend [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) {D : GluedSeq Y} (hU : IsHolSeq om J U C) {x : D.X.S}
    {ψ : OpenPartialHomeomorph D.X.S ℂ} (hd : AttachDisk D.𝒟 x ψ)
    (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (hx : x ∉ nodalPts D.X)
    {V : D.X.S → Q} (hV : IsJHolMap J D.X V)
    (hconv : ∀ q ∈ ψ.symm '' closedBall 0 1, q ≠ x → SmoothConvAt E2 E atTop (D.pull U) V q)
    {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀) {μ : ℝ≥0∞}
    (hm : LimMass (fun ρ n => D.neckEnergy om J U x ψ ρ (φ₀ n)) μ) (hlt : μ < ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SmoothConvAt E2 E atTop (fun n => D.pull U (φ₀ (φ n))) V x := by
  have hb : ∀ n, IsJHol J (fun z => D.pull U (φ₀ n) (ψ.symm z)) (ball 0 1) ∧
      energy om J (fun z => D.pull U (φ₀ n) (ψ.symm z)) (ball 0 1) ≤ C := fun n =>
    hd.hol_pull hU (hk _) isOpen_ball subset_rfl fun _ _ => Or.inr (parAt_of_notMem hx _)
  have hvh : IsJHol J (fun z => V (ψ.symm z)) (ball 0 1) :=
    (hV _ hd.hol).mono (ball_subset_closedBall.trans hd.target)
  have hloc : SmoothLocConv E (fun n z => D.pull U (φ₀ n) (ψ.symm z)) (fun z => V (ψ.symm z))
      (ball 0 1 \ {0}) := by
    refine smoothLocConv_of_smoothConvAt (isOpen_ball.sdiff isClosed_singleton) fun z hz => ?_
    have hz1 : ‖z‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hz.1).le
    exact smoothConvAt_symm_chart hd.hol (hd.target (ball_subset_closedBall hz.1))
      ((hconv _ (mem_unit_disc _ hz1) (hd.symm_ne hz1 hz.2)).comp_index hφ₀.tendsto_atTop)
  simp only [GluedSeq.neckEnergy] at hm
  have e0 : ∀ n, ‖parAt x (D.c n)‖ = 0 := fun n => by rw [parAt_of_notMem hx, norm_zero]
  simp only [e0, zero_div, energy_punctured] at hm
  obtain ⟨φ₂, hφ₂, h5⟩ := SmoothLocConv.exists_extend hJ hε isOpen_ball (Exhausts.const isOpen_ball)
    (fun n => (hb n).1) hU.ne_top (fun n => (hb n).2) hvh hloc
    (hm.congr_small (ρ₀ := 1) (fun _ _ _ h => energy_mono _ (ball_subset_ball h))
      (fun _ _ _ h => energy_mono _ (inter_subset_inter_left _ (ball_subset_ball h))) one_pos
      fun ρ _ hρ1 => Eventually.of_forall fun n => by rw [inter_eq_left.2 (ball_subset_ball hρ1)]) hlt
  refine ⟨φ₂, hφ₂, smoothConvAt_of_chart hd.hol hd.mem ?_⟩
  rw [hd.zero]
  refine h5.smoothConvAt (mem_ball_self one_pos) ?_ ?_
  · filter_upwards [eventually_snd (ball_mem_nhds (0 : ℂ) one_pos)] with q hq
    exact (hb (φ₂ q.1)).1.smooth.contMDiffAt (isOpen_ball.mem_nhds hq)
  · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with q hq
    exact hvh.smooth.contMDiffAt (isOpen_ball.mem_nhds hq)

/-- **The first state**: a sequence of holomorphic maps on surfaces glued from `(S, k_n)`, `k_n → j`, with
parameters `c_n → 0`, has a subsequence with a state of a bubble tree, if every component of the nodal
surface `S` is stable. -/
theorem GluedSeq.exists_state [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (D : GluedSeq Y) (hU : IsHolSeq om J U C)
    (hst : ∀ x, ¬ D.X.IsUnstableComponent x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V : D'.X.S → Q) (A : Finset D'.X.S)
      (Ψ : D'.X.S → OpenPartialHomeomorph D'.X.S ℂ) (M : D'.X.S → ℝ≥0∞),
      BubbleState om J ε (fun n => U (φ n)) D' V A Ψ M := by
  classical
  obtain ⟨φ, V, A₀, hφ, hV, hA₀, hconv⟩ := D.exists_limit_map hJ hε hU
  obtain ⟨N, 𝒟', c', k', ag, iso, cl, kl, Ψ₀, h1, h2, h3, h4⟩ :=
    (D.comp hφ).exists_prepared (E := E) (Q := Q) A₀ hA₀
  have hfin : (nodalPts D.X).Finite := finite_nodalPts D.X
  set D₂ : GluedSeq fun n => Y (φ (n + N)) := glued_mk 𝒟' c' k' ag iso cl kl with hD₂
  have hU₂ : IsHolSeq om J (Y := fun n => Y (φ (n + N))) (fun n => U (φ (n + N))) C :=
    hU.comp fun n => φ (n + N)
  have hc₂ : ∀ q, q ∉ A₀ → q ∉ nodalPts D.X →
      SmoothConvAt E2 E atTop (D₂.pull fun n => U (φ (n + N))) V q := fun q hq hqn =>
    (h4 (fun n => U (φ n)) V id tendsto_id q hqn).2
      ((hconv q hq hqn).comp_index (strictMono_shift N).tendsto_atTop)
  -- the discs at all points
  set Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ := fun p =>
    if h : p ∈ nodalPts D.X then 𝒟'.chart ⟨p, h⟩ else Ψ₀ p with hΨ
  have hΨn : ∀ y : nodalPts D.X, Ψ y.1 = 𝒟'.chart y := fun y => dif_pos y.2
  have hΨo : ∀ p ∈ A₀, Ψ p = Ψ₀ p := fun p hp => dif_neg (hA₀ p hp)
  set B : Finset D.X.S := A₀ ∪ hfin.toFinset with hBdef
  have hBc : ∀ p ∈ B, p ∈ A₀ ∨ p ∈ nodalPts D.X := fun p hp =>
    (Finset.mem_union.1 hp).imp_right fun h => hfin.mem_toFinset.1 h
  have hatt : ∀ p ∈ B, AttachDisk 𝒟' p (Ψ p) := fun p hp => by
    rcases hBc p hp with h | h
    · rw [hΨo p h]; exact h1 p h
    · rw [hΨn ⟨p, h⟩]; exact attachDisk_nodal ⟨p, h⟩
  have hnc : ∀ (y : nodalPts D.X) (q : D.X.S), q ∈ (Ψ y.1).symm '' closedBall 0 1 ↔ q ∈ 𝒟'.cdisk y 1 :=
    fun y q => by
      rw [hΨn y]
      exact (attachDisk_nodal (𝒟 := 𝒟') y).norm_image
  have hstr : ∀ p ∈ B, ∀ n, ∀ q ∈ (Ψ p).symm '' closedBall 0 1, (k' n).J q = D.X.j.J q := fun p hp n q hq => by
    rcases hBc p hp with h | h
    · rw [hΨo p h] at hq; exact h3 p h n q hq
    · exact ag n ⟨p, h⟩ q ((hnc ⟨p, h⟩ q).1 hq)
  have hdisj : (B : Set D.X.S).PairwiseDisjoint fun p => (Ψ p).symm '' closedBall 0 1 := by
    intro p hp q hq hpq
    rcases hBc p hp with h | h
    · rcases hBc q hq with h' | h'
      · have := h2 h h' hpq
        change Disjoint ((Ψ p).symm '' closedBall 0 1) ((Ψ q).symm '' closedBall 0 1)
        rw [hΨo p h, hΨo q h']; exact this
      · have h5 := (hatt p hp).disjoint ⟨q, h'⟩ hpq.symm
        exact disjoint_left.2 fun r hr hr' => disjoint_left.1 h5 ((hnc ⟨q, h'⟩ r).1 hr') hr
    · have h5 := (hatt q hq).disjoint ⟨p, h⟩ hpq
      exact disjoint_left.2 fun r hr hr' => disjoint_left.1 h5 ((hnc ⟨p, h⟩ r).1 hr) hr'
  -- the masses
  obtain ⟨φ₁, μ, hφ₁, hμ⟩ := exists_limMass (ι := B)
    (fun p => D₂.neckEnergy om J (fun n => U (φ (n + N))) p.1 (Ψ p.1))
    (fun p n => D₂.monotone_neckEnergy _ p.1 (Ψ p.1) n)
  set M : D.X.S → ℝ≥0∞ := fun p => if h : p ∈ B then μ ⟨p, h⟩ else 0 with hM
  have hMμ : ∀ p (hp : p ∈ B), LimMass (fun ρ n => D₂.neckEnergy om J (fun n => U (φ (n + N))) p (Ψ p) ρ (φ₁ n))
      (M p) := fun p hp => by
    have : M p = μ ⟨p, hp⟩ := dif_pos hp
    rw [this]; exact hμ ⟨p, hp⟩
  -- points of small mass
  obtain ⟨ψ, hψ, hP⟩ := exists_subseq_finset A₀
    (fun p ψ => M p < ENNReal.ofReal ε → SmoothConvAt E2 E atTop
      (fun n => D₂.pull (fun n => U (φ (n + N))) (φ₁ (ψ n))) V p)
    (fun p φ ψ _ hψ h hp => (h hp).comp_index hψ.tendsto_atTop) (fun p hp ψ hψ => by
      by_cases hlt : M p < ENNReal.ofReal ε
      swap
      · exact ⟨id, strictMono_id, fun h => absurd h hlt⟩
      have hpB : p ∈ B := Finset.mem_union_left _ hp
      have hd := hatt p hpB
      refine (AttachDisk.exists_extend (D := D₂) hJ hε hU₂ hd (hstr p hpB) (hA₀ p hp) hV (fun q hq hqp =>
        hc₂ q (fun hA => ?_) (hd.notMem_nodalPts hq hqp)) (hφ₁.comp hψ) ((hMμ p hpB).comp hψ.tendsto_atTop)
        hlt).imp fun φ₂ h5 => ⟨h5.1, fun _ => h5.2⟩
      have hAB := Finset.mem_union_left hfin.toFinset hA
      exact disjoint_left.1 (hdisj hpB hAB hqp.symm) hq ⟨0, by simp, (hatt _ hAB).symm_zero⟩)
  have hχ : StrictMono (φ₁ ∘ ψ) := hφ₁.comp hψ
  refine ⟨fun n => φ (φ₁ (ψ n) + N), fun a b hab => hφ (Nat.add_lt_add_right (hχ hab) N), D₂.comp hχ, V,
    B.filter fun p => ENNReal.ofReal ε ≤ M p, Ψ, M, hV, fun p hp hpn => ?_, fun p hp => ?_, ?_, fun p hp n => ?_,
    fun p hp => ?_, fun y hy => ?_, fun x hx => absurd (hx.of_empty (Finset.finite_toSet _)) (hst x)⟩
  · by_cases hpA : p ∈ A₀
    · refine hP p hpA (not_le.1 fun h => hp (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hpA, h⟩))
    · exact (hc₂ p hpA hpn).comp_index hχ.tendsto_atTop
  · exact hatt p (Finset.mem_filter.1 hp).1
  · exact hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  · exact hstr p (Finset.mem_filter.1 hp).1 _
  · exact ⟨(Finset.mem_filter.1 hp).2, (hMμ p (Finset.mem_filter.1 hp).1).comp hψ.tendsto_atTop⟩
  · have hyB : y.1 ∈ B := Finset.mem_union_right _ (hfin.mem_toFinset.2 y.2)
    have hlt : M y.1 < ENNReal.ofReal ε := not_le.1 fun h => hy (Finset.mem_filter.2 ⟨hyB, h⟩)
    have hd := hatt y.1 hyB
    have hm := (hMμ y.1 hyB).comp hψ.tendsto_atTop
    have h0 : M y.1 = 0 := by
      refine neckMass_eq_zero hε one_pos (fun n => norm_nonneg (parAt y.1 (D₂.c (φ₁ (ψ n))))) (fun n => ?_) hm hlt
      exact (AttachDisk.hol_pull (D := D₂) hU₂ hd (hstr _ hyB _) (isOpen_annulus _ _)
        (fun z hz => by simpa using hz.2) fun z hz => Or.inl hz.1).1
    rw [h0, hΨn y] at hm
    exact hm

end GWMemoir.General
