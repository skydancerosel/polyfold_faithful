import GWMemoir.General.BubbleTreeShrink

/-!
# Discs at given points of the limit surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  Let the surfaces `Y_n` be glued from `(S, k_n)`, `k_n → j`, with
parameters `c_n → 0`.  At finitely many points of `S` which are not nodal there are discs on which the
structures do not vary, after a change of the presentation by diffeomorphisms which converge to the
identity and preserve the points.

* **`smoothConvAt_symm_id`**: inverses of diffeomorphisms which converge to the identity.
* **`exists_freeze_fix`**: structures which do not vary near finitely many points; the points are preserved.
* `exists_shrink`: smaller discs of the small disk structure which avoid given points.
* **`GluedSeq.exists_prepared`**: the new presentation and the comparison of the convergence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {ι : Type*} {l : Filter ι}

/-- The inverses of diffeomorphisms which converge to the identity converge pointwise, locally uniformly. -/
lemma tendsto_symm_of_tendsto_id {f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (h : ∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) (q : X.S) :
    Tendsto (fun p : ι × X.S => (f p.1).symm p.2) (l ×ˢ 𝓝 q) (𝓝 q) := by
  rw [tendsto_iff_ultrafilter]
  intro g hg
  obtain ⟨q', -, hq'⟩ := isCompact_univ.ultrafilter_le_nhds (g.map fun p : ι × X.S => (f p.1).symm p.2)
    (by simp)
  have h1 : Tendsto (fun p : ι × X.S => (f p.1).symm p.2) g (𝓝 q') := hq'
  have h2 : Tendsto (fun p : ι × X.S => (p.1, (f p.1).symm p.2)) g (l ×ˢ 𝓝 q') :=
    (tendsto_fst.mono_left hg).prodMk h1
  have h3 := (h q').tendsto.comp h2
  have h4 : Tendsto (fun p : ι × X.S => p.2) g (𝓝 q) := tendsto_snd.mono_left hg
  have h5 : q' = q := tendsto_nhds_unique
    (h3.congr fun p : ι × X.S => (f p.1).apply_symm_apply p.2) h4
  rwa [h5] at h1

/-- **The inverses of diffeomorphisms which converge to the identity converge to the identity.** -/
theorem smoothConvAt_symm_id {f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (h : ∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) (q : X.S) :
    SmoothConvAt E2 E2 l (fun n => (f n).symm) (fun q => q) q := by
  set χ := chartAt E2 q with hχ
  have hq : q ∈ χ.source := mem_chart_source E2 q
  have hs : χ.source ∈ 𝓝 q := χ.open_source.mem_nhds hq
  have hx := tendsto_chart_symm_nhds (E₁ := E2) q
  have ht : ∀ᶠ y in 𝓝 (χ q), y ∈ χ.target := χ.open_target.mem_nhds (χ.map_source hq)
  have hid : (fun y => χ (χ.symm y)) =ᶠ[𝓝 (χ q)] fun y => y := by
    filter_upwards [ht] with y hy using χ.right_inv hy
  have h0 := tendsto_symm_of_tendsto_id h q
  have hx' := tendsto_chart_symm (E₁ := E2) l q
  have h1 : ∀ᶠ p in l ×ˢ 𝓝 (χ q), (f p.1).symm (χ.symm p.2) ∈ χ.source :=
    (h0.comp hx').eventually hs
  have e0 : χ (χ.symm (χ q)) = χ q := hid.self_of_nhds
  refine ⟨continuousAt_id, h0, ?_⟩
  have h2 : PointJetConv ⊤ l (fun n y => χ (f n (χ.symm y))) (fun y => χ (χ.symm y))
      ((fun y => χ (χ.symm y)) (χ q)) := by
    simp only [e0]; exact (h q).jet
  refine PointJetConv.symm (K := fun y => χ (χ.symm y)) h2 ⟨ContinuousLinearEquiv.refl ℝ E2, ?_⟩ ?_ ?_
    ?_ ?_ ?_
  · have h3 : (fun y => χ (χ.symm y)) =ᶠ[𝓝 (χ (χ.symm (χ q)))] fun y => y := by rw [e0]; exact hid
    rw [h3.fderiv_eq]
    exact fderiv_id.symm
  · filter_upwards [h1, eventually_snd ht] with p a1 a2
    exact contDiffAt_read (g := fun y => (f p.1).symm y) a2 a1 ((f p.1).symm.contMDiff _)
  · exact hid.eventually_nhds.mono fun y hy => contDiffAt_id.congr_of_eventuallyEq hy
  · change Tendsto _ _ (𝓝 (χ (χ.symm (χ q))))
    rw [e0]
    exact (χ.continuousAt hq).tendsto.comp (h0.comp hx')
  · filter_upwards [h1, eventually_snd ht] with p a1 a2
    change χ (f p.1 (χ.symm (χ ((f p.1).symm (χ.symm p.2))))) = p.2
    rw [χ.left_inv a1, (f p.1).apply_symm_apply, χ.right_inv a2]
  · filter_upwards [ht] with y hy
    rw [χ.right_inv hy, χ.right_inv hy]

lemma tendsto_symm_apply {f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (h : ∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) (p : X.S) :
    Tendsto (fun n => (f n).symm p) l (𝓝 p) :=
  (tendsto_symm_of_tendsto_id h p).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The composition of two sequences of diffeomorphisms which converge to the identity. -/
lemma smoothConvAt_trans_id {f g : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (hf : ∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q)
    (hg : ∀ q, SmoothConvAt E2 E2 l (fun n => g n) (fun q => q) q) (q : X.S) :
    SmoothConvAt E2 E2 l (fun n => (f n).trans (g n)) (fun q => q) q :=
  SmoothConvAt.comp (f := fun n => f n) (g := fun q => q) (f₂ := fun n => g n) (hg q) (hf q)

lemma eventuallyEq_id_trans {f g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} {q : X.S}
    (hf : f =ᶠ[𝓝 q] fun q => q) (hg : g =ᶠ[𝓝 q] fun q => q) : f.trans g =ᶠ[𝓝 q] fun q => q := by
  have b2 : Tendsto f (𝓝 q) (𝓝 q) := by
    have := f.continuous.tendsto q
    rwa [hf.eq_of_nhds] at this
  filter_upwards [hf, b2.eventually hg] with q' b3 b4
  change g (f q') = q'
  rw [b4, b3]

/-- The case of one point. -/
theorem exists_freeze_fix_one {k : AlmostComplexStructure E2 X.S} {kk : ι → AlmostComplexStructure E2 X.S}
    (hk : Tendsto kk l (𝓝 k)) {p : X.S} {W : Set X.S} (hW : W ∈ 𝓝 p) :
    ∃ (f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (k' : ι → AlmostComplexStructure E2 X.S)
      (K : Set X.S), IsClosed K ∧ K ⊆ W ∧ (∀ n, ∀ q ∉ K, f n =ᶠ[𝓝 q] fun q => q) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      (∀ n, IsHolDiffeo (f n) (k' n) (kk n)) ∧ Tendsto k' l (𝓝 k) ∧
      (∃ U, IsOpen U ∧ p ∈ U ∧ ∀ᶠ n in l, ∀ q ∈ U, (k' n).J q = k.J q) ∧
      ∀ᶠ n in l, f n p = p := by
  obtain ⟨φ, hφ, hp, h0, hφ1, hφW⟩ := exists_unit_chart (k := k) p hW
  obtain ⟨g, k'', g1, g2, g3, g4, g5⟩ := exists_freeze_point hk hφ one_pos hφ1
  -- the points mapped to `p`
  have hF' : Tendsto (fun n => (g n).symm p) l (𝓝 p) := tendsto_symm_apply g2 p
  have hx : Tendsto (fun n => φ ((g n).symm p)) l (𝓝 0) := by
    have := (φ.continuousAt hp).tendsto.comp hF'
    rwa [h0] at this
  have hq4 : closedBall (0 : ℂ) (1 / 4) ⊆ closedBall 0 1 := closedBall_subset_closedBall (by norm_num)
  obtain ⟨h, k₃, a1, a2, a3, a4, a5, a6⟩ := exists_move_point g4 hφ (show (0 : ℝ) < 1 / 4 by norm_num)
    (hq4.trans hφ1) g5 hx
  have hK : IsClosed (φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hφ1)).isClosed
  refine ⟨fun n => (h n).trans (g n), k₃, φ.symm '' closedBall 0 1, hK, ?_, fun n q hq =>
    eventuallyEq_id_trans (a1 n q fun h' => hq (image_mono hq4 h')) (g1 n q hq),
    smoothConvAt_trans_id a3 g2, fun n => (a4 n).trans (g3 n), a5,
    ⟨φ.source ∩ φ ⁻¹' ball 0 (1 / 4 / 2), φ.isOpen_inter_preimage isOpen_ball,
      ⟨hp, by rw [mem_preimage, h0]; exact mem_ball_self (by norm_num)⟩, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hφW (φ.map_target (hφ1 hz))
  · filter_upwards [a6] with n b2 q hq
    have := b2 (φ q) hq.2
    rwa [φ.left_inv hq.1] at this
  · filter_upwards [a2, hF'.eventually (φ.open_source.mem_nhds hp)] with n b2 b3
    have b4 := b2 0 (mem_closedBall_self (by norm_num))
    rw [add_zero, φ.left_inv b3, ← h0, φ.left_inv hp] at b4
    change g n (h n p) = p
    rw [b4]
    exact (g n).apply_symm_apply p

/-- **Structures which do not vary near finitely many points**, up to diffeomorphisms which converge to
the identity, are the identity near a given closed set, and preserve the points. -/
theorem exists_freeze_fix {k : AlmostComplexStructure E2 X.S} {kk : ι → AlmostComplexStructure E2 X.S}
    (hk : Tendsto kk l (𝓝 k)) (A : Finset X.S) {C : Set X.S} (hC : IsClosed C) (hAC : ∀ p ∈ A, p ∉ C) :
    ∃ (f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (k' : ι → AlmostComplexStructure E2 X.S),
      (∀ n, ∀ q ∈ C, f n =ᶠ[𝓝 q] fun q => q) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      (∀ n, IsHolDiffeo (f n) (k' n) (kk n)) ∧ Tendsto k' l (𝓝 k) ∧
      (∃ U, IsOpen U ∧ (∀ p ∈ A, p ∈ U) ∧ ∀ᶠ n in l, ∀ q ∈ U, (k' n).J q = k.J q) ∧
      ∀ᶠ n in l, ∀ p ∈ A, f n p = p := by
  classical
  induction A using Finset.induction_on generalizing C with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl _ _ _, kk, fun _ _ _ => Eventually.of_forall fun _ => rfl,
      fun q => smoothConvAt_const (Eventually.of_forall fun _ => contMDiffAt_id),
      fun n => isHolDiffeo_refl _, hk, ⟨∅, isOpen_empty, by simp, by simp⟩, by simp⟩
  | insert p A hpA ih =>
    have hW : (C ∪ A)ᶜ ∈ 𝓝 p := (hC.union A.finite_toSet.isClosed).isOpen_compl.mem_nhds fun h =>
      h.elim (hAC p (Finset.mem_insert_self _ _)) fun h => hpA h
    obtain ⟨K', hK'p, hK'c, hK'W⟩ := exists_mem_nhds_isClosed_subset hW
    obtain ⟨f, k', h1, h2, h3, h4, ⟨U, hU, hAU, h5⟩, h6⟩ := ih (hC.union hK'c) fun q hq h =>
      h.elim (hAC q (Finset.mem_insert_of_mem hq)) fun h => hK'W h (Or.inr hq)
    obtain ⟨g, k'', K, hK, hKW, g1, g2, g3, g4, ⟨V, hV, hpV, g5⟩, g6⟩ := exists_freeze_fix_one h4 hK'p
    have hKC : ∀ q ∈ K, q ∉ C ∧ q ∉ A := fun q hq =>
      ⟨fun h => hK'W (hKW hq) (Or.inl h), fun h => hK'W (hKW hq) (Or.inr h)⟩
    refine ⟨fun n => (g n).trans (f n), k'', fun n q hq => eventuallyEq_id_trans
      (g1 n q fun h => (hKC q h).1 hq) (h1 n q (Or.inl hq)), smoothConvAt_trans_id g2 h2,
      fun n => (g3 n).trans (h3 n), g4, ⟨(U ∩ Kᶜ) ∪ V, (hU.inter hK.isOpen_compl).union hV,
        fun q hq => ?_, ?_⟩, ?_⟩
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Or.inr hpV
      · exact Or.inl ⟨hAU q hq, fun h => (hKC q h).2 hq⟩
    · filter_upwards [h5, g5] with n b1 b2 q hq
      rcases hq with hq | hq
      · rw [← b1 q hq.1]
        exact (g3 n).eq_of_id (g1 n q hq.2)
      · exact b2 q hq
    · filter_upwards [h6, g6] with n b1 b2 q hq
      change f n (g n q) = q
      rcases Finset.mem_insert.1 hq with rfl | hq
      · rw [b2]; exact (h1 n q (Or.inr (mem_of_mem_nhds hK'p))).eq_of_nhds
      · rw [(g1 n q fun h => (hKC q h).2 hq).eq_of_nhds]
        exact b1 q hq

/-- The presentation with underlying surface `X`. -/
abbrev glued_mk {Y : ℕ → NodalSurface m} (𝒟 : SmallDiskStructure X) (c : ℕ → PlumbingPar X)
    (k : ℕ → AlmostComplexStructure E2 X.S) (ag : ∀ n, 𝒟.AgreesOn (k n))
    (iso : ∀ n, (𝒟.glueC (c n) (k n) (ag n)).Iso (Y n))
    (cl : ∀ x, Tendsto (fun n => (c n).at' x) atTop (𝓝 0)) (kl : Tendsto k atTop (𝓝 X.j)) :
    GluedSeq Y := ⟨X, 𝒟, c, k, ag, iso, cl, kl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- A factor for which finitely many points which are not nodal lie outside the smaller discs. -/
lemma exists_shrink (𝒟 : SmallDiskStructure X) (A : Finset X.S) (hA : ∀ p ∈ A, p ∉ nodalPts X) :
    ∃ l : SphereScale, ∀ p ∈ A, p ∉ (shrinkDisks 𝒟 l).union := by
  have h1 : ∀ᶠ t : ℝ in atTop, ∀ p ∈ A, ∀ y : nodalPts X, p ∈ (𝒟.chart y).source → 1 < t * ‖𝒟.chart y p‖ := by
    have : Finite (nodalPts X) := (finite_nodalPts X).to_subtype
    refine (eventually_all_finset A).2 fun p hp => eventually_all.2 fun y => ?_
    by_cases h : p ∈ (𝒟.chart y).source
    · have h2 : 0 < ‖𝒟.chart y p‖ := norm_pos_iff.2 fun h0 => hA p hp (by
        have : p = y.1 := (𝒟.chart y).injOn h (𝒟.mem y) (h0.trans (𝒟.zero y).symm)
        rw [this]; exact y.2)
      filter_upwards [(tendsto_id.atTop_mul_const h2).eventually_gt_atTop 1] with t ht _ using ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  obtain ⟨t, h2, h3⟩ := (h1.and (eventually_ge_atTop 2)).exists
  refine ⟨⟨t, h3⟩, fun p hp h => ?_⟩
  obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 h
  rw [mem_shrink_cdisk] at hy
  exact absurd hy.2 (not_le.2 (h2 p hp y hy.1))

/-- **Discs at finitely many given points**: for finitely many points which are not nodal there is, after a
shift of the index, a presentation of the sequence with the same limit surface and discs at the points
such that the structures `k_n` do not vary on the discs.  Convergence off the nodal points means the same
for both presentations. -/
theorem GluedSeq.exists_prepared {Y : ℕ → NodalSurface m} (D : GluedSeq Y) (A : Finset D.X.S)
    (hA : ∀ p ∈ A, p ∉ nodalPts D.X) :
    ∃ (N : ℕ) (𝒟' : SmallDiskStructure D.X) (c' : ℕ → PlumbingPar D.X)
      (k' : ℕ → AlmostComplexStructure E2 D.X.S) (ag : ∀ n, 𝒟'.AgreesOn (k' n))
      (iso : ∀ n, (𝒟'.glueC (c' n) (k' n) (ag n)).Iso (Y (n + N)))
      (cl : ∀ x, Tendsto (fun n => (c' n).at' x) atTop (𝓝 0)) (kl : Tendsto k' atTop (𝓝 D.X.j))
      (Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ),
      (∀ p ∈ A, AttachDisk 𝒟' p (Ψ p)) ∧
      ((A : Set D.X.S).PairwiseDisjoint fun p => (Ψ p).symm '' closedBall 0 1) ∧
      (∀ p ∈ A, ∀ n, ∀ q ∈ (Ψ p).symm '' closedBall 0 1, (k' n).J q = D.X.j.J q) ∧
      ∀ (U : ∀ n, (Y n).S → Q) (V : D.X.S → Q) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
        ∀ q ∉ nodalPts D.X, (SmoothConvAt E2 E atTop
          (fun n => (glued_mk 𝒟' c' k' ag iso cl kl).pull (fun n => U (n + N)) (φ n)) V q ↔
          SmoothConvAt E2 E atTop (fun n => D.pull U (φ n + N)) V q) := by
  classical
  have : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  obtain ⟨l, hl⟩ := exists_shrink D.𝒟 A hA
  set C : Set D.X.S := (shrinkDisks D.𝒟 l).union ∪ (range D.X.marked \ A) with hCdef
  have hC : IsClosed C := SmallDiskStructure.isClosed_union.union
    ((finite_range _).subset sdiff_subset).isClosed
  have hAC : ∀ p ∈ A, p ∉ C := fun p hp h => h.elim (hl p hp) fun h => h.2 hp
  obtain ⟨f, k₁, f1, f2, f3, f4, ⟨U₀, hU₀, hAU, f5⟩, f6⟩ := exists_freeze_fix D.k_lim A hC hAC
  have hpar : ∀ᶠ n in atTop, ∀ x, l.1 ^ 2 * ‖(D.c n).at' x‖ < 1 := eventually_all.2 fun x => by
    have h1 : Tendsto (fun n => l.1 ^ 2 * ‖(D.c n).at' x‖) atTop (𝓝 0) := by
      simpa using ((D.c_lim x).norm.const_mul (l.1 ^ 2))
    exact h1.eventually_lt_const one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpar.and (f5.and f6))
  have hN' := fun n => hN (n + N) (Nat.le_add_left N n)
  have hsh := strictMono_shift N
  set D₁ : GluedSeq fun n => Y (n + N) := (D.comp hsh).shrink l fun n => (hN' n).1 with hD₁
  have e1 : ∀ n, ∀ q ∈ (shrinkDisks D.𝒟 l).union, f (n + N) =ᶠ[𝓝 q] fun q => q := fun n q hq =>
    f1 _ q (Or.inl hq)
  have e2 : ∀ n i, f (n + N) (D.X.marked i) = D.X.marked i := fun n i => by
    by_cases h : D.X.marked i ∈ A
    · exact (hN' n).2.2 _ h
    · exact (f1 _ _ (Or.inr ⟨mem_range_self i, h⟩)).eq_of_nhds
  have e3 : Tendsto (fun n => k₁ (n + N)) atTop (𝓝 D.X.j) := f4.comp hsh.tendsto_atTop
  -- the discs
  obtain ⟨T, hT, hTd⟩ := A.finite_toSet.t2_separation
  have hch : ∀ p, ∃ φ : OpenPartialHomeomorph D.X.S ℂ, p ∈ A → HolChart D.X.j φ ∧ p ∈ φ.source ∧ φ p = 0 ∧
      closedBall 0 1 ⊆ φ.target ∧ φ.source ⊆ U₀ ∩ Cᶜ ∩ T p := fun p => by
    by_cases hp : p ∈ A
    · obtain ⟨φ, h⟩ := exists_unit_chart (k := D.X.j) p (((hU₀.inter hC.isOpen_compl).inter (hT p).2).mem_nhds
        ⟨⟨hAU p hp, hAC p hp⟩, (hT p).1⟩)
      exact ⟨φ, fun _ => h⟩
    · exact ⟨(exists_unit_chart (k := D.X.j) p univ_mem).choose, fun h => absurd h hp⟩
  choose Ψ hΨ using hch
  have hΨs : ∀ p ∈ A, (Ψ p).symm '' closedBall 0 1 ⊆ U₀ ∩ Cᶜ ∩ T p := by
    rintro p hp _ ⟨z, hz, rfl⟩
    exact (hΨ p hp).2.2.2.2 ((Ψ p).map_target ((hΨ p hp).2.2.2.1 hz))
  set D₂ := D₁.adjust (fun n => f (n + N)) (fun n => k₁ (n + N)) e1 e2 (fun n => f3 _) e3 with hD₂
  refine ⟨N, D₂.𝒟, D₂.c, D₂.k, D₂.agrees, D₂.iso, D₂.c_lim, D₂.k_lim, Ψ, fun p hp => ?_, fun p hp q hq hpq => ?_,
    fun p hp n q hq => (hN' n).2.1 q (hΨs p hp hq).1.1, fun U V φ hφ q hq => ?_⟩
  · obtain ⟨a1, a2, a3, a4, -⟩ := hΨ p hp
    refine ⟨⟨a1.smooth, a1.smooth_symm, a1.holo⟩, a2, a3, a4, fun y hy => absurd (hy ▸ y.2) (hA p hp),
      fun y _ => disjoint_left.2 fun q hq hq' => (hΨs p hp hq').1.2 (Or.inl
        (SmallDiskStructure.mem_union.2 ⟨y, hq⟩)), fun i hi hq => ?_⟩
    by_cases h : D.X.marked i ∈ A
    · exact disjoint_left.1 (hTd h hp hi) (hT _).1 (hΨs p hp hq).2
    · exact (hΨs p hp hq).1.2 (Or.inr ⟨mem_range_self i, h⟩)
  · exact (hTd hp hq hpq).mono (fun _ h => (hΨs p hp h).2) fun _ h => (hΨs q hq h).2
  · have h1 : ∀ᶠ z in atTop ×ˢ 𝓝 q, z.2 ∈ D₂.𝒟.dom (D₂.c z.1) := D₂.eventually_mem_dom hq
    have h2 : Tendsto (fun z : ℕ × D.X.S => (φ z.1, z.2)) (atTop ×ˢ 𝓝 q) (atTop ×ˢ 𝓝 q) :=
      hφ.prodMap tendsto_id
    have hφN : Tendsto (fun n => φ n + N) atTop atTop := hsh.tendsto_atTop.comp hφ
    have key : ∀ n, ∀ q' ∈ D₂.𝒟.dom (D₂.c n), D₂.pull (fun n => U (n + N)) n q' =
        D.pull U (n + N) (f (n + N) q') := fun n q' hq' => by
      have b1 := GluedSeq.pull_adjust D₁ e1 e2 (fun n => f3 _) e3 (fun n => U (n + N)) hq'
      have b2 : f (n + N) q' ∈ (shrinkDisks D.𝒟 l).dom (shrinkPar l (D.c (n + N)) (hN' n).1) :=
        ((carries_of_id (𝒟 := shrinkDisks D.𝒟 l) (c := shrinkPar l (D.c (n + N)) (hN' n).1)
          fun q hq => (e1 n q hq).eq_of_nhds).1 q').2 hq'
      exact b1.trans (GluedSeq.pull_shrink (D.comp hsh) l (fun n => (hN' n).1) (fun n => U (n + N)) b2)
    constructor
    · intro h
      have h3 := (smoothConvAt_symm_id f2 q).comp_index hφN
      have h4 := SmoothConvAt.comp (g := fun q => q) (f := fun n => (f (φ n + N)).symm)
        (f₂ := fun n => D₂.pull (fun n => U (n + N)) (φ n)) h h3
      refine h4.congr ?_ (Eventually.of_forall fun _ => rfl)
      have h5 : Tendsto (fun z : ℕ × D.X.S => (z.1, (f (φ z.1 + N)).symm z.2)) (atTop ×ˢ 𝓝 q)
        (atTop ×ˢ 𝓝 q) := tendsto_fst.prodMk h3.tendsto
      filter_upwards [(h2.comp h5).eventually h1] with z hz
      refine ((key _ _ hz).trans (congrArg _ ?_)).symm
      exact (f (φ z.1 + N)).apply_symm_apply z.2
    · intro h
      have h4 := SmoothConvAt.comp (g := fun q => q) (f := fun n => f (φ n + N))
        (f₂ := fun n => D.pull U (φ n + N)) h ((f2 q).comp_index hφN)
      refine h4.congr ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [h2.eventually h1] with z hz
      exact key _ _ hz

end GWMemoir.General
