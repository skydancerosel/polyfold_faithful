import SFT.Orbit.CoretractionBoundary

/-!
# The topology of `Y`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.6.1: Lemma 3.58, Definition 3.59, Lemma 3.60,
Propositions 3.61, 3.62; Theorem 3.22 (1); blueprint 12.1–12.3.

`Y` has the quotient topology `𝒯` of `⊕̄ : V → Y` from the start (`isOpen_yd_iff`); the text works first with the topology `𝒯'` which is
given by `X` and `W`, and shows `𝒯 = 𝒯'` at the end.

* **`isOpenEmbedding_glued` (in `CoretractionInterior`), `isEmbedding_corK`, `isOpen_iff_cover`** (Lemma 3.58, Definition 3.59, Proposition 3.62): `X` and `W` are open,
  `𝒯` induces on `X` its original topology and on `W` the topology of the retract `K(W)`; a set is open for `𝒯` iff its
  intersections with `X` and `W` are open.
* **`closure_subset_wSet`, `exists_closure_subset`** (Lemma 3.60): every neighbourhood of a point `(0, u₀)` contains the closure of a
  neighbourhood.
* **`metrizableSpace_yd`** (Proposition 3.61): `Y` is second countable, regular and Hausdorff, hence metrizable.
* `isClosedEmbedding_node`: `∂Z` is closed and `𝒯` induces on it the original topology of `Z_D`; `denseRange_glued`: `X` is dense
  (Theorem 3.22 (1), and a part of Proposition 3.23).
* `separableSpace_level`: the levels of an sc-Banach space are separable, because the inclusions are compact with dense image.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Separability -/

section Separable

/-- **The levels of an sc-Banach space are separable**: the image of the compact map `E_{m+1} → E_m` is separable and dense. -/
theorem separableSpace_level (E : ScBanach) (m : ℕ) : TopologicalSpace.SeparableSpace (E m) := by
  have h1 : TopologicalSpace.IsSeparable (range (E.incl m)) := by
    have e : range (E.incl m) = ⋃ n : ℕ, E.incl m '' Metric.ball 0 n := by
      rw [← image_iUnion, Metric.iUnion_ball_nat, image_univ]
    rw [e]
    refine .iUnion fun n => ?_
    obtain ⟨K, hK, h⟩ := (E.incl_isCompactOperator m).image_ball_subset_compact (𝕜₁ := ℝ) (f := (E.incl m : E (m + 1) →ₗ[ℝ] E m)) n
    exact hK.isSeparable.mono h
  have h2 := (E.denseRange_incl m).closure_range
  exact TopologicalSpace.isSeparable_univ_iff.1 (h2 ▸ h1.closure)

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

instance zd_separable : TopologicalSpace.SeparableSpace (ZD D o) := by
  have h1 := separableSpace_level (WeightedOrbit.sc o) 0
  have h2 : Continuous (zdLift (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _)) :=
    continuousOn_univ.1 (isScSmoothMap_zdLift _ _ _).continuousOn
  have h3 : TopologicalSpace.SeparableSpace ((zdSc o) 0) := inferInstanceAs (TopologicalSpace.SeparableSpace (W4 × (WeightedOrbit.sc o) 0))
  exact (zdLift_surjective _ _ _).denseRange.separableSpace h2

instance zd_secondCountable : SecondCountableTopology (ZD D o) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (ZD D o)
  exact UniformSpace.secondCountable_of_separable _

instance xd_secondCountable : SecondCountableTopology (XD D o hβ) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (XD D o hβ)
  have h1 : Continuous fun p : vPos D o => gluePos hβ p.1 := (isImprintedStructure_gluePos hβ).continuous
  have h2 := (isImprintedStructure_gluePos (D := D) (o := o) hβ).surjective.denseRange.separableSpace h1
  exact UniformSpace.secondCountable_of_separable _

end Separable

/-! ## 2. The topology on `X` and on `W` -/

section Cover

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀))

lemma isQuotientMap_glueBar : IsQuotientMap fun p : vSet D o => glueBar hβ p.1 := ⟨⟨rfl⟩, glueBar_surjective hβ⟩

/-- **`r̄ : Y → [0,1)` is continuous.** -/
lemma continuous_rBarY : Continuous (rBarY (D := D) (o := o) hβ) :=
  (isQuotientMap_glueBar hβ).continuous_iff.2
    ((continuous_fst.comp continuous_subtype_val).congr fun p => (rBarY_glueBar hβ p.1).symm)

/-- **`K` is continuous on `W`.** -/
theorem continuousOn_corK : ContinuousOn (corK (D := D) hβ hγ₀ A) (wSet hβ hγ₀ A) := by
  refine ((isQuotientMap_glueBar hβ).continuousOn_isOpen_iff (isOpen_wSet hβ hγ₀ A)).2 ?_
  exact (isScSmoothOn_corK_glueBar hβ hγ₀ A).continuousOn.comp (f := fun p : vSet D o => p.1)
    continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩

/-- **`𝒯` induces on `W` the topology of the retract `K(W) ⊂ V`** (Lemma 3.58). -/
theorem isEmbedding_corK : IsEmbedding fun y : wSet (D := D) hβ hγ₀ A => corK hβ hγ₀ A y.1 := by
  have h1 : Continuous fun y : wSet (D := D) hβ hγ₀ A => (⟨corK hβ hγ₀ A y.1, corK_mem_vSet hβ hγ₀ A y.1⟩ : vSet D o) :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_corK hβ hγ₀ A)).subtype_mk _
  have h2 : IsEmbedding ((fun p : vSet D o => glueBar hβ p.1) ∘ fun y : wSet (D := D) hβ hγ₀ A =>
      (⟨corK hβ hγ₀ A y.1, corK_mem_vSet hβ hγ₀ A y.1⟩ : vSet D o)) := by
    have e : ((fun p : vSet D o => glueBar hβ p.1) ∘ fun y : wSet (D := D) hβ hγ₀ A =>
      (⟨corK hβ hγ₀ A y.1, corK_mem_vSet hβ hγ₀ A y.1⟩ : vSet D o)) = Subtype.val := funext fun y => glueBar_corK hβ hγ₀ A y.1
    rw [e]; exact .subtypeVal
  exact IsEmbedding.subtypeVal.comp (.of_comp h1 (continuous_glueBar hβ) h2)

/-- **`𝒯 = 𝒯'`** (Definition 3.59, Proposition 3.62): a set is open iff its intersections with `X` and `W` are open. -/
theorem isOpen_iff_cover {O : Set (YD D o hβ)} : IsOpen O ↔
    IsOpen (YD.glued hβ ⁻¹' O) ∧ IsOpen ((Subtype.val : wSet hβ hγ₀ A → YD D o hβ) ⁻¹' O) := by
  refine ⟨fun h => ⟨h.preimage (isOpenEmbedding_glued hβ).continuous, h.preimage continuous_subtype_val⟩, fun h => ?_⟩
  have h1 := (isOpenEmbedding_glued hβ).isOpenMap _ h.1
  have h2 := (isOpen_wSet (D := D) hβ hγ₀ A).isOpenMap_subtype_val _ h.2
  rw [image_preimage_eq_inter_range] at h1 h2
  rw [Subtype.range_val] at h2
  have e : O = O ∩ range (YD.glued hβ) ∪ O ∩ wSet hβ hγ₀ A := by
    rw [← inter_union_distrib_left, union_comm, wSet_union_range, inter_univ]
  rw [e]; exact h1.union h2

/-- **`Y` is second countable.** -/
theorem secondCountable_yd : SecondCountableTopology (YD D o hβ) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  let U : Bool → Set (YD D o hβ) := fun b => cond b (range (YD.glued hβ)) (wSet hβ hγ₀ A)
  have h1 : ∀ b, SecondCountableTopology (U b) := by
    rintro (_ | _)
    · exact (isEmbedding_corK (D := D) hβ hγ₀ A).secondCountableTopology
    · exact (isOpenEmbedding_glued (D := D) (o := o) hβ).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) ?_ ?_
  · rintro (_ | _)
    · exact isOpen_wSet hβ hγ₀ A
    · exact isOpen_range_glued hβ
  · refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    rcases (wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

/-- Points which cannot be separated by open sets are equal. -/
theorem t0Space_yd : T0Space (YD D o hβ) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  refine ⟨fun y y' h => ?_⟩
  by_cases hy : y ∈ wSet hβ hγ₀ A
  · have hO := isOpen_wSet (D := D) hβ hγ₀ A
    have hy' := (h.mem_open_iff hO).1 hy
    have hK := continuousOn_corK (D := D) hβ hγ₀ A
    have h1 := (h.map_of_continuousAt (hK.continuousAt (hO.mem_nhds hy)) (hK.continuousAt (hO.mem_nhds hy'))).eq
    rw [← glueBar_corK hβ hγ₀ A y, h1, glueBar_corK]
  · have hX := isOpen_range_glued (D := D) (o := o) hβ
    have h1 : y ∈ range (YD.glued hβ) :=
      ((wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y)).resolve_left hy
    obtain ⟨z', rfl⟩ := (h.mem_open_iff hX).1 h1
    obtain ⟨z, rfl⟩ := h1
    exact congrArg _ ((isOpenEmbedding_glued hβ).isInducing.inseparable_iff.1 h).eq

end Cover

/-! ## 3. The closure lemma -/

section Closure

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- The loops `w̄(s, ·)`, `|s| ≤ 3`, of the middle part differ from one loop `t ↦ γ₀(k t + m)` by less than `ε`. -/
def NearOrbit (ε : ℝ) (z : XDot D o hβ) : Prop :=
  ∃ m : S1, ∀ q : Icc (-3 : ℝ) 3 × S1, ‖winLoop hβ x₀ y₀ z q - coveredLoop (orbitLoop hγ₀) o.k m q.2‖ < ε

/-- Maps on `[-3, 3] × S¹` which are close to `(s, t) ↦ γ₀(k t + m)` have values in `U` and the degree `k`. -/
lemma exists_near_mem_windowLoops : ∃ ε > 0, ∀ (κ : C(Icc (-3 : ℝ) 3 × S1, RN N)) (m : S1),
    (∀ q, ‖κ q - coveredLoop (orbitLoop hγ₀) o.k m q.2‖ < ε) → κ ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k := by
  obtain ⟨ε, hε, h1⟩ := A.exists_coveredLoop_add_mem
  refine ⟨ε, hε, fun κ m h2 => ?_⟩
  have key : ∀ s : Icc (-3 : ℝ) 3, κ.comp (⟨fun t => (s, t), by fun_prop⟩ : C(S1, Icc (-3 : ℝ) 3 × S1)) ∈
      degreeLoops A.toFun A.domain o.k := fun s => by
    have h3 : ∀ w : C(S1, RN N), (∀ t, ‖(w - coveredLoop (orbitLoop hγ₀) o.k m) t‖ < ε) →
        w ∈ degreeLoops A.toFun A.domain o.k := fun w hw => by
      have h4 := (h1 o.k m _ hw).2
      rwa [add_sub_cancel] at h4
    exact h3 _ fun t => h2 (s, t)
  exact ⟨fun q => (key q.1).1 q.2, fun s => (key s).2⟩

/-- Such elements lie in `W`, for small `ε`. -/
lemma exists_nearOrbit_mem : ∃ ε > 0, ∀ z : XD D o hβ, NearOrbit hβ hγ₀ x₀ y₀ ε z.2 → YD.glued hβ z ∈ wSet hβ hγ₀ A := by
  obtain ⟨ε, hε, h1⟩ := exists_near_mem_windowLoops hγ₀ A
  exact ⟨ε, hε, fun z ⟨m, h2⟩ => (mem_wSet_glued_iff hβ hγ₀ A x₀ y₀ z).2 (h1 _ m h2)⟩

/-- **Near `(0, u₀)` the middle parts are close to the orbit.** -/
lemma exists_nhds_nearOrbit (u₀ : ZD D o) {r₀ : Ico (0 : ℝ) 1} (hr₀ : (r₀ : ℝ) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : Ico (0 : ℝ) 1 × ZD D o in 𝓝 (r₀, u₀), q ∈ vPos D o → NearOrbit hβ hγ₀ x₀ y₀ ε (gluedPt hβ q) := by
  obtain ⟨W, κ, hu, hκ, hl⟩ := exists_zdLift_section hγ₀ x₀ y₀ u₀
  obtain ⟨ρ, hρ, h2⟩ := exists_small_winFun (o := o) hβ (κ u₀).2 hε
  have hW : ∀ᶠ q : Ico (0 : ℝ) 1 × ZD D o in 𝓝 (r₀, u₀), q.2 ∈ W :=
    continuous_snd.continuousAt (x := (r₀, u₀)) (hκ.isOpen.mem_nhds hu)
  have c1 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => κ q.2) (r₀, u₀) :=
    ContinuousAt.comp (f := Prod.snd) (hκ.continuousOn.continuousAt (hκ.isOpen.mem_nhds hu)) continuousAt_snd
  have c2 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => (κ q.2).2) (r₀, u₀) := continuous_snd.continuousAt.comp c1
  have c3 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => (((q.1 : ℝ), (κ q.2).1) : ℝ × W4)) (r₀, u₀) :=
    (continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk (continuous_fst.continuousAt.comp c1)
  have hp : (((r₀ : ℝ), (κ u₀).1) : ℝ × W4) ∈ parOpen o.T :=
    mem_parOpen hγ₀ x₀ y₀ (r := r₀) (p := κ u₀) (by rw [hl _ hu]; exact zero_mem_vSet hr₀ u₀)
  have c4 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖parGl o.T ((q.1 : ℝ), (κ q.2).1)‖) (r₀, u₀) :=
    (((contDiffOn_parGl o.T).continuousOn.continuousAt ((isOpen_parOpen o.T).mem_nhds hp)).comp
      (f := fun q : Ico (0 : ℝ) 1 × ZD D o => (((q.1 : ℝ), (κ q.2).1) : ℝ × W4)) c3).norm
  have e0 : ‖parGl o.T ((r₀ : ℝ), (κ u₀).1)‖ < ρ := by
    rw [parGl, (orbitGluing_eq_zero_iff hp.1 _).2 hr₀, norm_zero]; exact hρ
  filter_upwards [hW, c2.eventually h2, c4.eventually (gt_mem_nhds e0)] with q a1 a2 a3 a4
  obtain ⟨r, u⟩ := q
  have a5 : (r, zdLift hγ₀ x₀ y₀ (κ u)) ∈ vPos D o := by rw [hl _ a1]; exact a4
  refine ⟨((κ u).1.2.2.1 : S1), fun q => ?_⟩
  have e3 := congrArg Prod.snd (winMap_gluedPt hβ x₀ y₀ hγ₀ a5 q)
  rw [hl _ a1] at e3
  have e4 : winLoop hβ x₀ y₀ (gluedPt hβ (r, u)) q - coveredLoop (orbitLoop hγ₀) o.k ((κ u).1.2.2.1 : S1) q.2 =
      (winFun β ((parGl o.T ((r : ℝ), (κ u).1), (κ u).2) : (xSc o) 0) q.1 q.2).2 := by
    change (winMap hβ x₀ y₀ (gluedPt hβ (r, u)) q).2 - γ₀ ((o.k : ℤ) • q.2 + ((κ u).1.2.2.1 : S1)) = _
    refine (congrArg (· - _) e3).trans ?_
    change γ₀ (o.k • q.2 + ((κ u).1.2.2.1 : S1)) + _ - _ = _
    rw [natCast_zsmul, add_sub_cancel_left]
  rw [e4]
  exact (norm_snd_le _).trans_lt (a2 _ (parGl_mem ⟨mem_parOpen hγ₀ x₀ y₀ a5.1, a4.2⟩).1 a3 _ q.1.2 _)

/-- The condition `NearOrbit` passes to limits, with a larger `ε`. -/
lemma nearOrbit_of_mem_closure {ε : ℝ} (hε : 0 < ε) {S : Set (XDot D o hβ)} (hS : ∀ z ∈ S, NearOrbit hβ hγ₀ x₀ y₀ (ε / 2) z)
    {z : XDot D o hβ} (hz : z ∈ closure S) : NearOrbit hβ hγ₀ x₀ y₀ ε z := by
  have h1 : ∀ᶠ z' in 𝓝 z, dist (winLoop hβ x₀ y₀ z') (winLoop hβ x₀ y₀ z) < ε / 2 :=
    (continuous_winLoop hβ x₀ y₀).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨z', h2, h3⟩ := (mem_closure_iff_nhds.1 hz _ h1)
  obtain ⟨m, hm⟩ := hS z' h3
  refine ⟨m, fun q => ?_⟩
  have h4 : ‖winLoop hβ x₀ y₀ z q - winLoop hβ x₀ y₀ z' q‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist q).trans_lt h2
  have h5 := norm_add_le (winLoop hβ x₀ y₀ z q - winLoop hβ x₀ y₀ z' q)
    (winLoop hβ x₀ y₀ z' q - coveredLoop (orbitLoop hγ₀) o.k m q.2)
  rw [sub_add_sub_cancel] at h5
  linarith [hm q]

/-- **Lemma 3.60, first part**: every point `(0, u₀)` has an open neighbourhood whose closure is contained in `W`. -/
theorem closure_subset_wSet (u₀ : ZD D o) : ∃ O : Set (YD D o hβ), IsOpen O ∧ YD.node hβ u₀ ∈ O ∧ O ⊆ wSet hβ hγ₀ A ∧
    closure O ⊆ wSet hβ hγ₀ A := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨ε, hε, h1⟩ := exists_nearOrbit_mem hβ hγ₀ A x₀ y₀
  have h2 := exists_nhds_nearOrbit hβ hγ₀ x₀ y₀ u₀ (r₀ := ⟨0, le_rfl, one_pos⟩) rfl (half_pos hε)
  obtain ⟨B, hB, hBo, hu⟩ := mem_nhds_iff.1 h2
  have hO := (continuousOn_corK (D := D) hβ hγ₀ A).isOpen_inter_preimage (isOpen_wSet hβ hγ₀ A) hBo
  refine ⟨_, hO, ⟨node_mem_wSet hβ hγ₀ A u₀, hu⟩, inter_subset_left, fun y hy => ?_⟩
  induction y using YD.ind with
  | h0 u => exact node_mem_wSet hβ hγ₀ A u
  | h1 z =>
    refine h1 z (nearOrbit_of_mem_closure hβ hγ₀ x₀ y₀ hε
      (S := {z' : XDot D o hβ | NearOrbit hβ hγ₀ x₀ y₀ (ε / 2) z'}) (fun _ h => h) ?_)
    have e := (isOpenEmbedding_glued (D := D) (o := o) hβ)
    have h3 : z ∈ closure (YD.glued hβ ⁻¹' (wSet hβ hγ₀ A ∩ corK hβ hγ₀ A ⁻¹' B)) := by
      rw [← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous]; exact hy
    refine map_mem_closure continuous_snd h3 fun z' hz' => ?_
    have h4 := hB hz'.2 ⟨corK_mem_vSet hβ hγ₀ A _, by rw [rBar_corK]; exact z'.1.2.1⟩
    have h5 : gluePos hβ (corK hβ hγ₀ A (YD.glued hβ z')) = z' := by
      refine YD.glued_injective hβ ?_
      rw [← glueBar_glued hβ (by rw [rBar_corK]; exact z'.1.2.1), glueBar_corK]
    have h6 : gluedPt hβ (corK hβ hγ₀ A (YD.glued hβ z')) = z'.2 := congrArg Prod.snd h5
    rw [← h6]; exact h4

/-- **Lemma 3.60**: every neighbourhood of a point `(0, u₀)` contains the closure of an open neighbourhood. -/
theorem exists_closure_subset (u₀ : ZD D o) {O : Set (YD D o hβ)} (hO : O ∈ 𝓝 (YD.node hβ u₀)) :
    ∃ O' : Set (YD D o hβ), IsOpen O' ∧ YD.node hβ u₀ ∈ O' ∧ closure O' ⊆ O := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  obtain ⟨O₁, h1, h2, h3, h4⟩ := closure_subset_wSet hβ hγ₀ A u₀
  obtain ⟨O₀, h5, h6, h7⟩ := mem_nhds_iff.1 hO
  -- the points `(r, u) ∈ V` with `⊕̄(r, u) ∈ O₀`
  have h8 : IsOpen {q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ O₀} := by
    have h := isOpen_vSet.isOpenMap_subtype_val _ (h6.preimage (continuous_glueBar (D := D) (o := o) hβ))
    refine (congrArg IsOpen ?_).mp h
    exact Set.ext fun q => ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨p.2, hp⟩, fun h => ⟨⟨q, h.1⟩, h.2, rfl⟩⟩
  have hK := continuousOn_corK (D := D) hβ hγ₀ A
  have h9 : corK hβ hγ₀ A (YD.node hβ u₀) ∈ {q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ O₀} :=
    ⟨corK_mem_vSet hβ hγ₀ A _, by rw [glueBar_corK]; exact h7⟩
  obtain ⟨F, hF, hFc, hFO⟩ := exists_mem_nhds_isClosed_subset (h8.mem_nhds h9)
  refine ⟨O₁ ∩ (wSet hβ hγ₀ A ∩ corK hβ hγ₀ A ⁻¹' interior F), h1.inter (hK.isOpen_inter_preimage (isOpen_wSet hβ hγ₀ A) isOpen_interior),
    ⟨h2, node_mem_wSet hβ hγ₀ A u₀, mem_interior_iff_mem_nhds.2 hF⟩, fun y hy => ?_⟩
  have hyW : y ∈ wSet hβ hγ₀ A := h4 (closure_mono inter_subset_left hy)
  have hyF : corK hβ hγ₀ A y ∈ F := by
    have h10 := ((hK.continuousAt ((isOpen_wSet hβ hγ₀ A).mem_nhds hyW)).continuousWithinAt
      (s := O₁ ∩ (wSet hβ hγ₀ A ∩ corK hβ hγ₀ A ⁻¹' interior F))).mem_closure_image hy
    refine hFc.closure_subset_iff.2 ?_ h10
    rintro _ ⟨y', hy', rfl⟩
    exact interior_subset hy'.2.2
  have h11 := (hFO hyF).2
  rw [glueBar_corK] at h11
  exact h5 h11

end Closure

/-! ## 4. Metrizability -/

section Metrizable

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`Y` is regular.** -/
theorem regularSpace_yd : RegularSpace (YD D o hβ) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun y O hO => ?_
  induction y using YD.ind with
  | h0 u =>
    obtain ⟨O', h1, h2, h3⟩ := exists_closure_subset hβ u hO
    exact ⟨closure O', mem_of_superset (h1.mem_nhds h2) subset_closure, isClosed_closure, h3⟩
  | h1 z =>
    have e := isOpenEmbedding_glued (D := D) (o := o) hβ
    obtain ⟨F, hF, hFc, hFO⟩ := exists_mem_nhds_isClosed_subset (e.continuous.continuousAt hO)
    -- the part `r ≥ r₀/2` of `F`
    have h1 : IsClosed {y : YD D o hβ | (z.1 : ℝ) / 2 ≤ rBarY hβ y} :=
      isClosed_le continuous_const (continuous_subtype_val.comp (continuous_rBarY hβ))
    have h2 : (z.1 : ℝ) / 2 < rBarY hβ (YD.glued hβ z) := by rw [rBarY_glued]; linarith [z.1.2.1]
    have h3 : {y : YD D o hβ | (z.1 : ℝ) / 2 ≤ rBarY hβ y} ∈ 𝓝 (YD.glued hβ z) :=
      mem_of_superset ((isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_rBarY hβ))).mem_nhds h2)
        fun y (hy : (z.1 : ℝ) / 2 < rBarY hβ y) => hy.le
    refine ⟨YD.glued hβ '' F ∩ {y | (z.1 : ℝ) / 2 ≤ rBarY hβ y}, inter_mem (e.isOpenMap.image_mem_nhds hF) h3, ?_,
      fun y ⟨⟨z', hz', e'⟩, _⟩ => e' ▸ hFO hz'⟩
    refine isClosed_of_closure_subset fun y hy => ?_
    have h4 : (z.1 : ℝ) / 2 ≤ rBarY hβ y := h1.closure_subset_iff.2 inter_subset_right hy
    refine ⟨?_, h4⟩
    induction y using YD.ind with
    | h0 u => rw [rBarY_node] at h4; linarith [z.1.2.1]
    | h1 z' =>
      refine mem_image_of_mem _ (hFc.closure_eq ▸ ?_ : z' ∈ F)
      have h5 : z' ∈ closure (YD.glued hβ ⁻¹' (YD.glued hβ '' F)) := by
        rw [← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous]; exact closure_mono inter_subset_left hy
      rwa [preimage_image_eq _ (YD.glued_injective hβ)] at h5

/-- **Proposition 3.61: `Y` is metrizable.** -/
instance metrizableSpace_yd : TopologicalSpace.MetrizableSpace (YD D o hβ) := by
  have h1 := t0Space_yd (D := D) (o := o) hβ
  have h2 := regularSpace_yd (D := D) (o := o) hβ
  have h3 := secondCountable_yd (D := D) (o := o) hβ
  have h4 : T3Space (YD D o hβ) := ⟨⟩
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

instance t2Space_yd : T2Space (YD D o hβ) := inferInstance

instance paracompactSpace_yd : ParacompactSpace (YD D o hβ) := paracompactSpace_of_metrizableSpace _

/-! ### The subsets `∂Z` and `X` -/

lemma continuous_node : Continuous (YD.node (D := D) (o := o) hβ) := by
  have h1 : Continuous fun u : ZD D o => (⟨((⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1), u), zero_mem_vSet rfl u⟩ : vSet D o) :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  exact ((continuous_glueBar hβ).comp h1).congr fun u => glueBar_node hβ rfl

lemma range_node : range (YD.node (D := D) (o := o) hβ) = {y | (rBarY hβ y : ℝ) = 0} := by
  ext y
  induction y using YD.ind with
  | h0 u => exact ⟨fun _ => rfl, fun _ => ⟨u, rfl⟩⟩
  | h1 z => exact ⟨fun ⟨u, hu⟩ => absurd hu (YD.node_ne_glued hβ _ _), fun h => absurd h (ne_of_gt z.1.2.1)⟩

lemma range_glued : range (YD.glued (D := D) (o := o) hβ) = {y | 0 < (rBarY hβ y : ℝ)} := by
  ext y
  induction y using YD.ind with
  | h0 u => exact ⟨fun ⟨z, hz⟩ => absurd hz.symm (YD.node_ne_glued hβ _ _), fun h => absurd (show (0 : ℝ) < 0 from h) (lt_irrefl _)⟩
  | h1 z => exact ⟨fun _ => z.1.2.1, fun _ => ⟨z, rfl⟩⟩

/-- **`∂Z = {0} × Z_D` is closed in `Y` and has its original topology** (Theorem 3.22 (1), Proposition 3.23 (2)). -/
theorem isClosedEmbedding_node : IsClosedEmbedding (YD.node (D := D) (o := o) hβ) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  refine ⟨?_, ?_⟩
  · have h1 : Continuous fun u : ZD D o => (⟨YD.node hβ u, node_mem_wSet hβ hγ₀ A u⟩ : wSet hβ hγ₀ A) :=
      (continuous_node hβ).subtype_mk _
    have h2 : Continuous fun y : wSet (D := D) hβ hγ₀ A => (corK hβ hγ₀ A y.1).2 :=
      continuous_snd.comp (isEmbedding_corK (D := D) hβ hγ₀ A).continuous
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp h1 h2 IsEmbedding.id)
  · rw [range_node]
    exact isClosed_eq (continuous_subtype_val.comp (continuous_rBarY hβ)) continuous_const

/-- **`X` is dense in `Y`** (Proposition 3.23 (1)): `⊕̄(r, u) → (0, u)` for `r → 0`. -/
theorem denseRange_glued : DenseRange (YD.glued (D := D) (o := o) hβ) := fun y => by
  induction y using YD.ind with
  | h1 z => exact subset_closure ⟨z, rfl⟩
  | h0 u =>
    let c : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨max 0 (min t (1 / 2)), le_max_left _ _, by
      exact max_lt one_pos (lt_of_le_of_lt (min_le_right _ _) (by norm_num))⟩
    have hc : Continuous c := by fun_prop
    have h0 : c 0 = ⟨0, le_rfl, one_pos⟩ := Subtype.ext (by simp [c])
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (c t, u) ∈ vSet D o :=
      (hc.prodMk continuous_const).continuousAt.eventually (isOpen_vSet.mem_nhds (by
        change (c 0, u) ∈ vSet D o; rw [h0]; exact zero_mem_vSet rfl u))
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨O', hO', ho, hu⟩ := mem_nhds_iff.1 hO
    have h2 : IsOpen {q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ O'} := by
      have h := isOpen_vSet.isOpenMap_subtype_val _ (ho.preimage (continuous_glueBar (D := D) (o := o) hβ))
      refine (congrArg IsOpen ?_).mp h
      exact Set.ext fun q => ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨p.2, hp⟩, fun h => ⟨⟨q, h.1⟩, h.2, rfl⟩⟩
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (c t, u) ∈ {q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ O'} :=
      (hc.prodMk continuous_const).continuousAt.eventually (h2.mem_nhds (by
        change (c 0, u) ∈ _; rw [h0]; exact ⟨zero_mem_vSet rfl u, by rw [glueBar_node hβ rfl]; exact hu⟩))
    obtain ⟨t, ht, ht0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have h4 : 0 < (c t : ℝ) := lt_max_of_lt_right (lt_min ht0 (by norm_num))
    exact ⟨_, hO' ht.2, (glueBar_mem_range_glued_iff hβ (c t, u)).2 h4⟩

end Metrizable

end SFT
