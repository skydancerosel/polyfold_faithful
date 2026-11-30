import GWMemoir.S2QSc

/-!
# Atlases at `u : S² → Q` whose discs are small for the target structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
on `sphere3`, for a finite-dimensional target `Q` with an almost complex structure `J`, at a
smooth centre `u : S² → Q`.  In the disc `i` of an atlas the target structure is read in the
chart at `u(z_i)` as the field `K(p) = J̃(U(place p))`, `K² = -1`; `K_c = K(p_c)` at the centre
`p_c = (0, 1/2)` of the disc.  The frame `Ψ(p) = ½ (1 − K_c K(p))` of `GWMemoir.S2Q.S2QRegFrame`
satisfies `Ψ K = K_c Ψ`, and it is invertible exactly where `K(p) + K_c` is.

* `qJ_sq`: `J̃² = -1` on the chart target;
* `qKp`, **`QFrameGood`**: `K(p) + K_c` is invertible for every disc and every `p ∈ KP`;
* `exists_sectionAtlas_discs_nhds`: on `sphere3`, for every choice of neighbourhoods `V z` of
  the chart points, an atlas whose discs lie in the charts and in the `V`;
* **`exists_sectionAtlas_frameGood`**: every smooth `u` has an atlas with discs in the charts that
  satisfies `QFrameGood` (by continuity of `K`, since `K_c + K_c = 2 K_c` is invertible);
* `qcut_nonneg`, `qcut_le_one`, `qcut_ne_zero`, `q_Jc_one_add`: small facts on the cut-off and
  the matrix entries.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Small facts -/

/-- **`J̃² = -1`** on the chart target. -/
theorem qJ_sq (J : AlmostComplexStructure E Q) (w : Q) {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qJ J w x ∘L qJ J w x = -ContinuousLinearMap.id ℝ E := by
  have hy := q_symm_mem_source w hx
  refine ContinuousLinearMap.ext fun v => ?_
  have hJ := congrArg (fun T : E →L[ℝ] E => T (tangentCoordChange 𝓘(ℝ, E) w
    ((extChartAt 𝓘(ℝ, E) w).symm x) ((extChartAt 𝓘(ℝ, E) w).symm x) v))
    (J.sq ((extChartAt 𝓘(ℝ, E) w).symm x))
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply] at hJ
  simp only [qJ, qJMat, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply]
  rw [q_tcc_inv w _ hy, hJ, map_neg, q_tcc_inv' w _ hy]

lemma q_Jc_one_add (P : E →L[ℝ] E) (a l : Fin (Module.finrank ℝ E)) :
    Jc (1 + P) a l = (if a = l then (1 : ℝ) else 0) + crd a (P (Module.finBasis ℝ E l)) := by
  rw [← NcJData.ncJ_Jc_id (E := E) a l]
  simp only [Jc, _root_.add_apply, map_add]
  rfl

variable (ε₀ : ℝ)

lemma qcut_nonneg (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : 0 ≤ qcut ε₀ y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma qcut_le_one (y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ) : qcut ε₀ y ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

variable {ε₀}

/-- Where the cut-off does not vanish, the point is in `KP` and `‖c‖ ≤ ε₀`. -/
lemma qcut_ne_zero (hε₀ : 0 < ε₀) {y : Fin 2 ⊕ Fin (Module.finrank ℝ E) → ℝ}
    (hy : qcut ε₀ y ≠ 0) : qpt E y ∈ KP ∧ ‖qcv y‖ ≤ ε₀ := by
  refine ⟨by_contra fun h => hy (by rw [qcut, chiP_eq_zero h, zero_mul]), ?_⟩
  by_contra h
  have h2 : ε₀ ^ 2 / 2 ≤ ‖qcv y‖ ^ 2 := by
    have : ε₀ ^ 2 ≤ ‖qcv y‖ ^ 2 := pow_le_pow_left₀ hε₀.le (not_le.1 h).le 2
    linarith [sq_nonneg ε₀]
  exact hy (by rw [qcut, qbump_eq_zero hε₀ h2, mul_zero])

/-! ## 2. Atlases with small discs -/

/-- The centre `p_c = (0, 1/2)` of the strip is placed at the chart point. -/
lemma place_centre (z : sphere3.S) (ε : ℝ) :
    sphere3.place z ε (0, 1 / 2) = extChartAt 𝓘(ℝ, E2) z z := by
  have h0 : ∀ i : Fin 2, (EuclideanSpace.single i (0 : ℝ) : E2) = 0 := fun i => by
    ext j; simp
  simp [NodalSurface.place, h0]

/-- **Atlases with discs in the charts and in given neighbourhoods**: for every choice of a
neighbourhood `V z` of the chart point of every `z`, a continuous `u` has an atlas whose discs lie
in the charts of `Q` and whose disc of centre `z` is placed in `V z`. -/
theorem exists_sectionAtlas_discs_nhds (u : sphere3.S → Q) (hu : Continuous u)
    (V : sphere3.S → Set E2) (hV : ∀ z, V z ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z)) :
    ∃ A : SectionAtlas (E := E) sphere3 u, DiscsInCharts A ∧
      ∀ i, ∀ p ∈ KP, sphere3.place (A.center i) (A.ε i) p ∈ V (A.center i) := by
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      (w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E) (u z)).source) ∧
        w ∈ V z := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹' (extChartAt 𝓘(ℝ, E) (u z)).source
        ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      have hc : ContinuousAt (fun w => u ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hu.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (u z)
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem h1 h2) (hV z))
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : sphere3.S → Set sphere3.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      sphere3.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  have hKP : ∀ p ∈ KP, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 := fun p hp => by
    simp only [KP, mem_ofPred_eq] at hp; linarith
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => (hball _ _ (hplace _ p (by linarith))).1
    disc_avoid := fun i p _ q hq => absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).1.2,
    fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
  have hεz := hε z
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : sphere3.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
      rw [NodalSurface.place]
      simp only [add_sub_cancel_right]
      rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
        add_sub_cancel]
    rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]

/-! ## 3. The frame condition -/

section Frame

variable (J : AlmostComplexStructure E Q) (u : sphere3.S → Q)

/-- The target structure `K(p) = J̃(U(place p))` in the disc of `(z, ε)`. -/
def qKp (z : sphere3.S) (ε : ℝ) (p : ℝ × ℝ) : E →L[ℝ] E :=
  qJ J (u z) (qU (E := E) u z (sphere3.place z ε p))

/-- **The frame condition on an atlas**: in every disc, `K(p) + K_c` is invertible for `p ∈ KP`,
with `K_c = K(p_c)` at the centre `p_c = (0, 1/2)`. -/
def QFrameGood (A : SectionAtlas (E := E) sphere3 u) : Prop :=
  ∀ i, ∀ p ∈ KP, IsUnit (qKp J u (A.center i) (A.ε i) p + qKp J u (A.center i) (A.ε i) (0, 1 / 2))

variable {J u}

lemma isUnit_add_self {K : E →L[ℝ] E} (hK : K ∘L K = -ContinuousLinearMap.id ℝ E) :
    IsUnit (K + K) := by
  have hv : ∀ v, K (K v) = -v := fun v => by
    simpa using congrArg (fun T : E →L[ℝ] E => T v) hK
  refine ⟨⟨K + K, -(1 / 2 : ℝ) • K, ?_, ?_⟩, rfl⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    change (K + K) ((-(1 / 2 : ℝ) • K) v) = v
    simp only [_root_.add_apply, _root_.smul_apply, map_smul, hv]
    module
  · refine ContinuousLinearMap.ext fun v => ?_
    change (-(1 / 2 : ℝ) • K) ((K + K) v) = v
    simp only [_root_.add_apply, _root_.smul_apply, map_add, hv]
    module

/-- **Every smooth centre has an atlas with discs in the charts that satisfies the frame
condition.** -/
theorem exists_sectionAtlas_frameGood (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ∃ A : SectionAtlas (E := E) sphere3 u, DiscsInCharts A ∧ QFrameGood J u A := by
  set w0 : sphere3.S → E2 := fun z => extChartAt 𝓘(ℝ, E2) z z
  set V : sphere3.S → Set E2 := fun z => qUDom (E := E) u z ∩
    {w | IsUnit (qJ J (u z) (qU (E := E) u z w) + qJ J (u z) (qU (E := E) u z (w0 z)))}
  have hV : ∀ z, V z ∈ 𝓝 (w0 z) := by
    intro z
    have hz0 : w0 z ∈ qUDom (E := E) u z := by
      change u ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z)) ∈
        (extChartAt 𝓘(ℝ, E) (u z)).source
      rw [(extChartAt 𝓘(ℝ, E2) z).left_inv (mem_extChartAt_source z)]
      exact mem_extChartAt_source (I := 𝓘(ℝ, E)) (u z)
    have hO : qUDom (E := E) u z ∈ 𝓝 (w0 z) := (isOpen_qUDom hu.continuous z).mem_nhds hz0
    have ht := qU_mem_target (E := E) hz0
    have hc : ContinuousAt (fun w => qJ J (u z) (qU (E := E) u z w) +
        qJ J (u z) (qU (E := E) u z (w0 z))) (w0 z) :=
      ((contDiffAt_qJ J (u z) ht).continuousAt.comp
        ((contDiffOn_qU hu z).continuousOn.continuousAt hO)).add continuousAt_const
    have hu0 : IsUnit (qJ J (u z) (qU (E := E) u z (w0 z)) +
        qJ J (u z) (qU (E := E) u z (w0 z))) := isUnit_add_self (qJ_sq J (u z) ht)
    exact Filter.inter_mem hO (hc.preimage_mem_nhds (Units.isOpen.mem_nhds hu0))
  obtain ⟨A, hA, hAV⟩ := exists_sectionAtlas_discs_nhds (E := E) u hu.continuous V hV
  refine ⟨A, hA, fun i p hp => ?_⟩
  have h := (hAV i p hp).2
  simp only [mem_ofPred_eq] at h
  unfold qKp
  rw [place_centre]
  exact h

end Frame

end S2Q

end GWMemoir
