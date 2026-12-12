import GWMemoir.P1NGluObj
import GWMemoir.P1NZeroObj
import GWMemoir.P1NLocAdd

/-!
# The reading at the node of the sections of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–70), for the
ghost-bubble chart of `Z_{0,3}(ℙ¹)` over `a ≠ 0` (`GWMemoir.P1NGluObj`).  For a section `η`
along `u₀` and the local addition `p1NLoc`, which is the addition of the chart `φ` of `S²` at
`e₂` on the disc `‖φ‖ < 1`, this file constructs the section `ζ` along the constant map `e₂` of
the hypothesis `P1NGluNeck 1 δ₀ η ζ`.

## The section `ζ`

Let `Θ` be the smooth function on `twoSpheres` which is `1` on the ghost sphere and, on the main
sphere, a cut-off in the chart `φ`, `1` on `‖φ‖ ≤ 1` and `0` outside `‖φ‖ < 2` (`p1nfTheta`).
Then

  `ζ = Θ · (φ ∘ exp_{u₀}(η) - φ ∘ u₀)`  (`p1nfZeta`).

On the disc `‖φ‖ < 1` of the main sphere `ζ = Γ η`, and on the ghost sphere `ζ = η`
(`p1nfZeta_inl`, `p1nfZeta_inr`), because `φ(ex(y, v)) = φ(y) + Γ_{y → e₂} v` there
(`p1NLoc_chart`).

## Main statements

* `p1nfC`: the closed set `{‖φ‖ ≤ 2}` of the main sphere together with the ghost sphere; `Θ = 0`
  outside it;
* `P1NFNeckHyp η`: `exp_{u₀}(η)` is continuous, on `p1nfC` it lies in the chart `φ` with
  `‖φ ∘ exp_{u₀}(η) - φ ∘ u₀‖ < 1`, and `φ ∘ exp_{u₀}(η)` is of class `H³_loc` at the points
  which are not nodal;
* **`p1nf_gluNeck`**: under `P1NFNeckHyp η`, for an atlas with `s₀ ≥ 1` on the necks and a
  continuous section `η` represented by a block tuple, `P1NGluNeck 1 δ₀ η (p1nfZeta η)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- The chart of `S²` at `e₂`. -/
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The cut-off -/

/-- The bump function on `ℝ²`: `1` on `‖v‖ ≤ 1`, `0` on `‖v‖ ≥ 2`. -/
def p1nfBump : ContDiffBump (0 : E2) := ⟨1, 2, one_pos, one_lt_two⟩

open Classical in
/-- The cut-off on the main sphere: `p1nfBump ∘ φ` on `S² ∖ {-e₂}`, `0` at `-e₂`. -/
def p1nfTheta1 (y : S2) : ℝ := if y = -pt 2 then 0 else p1nfBump (φp y)

/-- **The cut-off `Θ`** on `twoSpheres`: `p1nfTheta1` on the main sphere, `1` on the ghost
sphere. -/
def p1nfTheta : twoSpheres.S → ℝ := Sum.elim p1nfTheta1 fun _ => 1

@[simp] lemma p1nfTheta_inl (y : S2) : p1nfTheta (Sum.inl y) = p1nfTheta1 y := rfl

@[simp] lemma p1nfTheta_inr (y : S2) : p1nfTheta (Sum.inr y) = 1 := rfl

lemma p1nfTheta1_of_lt {y : S2} (hy : y ≠ -pt 2) (h : ‖φp y‖ ≤ 1) : p1nfTheta1 y = 1 := by
  rw [p1nfTheta1, if_neg hy]
  exact p1nfBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)

lemma p1nfTheta1_of_far {y : S2} (h : ¬ (y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2)) : p1nfTheta1 y = 0 := by
  rw [p1nfTheta1]
  split_ifs with hy
  · rfl
  · refine p1nfBump.zero_of_le_dist ?_
    rw [dist_zero_right]
    by_contra hc
    exact h ⟨hy, (not_le.1 hc).le⟩

theorem contMDiff_p1nfTheta1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nfTheta1 := by
  intro y
  by_cases hy : y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2
  · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun y : S2 => p1nfBump (φp y)) y :=
      ContMDiffAt.comp (g := (p1nfBump : E2 → ℝ)) (f := φp) y
        p1nfBump.contDiff.contMDiff.contMDiffAt
        (contMDiffAt_extChartAt' (by
          rw [← extChartAt_source 𝓘(ℝ, E2)]; exact p1ng_mem_source hy.1))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy.1] with y' hy'
    rw [p1nfTheta1, if_neg hy']
  · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun _ : S2 => (0 : ℝ)) y := contMDiffAt_const
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(p1ng_isClosed_disc 2).isOpen_compl.mem_nhds hy] with y' hy'
    exact p1nfTheta1_of_far hy'

theorem contMDiff_p1nfTheta : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nfTheta :=
  ContMDiff.sumElim contMDiff_p1nfTheta1 contMDiff_const

/-- **The set where the estimates are used**: `{‖φ‖ ≤ 2}` on the main sphere, and the ghost
sphere. -/
def p1nfC : Set twoSpheres.S :=
  Sum.inl '' {y : S2 | y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2} ∪ range Sum.inr

lemma isClosed_p1nfC : IsClosed p1nfC :=
  ((Topology.IsClosedEmbedding.inl).isClosedMap _ (p1ng_isClosed_disc 2)).union
    isClosed_range_inr

lemma inr_mem_p1nfC (y : S2) : (Sum.inr y : twoSpheres.S) ∈ p1nfC := Or.inr ⟨y, rfl⟩

lemma inl_mem_p1nfC {y : S2} : (Sum.inl y : twoSpheres.S) ∈ p1nfC ↔ y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2 := by
  constructor
  · rintro (⟨y', hy', h⟩ | ⟨y', h⟩)
    · rwa [← Sum.inl_injective h]
    · exact absurd h Sum.inr_ne_inl
  · exact fun h => Or.inl ⟨y, h, rfl⟩

lemma p1nfTheta_of_not_mem {z : twoSpheres.S} (hz : z ∉ p1nfC) : p1nfTheta z = 0 := by
  rcases z with y | y
  · exact p1nfTheta1_of_far fun h => hz (inl_mem_p1nfC.2 h)
  · exact absurd (inr_mem_p1nfC y) hz

lemma p1nfC_fold {z : twoSpheres.S} (hz : z ∈ p1nfC) : p1NFold z ∈ (φp).source := by
  rcases z with y | y
  · exact p1ng_mem_source (inl_mem_p1nfC.1 hz).1
  · exact mem_extChartAt_source _

/-! ## 2. The section `ζ` -/

/-- **The section `ζ = Θ · (φ ∘ exp_{u₀}(η) - φ ∘ u₀)`** along the constant map `e₂`. -/
def p1nfZeta (η : Section E2 twoSpheres) (z : twoSpheres.S) : E2 :=
  p1nfTheta z • (φp (p1NPre p1NLoc η z) - φp (p1NFold z))

/-- `φ(ex(y, v)) - φ(y) = Γ_{y → e₂} v` on the disc `‖φ‖ < 1`. -/
lemma p1nf_chart_sub {y : S2} (hy : y ≠ -pt 2) (h : ‖φp y‖ < 1) (v : E2) :
    φp (p1NLoc.ex ⟨y, v⟩) - φp y = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y v := by
  have hx := p1ng_mem_source hy
  rw [p1NLoc_chart hx (p1lCen_of_chart_lt hx h), p1ng_phi_symm, add_sub_cancel_left]

/-- **`ζ = Γ η` on the disc `‖φ‖ < 1` of the main sphere.** -/
theorem p1nfZeta_inl (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2) (h : ‖φp y‖ < 1) :
    p1nfZeta η (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)) := by
  change p1nfTheta (Sum.inl y) • (_ - _) = _
  rw [p1nfTheta_inl, p1nfTheta1_of_lt hy h.le, one_smul]
  exact p1nf_chart_sub hy h _

/-- **`ζ = η` on the ghost sphere.** -/
theorem p1nfZeta_inr (η : Section E2 twoSpheres) (y : S2) :
    p1nfZeta η (Sum.inr y) = η (Sum.inr y) := by
  change p1nfTheta (Sum.inr y) • (_ - _) = _
  rw [p1nfTheta_inr, one_smul]
  have h := p1nf_chart_sub (pt_ne_neg 2) (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)
    (η (Sum.inr y))
  rw [tangentCoordChange_self (mem_extChartAt_source _)] at h
  exact h

lemma p1nfTheta_mem (z : twoSpheres.S) : p1nfTheta z ∈ Icc (0 : ℝ) 1 := by
  rcases z with y | y
  · rw [p1nfTheta_inl, p1nfTheta1]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨p1nfBump.nonneg, p1nfBump.le_one⟩
  · rw [p1nfTheta_inr]; exact ⟨zero_le_one, le_rfl⟩

lemma p1nfZeta_of_not_mem (η : Section E2 twoSpheres) {z : twoSpheres.S} (hz : z ∉ p1nfC) :
    p1nfZeta η z = 0 := by
  change p1nfTheta z • (_ - _) = _
  rw [p1nfTheta_of_not_mem hz, zero_smul]

/-! ## 3. The hypotheses on `exp_{u₀}(η)` -/

/-- **The hypotheses on `exp_{u₀}(η)` for the reading at the node**: it is continuous; on
`p1nfC` it lies in the chart `φ` at `e₂` and `‖φ ∘ exp_{u₀}(η) - φ ∘ u₀‖ < 1`; and
`φ ∘ exp_{u₀}(η)` is of class `H³_loc` at the points which are not nodal. -/
structure P1NFNeckHyp (η : Section E2 twoSpheres) : Prop where
  cont : Continuous (p1NPre p1NLoc η)
  close : ∀ z ∈ p1nfC, p1NPre p1NLoc η z ∈ (φp).source ∧
    ‖φp (p1NPre p1NLoc η z) - φp (p1NFold z)‖ < 1
  hloc : ∀ x, x ∉ twoSpheres.nodalPts → p1NPre p1NLoc η x ∈ (φp).source →
    SobInvHloc 3 (fun y => φp (p1NPre p1NLoc η y)) x

variable {η : Section E2 twoSpheres}

/-- `‖ζ‖ < 1`. -/
theorem p1nfZeta_norm_lt (h : P1NFNeckHyp η) (z : twoSpheres.S) : ‖p1nfZeta η z‖ < 1 := by
  by_cases hz : z ∈ p1nfC
  · change ‖p1nfTheta z • (_ - _)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p1nfTheta_mem z).1]
    have h1 := (h.close z hz).2
    have h2 := (p1nfTheta_mem z).2
    have h3 := (p1nfTheta_mem z).1
    nlinarith [norm_nonneg (φp (p1NPre p1NLoc η z) - φp (p1NFold z))]
  · rw [p1nfZeta_of_not_mem η hz, norm_zero]; exact one_pos

/-- `ζ` is continuous. -/
theorem p1nfZeta_continuous (h : P1NFNeckHyp η) : Continuous (p1nfZeta η) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ p1nfC
  · have h1 : ContinuousAt (fun z => φp (p1NPre p1NLoc η z)) z :=
      ContinuousAt.comp (g := φp) (continuousAt_extChartAt' (h.close z hz).1) h.cont.continuousAt
    have h2 : ContinuousAt (fun z => φp (p1NFold z)) z :=
      ContinuousAt.comp (g := φp) (continuousAt_extChartAt' (p1nfC_fold hz))
        contMDiff_p1NFold.continuous.continuousAt
    exact contMDiff_p1nfTheta.continuous.continuousAt.smul (h1.sub h2)
  · have h1 : ContinuousAt (fun _ : twoSpheres.S => (0 : E2)) z := continuousAt_const
    refine h1.congr ?_
    filter_upwards [isClosed_p1nfC.isOpen_compl.mem_nhds hz] with z' hz'
    exact (p1nfZeta_of_not_mem η hz').symm

/-- `ζ` is of class `H³_loc` at the points which are not nodal. -/
theorem p1nfZeta_hloc (h : P1NFNeckHyp η) {x : twoSpheres.S} (hx : x ∉ twoSpheres.nodalPts) :
    SobInvHloc 3 (p1nfZeta η) x := by
  by_cases hz : x ∈ p1nfC
  · have hT : SobInvHloc 3 p1nfTheta x :=
      p1nz_sobInvHloc_of_smooth isOpen_univ (mem_univ x) fun y _ => contMDiff_p1nfTheta y
    have hF : SobInvHloc 3 (fun y => φp (p1NFold y)) x := by
      have hO : IsOpen (p1NFold ⁻¹' (φp).source) :=
        (isOpen_extChartAt_source _).preimage contMDiff_p1NFold.continuous
      refine p1nz_sobInvHloc_of_smooth hO (p1nfC_fold hz) fun y hy => ?_
      exact ContMDiffAt.comp (g := φp) (f := p1NFold) y
        (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hy))
        (contMDiff_p1NFold y)
    have hP := h.hloc x hx (h.close x hz).1
    have hG := p1nz_sobInvHloc_pair hT (p1nz_sobInvHloc_pair hP hF)
    exact p1nz_sobInvHloc_smooth_comp hG (T := fun q : ℝ × (E2 × E2) => q.1 • (q.2.1 - q.2.2))
      isOpen_univ (mem_univ _) fun q _ => by fun_prop
  · have h1 : SobInvHloc 3 (fun _ : twoSpheres.S => (0 : E2)) x :=
      p1nz_sobInvHloc_of_smooth isOpen_univ (mem_univ x) fun y _ => contMDiffAt_const
    refine p1nz_sobInvHloc_congr h1 ?_
    filter_upwards [isClosed_p1nfC.isOpen_compl.mem_nhds hz] with z' hz'
    exact (p1nfZeta_of_not_mem η hz').symm

/-! ## 4. The hypothesis `P1NGluNeck` -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hA in
/-- **`ζ` is the neck reading of `η`** on `s ≥ s₀` of the necks and at the nodal points, when
`s₀ ≥ 1`. -/
lemma p1nfZeta_polar (η : Section E2 twoSpheres) (j : Fin A.nn) (hs0 : 1 ≤ A.s0 j)
    {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    p1nfZeta η (twoSpheres.polar (A.hol j) p) =
      secAt p1NFold (A.node j) η (twoSpheres.polar (A.hol j) p) := by
  have hfold : p1NFold (A.node j) = pt 2 := p1NFold_node j
  rcases A.node_cases j with hj | hj
  · have hh : A.hol j = holChartInl := by rw [hA j, hj]; rfl
    have e3 : twoSpheres.polar (A.hol j) p = (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) := by
      rw [hh]; exact nodeSec_holChartInl_symm (expPolar p)
    rw [e3]
    have hy : nodeU_chart.symm (expPolar p) ≠ -pt 2 := nodeSa_chi_symm_ne _
    have hlt : ‖φp (nodeU_chart.symm (expPolar p))‖ < 1 := by
      rw [p1ng_norm_phi hy, nodeSa_chi_chi_symm, norm_expPolar]
      have hpi := Real.pi_pos
      have h1 : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-2) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
      have h2 : Real.exp (-2) < 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [show (-2 : ℝ) = -(1 + 1) by norm_num, Real.exp_neg, Real.exp_add]
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    rw [p1nfZeta_inl η hy hlt]
    change _ = tangentCoordChange 𝓘(ℝ, E2) (nodeU_chart.symm (expPolar p))
      (p1NFold (A.node j)) (nodeU_chart.symm (expPolar p)) _
    rw [hfold]
  · have hh : A.hol j = holChartInr := by rw [hA j, hj]; rfl
    have e3 : twoSpheres.polar (A.hol j) p = (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
      rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
    rw [e3, p1nfZeta_inr]
    change _ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold (A.node j)) (pt 2 : S2) _
    rw [hfold]
    exact (tangentCoordChange_self (mem_extChartAt_source _)).symm

/-- `ζ = η` at the nodal points. -/
lemma p1nfZeta_node (η : Section E2 twoSpheres) (j : Fin A.nn) :
    p1nfZeta η (A.node j) = η (A.node j) := by
  rcases A.node_cases j with hj | hj
  · rw [hj, p1nfZeta_inl η (pt_ne_neg 2) (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  · rw [hj, p1nfZeta_inr]

include hA in
/-- **The hypothesis `P1NGluNeck 1 δ₀ η ζ`** for a continuous section `η` represented by a block
tuple, with `exp_{u₀}(η)` as in `P1NFNeckHyp`, for an atlas with `s₀ ≥ 1` on the necks. -/
theorem p1nf_gluNeck (hs0 : ∀ j, 1 ≤ A.s0 j) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (h : P1NFNeckHyp η) : P1NGluNeck 1 (δ 0) η (p1nfZeta η) where
  sob := by
    refine ⟨p1nfZeta_continuous h, fun q hq x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨j, rfl⟩ := A.nodal_node q hq x hx
      refine ⟨A.hol j, A.isHol j, A.s0 j, fun p hp => ⟨(A.neck_chart j p hp).1, by
        rw [extChartAt_model_space_eq_id]; exact mem_univ _⟩,
        fun ℓ => ?_⟩
      have hm := p1nz_neck_memH (A := p1NAtlas A hA) hr j ℓ
      refine (congrArg (MemH 3 (δ 0)) (funext fun p => ?_)).mp hm
      by_cases hp : p.1 ≤ A.s0 j
      · have e : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        change Real.smoothTransition (p.1 - A.s0 j) * _ = Real.smoothTransition (p.1 - A.s0 j) * _
        rw [e, zero_mul, zero_mul]
      · have e1 := p1nfZeta_polar hA η j (hs0 j) (not_le.1 hp).le
        have e2 := p1nfZeta_node η j
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
        change _ = Real.smoothTransition (p.1 - A.s0 j) *
          ℓ (p1nfZeta η (twoSpheres.polar (A.hol j) p) - p1nfZeta η (A.node j))
        rw [e1, e2]
        rfl
    · have hx' : x ∉ twoSpheres.nodalPts := fun ⟨q, hq, hxq⟩ => hx q hq hxq
      refine p1sr_isHlocNear_of twoSpheres twoSpheres_target
        (p1nfZeta_continuous h).continuousAt ?_
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
        p1nfZeta_hloc h hx'
  small := p1nfZeta_norm_lt h
  main y hy hlt := p1nfZeta_inl η hy hlt
  ghost := p1nfZeta_inr η

end GWMemoir
