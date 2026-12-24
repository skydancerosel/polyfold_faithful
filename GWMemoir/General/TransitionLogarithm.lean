import GWMemoir.General.TransitionBlocks
import GWMemoir.General.RegularityExponential

/-!
# The logarithm in affine charts, and a cut-off in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13, Lemma 3.17.

* `ExpRadius.affineSet`, `ExpRadius.isOpen_affineSet`, `ExpRadius.log_of_mem_affineSet`: in a chart `ψ` in which the
  exponential map is the addition, the vector `v` with `exp_q(v) = q'` is `Tψ(q)⁻¹(ψ(q') - ψ(q))`;
* `capAtNeck c z`: the cut-off in the coordinate `z` of a neck with `z z' = c`, equal to `1` for `s ≤ R/2 + 1` and to `0`
  for `s ≥ R/2 + 3/2`, and to `1` if `c = 0`; its smoothness in `(c, z)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas

/-! ## 1. The logarithm -/

namespace ExpRadius

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g) {ψ : OpenPartialHomeomorph Q E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

/-- The pairs `(q, q')` in the domain of `ψ` with `|ψ(q)| < 2`, `|ψ(q') - ψ(q)| < 2` such that the vector which is read
as `ψ(q') - ψ(q)` is shorter than the radius of the exponential map. -/
def affineSet (ρ : ExpRadius L g) (ψ : OpenPartialHomeomorph Q E) : Set (Q × Q) :=
  {y | (y.1 ∈ ψ.source ∧ y.2 ∈ ψ.source) ∧ (‖ψ y.1‖ < 2 ∧ ‖ψ y.2 - ψ y.1‖ < 2) ∧
    metricNorm g ⟨y.1, rdInv ψ y.1 (ψ y.2 - ψ y.1)⟩ < ρ.ε}

include hψ in
/-- The vector which is read as `ψ(q') - ψ(q)` depends smoothly on `(q, q')`. -/
lemma tangentChart_symm_eq {q : Q} (hq : q ∈ ψ.source) (v : E) :
    (tangentChart ψ hψ).symm (ψ q, v) = (⟨q, rdInv ψ q v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  have h : tangentChart ψ hψ ⟨q, rdInv ψ q v⟩ = (ψ q, v) :=
    Prod.ext rfl (rd_rdInv hψ hq v)
  rw [← h]; exact (tangentChart ψ hψ).left_inv (x := (⟨q, rdInv ψ q v⟩ : TangentBundle 𝓘(ℝ, E) Q)) hq

include hψ in
lemma isOpen_affineSet : IsOpen (ρ.affineSet ψ) := by
  refine isOpen_iff_mem_nhds.2 fun y ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ => ?_
  have c1 : ContinuousAt (fun y : Q × Q => ψ y.1) y := (ψ.continuousAt h1).comp continuousAt_fst
  have c2 : ContinuousAt (fun y : Q × Q => ψ y.2) y := (ψ.continuousAt h2).comp continuousAt_snd
  have c3 : ContinuousAt (fun y : Q × Q => (tangentChart ψ hψ).symm (ψ y.1, ψ y.2 - ψ y.1)) y :=
    ContinuousAt.comp (g := (tangentChart ψ hψ).symm) ((tangentChart ψ hψ).continuousAt_symm
      ⟨ψ.map_source h1, mem_univ _⟩) (c1.prodMk (c2.sub c1))
  have o1 : ∀ᶠ y' : Q × Q in 𝓝 y, y'.1 ∈ ψ.source := continuousAt_fst.eventually (ψ.open_source.mem_nhds h1)
  have o2 : ∀ᶠ y' : Q × Q in 𝓝 y, y'.2 ∈ ψ.source := continuousAt_snd.eventually (ψ.open_source.mem_nhds h2)
  have o5 := ((continuous_metricNorm g).continuousAt.comp c3).eventually_lt continuousAt_const
    (show metricNorm g ((tangentChart ψ hψ).symm (ψ y.1, ψ y.2 - ψ y.1)) < ρ.ε by
      rw [tangentChart_symm_eq hψ h1]; exact h5)
  filter_upwards [o1, o2, c1.norm.eventually_lt continuousAt_const h3,
    (c2.sub c1).norm.eventually_lt continuousAt_const h4, o5] with y' a1 a2 a3 a4 a5
  refine ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ?_⟩
  have a6 : metricNorm g ((tangentChart ψ hψ).symm (ψ y'.1, ψ y'.2 - ψ y'.1)) < ρ.ε := a5
  rwa [tangentChart_symm_eq hψ a1] at a6

include hψ in
/-- **The logarithm in a chart in which the exponential map is the addition.** -/
theorem log_of_mem_affineSet (ha : L.IsAffineIn ψ) {y : Q × Q} (hy : y ∈ ρ.affineSet ψ) :
    y ∈ ρ.pair.target ∧ ρ.log y = ⟨y.1, rdInv ψ y.1 (ψ y.2 - ψ y.1)⟩ := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hy
  have h6 : rd ψ y.1 (rdInv ψ y.1 (ψ y.2 - ψ y.1)) = ψ y.2 - ψ y.1 := rd_rdInv hψ h1 _
  obtain ⟨k1, k2⟩ := ex_of_isAffineIn ha h1 h3 (V := rdInv ψ y.1 (ψ y.2 - ψ y.1)) (by
    change ‖rd ψ y.1 _‖ ≤ 2
    rw [h6]; exact h4.le)
  have k3 : L.ex ⟨y.1, rdInv ψ y.1 (ψ y.2 - ψ y.1)⟩ = y.2 := by
    refine ψ.injOn k1 h2 (k2.trans ?_)
    change ψ y.1 + rd ψ y.1 _ = _
    rw [h6]; abel
  have m := ρ.mem_target h5
  have l := ρ.log_ex h5
  rw [k3] at m l
  exact ⟨m, l⟩

include hψ in
/-- The end point of a short vector. -/
theorem mem_affineSet (ha : L.IsAffineIn ψ) {q : Q} {v : E} (hq : q ∈ ψ.source) (hq2 : ‖ψ q‖ < 2)
    (hv : ‖rd ψ q v‖ < 2) (hn : metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) < ρ.ε) :
    (q, L.ex ⟨q, v⟩) ∈ ρ.affineSet ψ ∧ rdInv ψ q (ψ (L.ex ⟨q, v⟩) - ψ q) = v := by
  obtain ⟨k1, k2⟩ := ex_of_isAffineIn ha hq hq2 (V := v) hv.le
  have k3 : ψ (L.ex ⟨q, v⟩) - ψ q = rd ψ q v := sub_eq_of_eq_add' k2
  have k4 : rdInv ψ q (ψ (L.ex ⟨q, v⟩) - ψ q) = v := by rw [k3]; exact rdInv_rd hψ hq v
  exact ⟨⟨⟨hq, k1⟩, ⟨hq2, by change ‖ψ (L.ex ⟨q, v⟩) - ψ q‖ < 2; rw [k3]; exact hv⟩, by
    change metricNorm g ⟨q, rdInv ψ q (ψ (L.ex ⟨q, v⟩) - ψ q)⟩ < _; rw [k4]; exact hn⟩, k4⟩

include hψ in
/-- The reading of the logarithm in a chart is smooth. -/
lemma contMDiffAt_rd_log {y : Q × Q} (hy : y ∈ ρ.pair.target) (hs : y.1 ∈ ψ.source) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun y => vecCoord ψ (ρ.log y)) y := by
  refine ContMDiffAt.comp (g := fun x => vecCoord ψ x) y ?_ (ρ.contMDiffAt_log hy)
  exact (contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds (by
    change (ρ.log y).proj ∈ ψ.source; rw [ρ.log_proj hy]; exact hs))

lemma vecCoord_log {y : Q × Q} (hy : y ∈ ρ.pair.target) : vecCoord ψ (ρ.log y) = rd ψ y.1 (ρ.log y).2 := by
  rw [← ρ.log_proj hy]; rfl

end ExpRadius

/-! ## 2. The cut-off in the necks -/

/-- A cut-off with the value `1` for `y ≤ 1` and `0` for `y ≥ 3/2`. -/
def capStep (y : ℝ) : ℝ := Real.smoothTransition (3 - 2 * y)

lemma contDiff_capStep : ContDiff ℝ ∞ capStep :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma capStep_one {y : ℝ} (h : y ≤ 1) : capStep y = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma capStep_zero {y : ℝ} (h : 3 / 2 ≤ y) : capStep y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

open Classical in
/-- **The cut-off in the neck `z z' = c`**, in the coordinate `z`. -/
def capAtNeck (c z : ℂ) : ℝ := if c = 0 then 1 else if z = 0 then 0 else capStep (radius z - radius c / 2)

variable {c z : ℂ}

lemma capAtNeck_c_zero (z : ℂ) : capAtNeck 0 z = 1 := if_pos rfl

lemma capAtNeck_z_zero (hc : c ≠ 0) : capAtNeck c 0 = 0 := by rw [capAtNeck, if_neg hc, if_pos rfl]

lemma capAtNeck_eq (hc : c ≠ 0) (hz : z ≠ 0) : capAtNeck c z = capStep (radius z - radius c / 2) := by
  rw [capAtNeck, if_neg hc, if_neg hz]

lemma capAtNeck_one (hz : z ≠ 0) (h : c ≠ 0 → radius z ≤ radius c / 2 + 1) : capAtNeck c z = 1 := by
  by_cases hc : c = 0
  · rw [hc, capAtNeck_c_zero]
  · rw [capAtNeck_eq hc hz, capStep_one (by linarith [h hc])]

lemma capAtNeck_zero (hc : c ≠ 0) (h : z ≠ 0 → radius c / 2 + 3 / 2 ≤ radius z) : capAtNeck c z = 0 := by
  by_cases hz : z = 0
  · rw [hz, capAtNeck_z_zero hc]
  · rw [capAtNeck_eq hc hz, capStep_zero (by linarith [h hz])]

/-- For small `z ≠ 0` the radius is large. -/
lemma eventually_radius_gt (T : ℝ) : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → T < radius z := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * T))] with z hz hz0
  by_contra hn
  have h1 : Real.exp (-2 * Real.pi * T) ≤ ‖z‖ := by
    rcases (not_lt.1 hn).lt_or_eq with h2 | h2
    · exact ((radius_lt_iff hz0).1 h2).le
    · exact ((radius_eq_iff hz0).1 h2).ge
  exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 h1)

lemma continuousAt_capAtNeck (c z : ℂ) : ContinuousAt (capAtNeck c) z := by
  by_cases hc : c = 0
  · subst hc
    exact continuousAt_const.congr (Eventually.of_forall fun z => (capAtNeck_c_zero z).symm)
  · by_cases hz : z = 0
    · subst hz
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [eventually_radius_gt (radius c / 2 + 3 / 2)] with w hw
      exact (capAtNeck_zero hc fun h => (hw h).le).symm
    · have h1 : ContinuousAt (fun z => capStep (radius z - radius c / 2)) z :=
        contDiff_capStep.continuous.continuousAt.comp (f := fun z => radius z - radius c / 2)
          ((contDiffAt_radius hz).continuousAt.sub continuousAt_const)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (capAtNeck_eq hc hw).symm

/-- Near a point with `c = 0`, `z ≠ 0` the cut-off is `1`. -/
lemma eventually_capAtNeck_one (hz : z ≠ 0) : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, z), capAtNeck w.1 w.2 = 1 := by
  have h1 : ContinuousAt (fun w : ℂ × ℂ => radius w.2) (0, z) := ContinuousAt.comp (g := radius)
    (f := fun w : ℂ × ℂ => w.2) (contDiffAt_radius hz).continuousAt continuousAt_snd
  have h2 := h1.eventually_lt continuousAt_const (lt_add_one (radius z))
  have h3 : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, z), w.1 ≠ 0 → 2 * (radius z + 1) < radius w.1 :=
    (continuousAt_fst (p := ((0 : ℂ), z))).eventually (eventually_radius_gt (2 * (radius z + 1)))
  have h4 : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, z), w.2 ≠ 0 :=
    (continuousAt_snd (p := ((0 : ℂ), z))).eventually (isOpen_ne.mem_nhds hz)
  filter_upwards [h2, h3, h4] with w a1 a2 a3
  exact capAtNeck_one a3 fun h => by linarith [a2 h]

/-- **The cut-off is smooth in `(c, z)`** near every point with `z ≠ 0`. -/
lemma contDiffAt_capAtNeck (hz : z ≠ 0) (c : ℂ) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (c, z), ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => capAtNeck w.1 w.2) w := by
  by_cases hc : c = 0
  · subst hc
    filter_upwards [(eventually_capAtNeck_one hz).eventually_nhds] with w hw
    exact contDiffAt_const.congr_of_eventuallyEq hw
  · have h3 : ∀ᶠ w : ℂ × ℂ in 𝓝 (c, z), w.1 ≠ 0 :=
      (continuousAt_fst (p := (c, z))).eventually (isOpen_ne.mem_nhds hc)
    have h4 : ∀ᶠ w : ℂ × ℂ in 𝓝 (c, z), w.2 ≠ 0 :=
      (continuousAt_snd (p := (c, z))).eventually (isOpen_ne.mem_nhds hz)
    filter_upwards [h3.eventually_nhds, h4.eventually_nhds] with w a1 a2
    have k : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => capStep (radius w.2 - radius w.1 / 2)) w :=
      contDiff_capStep.contDiffAt.comp w (((contDiffAt_radius a2.self_of_nhds).comp w contDiffAt_snd).sub
        (((contDiffAt_radius a1.self_of_nhds).comp w contDiffAt_fst).div_const _))
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [a1, a2] with w' b1 b2 using capAtNeck_eq b1 b2

section Cylinder

open Polyfold Polyfold.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {X : ScBanach} {k : ℕ} {U : Set (X 0)} {F : X 0 → ℝ × ℝ → V} {a : X 0 → ℂ}

open Classical in
/-- **The multiplication with the cut-off** on the cylinder. -/
theorem IsScCyl.capStep (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F)
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (ha' : ∀ x ∈ U, ‖a x‖ < 1 / 2) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    IsScCyl δ h0 hmono k U fun x p => if a x = 0 then F x p else
      General.capStep (p.1 - glLength (a x) / 2) • F x p := by
  have hχ : MidCut fun y => General.capStep y - β y := by
    refine ⟨contDiff_capStep.sub hβ.smooth, fun y hy => ?_⟩
    rcases le_abs.1 hy with h | h
    · rw [capStep_zero (by linarith), hβ.zero_of_ge (by linarith), sub_zero]
    · rw [capStep_one (by linarith), hβ.one_of_le _ (by linarith), sub_self]
  refine ((hF.low hU ha ha' hβ).add hU (hF.midX hU ha ha' hχ)).congr fun x _ => funext fun p => ?_
  by_cases h : a x = 0
  · simp only [if_pos h, add_zero]
  · simp only [if_neg h, ← add_smul, add_sub_cancel]

end Cylinder

end GWMemoir.General
