import GWMemoir.General.TransitionSection
import GWMemoir.General.GluingConstantSmooth

/-!
# Families of maps near a glued map and the sections which they determine

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13, Lemma 3.17.

Let `x ↦ (a(x), V_x)` be a family of gluing parameters and of maps `V_x : S → Q`, which define maps on the noded
surfaces `S_{a(x)}`.  Suppose that `V` is sc-smooth near the points which are not nodal, that in the necks which are
nodal at `x₀` the map `V_x` is of the form `γ(x) + H(x)` with a sc-smooth family `H(x)` on the cylinder, and that
`V_{x₀}` is the glued map `⊕_{a(x₀)} exp_u(ξ₀)`.  Then the sections `η(x)` of `NearSec.nearSec` depend sc-smoothly on
`x` near `x₀`.

## Main results

* `NearSec.IsMapFamily`: the conditions on the family;
* **`NearSec.IsMapFamily.eventually_isReadable`**: the conditions `IsReadable` hold for `x` near `x₀`;
* **`NearSec.IsMapFamily.exists_isScSmooth`**: the sections `η(x)` depend sc-smoothly on `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {u : S.S → Q} {δ : ℕ → ℝ}

namespace NearSec

variable (𝒟 : SmallDiskStructure S) (A : HolAtlas (E := E) S u) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {X : ScBanach}

/-- **Families of maps on the glued surfaces** which are sc-smooth near `x₀`. -/
structure IsMapFamily (N : Set (X 0)) (x₀ : X 0) (a : X 0 → GluingPar S) (V : X 0 → S.S → Q)
    (γ : X 0 → nodalPts S → E) : Prop where
  isOpen : IsOpen N
  mem : x₀ ∈ N
  smooth_a : IsScSmooth (F := ScBanach.const (S.nodes → ℂ)) N fun x => (a x).1
  smooth_γ : ∀ y, IsScSmooth (F := ScBanach.const E) N fun x => γ x y
  cont : ∀ x ∈ N, ∀ y ∈ 𝒟.dom (a x).toPlumbing, ContinuousAt (V x) y
  rel : ∀ x ∈ N, ∀ y p q, 𝒟.RelAt (a x).toPlumbing y p q → V x p = V x q
  node : ∀ x ∈ N, ∀ y : nodalPts S, (a x).toPlumbing.at' y = 0 → V x y = V x (partner y)
  partner : ∀ x ∈ N, ∀ y, γ x (partner y) = γ x y
  loc : ∀ y ∈ 𝒟.dom (a x₀).toPlumbing, y ∉ nodalPts S → SurfScAt (A := E2) (E := E) δ h0 hmono V x₀ y
  /-- in the necks which are nodal at `x₀` -/
  neck : ∀ y : nodalPts S, (a x₀).toPlumbing.at' y = 0 → ∃ T : ℝ, 1 ≤ T ∧ ∃ H : X 0 → ℝ × ℝ → E,
    IsScCyl δ h0 hmono 3 N H ∧ ∀ x ∈ N,
      (∀ p : ℝ × ℝ, T < p.1 → ((a x).toPlumbing.at' y ≠ 0 → p.1 < radius ((a x).toPlumbing.at' y) / 2 + 2) →
        V x (A.neckPt y p) ∈ (A.neckQ y).source ∧ A.neckQ y (V x (A.neckPt y p)) = γ x y + H x p) ∧
      ((a x).toPlumbing.at' y = 0 → V x y ∈ (A.neckQ y).source ∧ A.neckQ y (V x y) = γ x y)

variable {𝒟 A h0 hmono} {L : LocalAddition E Q} {g : RiemMetric E Q} {ρ : ExpRadius L g}
  {N : Set (X 0)} {x₀ : X 0} {a : X 0 → GluingPar S} {V : X 0 → S.S → Q} {γ : X 0 → nodalPts S → E}

/-- On the outer parts of the necks the glued map is the map. -/
lemma preGlue_outer {β : ℝ → ℝ} (hβ : IsCutoff β) {b : GluingPar S} {ψ : nodalPts S → OpenPartialHomeomorph Q E}
    {f : S.S → Q} (hψ : 𝒟.GlueCharts ψ f) {y : S.S} (hy : ∀ x, y ∉ 𝒟.disk x (1 / 4)) :
    𝒟.preGlue b.toPlumbing β ψ f y = f y := by
  refine preGlue_eq_self hβ hψ fun x h0 hx => ?_
  have hz : 1 / 4 ≤ ‖𝒟.chart x y‖ := not_lt.1 fun h2 => hy x ⟨hx.1, h2⟩
  linarith [radius_lt_one hz, four_lt_radius h0]

/-- The value of the glued map at a point of a neck lies in the domain of the chart. -/
lemma preGlue_mem_source {β : ℝ → ℝ} {c : PlumbingPar S} {ψ : nodalPts S → OpenPartialHomeomorph Q E}
    {f : S.S → Q} (hψ : 𝒟.GlueCharts ψ f) {y : S.S} {x : nodalPts S} (hx : y ∈ 𝒟.cdisk x 1) :
    𝒟.preGlue c β ψ f y ∈ (ψ x).source := by
  by_cases h : ∃ x', c.at' x' ≠ 0 ∧ y ∈ 𝒟.disk x' 1
  · obtain ⟨x', h0, hx'⟩ := h
    have e : x' = x := eq_of_mem (disk_subset_cdisk _ _ hx') hx
    subst e
    rw [preGlue_of_mem h0 hx']; exact (ψ x').map_target (by rw [hψ.onto]; trivial)
  · rw [preGlue_of_notMem fun x' h0 hx' => h ⟨x', h0, hx'⟩]; exact hψ.maps x y hx

lemma chart_neckPt (h : 𝒟.IsGluingData A) (x : nodalPts S) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.neckPt x p ∈ 𝒟.cdisk x 1 ∧ 𝒟.chart x (A.neckPt x p) = expPolar p := by
  have h1 : ‖expPolar p‖ ≤ 1 := by
    rw [norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  rw [h.neckPt_eq]
  exact ⟨pt_mem_cdisk h1 h1, chart_pt h1⟩

/-- Points of a disc are points of the neck. -/
lemma neckPt_of_mem (h : 𝒟.IsGluingData A) {x : nodalPts S} {y : S.S} (hy : y ∈ 𝒟.cdisk x 1)
    (hz : 𝒟.chart x y ≠ 0) : A.neckPt x (logE (𝒟.chart x y)) = y := by
  rw [h.neckPt_eq, expPolar_logE hz, pt_chart hy.1]

lemma eq_nodal_of_chart_eq_zero {x : nodalPts S} {y : S.S} (hy : y ∈ 𝒟.cdisk x 1) (hz : 𝒟.chart x y = 0) : y = x.1 :=
  (𝒟.chart x).injOn hy.1 (𝒟.mem x) (hz.trans (𝒟.zero x).symm)

lemma chart_ne_zero_of_not_nodal {x : nodalPts S} {y : S.S} (hy : y ∈ 𝒟.cdisk x 1) (hn : y ∉ nodalPts S) :
    𝒟.chart x y ≠ 0 := fun hz => hn (by rw [eq_nodal_of_chart_eq_zero hy hz]; exact x.2)

/-- A nodal point lies in every disc at which it lies only as the centre. -/
lemma not_nodal_of_chart_ne {x : nodalPts S} {y : S.S} (hy : y ∈ 𝒟.cdisk x 1) (hz : 𝒟.chart x y ≠ 0) :
    y ∉ nodalPts S := fun hn => by
  have e : (⟨y, hn⟩ : nodalPts S) = x := eq_of_nodal_mem hy
  exact hz (by rw [← e]; exact 𝒟.zero _)

namespace IsMapFamily

variable (h : 𝒟.IsGluingData A) (hF : IsMapFamily 𝒟 A h0 hmono N x₀ a V γ)

include hF

lemma continuousAt_a : ContinuousAt (fun x => (a x).1) x₀ :=
  (continuousOn_of_isScSmooth hF.smooth_a).continuousAt (hF.isOpen.mem_nhds hF.mem)

lemma continuousAt_c (y : nodalPts S) : ContinuousAt (fun x => (a x).toPlumbing.at' y) x₀ := by
  have h1 : ContinuousAt (fun x => (a x).1 (nodeOf y)) x₀ :=
    ContinuousAt.comp (g := fun b : S.nodes → ℂ => b (nodeOf y)) (f := fun x => (a x).1)
      (continuous_apply (nodeOf y)).continuousAt hF.continuousAt_a
  exact ContinuousAt.comp (g := gluingConst) (f := fun x => (a x).1 (nodeOf y))
    contDiff_gluingConst.continuous.continuousAt h1

lemma eventually_radius {y : nodalPts S} (h1 : (a x₀).toPlumbing.at' y ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, (a x).toPlumbing.at' y ≠ 0 ∧
      |radius ((a x).toPlumbing.at' y) - radius ((a x₀).toPlumbing.at' y)| < ε := by
  have h2 : ContinuousAt (fun x => radius ((a x).toPlumbing.at' y)) x₀ :=
    ContinuousAt.comp (g := radius) (contDiffAt_radius h1).continuousAt (hF.continuousAt_c y)
  exact ((hF.continuousAt_c y).eventually_ne h1).and (Metric.tendsto_nhds.1 h2 ε hε)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hu : Continuous u) (hL : ∀ x, L.IsAffineIn (A.neckQ x))
  {ξ₀ : Section E S} (hsm : 𝒟.SmallOnDisks L A.neckQ u ξ₀) (hn : ∀ z, metricNorm g (vecAt u ξ₀ z) < ρ.ε)
  (hV : ∀ y ∈ 𝒟.dom (a x₀).toPlumbing, 𝒟.preGlue (a x₀).toPlumbing β A.neckQ (expMap L u ξ₀) y = V x₀ y)

omit hF in
lemma mem_dom_far {b : GluingPar S} {y : S.S} (hy : ∀ x, y ∉ 𝒟.disk x (1 / 4)) : y ∈ 𝒟.dom b.toPlumbing := by
  intro x h1 hx
  refine hy x ⟨hx.1, hx.2.trans_lt ?_⟩
  have h5 := norm_lt_of_radius_lt (z := (1 / 4 : ℂ)) h1 (by norm_num)
    (by linarith [four_lt_radius h1, radius_lt_one (z := (1 / 4 : ℂ)) (by norm_num)])
  norm_num at h5 ⊢
  exact h5

include hβ hu hsm hn hV in
lemma eventually_far : ∀ᶠ x in 𝓝 x₀, ∀ y, (∀ z, y ∉ 𝒟.disk z (1 / 4)) → (u y, V x y) ∈ ρ.pair.target := by
  have hK : IsCompact {y : S.S | ∀ z, y ∉ 𝒟.disk z (1 / 4)} := by
    have h1 : {y : S.S | ∀ z, y ∉ 𝒟.disk z (1 / 4)} = ⋂ z, (𝒟.disk z (1 / 4))ᶜ := by ext; simp
    rw [h1]; exact (isClosed_iInter fun z => (isOpen_disk z _).isClosed_compl).isCompact
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have hd : y ∈ 𝒟.dom (a x₀).toPlumbing := mem_dom_far hy
  have h1 := (hF.loc y hd fun hn => hy ⟨y, hn⟩ (self_mem_disk _ (by norm_num))).1
  have h2 : ContinuousAt (fun w : X 0 × S.S => (u w.2, V w.1 w.2)) (x₀, y) :=
    (hu.continuousAt.comp continuousAt_snd).prodMk h1
  refine h2.eventually (ρ.pair.open_target.mem_nhds ?_)
  change (u y, V x₀ y) ∈ _
  rw [← hV y hd, preGlue_outer hβ (glueCharts_expMap hsm) hy]
  exact ρ.mem_target (x := vecAt u ξ₀ y) (hn y)

include h hβ hu hL hsm hn hV in
lemma eventually_ann : ∀ᶠ x in 𝓝 x₀, ∀ z, ∀ y ∈ 𝒟.cdisk z 1, 1 / 4 ≤ ‖𝒟.chart z y‖ →
    (u y, V x y) ∈ ρ.affineSet (A.neckQ z) := by
  refine eventually_all.2 fun z => ?_
  have hK : IsCompact (𝒟.cdisk z 1 \ 𝒟.disk z (1 / 4)) := (isCompact_cdisk z le_rfl).diff (isOpen_disk z _)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ 𝒟.cdisk z 1 \ 𝒟.disk z (1 / 4), (u y, V x y) ∈ ρ.affineSet (A.neckQ z) := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hy' : ∀ z', y ∉ 𝒟.disk z' (1 / 4) := fun z' hz' => hy.2 (by
      have e : z' = z := eq_of_mem (cdisk_mono (by norm_num) (disk_subset_cdisk _ _ hz')) hy.1
      rwa [e] at hz')
    have hd : y ∈ 𝒟.dom (a x₀).toPlumbing := mem_dom_far hy'
    have h1 := (hF.loc y hd fun hn => hy' ⟨y, hn⟩ (self_mem_disk _ (by norm_num))).1
    have h2 : ContinuousAt (fun w : X 0 × S.S => (u w.2, V w.1 w.2)) (x₀, y) :=
      (hu.continuousAt.comp continuousAt_snd).prodMk h1
    refine h2.eventually ((ρ.isOpen_affineSet (A.neckQ_mem z)).mem_nhds ?_)
    change (u y, V x₀ y) ∈ _
    rw [← hV y hd, preGlue_outer hβ (glueCharts_expMap hsm) hy']
    exact (ρ.mem_affineSet (A.neckQ_mem z) (hL z) (hsm.charts.maps z y hy.1)
      ((hsm.map_lt z y hy.1).trans one_lt_two) ((hsm.sec_le z y hy.1).trans_lt one_lt_two) (hn y)).1
  filter_upwards [key] with x hx y hy hz using hx y ⟨hy, fun h' => absurd h'.2 (not_lt.2 hz)⟩

omit hF in
lemma isCompact_ring (z : nodalPts S) (T : ℝ) :
    IsCompact {y | y ∈ 𝒟.cdisk z 1 ∧ Real.exp (-2 * Real.pi * T) ≤ ‖𝒟.chart z y‖} := by
  have e : {y | y ∈ 𝒟.cdisk z 1 ∧ Real.exp (-2 * Real.pi * T) ≤ ‖𝒟.chart z y‖} =
      𝒟.cdisk z 1 \ 𝒟.disk z (Real.exp (-2 * Real.pi * T)) := by
    ext y
    exact ⟨fun hy => ⟨hy.1, fun h' => absurd h'.2 (not_lt.2 hy.2)⟩, fun hy => ⟨hy.1, not_lt.1 fun h' => hy.2 ⟨hy.1.1, h'⟩⟩⟩
  rw [e]; exact (isCompact_cdisk z le_rfl).diff (isOpen_disk z _)

include hsm hV in
/-- Compact parts of a neck are mapped into the domain of the chart. -/
lemma eventually_ring (z : nodalPts S) (T : ℝ)
    (hT : (a x₀).toPlumbing.at' z ≠ 0 → T < radius ((a x₀).toPlumbing.at' z)) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ 𝒟.cdisk z 1, 𝒟.chart z y ≠ 0 → radius (𝒟.chart z y) ≤ T →
      V x y ∈ (A.neckQ z).source := by
  have key : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ {y | y ∈ 𝒟.cdisk z 1 ∧ Real.exp (-2 * Real.pi * T) ≤ ‖𝒟.chart z y‖},
      V x y ∈ (A.neckQ z).source := by
    refine (isCompact_ring z T).eventually_forall_of_forall_eventually fun y hy => ?_
    have hz : 𝒟.chart z y ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hy.2)
    have hd : y ∈ 𝒟.dom (a x₀).toPlumbing := (mem_dom_iff hy.1).2 fun h1 => by
      rw [norm_eq_exp_radius h1]
      exact lt_of_lt_of_le (Real.exp_lt_exp.2 (by nlinarith [hT h1, Real.pi_pos])) hy.2
    refine (hF.loc y hd (not_nodal_of_chart_ne hy.1 hz)).1.eventually ((A.neckQ z).open_source.mem_nhds ?_)
    change V x₀ y ∈ _
    rw [← hV y hd]; exact preGlue_mem_source (glueCharts_expMap hsm) hy.1
  filter_upwards [key] with x hx y hy hz hr
  refine hx y ⟨hy, ?_⟩
  rw [norm_eq_exp_radius hz]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

include h hsm hV in
lemma eventually_near : ∀ᶠ x in 𝓝 x₀, ∀ z, ∀ y ∈ 𝒟.cdisk z 1, y ∈ 𝒟.dom (a x).toPlumbing →
    ((a x).toPlumbing.at' z ≠ 0 → radius (𝒟.chart z y) ≤ radius ((a x).toPlumbing.at' z) / 2 + 7 / 4) →
      V x y ∈ (A.neckQ z).source := by
  refine eventually_all.2 fun z => ?_
  by_cases h1 : (a x₀).toPlumbing.at' z = 0
  · obtain ⟨T, hT1, H, -, hH⟩ := hF.neck z h1
    filter_upwards [hF.isOpen.mem_nhds hF.mem, hF.eventually_ring hsm hV z T fun h' => absurd h1 h'] with x hx h2 y hy hd hr
    by_cases hz : 𝒟.chart z y = 0
    · have e := eq_nodal_of_chart_eq_zero hy hz
      have hc : (a x).toPlumbing.at' z = 0 := by
        by_contra hc
        have h3 := (mem_dom_iff hy).1 hd hc
        rw [hz, norm_zero] at h3
        exact absurd h3 (not_lt.2 (norm_nonneg _))
      rw [e]; exact ((hH x hx).2 hc).1
    · by_cases h3 : radius (𝒟.chart z y) ≤ T
      · exact h2 y hy hz h3
      · have h4 := ((hH x hx).1 (logE (𝒟.chart z y)) (by rw [← radius_eq_logE hz]; exact not_le.1 h3)
          fun hc => by rw [← radius_eq_logE hz]; linarith [hr hc]).1
        rwa [neckPt_of_mem h hy hz] at h4
  · filter_upwards [hF.eventually_ring hsm hV z (radius ((a x₀).toPlumbing.at' z) / 2 + 2) fun h' => by
      linarith [four_lt_radius h'], hF.eventually_radius h1 (ε := 1 / 2) (by norm_num)] with x h2 h3 y hy hd hr
    have hz : 𝒟.chart z y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt ((mem_dom_iff hy).1 hd h3.1))
    exact h2 y hy hz (by linarith [hr h3.1, (abs_lt.1 h3.2).2])

include h hβ hu hL hsm hn hV in
/-- **The conditions `IsReadable` hold for `x` near `x₀`.** -/
theorem eventually_isReadable : ∀ᶠ x in 𝓝 x₀, IsReadable 𝒟 A ρ (a x) (V x) (γ x) := by
  filter_upwards [hF.isOpen.mem_nhds hF.mem, hF.eventually_far hβ hu hsm hn hV,
    hF.eventually_ann h hβ hu hL hsm hn hV, hF.eventually_near h hsm hV] with x hx h1 h2 h3
  exact ⟨h1, h2, h3, hF.cont x hx, hF.rel x hx, hF.node x hx, hF.partner x hx⟩

/-! ## 2. The sections depend sc-smoothly on the parameter -/

omit hF in
private lemma contMDiffAt_neckQ {x : nodalPts S} {q : Q} (hq : q ∈ (A.neckQ x).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (A.neckQ x) q := contMDiffAt_of_mem_maximalAtlas (A.neckQ_mem x) hq

/-- The parameters `(a, γ_x)` are sc-smooth. -/
lemma isScSmooth_par (y : nodalPts S) :
    IsScSmooth (F := ScBanach.const ((S.nodes → ℂ) × E)) N fun x => ((a x).1, γ x y) := by
  have h := hF.smooth_a.scPair (isScDomain_open hF.isOpen) (hF.smooth_γ y)
  exact h

include h hu hsm hV in
/-- **The capped reading is sc-smooth** near the points of the discs which are not nodal. -/
lemma surfScAt_capRead (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {z : nodalPts S} {y : S.S} (hy : y ∈ 𝒟.disk z 1)
    (hz : 𝒟.chart z y ≠ 0) : SurfScAt (A := E2) (E := E) δ h0 hmono
      (fun x y => capRead 𝒟 A (a x) (V x) (γ x) z y - A.neckQ z (u y)) x₀ y := by
  have hyc := disk_subset_cdisk _ _ hy
  have hus' : u y ∈ (A.neckQ z).source := h.glueCharts.maps z y hyc
  have hθ := hF.isScSmooth_par z
  -- the smooth functions of `(a, γ, y)`
  have hR : ∀ᶠ w : ((S.nodes → ℂ) × E) × S.S in 𝓝 (((a x₀).1, γ x₀ z), y),
      ContMDiffAt (𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) ∞
        (fun w : ((S.nodes → ℂ) × E) × S.S => A.neckQ z (u w.2)) w := by
    filter_upwards [(hu.continuousAt.comp (x := (((a x₀).1, γ x₀ z), y)) continuousAt_snd).eventually
      ((A.neckQ z).open_source.mem_nhds hus')] with w hw
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun y => A.neckQ z (u y)) w
      (ContMDiffAt.comp (I' := 𝓘(ℝ, E)) w.2 (contMDiffAt_neckQ hw) hus.contMDiffAt) contMDiffAt_snd
  have hg : ∀ w : ((S.nodes → ℂ) × E) × S.S, ContMDiffAt (𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E) ∞
      (fun w : ((S.nodes → ℂ) × E) × S.S => w.1.2) w := fun w =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, (S.nodes → ℂ) × E)) (g := fun v : (S.nodes → ℂ) × E => v.2) w
      contDiff_snd.contMDiff.contMDiffAt contMDiffAt_fst
  by_cases hs : (a x₀).toPlumbing.at' z ≠ 0 →
      radius (𝒟.chart z y) ≤ radius ((a x₀).toPlumbing.at' z) / 2 + 7 / 4
  · have hd : y ∈ 𝒟.dom (a x₀).toPlumbing := (mem_dom_iff hyc).2 fun h1 =>
      norm_lt_of_radius_lt h1 hz (by linarith [hs h1, four_lt_radius h1])
    have hVs : V x₀ y ∈ (A.neckQ z).source := by
      rw [← hV y hd]; exact preGlue_mem_source (glueCharts_expMap hsm) hyc
    have hκ : ∀ᶠ w : ((S.nodes → ℂ) × E) × S.S in 𝓝 (((a x₀).1, γ x₀ z), y),
        ContMDiffAt (𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞
          (fun w : ((S.nodes → ℂ) × E) × S.S => capAtNeck (gluingConst (w.1.1 (nodeOf z))) (𝒟.chart z w.2)) w := by
      have c1 : Continuous fun w : ((S.nodes → ℂ) × E) × S.S => gluingConst (w.1.1 (nodeOf z)) :=
        contDiff_gluingConst.continuous.comp ((continuous_apply (nodeOf z)).comp
          (continuous_fst.comp continuous_fst))
      have c2 : ContinuousAt (fun w : ((S.nodes → ℂ) × E) × S.S => 𝒟.chart z w.2) (((a x₀).1, γ x₀ z), y) :=
        ContinuousAt.comp (g := 𝒟.chart z) ((𝒟.chart z).continuousAt hy.1) continuousAt_snd
      have c3 : Tendsto (fun w : ((S.nodes → ℂ) × E) × S.S => (gluingConst (w.1.1 (nodeOf z)), 𝒟.chart z w.2))
        (𝓝 (((a x₀).1, γ x₀ z), y)) (𝓝 (gluingConst ((a x₀).1 (nodeOf z)), 𝒟.chart z y)) :=
        c1.continuousAt.prodMk c2
      filter_upwards [c3.eventually (contDiffAt_capAtNeck hz _),
        continuousAt_snd.eventually ((𝒟.chart z).open_source.mem_nhds hy.1)] with w hw hw'
      have a1 : ContMDiffAt (𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
          (fun w : ((S.nodes → ℂ) × E) × S.S => gluingConst (w.1.1 (nodeOf z))) w :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, (S.nodes → ℂ) × E)) (g := fun v : (S.nodes → ℂ) × E => gluingConst (v.1 (nodeOf z))) w
          (contDiff_gluingConst.comp ((contDiff_apply ℝ ℂ (nodeOf z)).comp contDiff_fst)).contMDiff.contMDiffAt
          contMDiffAt_fst
      have a2 : ContMDiffAt (𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
          (fun w : ((S.nodes → ℂ) × E) × S.S => 𝒟.chart z w.2) w :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) w (contMDiffAt_chart hw') contMDiffAt_snd
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => capAtNeck q.1 q.2)
        (f := fun w : ((S.nodes → ℂ) × E) × S.S => (gluingConst (w.1.1 (nodeOf z)), 𝒟.chart z w.2)) w
        hw.contMDiffAt (a1.prodMk_space a2)
    have h1 : Tendsto (fun w : (((S.nodes → ℂ) × E) × S.S) × Q => w.1)
        (𝓝 ((((a x₀).1, γ x₀ z), y), V x₀ y)) (𝓝 (((a x₀).1, γ x₀ z), y)) := continuousAt_fst
    refine (hF.loc y hd (not_nodal_of_chart_ne hyc hz)).smooth hF.isOpen hF.mem hθ
      (Φ := fun w : (((S.nodes → ℂ) × E) × S.S) × Q =>
        (capAtNeck (gluingConst (w.1.1.1 (nodeOf z))) (𝒟.chart z w.1.2) • A.neckQ z w.2 +
          (1 - capAtNeck (gluingConst (w.1.1.1 (nodeOf z))) (𝒟.chart z w.1.2)) • w.1.1.2) - A.neckQ z (u w.1.2)) ?_
    filter_upwards [h1.eventually hκ, h1.eventually hR,
      continuousAt_snd.eventually ((A.neckQ z).open_source.mem_nhds hVs)] with w b1 b2 b3
    have k1 := ContMDiffAt.comp (I' := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (f := Prod.fst) w b1
      (contMDiffAt_fst (I := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E)))
    have k2 := ContMDiffAt.comp (I' := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (f := Prod.fst) w b2
      (contMDiffAt_fst (I := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E)))
    have k3 := ContMDiffAt.comp (I' := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (f := Prod.fst) w (hg w.1)
      (contMDiffAt_fst (I := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E)))
    have k4 := ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := A.neckQ z) (f := Prod.snd) w (contMDiffAt_neckQ b3)
      (contMDiffAt_snd (I := 𝓘(ℝ, (S.nodes → ℂ) × E).prod 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E)))
    exact ((k1.smul k4).add ((contMDiffAt_const.sub k1).smul k3)).sub k2
  · obtain ⟨h1, h2⟩ := Classical.not_imp.1 hs
    have key : SurfScAt (A := E2) (E := E) δ h0 hmono (fun x y => γ x z - A.neckQ z (u y)) x₀ y := by
      refine surfScAt_const hF.isOpen hF.mem hθ
        (Φ := fun w : ((S.nodes → ℂ) × E) × S.S => w.1.2 - A.neckQ z (u w.2)) ?_
      filter_upwards [hR] with w hw using (hg w).sub hw
    refine key.congr ?_
    have e1 := (continuousAt_fst (p := (x₀, y))).eventually (hF.eventually_radius h1 (ε := 1 / 4) (by norm_num))
    have e2 : ContinuousAt (fun w : X 0 × S.S => radius (𝒟.chart z w.2)) (x₀, y) :=
      ContinuousAt.comp (g := fun y => radius (𝒟.chart z y)) (f := Prod.snd)
        (ContinuousAt.comp (g := radius) (contDiffAt_radius hz).continuousAt ((𝒟.chart z).continuousAt hy.1))
        continuousAt_snd
    have e3 := e2.eventually_const_lt (not_le.1 h2)
    filter_upwards [e1, e3] with w h3 h4
    rw [capRead, capAtNeck_zero h3.1 fun _ => by linarith [(abs_lt.1 h3.2).2], zero_smul, sub_zero, one_smul, zero_add]

include h hβ hu hL hsm hn hV in
/-- **The sections `η(x)` are sc-smooth near the points which are not nodal.** -/
theorem secScAt_nearSec (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {y : S.S} (hy : y ∉ nodalPts S) :
    SecScAt u δ h0 hmono (fun x => nearSec 𝒟 A ρ (a x) (V x) (γ x)) x₀ y := by
  by_cases h1 : ∃ z, y ∈ 𝒟.disk z 1
  · obtain ⟨z, hz⟩ := h1
    have hyc := disk_subset_cdisk _ _ hz
    refine ⟨A.neckQ z, A.neckQ_mem z, h.glueCharts.maps z y hyc,
      (hF.surfScAt_capRead h hu hsm hV hus hz (chart_ne_zero_of_not_nodal hyc hy)).congr ?_⟩
    filter_upwards [(continuousAt_snd (p := (x₀, y))).eventually (eventually_disk hz)] with w hw
    exact (rd_nearSec h hw).symm
  · have h2 : ∀ x, y ∉ 𝒟.cdisk x (1 / 4) := fun x hx => h1 ⟨x, cdisk_subset_disk (by norm_num) hx⟩
    have h3 : ∀ᶠ p in 𝓝 y, ∀ x, p ∉ 𝒟.disk x (1 / 4) := by
      refine eventually_all.2 fun x => ?_
      filter_upwards [(isClosed_cdisk (𝒟 := 𝒟) x (by norm_num : (1 / 4 : ℝ) ≤ 1)).isOpen_compl.mem_nhds (h2 x)]
        with p hp hp' using hp (disk_subset_cdisk _ _ hp')
    have hr := hF.eventually_isReadable h hβ hu hL hsm hn hV
    have hm := hr.self_of_nhds.far y h3.self_of_nhds
    set ψ := chartAt E (u y)
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
    have hs : u y ∈ ψ.source := mem_chart_source E (u y)
    have hloc := hF.loc y (mem_dom_far h3.self_of_nhds) hy
    refine ⟨ψ, hψ, hs, (hloc.smooth hF.isOpen hF.mem hF.smooth_a
      (Φ := fun w : ((S.nodes → ℂ) × S.S) × Q => vecCoord ψ (ρ.log (u w.1.2, w.2))) ?_).congr ?_⟩
    · have c1 : ContinuousAt (fun w : ((S.nodes → ℂ) × S.S) × Q => (u w.1.2, w.2)) (((a x₀).1, y), V x₀ y) :=
        ((hu.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousAt
      filter_upwards [c1.eventually (ρ.pair.open_target.mem_nhds hm),
        (continuousAt_fst.comp c1).eventually (ψ.open_source.mem_nhds hs)] with w b1 b2
      have k1 : ContMDiffAt ((𝓘(ℝ, S.nodes → ℂ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun w : ((S.nodes → ℂ) × S.S) × Q => u w.1.2) w :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := u) w hus.contMDiffAt
          (ContMDiffAt.comp (I' := 𝓘(ℝ, S.nodes → ℂ).prod 𝓘(ℝ, E2)) (g := Prod.snd) (f := Prod.fst) w
            contMDiffAt_snd contMDiffAt_fst)
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, E).prod 𝓘(ℝ, E)) (g := fun q : Q × Q => vecCoord ψ (ρ.log q))
        (f := fun w : ((S.nodes → ℂ) × S.S) × Q => (u w.1.2, w.2)) w (ρ.contMDiffAt_rd_log hψ b1 b2)
        (k1.prodMk contMDiffAt_snd)
    · filter_upwards [(continuousAt_fst (p := (x₀, y))).eventually hr,
        (continuousAt_snd (p := (x₀, y))).eventually h3] with w hw hw'
      change vecCoord ψ (ρ.log (u w.2, V w.1 w.2)) = rd ψ (u w.2) (nearSec 𝒟 A ρ (a w.1) (V w.1) (γ w.1) w.2)
      rw [ρ.vecCoord_log (hw.far _ hw'), nearSec_far hw hL hw']

include h in
/-- The values at the nodal points. -/
lemma eventually_nodeVal (z : nodalPts S) : ∀ᶠ x in 𝓝 x₀,
    nodeVal A (nearSec 𝒟 A ρ (a x) (V x) (γ x)) z = γ x z - A.neckQ z (u z.1) := by
  have e : ∀ x, nodeVal A (nearSec 𝒟 A ρ (a x) (V x) (γ x)) z =
      capRead 𝒟 A (a x) (V x) (γ x) z z.1 - A.neckQ z (u z.1) := fun x => rd_nearSec h (self_mem_disk z one_pos)
  have h2 : ∀ x, (a x).toPlumbing.at' z ≠ 0 → capRead 𝒟 A (a x) (V x) (γ x) z z.1 = γ x z := fun x h3 => by
    rw [capRead, 𝒟.zero z, capAtNeck_z_zero h3, zero_smul, sub_zero, one_smul, zero_add]
  by_cases h1 : (a x₀).toPlumbing.at' z = 0
  · obtain ⟨T, -, H, -, hH⟩ := hF.neck z h1
    filter_upwards [hF.isOpen.mem_nhds hF.mem] with x hx
    rw [e]
    by_cases h3 : (a x).toPlumbing.at' z = 0
    · rw [capRead_of_one (by rw [h3, capAtNeck_c_zero]), ((hH x hx).2 h3).2]
    · rw [h2 x h3]
  · filter_upwards [(hF.continuousAt_c z).eventually_ne h1] with x h3
    rw [e, h2 x h3]

variable (hC : IsCentre A δ)

omit hF in
/-- The map `u` on the necks, minus its value at the nodal point, multiplied with a cut-off. -/
lemma isScCyl_centre (hN : IsScDomain X N) (z : nodalPts S) {T : ℝ} (hT : 0 ≤ T) :
    IsScCyl δ hC.pos.le hC.mono 3 N fun _ p =>
      Real.smoothTransition (p.1 - T) • (A.neckQ z (u (A.neckPt z p)) - A.neckQ z (u z.1)) := by
  have h1 : IsScSmooth N fun _ : X 0 => (0 : hC.sections 0) :=
    ScOperator.isScSmooth (⟨fun _ => 0, fun _ _ => by simp⟩ : ScOperator X hC.sections) hN
  have h2 := ((isScCyl_neckPairRem hC hN h1 z).clm (ContinuousLinearMap.fst ℝ E E)).mulS hN (cbdd_translate cbdd_step T)
  refine h2.congr fun x _ => funext fun p => ?_
  rcases le_or_gt p.1 T with hp | hp
  · simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp), zero_smul]
  · have h3 := A.neckPair_eq (η := hC.sec (0 : hC.sections 0)) z (p := p) (by linarith)
    have h4 : (A.neckPairRem (hC.sec (0 : hC.sections 0)) z p).1 =
        A.neckQ z (u (A.neckPt z p)) - A.neckQ z (u z.1) := by
      rw [eq_sub_iff_add_eq']
      exact (congrArg Prod.fst h3).symm
    exact congrArg (Real.smoothTransition (p.1 - T) • ·) h4

include h hβ in
/-- **The blocks at the ends of the necks.** -/
lemma exists_isScCyl_end (h0' : h0 = hC.pos.le) (z : nodalPts S) : ∃ T : ℝ, 1 ≤ T ∧ ∃ N' : Set (X 0), IsOpen N' ∧ x₀ ∈ N' ∧
    N' ⊆ N ∧ IsScCyl δ h0 hmono 3 N' fun x p => Real.smoothTransition (p.1 - T) •
      (A.nv (nearSec 𝒟 A ρ (a x) (V x) (γ x)) z p - nodeVal A (nearSec 𝒟 A ρ (a x) (V x) (γ x)) z) := by
  subst h0'
  have hread : ∀ x p, 0 < p.1 → A.nv (nearSec 𝒟 A ρ (a x) (V x) (γ x)) z p =
      capRead 𝒟 A (a x) (V x) (γ x) z (A.neckPt z p) - A.neckQ z (u (A.neckPt z p)) := fun x p hp => by
    obtain ⟨h1, h2⟩ := chart_neckPt h z hp.le
    refine rd_nearSec h ⟨h1.1, ?_⟩
    rw [h2, norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hch : ∀ p : ℝ × ℝ, 0 < p.1 → 𝒟.chart z (A.neckPt z p) = expPolar p := fun p hp => (chart_neckPt h z hp.le).2
  by_cases h1 : (a x₀).toPlumbing.at' z = 0
  · obtain ⟨T, hT1, H, hHs, hH⟩ := hF.neck z h1
    obtain ⟨N', hN's, hN'o, hxN'⟩ := _root_.mem_nhds_iff.1
      (Filter.inter_mem (hF.isOpen.mem_nhds hF.mem) (hF.eventually_nodeVal (ρ := ρ) h z))
    have hdm := isScDomain_open (X := X) hN'o
    have hsub : N' ⊆ N := fun x hx => (hN's hx).1
    have ka : IsScSmooth (F := ScBanach.const ℂ) N' fun x => (a x).1 (nodeOf z) := by
      have k := IsScSmooth.of_subset hdm hsub hF.smooth_a
      exact isScSmooth_clm_comp hdm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S.nodes => ℂ) (nodeOf z)) k
    have k1 := ((hHs.restrict hdm hsub).capStep hdm ka (fun x _ => (a x).2 _) hβ).mulS hdm
      (cbdd_translate cbdd_step T)
    have k2 := isScCyl_centre hC hdm z (T := T) (by linarith)
    refine ⟨T, hT1, N', hN'o, hxN', hsub, (k1.sub hdm k2).congr fun x hx => funext fun p => ?_⟩
    rcases le_or_gt p.1 T with hp | hp
    · simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp), zero_smul, sub_zero]
    · have hp0 : 0 < p.1 := by linarith
      rw [← smul_sub, hread x p hp0, (hN's hx).2, capRead, hch p hp0]
      congr 1
      by_cases h3 : (a x).1 (nodeOf z) = 0
      · have h3' : (a x).toPlumbing.at' z = 0 := (a x).toPlumbing_at_eq_zero.2 h3
        rw [if_pos h3, h3', capAtNeck_c_zero, ((hH x (hsub hx)).1 p hp fun h => absurd h3' h).2]
        module
      · have h3' : (a x).toPlumbing.at' z ≠ 0 := at_ne_zero_iff.2 h3
        have hR : radius ((a x).toPlumbing.at' z) = glLength ((a x).1 (nodeOf z)) := radius_at h3'
        rw [if_neg h3, capAtNeck_eq h3' (expPolar_ne_zero p), radius_expPolar, hR]
        by_cases h4 : p.1 < glLength ((a x).1 (nodeOf z)) / 2 + 2
        · rw [((hH x (hsub hx)).1 p hp fun _ => by rw [hR]; exact h4).2]
          module
        · rw [capStep_zero (by linarith [not_lt.1 h4])]
          module
  · set R₀ := radius ((a x₀).toPlumbing.at' z)
    have hR₀ : 4 < R₀ := four_lt_radius h1
    obtain ⟨N', hN's, hN'o, hxN'⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem
      (hF.isOpen.mem_nhds hF.mem) (hF.eventually_nodeVal (ρ := ρ) h z)) (hF.eventually_radius h1 one_pos))
    have hdm := isScDomain_open (X := X) hN'o
    refine ⟨R₀ / 2 + 2, by linarith, N', hN'o, hxN', fun x hx => (hN's hx).1.1,
      ((isScCyl_zero hdm).sub hdm (isScCyl_centre hC hdm z (T := R₀ / 2 + 2) (by linarith))).congr
        fun x hx => funext fun p => ?_⟩
    rcases le_or_gt p.1 (R₀ / 2 + 2) with hp | hp
    · simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp), zero_smul, sub_zero]
    · have hp0 : 0 < p.1 := by linarith
      obtain ⟨⟨-, b1⟩, b2, b3⟩ := hN's hx
      rw [zero_sub, ← smul_neg, hread x p hp0, b1, capRead, hch p hp0,
        capAtNeck_zero b2 fun _ => by rw [radius_expPolar]; linarith [(abs_lt.1 b3).2]]
      congr 1
      module

include h hβ hL hsm hn hV in
/-- **The sections `η(x)` depend sc-smoothly on `x`** near `x₀`. -/
theorem exists_isScSmooth (h0' : h0 = hC.pos.le) : ∃ (N₁ : Set (X 0)) (r : X 0 → hC.sections 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧
    N₁ ⊆ N ∧ IsScSmooth N₁ r ∧ ∀ x ∈ N₁, IsReadable 𝒟 A ρ (a x) (V x) (γ x) ∧
      hC.sec (r x) = nearSec 𝒟 A ρ (a x) (V x) (γ x) := by
  classical
  have hu := hC.smooth.continuous
  choose T hT1 Nz hNz hxz hsz hz using hF.exists_isScCyl_end (ρ := ρ) h hβ hC h0'
  obtain ⟨N', hN's, hN'o, hxN'⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem
    (hF.isOpen.mem_nhds hF.mem) (hF.eventually_isReadable h hβ hu hL hsm hn hV))
    (Filter.inter_mem (eventually_all.2 fun z => hF.eventually_nodeVal (ρ := ρ) h z)
      (Filter.iInter_mem.2 fun z => (hNz z).mem_nhds (hxz z))))
  have hdm := isScDomain_open (X := X) hN'o
  subst h0'
  obtain ⟨N₁, r, b1, b2, b3, b4, b5⟩ := hC.exists_isScSmooth_of_local (X := X)
    (η := fun x => nearSec 𝒟 A ρ (a x) (V x) (γ x)) hN'o hxN'
    (fun x hx => isContSection_nearSec h (hN's hx).1.2 hu hL)
    (fun x hx => isMatchingSection_nearSec h (hN's hx).1.2 hC.matching)
    (fun y hy => hF.secScAt_nearSec h hβ hu hL hsm hn hV hC.smooth hy)
    (fun z => by
      have k := IsScSmooth.of_subset hdm (fun x hx => (hN's hx).1.1) (hF.smooth_γ z)
      have k2 : IsScSmooth (F := ScBanach.const E) N' fun x => γ x z - A.neckQ z (u z.1) :=
        IsScSmooth.sub hdm k (isScSmooth_const_val hdm (A.neckQ z (u z.1)))
      exact IsScSmooth.congr hdm (fun x hx => ((hN's hx).2.1 z).symm) k2)
    (fun z => ⟨T z, hT1 z, (hz z).restrict hdm fun x hx => mem_iInter.1 (hN's hx).2.2 z⟩)
  exact ⟨N₁, r, b1, b2, fun x hx => (hN's (b3 hx)).1.1, b4, fun x hx => ⟨(hN's (b3 hx)).1.2, b5 x hx⟩⟩

end IsMapFamily

end NearSec

end GWMemoir.General
