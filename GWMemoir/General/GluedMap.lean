import GWMemoir.General.GluedCharts
import GWMemoir.General.MapRegularity

/-!
# The glued map `⊕_a f : S_a → Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §3.1, for an arbitrary
noded Riemann surface with a small disk structure, all nodal pairs at the same time, and an arbitrary
target manifold.

Let `ψ_x`, `x ∈ |D|`, be charts of `Q` onto `E`, the same at the two points of a nodal pair, and
`f : S → Q` a map with `f(D_x)` in the domain of `ψ_x`.  In the memoir `ψ_x = ψ_{u(x)}` and
`f = exp_u(η)`.  On the core the glued map is `f`; on the neck of length `R` at a glued nodal pair
`{x, y}` it is, read in the chart `ψ_x`,

`β(s - R/2) f(s, t) + (1 - β(s - R/2)) f(s - R, t - ϑ)`,

the first term read on `D_x`, the second on `D_y`.  The formula is symmetric in `x` and `y`, so that it
gives a map on the quotient `S_a`.

* `radius`: the coordinate `s` of `z = e^{-2π(s + it)}`; `weight β c z = β(s - R/2)`;
  `weight_partner`: the weights at `x` and at `y` add up to `1`.
* `GlueCharts 𝒟 ψ f`: the conditions on the charts and the map.
* `preGlue`: the formula on `S°`; `preGlue_relAt`: it takes equal values at identified points.
* **`gluedMap`**: the map on `S_a`; `gluedMap_proj`; **`gluedMap_neck`**: the formula in the coordinate
  of a neck; **`gluedMap_core`**: on the core it is `f`; `gluedMap_nodal`: so it is at the remaining
  nodal points.
* `LongNecks c`: the necks have length `R > 2`; `longNecks_toPlumbing`: this holds for the parameters
  `|a| < 1/2` and the exponential gluing profile, where `R > 4`.
* **`mapClass_gluedMap`**: `⊕_a f` is continuous, of class `H^k_loc` off the remaining nodes and of
  class `(k, δ)` there, if `f` is of class `(k, δ)`, `k ≥ 3`.
* `continuous_gluedMap_family`: a continuous family of maps gives a continuous family of glued maps.
* `gluedMap_matching`: it takes equal values at the points of a remaining nodal pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The weight -/

/-- The coordinate `s` of `z = e^{-2π(s + it)}`. -/
def radius (z : ℂ) : ℝ := -Real.log ‖z‖ / (2 * Real.pi)

lemma radius_eq_iff {z : ℂ} (hz : z ≠ 0) {s : ℝ} :
    radius z = s ↔ ‖z‖ = Real.exp (-2 * Real.pi * s) := by
  have hpi := Real.pi_pos
  rw [radius, div_eq_iff (by positivity), ← Real.log_injOn_pos.eq_iff (norm_pos_iff.2 hz)
    (Real.exp_pos _), Real.log_exp]
  constructor <;> intro h <;> linarith

@[simp] lemma radius_expPolar (p : ℝ × ℝ) : radius (expPolar p) = p.1 :=
  (radius_eq_iff (expPolar_ne_zero' p)).2 (norm_expPolar' p)

lemma radius_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : radius (z * w) = radius z + radius w := by
  rw [radius, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hw), radius, radius]
  ring

lemma lt_radius_iff {z : ℂ} (hz : z ≠ 0) {s : ℝ} :
    s < radius z ↔ ‖z‖ < Real.exp (-2 * Real.pi * s) := by
  have hpi := Real.pi_pos
  rw [radius, lt_div_iff₀ (by positivity), ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)]
  constructor <;> intro h <;> linarith

lemma radius_lt_iff {z : ℂ} (hz : z ≠ 0) {s : ℝ} :
    radius z < s ↔ Real.exp (-2 * Real.pi * s) < ‖z‖ := by
  have hpi := Real.pi_pos
  rw [radius, div_lt_iff₀ (by positivity), ← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)]
  constructor <;> intro h <;> linarith

lemma contDiffAt_radius {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ radius z :=
  (((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).neg).div_const _

/-- The weight `β(s - R/2)` at `z = e^{-2π(s + it)}` for the gluing constant `c = e^{-2π(R + iϑ)}`. -/
def weight (β : ℝ → ℝ) (c z : ℂ) : ℝ := β (radius z - radius c / 2)

section Weight

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {c z w : ℂ}

include hβ in
/-- **The weights at the two ends of a neck add up to `1`.** -/
lemma weight_partner (hc : c ≠ 0) (h : z * w = c) : weight β c w = 1 - weight β c z := by
  have hz : z ≠ 0 := fun h0 => hc (by rw [← h, h0, zero_mul])
  have hw : w ≠ 0 := fun h0 => hc (by rw [← h, h0, mul_zero])
  have h1 := hβ.symm (radius z - radius c / 2)
  rw [weight, weight, show radius w - radius c / 2 = -(radius z - radius c / 2) by
    rw [← h, radius_mul hz hw]; ring]
  linarith

include hβ in
lemma weight_eq_one (h : radius z ≤ radius c / 2 - 1) : weight β c z = 1 :=
  hβ.one_of_le _ (by linarith)

include hβ in
lemma weight_mem (c z : ℂ) : weight β c z ∈ Icc (0 : ℝ) 1 := hβ.mem _

include hβ in
lemma contDiffAt_weight (hz : z ≠ 0) : ContDiffAt ℝ ∞ (weight β c) z :=
  hβ.smooth.contDiffAt.comp z ((contDiffAt_radius hz).sub contDiffAt_const)

end Weight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m}

/-- The necks have length `R > 2`. -/
def LongNecks (c : PlumbingPar X) : Prop := ∀ x, c.at' x ≠ 0 → 2 < radius (c.at' x)

/-- For gluing parameters `|a| < 1/2` and the exponential gluing profile `R > 4`. -/
theorem longNecks_toPlumbing (a : GluingPar X) : LongNecks a.toPlumbing := by
  intro x h0
  have h1 : a.at' x ≠ 0 := fun h => h0 ((a.toPlumbing_at_eq_zero).2 h)
  rw [GluingPar.toPlumbing_at_eq a h1, radius_expPolar]
  exact (by norm_num : (2 : ℝ) < 4).trans (Neck.four_lt_glLength h1 (a.norm_lt x))

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X) (c : PlumbingPar X)

/-! ## 2. The formula on `S°` -/

/-- **The conditions for gluing `f`** in the charts `ψ_x` of `Q`: they are smooth, onto `E`, and equal
at the points of a nodal pair; `f` maps `D_x` into the domain of `ψ_x`. -/
structure GlueCharts (ψ : nodalPts X → OpenPartialHomeomorph Q E) (f : X.S → Q) : Prop where
  atlas : ∀ x, ψ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q
  onto : ∀ x, (ψ x).target = univ
  partner : ∀ x, ψ (partner x) = ψ x
  maps : ∀ x, ∀ p ∈ 𝒟.cdisk x 1, f p ∈ (ψ x).source

open Classical in
/-- **The glued map on `S°`.** -/
def preGlue (β : ℝ → ℝ) (ψ : nodalPts X → OpenPartialHomeomorph Q E) (f : X.S → Q) (p : X.S) : Q :=
  if h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 then
    (ψ h.choose).symm (weight β (c.at' h.choose) (𝒟.chart h.choose p) • ψ h.choose (f p) +
      (1 - weight β (c.at' h.choose) (𝒟.chart h.choose p)) •
        ψ h.choose (f (𝒟.trans c h.choose p)))
  else f p

/-- **The glued map** `⊕_a f : S_a → Q`. -/
def gluedMap (β : ℝ → ℝ) (ψ : nodalPts X → OpenPartialHomeomorph Q E) (f : X.S → Q) :
    𝒟.Glued c → Q := (𝒟.plumb c).lift (𝒟.preGlue c β ψ f)

variable {𝒟 c}
variable {ψ : nodalPts X → OpenPartialHomeomorph Q E} {f : X.S → Q} {β : ℝ → ℝ}
  {x y : nodalPts X} {p q : X.S} {k : ℕ} {δ : ℝ}

lemma preGlue_of_mem (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) : 𝒟.preGlue c β ψ f p =
    (ψ x).symm (weight β (c.at' x) (𝒟.chart x p) • ψ x (f p) +
      (1 - weight β (c.at' x) (𝒟.chart x p)) • ψ x (f (𝒟.trans c x p))) := by
  have h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 := ⟨x, h0, hp⟩
  have hx : h.choose = x := eq_of_mem (disk_subset_cdisk _ _ h.choose_spec.2)
    (disk_subset_cdisk _ _ hp)
  rw [preGlue, dif_pos h, hx]

lemma preGlue_of_notMem (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : 𝒟.preGlue c β ψ f p = f p :=
  dif_neg fun ⟨x, h0, hp⟩ => h x h0 hp

/-- The formula is symmetric in the two points of the nodal pair. -/
theorem preGlue_relAt (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (h : 𝒟.RelAt c x p q) :
    𝒟.preGlue c β ψ f p = 𝒟.preGlue c β ψ f q := by
  have h' := h.symm
  rw [preGlue_of_mem h.1 h.2.1, preGlue_of_mem h'.1 h'.2.1, hψ.partner, c.at_partner, ← h.eq_trans,
    ← h'.eq_trans, weight_partner hβ h.1 h.2.2.2, sub_sub_cancel, add_comm]

lemma preGlue_rel (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (p q : X.S)
    (h : (𝒟.plumb c).rel p q) : 𝒟.preGlue c β ψ f p = 𝒟.preGlue c β ψ f q :=
  let ⟨_, h⟩ := h; preGlue_relAt hβ hψ h

/-- Near the end of the neck the formula gives `f`. -/
lemma preGlue_eq_self (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f)
    (h : ∀ x, c.at' x ≠ 0 → p ∈ 𝒟.disk x 1 → radius (𝒟.chart x p) ≤ radius (c.at' x) / 2 - 1) :
    𝒟.preGlue c β ψ f p = f p := by
  by_cases hp : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hp
    rw [preGlue_of_mem h0 hx, weight_eq_one hβ (h x h0 hx), sub_self, zero_smul, add_zero, one_smul]
    exact (ψ x).left_inv (hψ.maps x p (disk_subset_cdisk _ _ hx))
  · exact preGlue_of_notMem fun x h0 hx => hp ⟨x, h0, hx⟩

/-- Off the open discs of the glued nodal points the weights are `1`, in a neighbourhood. -/
lemma eventually_radius_le (hc : LongNecks c) (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) :
    ∀ᶠ p' in 𝓝 p, ∀ x, c.at' x ≠ 0 → p' ∈ 𝒟.disk x 1 →
      radius (𝒟.chart x p') ≤ radius (c.at' x) / 2 - 1 := by
  have hpi := Real.pi_pos
  set r : nodalPts X → ℝ := fun x => Real.exp (-2 * Real.pi * (radius (c.at' x) / 2 - 1)) with hr
  have hr1 : ∀ x, c.at' x ≠ 0 → r x < 1 := fun x h0 => by
    rw [hr, Real.exp_lt_one_iff]
    nlinarith [hc x h0]
  have hev : ∀ x, ∀ᶠ p' in 𝓝 p, c.at' x ≠ 0 → p' ∉ 𝒟.cdisk x (r x) := by
    intro x
    by_cases h0 : c.at' x = 0
    · exact Eventually.of_forall fun _ h' => absurd h0 h'
    · filter_upwards [(isClosed_cdisk x (hr1 x h0).le).isOpen_compl.mem_nhds fun hp =>
        h x h0 (cdisk_subset_disk (hr1 x h0) hp)] with p' hp' _ using hp'
  filter_upwards [eventually_all.2 hev] with p' hp' x h0 hx
  have h1 : r x < ‖𝒟.chart x p'‖ := not_le.1 fun h2 => hp' x h0 ⟨hx.1, h2⟩
  exact ((radius_lt_iff (norm_pos_iff.1 ((Real.exp_pos _).trans h1))).2 h1).le

/-- **Off the open discs of the glued nodal points the formula gives `f`, in a neighbourhood.** -/
lemma preGlue_eventuallyEq (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c)
    (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : 𝒟.preGlue c β ψ f =ᶠ[𝓝 p] f :=
  (eventually_radius_le hc h).mono fun _ hp' => preGlue_eq_self hβ hψ hp'

/-! ## 3. The glued map -/

lemma gluedMap_proj (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (hp : p ∈ 𝒟.dom c) :
    𝒟.gluedMap c β ψ f (𝒟.proj c p) = 𝒟.preGlue c β ψ f p :=
  GluingRel.lift_proj (G := 𝒟.plumb c) (preGlue_rel hβ hψ) hp

/-- **On the core** (and at every point of `S` off the open discs of the glued nodal points) the
glued map is `f`. -/
theorem gluedMap_core (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f)
    (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : 𝒟.gluedMap c β ψ f (𝒟.proj c p) = f p := by
  rw [gluedMap_proj hβ hψ fun x h0 hx => h x h0 (cdisk_subset_disk (c.norm_lt x) hx),
    preGlue_of_notMem h]

/-- **The formula in the coordinate `z` of a neck**, `|c_x| < |z| < 1`. -/
theorem gluedMap_neck (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (h0 : c.at' x ≠ 0) {z : ℂ}
    (h1 : ‖c.at' x‖ < ‖z‖) (h2 : ‖z‖ < 1) : 𝒟.gluedMap c β ψ f (𝒟.neckMap c x z) =
      (ψ x).symm (weight β (c.at' x) z • ψ x (f (𝒟.pt x z)) +
        (1 - weight β (c.at' x) z) • ψ x (f (𝒟.pt (partner x) (c.at' x / z)))) := by
  rw [neckMap_of_lt h1, gluedMap_proj hβ hψ (pt_mem_dom h1 h2.le),
    preGlue_of_mem h0 (pt_mem_disk h2.le h2), trans, chart_pt h2.le]

/-- At a remaining nodal point the value is that of `f`. -/
lemma gluedMap_nodal (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (h0 : c.at' x = 0) :
    𝒟.gluedMap c β ψ f (𝒟.proj c x.1) = f x.1 :=
  gluedMap_core hβ hψ fun y hy h => by
    obtain rfl := eq_of_nodal_mem (disk_subset_cdisk _ _ h)
    exact hy h0

/-- **The matching condition** at the remaining nodal pairs. -/
theorem gluedMap_matching {κ : AlmostComplexStructure E2 X.S} (hκ : 𝒟.AgreesOn κ)
    (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f)
    (hf : ∀ x y, s(x, y) ∈ X.nodes → f x = f y) (z w : 𝒟.Glued c)
    (h : s(z, w) ∈ (𝒟.glueC c κ hκ).nodes) : 𝒟.gluedMap c β ψ f z = 𝒟.gluedMap c β ψ f w := by
  obtain ⟨x, h0, h⟩ := h
  have h0' : c.at' (partner x) = 0 := by rwa [c.at_partner]
  have h1 := hf _ _ (pair_mem x)
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [gluedMap_nodal hβ hψ h0, gluedMap_nodal hβ hψ h0', h1]
  · rw [gluedMap_nodal hβ hψ h0, gluedMap_nodal hβ hψ h0', h1]

/-- **The glued maps of a continuous family** of maps are a continuous family. -/
theorem continuous_gluedMap_family {T : Type*} [TopologicalSpace T] {H : T → X.S → Q}
    (hβ : IsCutoff β) (hψ : ∀ t, 𝒟.GlueCharts ψ (H t)) (hc : LongNecks c)
    (hH : Continuous fun q : T × X.S => H q.1 q.2) :
    Continuous fun q : T × 𝒟.Glued c => 𝒟.gluedMap c β ψ (H q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, ζ⟩ => ?_
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  -- continuity of the formula on `S°`
  have key : ContinuousAt (fun q : T × X.S => 𝒟.preGlue c β ψ (H q.1) q.2) (t, p) := by
    by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := h
      have hr := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
      have hcs : ContinuousAt (fun q : T × X.S => 𝒟.chart x q.2) (t, p) :=
        ((𝒟.chart x).continuousAt hx.1).comp continuousAt_snd
      have hw : ContinuousAt (fun q : T × X.S => weight β (c.at' x) (𝒟.chart x q.2)) (t, p) :=
        ContinuousAt.comp (g := weight β (c.at' x))
          (contDiffAt_weight hβ hr.chart_ne_zero).continuousAt hcs
      have h1 : ContinuousAt (fun q : T × X.S => ψ x (H q.1 q.2)) (t, p) :=
        ContinuousAt.comp (g := ψ x) ((ψ x).continuousAt
          ((hψ t).maps x p (disk_subset_cdisk _ _ hx))) hH.continuousAt
      have h2 : ContinuousAt (fun q : T × X.S => (q.1, 𝒟.trans c x q.2)) (t, p) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (g := 𝒟.trans c x)
          (f := fun q : T × X.S => q.2) (contMDiffAt_trans hr).continuousAt continuousAt_snd)
      have h3 : ContinuousAt (fun q : T × X.S => ψ x (H q.1 (𝒟.trans c x q.2))) (t, p) := by
        refine ContinuousAt.comp (g := ψ x) ((ψ x).continuousAt ?_)
          (ContinuousAt.comp (g := fun q : T × X.S => H q.1 q.2) hH.continuousAt h2)
        rw [← hψ t |>.partner x]
        exact (hψ t).maps _ _ (disk_subset_cdisk _ _ hr.2.2.1)
      refine (ContinuousAt.comp (g := (ψ x).symm) ((ψ x).continuousAt_symm ?_)
        ((hw.smul h1).add (((continuousAt_const (y := (1 : ℝ))).sub hw).smul h3))).congr ?_
      · rw [(hψ t).onto]; trivial
      · filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_disk x 1).mem_nhds hx)]
          with q hq using (preGlue_of_mem h0 hq).symm
    · refine hH.continuousAt.congr ?_
      filter_upwards [continuousAt_snd.eventually
        (eventually_radius_le (𝒟 := 𝒟) hc (p := p) fun x h0 hx => h ⟨x, h0, hx⟩)] with q hq
      exact (preGlue_eq_self hβ (hψ q.1) hq).symm
  have hs : ContinuousAt (fun q : T × 𝒟.Glued c =>
      (q.1, (GluingRel.loc (G := 𝒟.plumb c) hp).symm q.2)) (t, 𝒟.proj c p) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := (GluingRel.loc (G := 𝒟.plumb c) hp).symm)
      (f := fun q : T × 𝒟.Glued c => q.2) (GluingRel.contMDiffAt_loc_symm hp).continuousAt
      continuousAt_snd)
  refine (ContinuousAt.comp (g := fun q : T × X.S => 𝒟.preGlue c β ψ (H q.1) q.2)
    (by simpa only [GluingRel.loc_symm_proj] using key) hs).congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((GluingRel.loc (G := 𝒟.plumb c) hp).open_target.mem_nhds (GluingRel.mem_loc_target hp))]
    with q hq
  have hd := GluingRel.loc_source_subset hp ((GluingRel.loc (G := 𝒟.plumb c) hp).map_target hq)
  have e := gluedMap_proj (c := c) hβ (hψ q.1) hd
  have e' : 𝒟.proj c ((GluingRel.loc (G := 𝒟.plumb c) hp).symm q.2) = q.2 :=
    GluingRel.proj_loc_symm hp hq
  rw [e'] at e
  exact e.symm

/-! ## 4. Local classes on the glued surface -/

section Class

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **`H^k_loc` on `S_a` is `H^k_loc` on `S°`.** -/
theorem hloc_proj_iff {g : 𝒟.Glued c → F} (hp : p ∈ 𝒟.dom c) :
    SobInvHloc k g (𝒟.proj c p) ↔ SobInvHloc k (fun p => g (𝒟.proj c p)) p := by
  obtain ⟨φ₀, hφ₀, hp₀, -⟩ := p1so_exists_holChart X p
  obtain ⟨U, hU, hpU, hUd, hUi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) hp
  set φ := φ₀.restrOpen U hU with hφ
  have hsrc : φ.source = φ₀.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hpφ : p ∈ φ.source := by rw [hsrc]; exact ⟨hp₀, hpU⟩
  have hφh : P1soHolChart X φ := P1soHolChart_restrOpen hφ₀ hU
  have hd : φ.source ⊆ 𝒟.dom c := by rw [hsrc]; exact fun q hq => hUd hq.2
  have hi : InjOn (𝒟.proj c) φ.source := by rw [hsrc]; exact hUi.mono inter_subset_right
  have h1 := pushChart_hol (𝒟 := 𝒟) (c := c) hd hi 𝒟.agreesOn_j (k := X.j) hφh
  have h2 : 𝒟.proj c p ∈ (pushChart φ hd hi).source := by
    rw [pushChart_source]; exact ⟨p, hpφ, rfl⟩
  rw [LocClass.iff_hol h1 h2, LocClass.iff_hol hφh hpφ, pushChart_proj hd hi hpφ]
  rfl

/-- `H^k_loc` is preserved by the transition map `z ↦ c / z`. -/
theorem hloc_trans {g : X.S → F} (h : 𝒟.RelAt c x p q) (hg : SobInvHloc k g q) :
    SobInvHloc k (fun p => g (𝒟.trans c x p)) p := by
  rw [LocClass.iff_hol (𝒟.hol x) h.2.1.1]
  rw [LocClass.iff_hol (𝒟.hol (partner x)) h.2.2.1.1] at hg
  have hz := h.chart_ne_zero
  have h1 : c.at' x / 𝒟.chart x p = 𝒟.chart (partner x) q := by
    rw [← h.2.2.2, mul_div_cancel_left₀ _ hz]
  have h2 := hg.comp (L₁ := sobInv_Lℂ) (ψ := fun z => c.at' x / z) (φ := fun z => c.at' x / z) h1 (by
    filter_upwards [isOpen_ne.mem_nhds hz] with z hz'
    have h3 : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ (fun z : ℂ => c.at' x / z) w := fun w hw => by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul (contDiffAt_id.inv hw)
    exact ⟨h3 z hz', div_div_cancel₀ h.1,
      (h3 _ (div_ne_zero h.1 hz')).differentiableAt (by simp)⟩)
  refine h2.congr ?_
  filter_upwards [(𝒟.chart x).open_target.mem_nhds ((𝒟.chart x).map_source h.2.1.1)] with z hz'
  simp only [comp_apply, trans, (𝒟.chart x).right_inv hz']
  rfl

/-- **The class at a remaining nodal point** is the class at the nodal point of `S`. -/
theorem nodeClass_proj {κ : AlmostComplexStructure E2 X.S} (hκ : 𝒟.AgreesOn κ)
    {g : 𝒟.Glued c → F} (h0 : c.at' x = 0)
    (h : NodeClass k δ (fun p => g (𝒟.proj c p)) x.1) :
    NodeClass (X := 𝒟.glueC c κ hκ) k δ g (𝒟.proj c x.1) := by
  set φ := (𝒟.chart x).restrOpen (𝒟.disk x 1) (isOpen_disk x 1) with hφ
  have hsrc : φ.source = 𝒟.disk x 1 := by
    rw [hφ, OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 fun p hp => hp.1
  have ha : 𝒟.disk x 1 ⊆ 𝒟.away x := (disk_subset_cdisk _ _).trans (cdisk_subset_away x)
  have hd : φ.source ⊆ 𝒟.dom c := by rw [hsrc]; exact fun p hp => (away_spec h0 (ha hp)).1
  have hi : InjOn (𝒟.proj c) φ.source := by rw [hsrc]; exact (injOn_away h0).mono ha
  have hx : x.1 ∈ φ.source := by rw [hsrc]; exact self_mem_disk x one_pos
  have hφh : P1soHolChart X φ := P1soHolChart_restrOpen (𝒟.hol x) _
  have hh := pushChart_hol hd hi hκ (holChart_withJ hφh fun p hp =>
    hκ x p (disk_subset_cdisk _ _ (hsrc ▸ hp)))
  refine ⟨pushChart φ hd hi, hh, by rw [pushChart_source]; exact ⟨_, hx, rfl⟩,
    (pushChart_proj hd hi hx).trans (𝒟.zero x), ?_⟩
  have h1 := h.read hφh hx (𝒟.zero x)
  exact h1

/-- **The class of a function at a point of `S_a`** from the class on `S°`. -/
theorem ptClass_proj {κ : AlmostComplexStructure E2 X.S} (hκ : 𝒟.AgreesOn κ)
    {g : 𝒟.Glued c → F} (hp : p ∈ 𝒟.dom c) (h : PtClass k δ (fun p => g (𝒟.proj c p)) p) :
    PtClass (X := 𝒟.glueC c κ hκ) k δ g (𝒟.proj c p) := by
  constructor
  · intro hn
    refine (hloc_proj_iff hp).2 (h.1 fun hpn => hn ?_)
    exact (mem_nodalPts_glueC hκ).2 ⟨⟨p, hpn⟩, (nodal_mem_dom_iff ⟨p, hpn⟩).1 hp, rfl⟩
  · intro hn
    obtain ⟨y, h0, hy⟩ := (mem_nodalPts_glueC hκ).1 hn
    obtain rfl := (proj_nodal_eq_iff h0 hp).1 hy
    exact nodeClass_proj hκ h0 (h.2 y.2)

end Class

/-! ## 5. The class of the glued map -/

lemma nodal_notMem_disk (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.dom c) (hx : p ∈ 𝒟.disk x 1) :
    p ∉ nodalPts X := fun hpn => by
  obtain rfl : (⟨p, hpn⟩ : nodalPts X) = x := eq_of_nodal_mem (disk_subset_cdisk _ _ hx)
  exact h0 ((nodal_mem_dom_iff _).1 hp)

/-- On the discs of the glued nodal points the formula, read in `ψ_x`, is a sum of functions of class
`H^k_loc`. -/
theorem hloc_preGlue (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (hk : 3 ≤ k)
    (hf : MapClass (E := E) k δ f) (h : 𝒟.RelAt c x p q) :
    𝒟.preGlue c β ψ f p ∈ (ψ x).source ∧
      SobInvHloc k (fun p => ψ x (𝒟.preGlue c β ψ f p)) p ∧
        ContinuousAt (𝒟.preGlue c β ψ f) p := by
  have hread : ∀ {y p q}, 𝒟.RelAt c y p q → SobInvHloc k (fun p => ψ y (f p)) p := fun {y p q} h =>
    (hf.read hk (hψ.atlas y) (hψ.maps y p (disk_subset_cdisk _ _ h.2.1))).1
      (nodal_notMem_disk h.1 h.mem_dom h.2.1)
  have hw : ∀ᶠ p' in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞
      (fun p' => weight β (c.at' x) (𝒟.chart x p')) p' := by
    filter_upwards [eventually_relAt_trans h] with p' h'
    exact (contDiffAt_weight hβ h'.chart_ne_zero).contMDiffAt.comp p' (contMDiffAt_chart h'.2.1.1)
  have hwS : SobInvHloc k (fun p' => weight β (c.at' x) (𝒟.chart x p')) p :=
    LocClass.of_smooth hk hw
  have hsmul : ∀ {ρ : X.S → ℝ} {v : X.S → E}, SobInvHloc k ρ p → SobInvHloc k v p →
      SobInvHloc k (fun p => ρ p • v p) p := fun h1 h2 =>
    LocClass.comp hk (LocClass.pair h1 h2) (T := fun q : ℝ × E => q.1 • q.2)
      (Eventually.of_forall fun _ => (contDiff_fst.smul contDiff_snd).contDiffAt)
  have h2 : SobInvHloc k (fun p => ψ x (f (𝒟.trans c x p))) p :=
    hloc_trans (g := fun q => ψ x (f q)) h (by have := hread h.symm; rwa [hψ.partner] at this)
  have hsum := LocClass.add (hsmul hwS (hread h))
    (hsmul (LocClass.comp hk hwS (T := fun r => 1 - r)
      (Eventually.of_forall fun _ => (contDiff_const.sub contDiff_id).contDiffAt)) h2)
  have hev : (fun p => (ψ x).symm (weight β (c.at' x) (𝒟.chart x p) • ψ x (f p) +
      (1 - weight β (c.at' x) (𝒟.chart x p)) • ψ x (f (𝒟.trans c x p)))) =ᶠ[𝓝 p]
        𝒟.preGlue c β ψ f := by
    filter_upwards [(isOpen_disk x 1).mem_nhds h.2.1] with p' hp'
    exact (preGlue_of_mem h.1 hp').symm
  have ht : ∀ v : E, v ∈ (ψ x).target := fun v => by rw [hψ.onto]; trivial
  refine ⟨?_, LocClass.congr hsum ?_, ?_⟩
  · rw [← hev.self_of_nhds]; exact (ψ x).map_target (ht _)
  · filter_upwards [hev] with p' hp'
    rw [← hp', (ψ x).right_inv (ht _)]
  · exact (ContinuousAt.comp (g := (ψ x).symm) ((ψ x).continuousAt_symm (ht _))
      hsum.continuousAt).congr hev

/-- **The regularity of the glued map**: if `f` is of class `(k, δ)`, `k ≥ 3`, then `⊕_a f` is
continuous, of class `H^k_loc` off the remaining nodal points and of class `(k, δ)` at them. -/
theorem mapClass_gluedMap {κ : AlmostComplexStructure E2 X.S} (hκ : 𝒟.AgreesOn κ)
    (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c) (hk : 3 ≤ k)
    (hf : MapClass (E := E) k δ f) :
    MapClass (E := E) (X := 𝒟.glueC c κ hκ) k δ (𝒟.gluedMap c β ψ f) := by
  have hlift : ∀ {p}, p ∈ 𝒟.dom c →
      (fun p => 𝒟.gluedMap c β ψ f (𝒟.proj c p)) =ᶠ[𝓝 p] 𝒟.preGlue c β ψ f := fun hp => by
    filter_upwards [isOpen_dom.mem_nhds hp] with q hq using gluedMap_proj hβ hψ hq
  have key : ∀ p ∈ 𝒟.dom c, ContinuousAt (𝒟.preGlue c β ψ f) p ∧
      ∃ ψ' : OpenPartialHomeomorph Q E, ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
        𝒟.preGlue c β ψ f p ∈ ψ'.source ∧ PtClass k δ (fun p => ψ' (𝒟.preGlue c β ψ f p)) p := by
    intro p hp
    by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := h
      have hr := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
      obtain ⟨h1, h2, h3⟩ := hloc_preGlue hβ hψ hk hf hr
      exact ⟨h3, ψ x, hψ.atlas x, h1, fun _ => h2, fun hn => absurd hn (nodal_notMem_disk h0 hp hx)⟩
    · have he := preGlue_eventuallyEq hβ hψ hc (p := p) fun x h0 hx => h ⟨x, h0, hx⟩
      obtain ⟨ψ', h1, h2, h3⟩ := hf.cls p
      refine ⟨hf.continuous.continuousAt.congr he.symm, ψ', h1, by rwa [he.self_of_nhds],
        h3.congr ?_⟩
      filter_upwards [he] with q hq
      rw [hq]
  refine ⟨continuous_iff_continuousAt.2 fun ζ => ?_, fun ζ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
    exact GluingRel.continuousAt_lift (G := 𝒟.plumb c) (preGlue_rel hβ hψ) hp (key p hp).1
  · obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
    obtain ⟨ψ', h1, h2, h3⟩ := (key p hp).2
    refine ⟨ψ', h1, ?_, ptClass_proj hκ hp (h3.congr ?_)⟩
    · change 𝒟.gluedMap c β ψ f (𝒟.proj c p) ∈ _
      rwa [gluedMap_proj hβ hψ hp]
    · filter_upwards [hlift hp] with q hq
      rw [hq]

end SmallDiskStructure

end GWMemoir.General
