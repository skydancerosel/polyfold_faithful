import GWMemoir.General.LocalGluing
import GWMemoir.General.DiskStructure

/-!
# The glued noded Riemann surface `(S_a, k_a, M_a, D_a)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 13–15, for an
arbitrary noded Riemann surface `X = (S, j, M, D)`, a small disk structure `𝒟` and all nodal pairs
at the same time.

For plumbing parameters `c : D → ℂ`, `|c| < 1` (`PlumbingPar X`), put
`S° = S \ ⋃ {|z_x| ≤ |c_x|}`, the union over the nodal points `x` with `c_x ≠ 0`, and identify
`p ∈ D_x`, `q ∈ D_y` in `S°`, for a nodal pair `{x, y}` with `c_{x,y} ≠ 0`, when
`z_x(p) z_y(q) = c_{x,y}`.  This is the memoir's identification of the annuli in polar coordinates
(`gluing_rule_iff`).

## Main results

* `SmallDiskStructure.plumb 𝒟 c : GluingRel E2 X.S`: this relation, so that `𝒟.Glued c`, the glued
  surface `S_a`, is a Hausdorff smooth surface with the local diffeomorphism
  `𝒟.proj c : S° → S_a` (`GWMemoir.General.LocalGluing`).
* `CompactSpace (𝒟.Glued c)`; `isPreconnected_annulus`.
* `AgreesOn 𝒟 k`: the condition `k = j` on `|D|` for an almost complex structure `k` on `S`;
  `invariant_plumb`: such a `k` descends to `S_a`.
* `proj_holo`: the projection is holomorphic.
* **`SmallDiskStructure.glueC 𝒟 c k hk : NodalSurface m`**: `(S_a, k_a, M_a, D_a)` for plumbing
  parameters `c`, with `M_a` the images of the marked points and `D_a` the nodal pairs with
  `c_{x,y} = 0`; in particular it is connected after identifying nodal pairs.
* **`SmallDiskStructure.glue 𝒟 a k hk`**: the same for the gluing parameters `a`, `|a| < 1/2`, and
  the exponential gluing profile.
* **`SmallDiskStructure.glueZeroIso`**: at `a = 0` the glued surface is isomorphic to
  `(S, k, M, D)`.
* `isOpen_dom_family`: the set `{(c, p) | p ∈ S°_c, p not a nodal point}` is open.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X) (c : PlumbingPar X)

/-! ## 1. The gluing relation -/

/-- `S°`: the complement of the closed discs `{|z_x| ≤ |c_x|}` at the nodal points with
`c_x ≠ 0`. -/
def dom : Set X.S := {p | ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.cdisk x ‖c.at' x‖}

/-- `p ∈ D_x` and `q ∈ D_y` are identified: `y` is the partner of `x`, `c_x ≠ 0` and
`z_x(p) z_y(q) = c_x`. -/
def RelAt (x : nodalPts X) (p q : X.S) : Prop :=
  c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 ∧ q ∈ 𝒟.disk (partner x) 1 ∧
    𝒟.chart x p * 𝒟.chart (partner x) q = c.at' x

/-- The identification of the annulus at `x` with the annulus at its partner, `z ↦ c / z`. -/
def trans (x : nodalPts X) (p : X.S) : X.S := 𝒟.pt (partner x) (c.at' x / 𝒟.chart x p)

variable {𝒟 c}
variable {x y : nodalPts X} {p q : X.S}

lemma isOpen_dom : IsOpen (𝒟.dom c) := by
  have : 𝒟.dom c = ⋂ x, {p | c.at' x ≠ 0 → p ∉ 𝒟.cdisk x ‖c.at' x‖} := by
    ext p; simp [dom]
  rw [this]
  refine isOpen_iInter_of_finite fun x => ?_
  by_cases h : c.at' x = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact (isClosed_cdisk x (c.norm_lt x).le).isOpen_compl

/-- A point of a disc `D_x` lies in `S°` iff `c_x = 0` or `|c_x| < |z_x|`. -/
lemma mem_dom_iff (hp : p ∈ 𝒟.cdisk x 1) :
    p ∈ 𝒟.dom c ↔ (c.at' x ≠ 0 → ‖c.at' x‖ < ‖𝒟.chart x p‖) := by
  constructor
  · intro h h0
    by_contra h1
    exact h x h0 ⟨hp.1, not_lt.1 h1⟩
  · intro h y h0 hy
    obtain rfl := eq_of_mem hp (cdisk_mono (c.norm_lt y).le hy)
    exact absurd (h h0) (not_lt.2 hy.2)

/-- A point outside of the discs lies in `S°`. -/
lemma mem_dom_of_not_mem (h : ∀ x, p ∉ 𝒟.disk x 1) : p ∈ 𝒟.dom c := fun x _ hp =>
  h x (cdisk_subset_disk (c.norm_lt x) hp)

lemma marked_mem_dom (i : Fin m) : X.marked i ∈ 𝒟.dom c :=
  mem_dom_of_not_mem fun x h => marked_not_mem x i (disk_subset_cdisk x 1 h)

/-- A nodal point lies in `S°` iff its gluing parameter is `0`. -/
lemma nodal_mem_dom_iff (x : nodalPts X) : x.1 ∈ 𝒟.dom c ↔ c.at' x = 0 := by
  rw [mem_dom_iff (self_mem_cdisk x zero_le_one), 𝒟.zero, norm_zero]
  constructor
  · intro h; by_contra h0; exact absurd (h h0) (not_lt.2 (norm_nonneg _))
  · intro h h0; exact absurd h h0

namespace RelAt

lemma symm (h : 𝒟.RelAt c x p q) : 𝒟.RelAt c (partner x) q p := by
  refine ⟨by rw [c.at_partner]; exact h.1, h.2.2.1, by rw [partner_partner]; exact h.2.1, ?_⟩
  rw [partner_partner, c.at_partner, mul_comm]; exact h.2.2.2

lemma chart_ne_zero (h : 𝒟.RelAt c x p q) : 𝒟.chart x p ≠ 0 := fun h0 => by
  have := h.2.2.2; rw [h0, zero_mul] at this; exact h.1 this.symm

lemma lt_norm (h : 𝒟.RelAt c x p q) : ‖c.at' x‖ < ‖𝒟.chart x p‖ := by
  rw [← h.2.2.2, norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.2 h.chart_ne_zero) h.2.2.1.2

lemma mem_dom (h : 𝒟.RelAt c x p q) : p ∈ 𝒟.dom c :=
  (mem_dom_iff (disk_subset_cdisk x 1 h.2.1)).2 fun _ => h.lt_norm

lemma eq_trans (h : 𝒟.RelAt c x p q) : q = 𝒟.trans c x p := by
  rw [trans, ← h.2.2.2, mul_div_cancel_left₀ _ h.chart_ne_zero, pt_chart h.2.2.1.1]

end RelAt

/-- The transition map identifies the points of the annulus `|c_x| < |z_x| < 1`. -/
lemma relAt_trans (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) (hc : ‖c.at' x‖ < ‖𝒟.chart x p‖) :
    𝒟.RelAt c x p (𝒟.trans c x p) := by
  have h1 : 0 < ‖𝒟.chart x p‖ := (norm_nonneg _).trans_lt hc
  have h2 : ‖c.at' x / 𝒟.chart x p‖ < 1 := by rw [norm_div, div_lt_one h1]; exact hc
  refine ⟨h0, hp, pt_mem_disk h2.le h2, ?_⟩
  rw [trans, chart_pt h2.le, mul_div_cancel₀ _ (norm_pos_iff.1 h1)]

lemma contMDiffAt_trans (h : 𝒟.RelAt c x p q) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (𝒟.trans c x) p := by
  have h1 : ‖c.at' x / 𝒟.chart x p‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ h.lt_norm.le (norm_nonneg _)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => c.at' x / z) (𝒟.chart x p) := by
    have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => c.at' x / z) (𝒟.chart x p) := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul (contDiffAt_id.inv h.chart_ne_zero)
    exact h3.contMDiffAt
  exact ((contMDiffAt_pt h1).comp _ h2).comp p (contMDiffAt_chart h.2.1.1)

lemma eventually_relAt_trans (h : 𝒟.RelAt c x p q) :
    ∀ᶠ p' in 𝓝 p, 𝒟.RelAt c x p' (𝒟.trans c x p') := by
  have h1 : ContinuousAt (fun p' => ‖𝒟.chart x p'‖) p :=
    ((𝒟.chart x).continuousAt h.2.1.1).norm
  filter_upwards [(isOpen_disk x 1).mem_nhds h.2.1, h1.eventually (lt_mem_nhds h.lt_norm)]
    with p' h2 h3 using relAt_trans h.1 h2 h3

/-- The relation at `x` is closed in `S° × S°`. -/
lemma relAt_closed (hp : p ∈ 𝒟.dom c) (hq : q ∈ 𝒟.dom c) (x : nodalPts X)
    (h : ∃ᶠ z in 𝓝 (p, q), 𝒟.RelAt c x z.1 z.2) : 𝒟.RelAt c x p q := by
  set K : Set (ℂ × ℂ) := (closedBall 0 1 ×ˢ closedBall 0 1) ∩ {z | z.1 * z.2 = c.at' x} with hK
  have hKc : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  have hC : IsClosed ((fun z : ℂ × ℂ => (𝒟.pt x z.1, 𝒟.pt (partner x) z.2)) '' K) := by
    refine (hKc.image_of_continuousOn ?_).isClosed
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuousOn_pt x).comp continuousOn_fst fun z hz => hz.1.1
    · exact (continuousOn_pt (partner x)).comp continuousOn_snd fun z hz => hz.1.2
  have hsub : ∀ z : X.S × X.S, 𝒟.RelAt c x z.1 z.2 →
      z ∈ (fun z : ℂ × ℂ => (𝒟.pt x z.1, 𝒟.pt (partner x) z.2)) '' K := fun z hz =>
    ⟨(𝒟.chart x z.1, 𝒟.chart (partner x) z.2),
      ⟨⟨by simpa using hz.2.1.2.le, by simpa using hz.2.2.1.2.le⟩, hz.2.2.2⟩,
      Prod.ext (pt_chart hz.2.1.1) (pt_chart hz.2.2.1.1)⟩
  obtain ⟨⟨z, w⟩, ⟨⟨hz, hw⟩, hzw⟩, hpq⟩ := hC.mem_of_frequently_of_tendsto (h.mono hsub) tendsto_id
  obtain ⟨_, h0⟩ := h.exists
  have h0 := h0.1
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  have hzw' : z * w = c.at' x := hzw
  obtain ⟨rfl, rfl⟩ : 𝒟.pt x z = p ∧ 𝒟.pt (partner x) w = q := Prod.ext_iff.1 hpq
  have h1 := (mem_dom_iff (pt_mem_cdisk hz' hz')).1 hp h0
  have h2 := (mem_dom_iff (pt_mem_cdisk hw' hw')).1 hq (by rwa [c.at_partner])
  rw [chart_pt hz', ← hzw', norm_mul] at h1
  rw [chart_pt hw', c.at_partner, ← hzw', norm_mul] at h2
  have h3 : ‖z‖ < 1 := by
    by_contra h; nlinarith [norm_nonneg w, le_antisymm hz' (not_lt.1 h)]
  have h4 : ‖w‖ < 1 := by
    by_contra h; nlinarith [norm_nonneg z, le_antisymm hw' (not_lt.1 h)]
  exact ⟨h0, pt_mem_disk hz' h3, pt_mem_disk hw' h4, by rw [chart_pt hz', chart_pt hw', hzw']⟩

lemma dom_nonempty : (𝒟.dom c).Nonempty := by
  obtain ⟨p⟩ : Nonempty X.S := by
    obtain ⟨x⟩ := X.connected.toNonempty
    exact ⟨Quot.out x⟩
  by_cases h : p ∈ 𝒟.dom c
  · exact ⟨p, h⟩
  · simp only [dom, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, h0, -⟩ := h
    refine ⟨𝒟.pt x 1, (mem_dom_iff (pt_mem_cdisk (by simp) (by simp))).2 fun _ => ?_⟩
    rw [chart_pt (by simp), norm_one]; exact c.norm_lt x

variable (𝒟 c) in
/-- **The gluing relation** of a small disk structure and plumbing parameters `c`. -/
def plumb : GluingRel E2 X.S where
  dom := 𝒟.dom c
  isOpen_dom := isOpen_dom
  nonempty_dom := dom_nonempty
  rel p q := ∃ x, 𝒟.RelAt c x p q
  mem_dom := fun ⟨_, h⟩ => h.mem_dom
  symm := fun ⟨x, h⟩ => ⟨partner x, h.symm⟩
  irrefl p := fun ⟨x, h⟩ =>
    partner_ne x (eq_of_mem (disk_subset_cdisk _ _ h.2.2.1) (disk_subset_cdisk _ _ h.2.1))
  unique := by
    rintro p q r ⟨x, h⟩ ⟨y, h'⟩
    obtain rfl : partner x = y :=
      eq_of_mem (disk_subset_cdisk _ _ h.2.2.1) (disk_subset_cdisk _ _ h'.2.1)
    rw [h.symm.eq_trans, h'.eq_trans]
  closed p hp q hq h := by
    by_contra hn
    push Not at hn
    refine h ?_
    have : ∀ᶠ z in 𝓝 (p, q), ∀ x, ¬ 𝒟.RelAt c x z.1 z.2 :=
      eventually_all.2 fun x => not_frequently.1 fun h => hn x (relAt_closed hp hq x h)
    filter_upwards [this] with z hz
    exact fun ⟨x, hx⟩ => hz x hx
  deck := fun ⟨x, h⟩ => ⟨𝒟.trans c x, contMDiffAt_trans h, h.eq_trans.symm,
    (eventually_relAt_trans h).mono fun _ h => ⟨x, h⟩⟩

variable (𝒟 c) in
/-- **The glued surface** `S_a`. -/
abbrev Glued : Type := (𝒟.plumb c).Space

variable (𝒟 c) in
/-- **The projection** `S° → S_a`, as a map on `S`. -/
abbrev proj : X.S → 𝒟.Glued c := (𝒟.plumb c).proj

lemma plumb_dom : (𝒟.plumb c).dom = 𝒟.dom c := rfl

lemma plumb_rel : (𝒟.plumb c).rel p q ↔ ∃ x, 𝒟.RelAt c x p q := Iff.rfl

lemma proj_eq_iff (hp : p ∈ 𝒟.dom c) (hq : q ∈ 𝒟.dom c) :
    𝒟.proj c p = 𝒟.proj c q ↔ p = q ∨ ∃ x, 𝒟.RelAt c x p q :=
  GluingRel.proj_eq_iff (G := 𝒟.plumb c) hp hq

lemma RelAt.proj_eq (h : 𝒟.RelAt c x p q) : 𝒟.proj c p = 𝒟.proj c q :=
  GluingRel.proj_eq_of_rel (G := 𝒟.plumb c) ⟨x, h⟩

/-- **The glued surfaces form a family**: the set of the pairs `(c, p)` with `p ∈ S°_c` not a nodal
point (that is, `|c_x| < |z_x(p)|` for every `x` with `p ∈ D_x`) is open.  At a nodal point `x` and
`c_x = 0` this cannot hold for the condition `p ∈ S°_c` alone, since `x ∉ S°_c` for `c_x ≠ 0`. -/
theorem isOpen_dom_family :
    IsOpen {z : PlumbingPar X × X.S | z.2 ∈ 𝒟.dom z.1 ∧ z.2 ∉ nodalPts X} := by
  have : {z : PlumbingPar X × X.S | z.2 ∈ 𝒟.dom z.1 ∧ z.2 ∉ nodalPts X} =
      ⋂ x, {z | z.2 ∈ 𝒟.cdisk x 1 ∧ ‖𝒟.chart x z.2‖ ≤ ‖z.1.at' x‖}ᶜ := by
    ext ⟨c, p⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩ x ⟨h3, h4⟩
      by_cases h0 : c.at' x = 0
      · rw [h0, norm_zero, norm_le_zero_iff, ← 𝒟.zero x] at h4
        exact h2 (chart_injOn x h3.1 (𝒟.mem x) h4 ▸ x.2)
      · exact h1 x h0 ⟨h3.1, h4⟩
    · intro h
      refine ⟨fun x _ hx => h x ⟨cdisk_mono (c.norm_lt x).le hx, hx.2⟩, fun hp => ?_⟩
      refine h ⟨p, hp⟩ ⟨self_mem_cdisk ⟨p, hp⟩ zero_le_one, ?_⟩
      rw [𝒟.zero ⟨p, hp⟩, norm_zero]; exact norm_nonneg _
  rw [this]
  refine isOpen_iInter_of_finite fun x => isOpen_compl_iff.2 ?_
  refine IsClosed.isClosed_le (s := {z : PlumbingPar X × X.S | z.2 ∈ 𝒟.cdisk x 1})
    ((isClosed_cdisk x le_rfl).preimage continuous_snd) ?_ ?_
  · exact ((𝒟.chart x).continuousOn.comp continuousOn_snd fun z hz => hz.1).norm
  · exact ((PlumbingPar.continuous_at' x).comp continuous_fst).norm.continuousOn

/-- A point of `S°_c` which is not nodal stays in `S°` for nearby parameters. -/
lemma eventually_mem_dom (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) :
    ∀ᶠ z in 𝓝 (c, p), z.2 ∈ 𝒟.dom z.1 := by
  filter_upwards [isOpen_dom_family.mem_nhds (x := (c, p)) ⟨hp, hn⟩] with z hz using hz.1

/-! ## 2. Compactness -/

/-- **The glued surface is compact.** -/
instance : CompactSpace (𝒟.Glued c) := by
  set K : Set X.S := {p | ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x √‖c.at' x‖} with hK
  have hKc : IsClosed K := by
    have : K = ⋂ x, {p | c.at' x ≠ 0 → p ∉ 𝒟.disk x √‖c.at' x‖} := by ext p; simp [hK]
    rw [this]
    refine isClosed_iInter fun x => ?_
    by_cases h : c.at' x = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact (isOpen_disk x _).isClosed_compl
  have hlt : ∀ x, c.at' x ≠ 0 → ‖c.at' x‖ < √‖c.at' x‖ := fun x h => by
    have h1 := norm_pos_iff.2 h
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [c.norm_lt x]
  have hsq : ∀ x, √‖c.at' x‖ ≤ 1 := fun x => Real.sqrt_le_one.2 (c.norm_lt x).le
  refine GluingRel.compactSpace_of (G := 𝒟.plumb c) (K := K) hKc.isCompact
    (fun p hp x h0 hx => hp x h0 (cdisk_subset_disk (hlt x h0) hx)) fun p hp => ?_
  by_cases h : p ∈ K
  · exact ⟨p, h, rfl⟩
  · simp only [hK, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, h0, hx⟩ := h
    have hx1 : p ∈ 𝒟.disk x 1 := disk_mono (hsq x) hx
    have hr := relAt_trans h0 hx1 ((mem_dom_iff (disk_subset_cdisk x 1 hx1)).1 hp h0)
    refine ⟨_, fun y hy0 hy => ?_, hr.proj_eq.symm⟩
    obtain rfl : partner x = y := eq_of_mem (disk_subset_cdisk _ _ hr.2.2.1)
      (disk_subset_cdisk _ _ (disk_mono (hsq y) hy))
    have h1 := hx.2
    have h2 := hy.2
    rw [c.at_partner] at h2
    have h3 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) (𝒟.trans c x p)‖ = ‖c.at' x‖ := by
      rw [← norm_mul, hr.2.2.2]
    have h4 := Real.mul_self_sqrt (norm_nonneg (c.at' x))
    have h5 := norm_pos_iff.2 hr.chart_ne_zero
    have h6 := norm_pos_iff.2 hr.symm.chart_ne_zero
    nlinarith

/-! ## 3. The annuli -/

/-- The annulus `r < |z| < 1`, `r > 0`, is connected. -/
lemma isPreconnected_annulus {r : ℝ} (hr : 0 < r) : IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have h : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} =
      expPolar '' (Ioo 0 (-Real.log r / (2 * Real.pi)) ×ˢ univ) := by
    have hpi := Real.pi_pos
    have key : ∀ s : ℝ, r < Real.exp (-2 * Real.pi * s) ↔ s < -Real.log r / (2 * Real.pi) := by
      intro s
      rw [← Real.log_lt_iff_lt_exp hr, lt_div_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rfl⟩ := exists_expPolar (norm_pos_iff.1 (hr.trans h1))
      rw [norm_expPolar'] at h1 h2
      refine ⟨p, ⟨⟨?_, (key _).1 h1⟩, trivial⟩, rfl⟩
      rw [Real.exp_lt_one_iff] at h2; nlinarith
    · rintro ⟨p, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      refine ⟨by rw [norm_expPolar']; exact (key _).2 h2, ?_⟩
      rw [norm_expPolar', Real.exp_lt_one_iff]; nlinarith
  rw [h]
  exact ((convex_Ioo _ _).prod convex_univ).isPreconnected.image _ continuous_expPolar.continuousOn

/-- `S° ∩ {|z_x| < 1}` is connected when `c_x ≠ 0`. -/
lemma isPreconnected_dom_inter (h0 : c.at' x ≠ 0) : IsPreconnected (𝒟.dom c ∩ 𝒟.disk x 1) := by
  have : 𝒟.dom c ∩ 𝒟.disk x 1 = 𝒟.pt x '' {z : ℂ | ‖c.at' x‖ < ‖z‖ ∧ ‖z‖ < 1} := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨𝒟.chart x p, ⟨(mem_dom_iff (disk_subset_cdisk x 1 h2)).1 h1 h0, h2.2⟩, pt_chart h2.1⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      have h3 := pt_mem_disk (𝒟 := 𝒟) (x := x) h2.le h2
      exact ⟨(mem_dom_iff (disk_subset_cdisk x 1 h3)).2 fun _ => by rwa [chart_pt h2.le], h3⟩
  rw [this]
  exact isPreconnected_image_pt (isPreconnected_annulus (norm_pos_iff.2 h0))
    fun z hz => by simpa using hz.2.le

/-- A pair of identified points in the annuli of a glued nodal pair. -/
lemma exists_relAt (h0 : c.at' x ≠ 0) : ∃ p q, 𝒟.RelAt c x p q := by
  have h1 := norm_pos_iff.2 h0
  obtain ⟨r, h2, h3⟩ := exists_between (c.norm_lt x)
  have h4 : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (h1.trans h2).le]
  exact ⟨_, _, relAt_trans h0 (pt_mem_disk (z := (r : ℂ)) (by rw [h4]; exact h3.le)
    (by rw [h4]; exact h3)) (by rw [chart_pt (by rw [h4]; exact h3.le), h4]; exact h2)⟩

/-! ## 4. The almost complex structure -/

variable (𝒟) in
/-- The condition `k = j` on `|D|` (p. 14) for an almost complex structure `k` on `S`. -/
def AgreesOn (k : AlmostComplexStructure E2 X.S) : Prop := ∀ x, ∀ p ∈ 𝒟.cdisk x 1, k.J p = X.j.J p

lemma agreesOn_j : 𝒟.AgreesOn X.j := fun _ _ _ => rfl

/-- The transition maps `z ↦ c / z` are holomorphic. -/
lemma trans_holo (h : 𝒟.RelAt c x p q) (v : E2) :
    (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans c x) p (X.j.J p v)) =
      X.j.J q (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans c x) p v) := by
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans c x) p
  have hq : 𝒟.trans c x p = q := h.eq_trans.symm
  have hz := h.chart_ne_zero
  have key : ∀ w, X.areaMD (𝒟.chart (partner x)) q (T w) =
      -(c.at' x) / (𝒟.chart x p) ^ 2 * X.areaMD (𝒟.chart x) p w := fun w => by
    have a0 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.chart (partner x)) (𝒟.trans c x p) := by
      rw [hq]; exact (contMDiffAt_chart h.2.2.1.1).mdifferentiableAt (by simp)
    have a1 := mfderiv_comp p a0 ((contMDiffAt_trans h).mdifferentiableAt (by simp))
    have d1 : HasDerivAt (fun z : ℂ => c.at' x / z) (-(c.at' x) / (𝒟.chart x p) ^ 2)
        (𝒟.chart x p) := by
      have := ((hasDerivAt_id (𝒟.chart x p)).inv hz).const_mul (c.at' x)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      · simp only [id_eq]; ring
      · exact div_eq_mul_inv _ _
    have d2 : HasFDerivAt (fun z : ℂ => c.at' x / z) _ (𝒟.chart x p) :=
      d1.hasFDerivAt.restrictScalars ℝ
    have a2 := d2.hasMFDerivAt.comp p
      ((contMDiffAt_chart h.2.1.1).mdifferentiableAt (by simp)).hasMFDerivAt
    have a3 : (𝒟.chart (partner x) ∘ 𝒟.trans c x) =ᶠ[𝓝 p]
        ((fun z : ℂ => c.at' x / z) ∘ 𝒟.chart x) := by
      filter_upwards [eventually_relAt_trans h] with r hr
      rw [comp_apply, comp_apply, eq_div_iff hr.chart_ne_zero, mul_comm]
      exact hr.2.2.2
    rw [a3.mfderiv_eq, a2.mfderiv, hq] at a1
    have := congrArg (fun L => L w) a1
    refine this.symm.trans ?_
    let L : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.toSpanSingleton ℂ (-(c.at' x) / (𝒟.chart x p) ^ 2)).restrictScalars ℝ
    change L (X.areaMD (𝒟.chart x) p w) = _
    change X.areaMD (𝒟.chart x) p w • (-(c.at' x) / (𝒟.chart x p) ^ 2) = _
    rw [smul_eq_mul, mul_comm]
  refine areaMD_injective (𝒟.hol (partner x)) h.2.2.1.1 ?_
  change X.areaMD (𝒟.chart (partner x)) q (T (X.j.J p v)) =
    X.areaMD (𝒟.chart (partner x)) q (X.j.J q (T v))
  rw [(𝒟.hol (partner x)).holo q h.2.2.1.1, key, key, (𝒟.hol x).holo p h.2.1.1]
  ring

/-- An almost complex structure with `k = j` on `|D|` is invariant under the identifications. -/
theorem invariant_plumb {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) :
    (𝒟.plumb c).Invariant k := by
  rintro p q ⟨x, h⟩
  refine ⟨𝒟.trans c x, contMDiffAt_trans h, h.eq_trans.symm,
    (eventually_relAt_trans h).mono fun _ h => ⟨x, h⟩, fun v => ?_⟩
  rw [hk x p (disk_subset_cdisk _ _ h.2.1), hk _ q (disk_subset_cdisk _ _ h.2.2.1)]
  exact trans_holo h v

/-- **The almost complex structure `k_a`** on the glued surface. -/
def gluedJ {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) :
    AlmostComplexStructure E2 (𝒟.Glued c) := (𝒟.plumb c).descend k (invariant_plumb hk)

/-- **The projection `S° → S_a` is holomorphic** from `k` to `k_a`. -/
theorem proj_holo {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (hp : p ∈ 𝒟.dom c)
    (v : E2) : (𝒟.plumb c).dproj p (k.J p v) =
      (gluedJ hk).J (𝒟.proj c p) ((𝒟.plumb c).dproj p v) :=
  (GluingRel.descend_proj (invariant_plumb hk) hp v).symm

/-! ## 5. Marked points and nodal pairs -/

lemma not_relAt_marked (i : Fin m) : ¬ 𝒟.RelAt c x (X.marked i) q := fun h =>
  marked_not_mem x i (disk_subset_cdisk _ _ h.2.1)

/-- An unglued nodal point is not identified with any other point. -/
lemma not_relAt_nodal (hy : c.at' y = 0) : ¬ 𝒟.RelAt c x y.1 q := fun h => by
  obtain rfl := eq_of_nodal_mem (disk_subset_cdisk _ _ h.2.1)
  exact h.1 hy

lemma proj_nodal_eq_iff (hy : c.at' y = 0) (hp : p ∈ 𝒟.dom c) :
    𝒟.proj c y.1 = 𝒟.proj c p ↔ y.1 = p := by
  rw [proj_eq_iff ((nodal_mem_dom_iff y).2 hy) hp, or_iff_left]
  rintro ⟨x, h⟩; exact not_relAt_nodal hy h

/-- The marked points `M_a`. -/
def gluedMarked : Fin m ↪ 𝒟.Glued c where
  toFun i := 𝒟.proj c (X.marked i)
  inj' i i' h := by
    rcases (proj_eq_iff (marked_mem_dom i) (marked_mem_dom i')).1 h with h | ⟨x, h⟩
    · exact X.marked.injective h
    · exact absurd h (not_relAt_marked i)

variable (𝒟 c) in
/-- The nodal pairs `D_a`: the images of the pairs with parameter `0`. -/
def gluedNodes : Set (Sym2 (𝒟.Glued c)) :=
  {e | ∃ x : nodalPts X, c.at' x = 0 ∧ e = s(𝒟.proj c x.1, 𝒟.proj c (partner x).1)}

lemma gluedNodes_finite : (𝒟.gluedNodes c).Finite := by
  refine (Set.finite_range fun x : nodalPts X =>
    s(𝒟.proj c x.1, 𝒟.proj c (partner x).1)).subset ?_
  rintro e ⟨x, -, rfl⟩; exact ⟨x, rfl⟩

/-- A point of a nodal pair of `S_a` is the image of an unglued nodal point `y`, and the pair is the
image of the pair of `y`. -/
lemma mem_gluedNodes {e : Sym2 (𝒟.Glued c)} (he : e ∈ 𝒟.gluedNodes c) {z : 𝒟.Glued c}
    (hz : z ∈ e) : ∃ y : nodalPts X, c.at' y = 0 ∧ z = 𝒟.proj c y.1 ∧
      e = s(𝒟.proj c y.1, 𝒟.proj c (partner y).1) := by
  obtain ⟨x, h0, rfl⟩ := he
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  · exact ⟨x, h0, rfl, rfl⟩
  · exact ⟨partner x, by rwa [c.at_partner], rfl, by rw [partner_partner, Sym2.eq_swap]⟩

/-! ## 6. Connectedness -/

/-- **The glued surface is connected** after identifying the remaining nodal pairs. -/
theorem glued_connected :
    ConnectedSpace (Quot fun z w : 𝒟.Glued c => s(z, w) ∈ 𝒟.gluedNodes c) := by
  classical
  set R : 𝒟.Glued c → 𝒟.Glued c → Prop := fun z w => s(z, w) ∈ 𝒟.gluedNodes c with hR
  have hne : Nonempty (Quot R) := ⟨Quot.mk R (Classical.arbitrary _)⟩
  have hpre : PreconnectedSpace (Quot R) := by
    refine preconnectedSpace_of_forall_constant fun f hf => ?_
    -- the function on `S°`
    set g : X.S → Bool := fun p => f (Quot.mk R (𝒟.proj c p)) with hg
    have hgc : ∀ p ∈ 𝒟.dom c, ContinuousAt g p := fun p hp =>
      (hf.comp continuous_quot_mk).continuousAt.comp
        (GluingRel.continuousAt_proj (G := 𝒟.plumb c) hp)
    have hgrel : ∀ {x p q}, 𝒟.RelAt c x p q → g p = g q := fun h => by
      simp only [hg, h.proj_eq]
    -- its extension over the removed discs
    choose b b' hb using fun x : {x : nodalPts X // c.at' x ≠ 0} => exists_relAt (𝒟 := 𝒟) x.2
    set F : X.S → Bool := fun p =>
      if h : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 then g (b h.choose)
      else g p with hF
    have hF1 : ∀ (x : {x : nodalPts X // c.at' x ≠ 0}) (p), p ∈ 𝒟.disk x.1 1 → F p = g (b x) := by
      intro x p hp
      have h : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 := ⟨x, hp⟩
      have hx : h.choose = x := Subtype.ext
        (eq_of_mem (disk_subset_cdisk _ _ h.choose_spec) (disk_subset_cdisk _ _ hp))
      simp only [hF, dif_pos h, hx]
    have hF2 : ∀ p ∈ 𝒟.dom c, F p = g p := by
      intro p hp
      by_cases h : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
      · obtain ⟨x, hx⟩ := h
        rw [hF1 x p hx]
        exact (isPreconnected_dom_inter x.2).constant
          (fun q hq => (hgc q hq.1).continuousWithinAt) ⟨(hb x).mem_dom, (hb x).2.1⟩ ⟨hp, hx⟩
      · simp only [hF, dif_neg h]
    have hFc : Continuous F := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      by_cases hp : p ∈ 𝒟.dom c
      · refine (hgc p hp).congr ?_
        filter_upwards [isOpen_dom.mem_nhds hp] with q hq using (hF2 q hq).symm
      · simp only [dom, mem_ofPred_eq, not_forall, not_not] at hp
        obtain ⟨x, h0, hx⟩ := hp
        have hx' := cdisk_subset_disk (c.norm_lt x) hx
        refine (continuousAt_const (y := g (b ⟨x, h0⟩))).congr ?_
        filter_upwards [(isOpen_disk x 1).mem_nhds hx'] with q hq
        exact (hF1 ⟨x, h0⟩ q hq).symm
    have hFn : ∀ p q, s(p, q) ∈ X.nodes → F p = F q := by
      intro p q hpq
      obtain ⟨hp, hq⟩ := mem_nodalPts_of_mem_nodes hpq
      obtain ⟨x, rfl⟩ : ∃ x : nodalPts X, x.1 = p := ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y : nodalPts X, y.1 = q := ⟨⟨q, hq⟩, rfl⟩
      obtain rfl := mem_nodes_iff.1 hpq
      by_cases h0 : c.at' x = 0
      · rw [hF2 _ ((nodal_mem_dom_iff x).2 h0),
          hF2 _ ((nodal_mem_dom_iff _).2 (by rwa [c.at_partner]))]
        exact congrArg f (Quot.sound ⟨x, h0, rfl⟩)
      · have h0' : c.at' (partner x) ≠ 0 := by rwa [c.at_partner]
        rw [hF1 ⟨x, h0⟩ _ (self_mem_disk x one_pos), hgrel (hb ⟨x, h0⟩),
          ← hF2 _ (hb ⟨x, h0⟩).symm.mem_dom, hF1 ⟨partner x, h0'⟩ _ (hb ⟨x, h0⟩).2.2.1,
          hF1 ⟨partner x, h0'⟩ _ (self_mem_disk _ one_pos)]
    have hconst : ∀ p q, F p = F q := by
      have := X.connected
      have h1 : Continuous (Quot.lift F hFn) := continuous_quot_lift _ hFc
      intro p q
      exact PreconnectedSpace.constant inferInstance h1 (x := Quot.mk _ p) (y := Quot.mk _ q)
    rintro ⟨z⟩ ⟨w⟩
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep z
    obtain ⟨q, hq, rfl⟩ := GluingRel.exists_rep w
    exact (hF2 p hp).symm.trans ((hconst p q).trans (hF2 q hq))
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

end SmallDiskStructure

/-! ## 7. The glued noded Riemann surface -/

/-- The noded surface `(S, k, M, D)` with another almost complex structure `k`. -/
abbrev withJ (X : NodalSurface m) (k : AlmostComplexStructure E2 X.S) : NodalSurface m :=
  { X with j := k }

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X)

/-- **The glued noded Riemann surface** `(S_a, k_a, M_a, D_a)` for plumbing parameters `c` and an
almost complex structure `k` with `k = j` on `|D|`. -/
abbrev glueC (c : PlumbingPar X) (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) :
    NodalSurface m where
  S := 𝒟.Glued c
  j := gluedJ hk
  marked := gluedMarked
  nodes := 𝒟.gluedNodes c
  finite_nodes := gluedNodes_finite
  not_diag := by
    rintro _ ⟨x, h0, rfl⟩ h
    have h1 := (proj_nodal_eq_iff h0 ((nodal_mem_dom_iff (partner x)).2 (by rwa [c.at_partner]))).1
      (Sym2.mk_isDiag_iff.1 h)
    exact partner_ne x (Subtype.ext h1.symm)
  disjoint := by
    intro e he e' he' z hz hz'
    obtain ⟨y, h0, rfl, rfl⟩ := mem_gluedNodes he hz
    obtain ⟨y', h0', h1, rfl⟩ := mem_gluedNodes he' hz'
    obtain rfl : y = y' := Subtype.ext
      ((proj_nodal_eq_iff h0 ((nodal_mem_dom_iff y').2 h0')).1 h1)
    rfl
  marked_not_nodal := by
    intro i e he h
    obtain ⟨y, h0, h1, -⟩ := mem_gluedNodes he h
    have := (proj_nodal_eq_iff h0 (marked_mem_dom i)).1 h1.symm
    exact marked_not_mem_nodalPts i (this ▸ y.2)
  connected := glued_connected

/-- **The glued noded Riemann surface** `α_a = (S_a, k_a, M_a, D_a)` of the memoir (p. 15), for
gluing parameters `a : D → ℂ`, `|a| < 1/2`, and the exponential gluing profile. -/
abbrev glue (a : GluingPar X) (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) :
    NodalSurface m := 𝒟.glueC a.toPlumbing k hk

variable {𝒟} {c : PlumbingPar X} {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)

@[simp] lemma glueC_marked (i : Fin m) :
    (𝒟.glueC c k hk).marked i = 𝒟.proj c (X.marked i) := rfl

/-- The nodal points of the glued surface are the images of the unglued nodal points. -/
lemma mem_nodalPts_glueC {z : 𝒟.Glued c} :
    z ∈ nodalPts (𝒟.glueC c k hk) ↔ ∃ y : nodalPts X, c.at' y = 0 ∧ 𝒟.proj c y.1 = z := by
  constructor
  · rintro ⟨e, he, hz⟩
    obtain ⟨y, h0, h1, -⟩ := mem_gluedNodes he hz
    exact ⟨y, h0, h1.symm⟩
  · rintro ⟨y, h0, rfl⟩
    exact ⟨_, ⟨y, h0, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- **At `a = 0`** the glued surface is isomorphic to `(S, k, M, D)`, by the projection. -/
def glueZeroIso : (withJ X k).Iso (𝒟.glueC 0 k hk) where
  φ := (𝒟.plumb 0).projDiffeo (eq_univ_of_forall fun _ _ h => absurd rfl h)
    fun _ _ ⟨_, h⟩ => h.1 rfl
  holo p := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact (GluingRel.descend_proj (invariant_plumb hk) (p := p) (fun _ h => absurd rfl h) v).symm
  marked _ := rfl
  nodes := by
    ext e
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx⟩ := exists_nodeOf (X := X) ⟨p, hp⟩
      have : p = s(x.1, (partner x).1) := by rw [← nodeOf_eq, hx]
      subst this
      exact ⟨x, rfl, rfl⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨_, pair_mem x, rfl⟩

@[simp] lemma glueZeroIso_apply (p : X.S) : (glueZeroIso hk).φ p = 𝒟.proj 0 p := rfl

end SmallDiskStructure

end GWMemoir.General
