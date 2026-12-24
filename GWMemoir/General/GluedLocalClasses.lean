import GWMemoir.General.HatTotalGluing
import GWMemoir.General.GluedMap

/-!
# The levels of the total gluing and of the total hat gluing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorems 2.49, 2.50 and
their proofs) and §3.6: the total gluing and the total hat gluing on the levels `H^{3+n,δ_n}` and
`H^{2+n,δ_n}`, at all the nodes of an arbitrary nodal surface.

Let `𝒟` be a small disk structure and `A` a holomorphic atlas along `u` with the same coordinates at
the nodal points, whose charts of `Q` at the nodal values are onto `E`
(`SmallDiskStructure.IsGluingData`).  A section over the glued surface, described by its restriction
to the core and by its readings on the necks, is read near every point of the domain
`S° = S \ ⋃ {|z_x| ≤ |c_x|}` of the projection `S° → S_a`, by a section along `u` over `S°`, and has
a class `H^k_loc`, resp. `(k, δ)` at the remaining nodal points.

## Main results

* `HolAtlas.liftSec ζ`, `HolAtlas.liftForm ζ`: the section, the form over `S°` with the readings
  given by `ζ`; `HolAtlas.GluedSecClass`, `HolAtlas.GluedFormClass`: the classes over `S_a`.
* `SmallDiskStructure.RelAt.totalGlue_read`, `RelAt.hatTotalGlue_read`: the formulas of the memoir
  in the disc coordinates.
* `hloc_weight_sum`: the interpolation of two functions on a neck is of class `H^k_loc`.
* **`HolAtlas.secClass_iff_glued`**: a section `η` with `π_a η = η` is of class `(k, δ)` if and only
  if `⊕_a η` is; **`HolAtlas.formClass_iff_glued`**: a form with `ρ_a ξ = ξ` is of class `(k, δ)` if
  and only if `⊕̂_a ξ` is.
* **`HolAtlas.totalGlueClassEquiv`**, **`HolAtlas.hatTotalGlueClassEquiv`**: `⊕_a` and `⊕̂_a` as
  linear bijections on the levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

/-! ## 1. The classes at a point -/

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable (u) in
/-- The class `(k, δ)` of a section at the point `y`. -/
def SecClassAt (k : ℕ) (δ : ℝ) (η : Section E X) (y : X.S) : Prop :=
  ∃ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
    u y ∈ ψ.source ∧ PtClass k δ (fun z => rd ψ (u z) (η z)) y

lemma secClass_iff_forall {η : Section E X} : SecClass k δ u η ↔ ∀ y, SecClassAt u k δ η y :=
  Iff.rfl

lemma SecClassAt.read (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η : Section E X} {y : X.S}
    (h : SecClassAt u k δ η y) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u y ∈ ψ.source) :
    PtClass k δ (fun z => rd ψ (u z) (η z)) y := by
  obtain ⟨ψ₀, h1, h2, h3⟩ := h
  exact ptClass_rd_change hk hu h1 hψ h2 hy h3

lemma SecClassAt.congr {η η' : Section E X} {y : X.S} (h : SecClassAt u k δ η y)
    (e : η =ᶠ[𝓝 y] η') : SecClassAt u k δ η' y := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  exact ⟨ψ, h1, h2, h3.congr (e.mono fun z hz => by simp only [hz])⟩

variable (u) in
/-- The class `(k, δ)` of a form at the point `y`. -/
def FormClassAt (k : ℕ) (δ : ℝ) (ξ : Form E X) (y : X.S) : Prop :=
  (y ∉ nodalPts X → FormReg u k ξ y) ∧ (y ∈ nodalPts X → FormEnd u k δ ξ y)

lemma formClass_iff_forall {ξ : Form E X} : FormClass u k δ ξ ↔ ∀ y, FormClassAt u k δ ξ y :=
  ⟨fun h y => ⟨h.1 y, h.2 y⟩, fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩⟩

/-- The class `H^k_loc` of a form depends only on the map and the form near the point. -/
lemma FormReg.congr_both {u' : X.S → Q} {ξ ξ' : Form E X} {y : X.S} (h : FormReg u k ξ y)
    (hu : u =ᶠ[𝓝 y] u') (e : ξ =ᶠ[𝓝 y] ξ') : FormReg u' k ξ' y := by
  obtain ⟨κ, h1, h2, ψ, h3, h4, h5⟩ := h
  refine ⟨κ, h1, h2, ψ, h3, by rwa [← hu.self_of_nhds], sobInvHloc_congr h5 ?_⟩
  filter_upwards [hu, e] with z hz hz'
  rw [formRead, formRead, hz, hz']

lemma FormEnd.congr_both {u' : X.S → Q} {ξ ξ' : Form E X} {y : X.S} (h : FormEnd u k δ ξ y)
    (hu : u =ᶠ[𝓝 y] u') (e : ξ =ᶠ[𝓝 y] ξ') : FormEnd u' k δ ξ' y := by
  obtain ⟨κ, h1, h2, h0, ψ, h3, h4, h5⟩ := h
  obtain ⟨s, hs⟩ := exists_polar_mem h2 h0 (hu.and e)
  refine ⟨κ, h1, h2, h0, ψ, h3, by rwa [← hu.self_of_nhds], h5.congr (s₁ := s) fun p hp => ?_⟩
  obtain ⟨-, k1, k2⟩ := hs p hp
  simp only [polarRead, paramRead]
  rw [k1, k2]

lemma FormClassAt.congr_both {u' : X.S → Q} {ξ ξ' : Form E X} {y : X.S}
    (h : FormClassAt u k δ ξ y) (hu : u =ᶠ[𝓝 y] u') (e : ξ =ᶠ[𝓝 y] ξ') :
    FormClassAt u' k δ ξ' y :=
  ⟨fun hy => (h.1 hy).congr_both hu e, fun hy => (h.2 hy).congr_both hu e⟩

lemma FormClassAt.congr {ξ ξ' : Form E X} {y : X.S} (h : FormClassAt u k δ ξ y)
    (e : ξ =ᶠ[𝓝 y] ξ') : FormClassAt u k δ ξ' y :=
  h.congr_both EventuallyEq.rfl e

lemma FormClass.zero (hδ : 0 ≤ δ) : FormClass u k δ (0 : Form E X) := by
  refine ⟨fun y _ => ?_, fun y _ => ?_⟩
  · obtain ⟨κ, hκ, hy, -⟩ := p1so_exists_holChart X y
    refine ⟨κ, hκ, hy, chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _, ?_⟩
    have : formRead u κ (chartAt E (u y)) (0 : Form E X) = fun _ => 0 := by
      funext z; simp [formRead]
    rw [this]; exact LocClass.const _
  · obtain ⟨κ, hκ, hy, h0⟩ := p1so_exists_holChart X y
    refine ⟨κ, hκ, hy, h0, chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _, ?_⟩
    have h := EndClass.const (k := k) hδ (0 : E)
    refine P1WiEnd.congr h (s₁ := 0) fun p _ => ?_
    simp [polarRead, paramRead]

lemma FormClassAt.add {JJ : ComplexAlong (E := E) u} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {ξ ξ' : Form E X} (hξ' : ∀ y ∉ nodalPts X, JJ.IsAnti ξ' y) {y : X.S}
    (h : FormClassAt u k δ ξ y) (h' : FormClassAt u k δ ξ' y) :
    FormClassAt u k δ (ξ + ξ') y := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := h.1 hy
    exact ⟨κ, hκ, hyκ, ψ, hψ, hyψ, sobInvHloc_congr
      (LocClass.add h1 ((h'.1 hy).all hu (eventually_anti hξ' hy) hκ hyκ hψ hyψ))
      (Eventually.of_forall fun z => (formRead_add κ ψ ξ ξ' z).symm)⟩
  · obtain ⟨κ, hκ, hyκ, h0, ψ, hψ, hyψ, h1⟩ := h.2 hy
    exact ⟨κ, hκ, hyκ, h0, ψ, hψ, hyψ, (P1WiEnd.add h1
      ((h'.2 hy).all hu (eventually_anti_node hξ' y) hκ hyκ h0 hψ hyψ)).congr (s₁ := 0)
        fun p _ => (paramRead_add κ ψ _ _ ξ ξ' p).symm⟩

lemma FormClassAt.smul {ξ : Form E X} {y : X.S} (h : FormClassAt u k δ ξ y) (c : ℝ) :
    FormClassAt u k δ (c • ξ) y := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := h.1 hy
    exact ⟨κ, hκ, hyκ, ψ, hψ, hyψ, sobInvHloc_congr
      (LocClass.clm h1 (c • ContinuousLinearMap.id ℝ E))
      (Eventually.of_forall fun z => (formRead_smul κ ψ c ξ z).symm)⟩
  · obtain ⟨κ, hκ, hyκ, h0, ψ, hψ, hyψ, h1⟩ := h.2 hy
    exact ⟨κ, hκ, hyκ, h0, ψ, hψ, hyψ,
      (P1WiEnd.clm h1 (c • ContinuousLinearMap.id ℝ E)).congr (s₁ := 0)
        fun p _ => (paramRead_smul κ ψ _ _ c ξ p).symm⟩

lemma SecClassAt.add (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η η' : Section E X} {y : X.S}
    (h : SecClassAt u k δ η y) (h' : SecClassAt u k δ η' y) : SecClassAt u k δ (η + η') y := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨ψ, h1, h2, (h3.add (h'.read hk hu h1 h2)).congr (Eventually.of_forall fun z => ?_)⟩
  simp only [Pi.add_apply, map_add]

lemma SecClassAt.smul {η : Section E X} {y : X.S} (h : SecClassAt u k δ η y) (c : ℝ) :
    SecClassAt u k δ (c • η) y := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  refine ⟨ψ, h1, h2, (h3.clm (c • ContinuousLinearMap.id ℝ E)).congr
    (Eventually.of_forall fun z => ?_)⟩
  simp

/-! ## 2. The data -/

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X) (A : HolAtlas (E := E) X u)

/-- **The coordinates of the atlas at the nodal points are those of the small disk structure**, and
the charts of `Q` at the nodal values are onto `E`. -/
structure IsGluingData : Prop where
  neck : ∀ x, A.neck x = 𝒟.chart x
  onto : ∀ x, (A.neckQ x).target = univ

variable {𝒟 A} (h : 𝒟.IsGluingData A) {x : nodalPts X} {p q : X.S} (a : GluingPar X)

namespace IsGluingData

include h

lemma openDisc_eq (x : nodalPts X) : A.openDisc x = 𝒟.disk x 1 := by
  rw [HolAtlas.openDisc, h.neck]; rfl

lemma deep_zero (x : nodalPts X) : A.deep x 0 = 𝒟.cdisk x 1 := by
  ext z; rw [HolAtlas.mem_deep_zero, h.neck]; rfl

lemma disjointNecks : A.DisjointNecks := fun x x' hne => by
  rw [h.deep_zero, h.deep_zero, cdisk_eq_image le_rfl, cdisk_eq_image le_rfl]
  exact 𝒟.disjoint x x' hne

lemma glueCharts : 𝒟.GlueCharts A.neckQ u where
  atlas := A.neckQ_mem
  onto := h.onto
  partner x := (A.neckQ_pair x (partner x) (pair_mem x)).symm
  maps x p hp := A.neck_image x p (by rw [h.neck]; exact hp.1)

lemma neckPt_eq (x : nodalPts X) (p : ℝ × ℝ) : A.neckPt x p = 𝒟.pt x (expPolar p) := by
  rw [HolAtlas.neckPt, h.neck]; rfl

end IsGluingData

omit h in
lemma neckQ_partner (A : HolAtlas (E := E) X u) (x : nodalPts X) :
    A.neckQ (partner x) = A.neckQ x := (A.neckQ_pair x (partner x) (pair_mem x)).symm

/-! ### The gluing constant -/

variable {a}

lemma at_ne_zero_iff : a.toPlumbing.at' x ≠ 0 ↔ a.1 (nodeOf x) ≠ 0 :=
  not_congr a.toPlumbing_at_eq_zero

lemma at_eq_expPolar (h0 : a.toPlumbing.at' x ≠ 0) : a.toPlumbing.at' x =
    expPolar (HolAtlas.lenAt a.1 x, glTwist (a.1 (nodeOf x))) :=
  a.toPlumbing_at_eq (at_ne_zero_iff.1 h0)

lemma radius_at (h0 : a.toPlumbing.at' x ≠ 0) :
    radius (a.toPlumbing.at' x) = HolAtlas.lenAt a.1 x := by
  rw [at_eq_expPolar h0, radius_expPolar]

lemma radius_eq_logE {z : ℂ} (hz : z ≠ 0) : radius z = (logE z).1 := by
  conv_lhs => rw [← expPolar_logE hz]
  exact radius_expPolar _

lemma weight_eq_βa (β : ℝ → ℝ) (h0 : a.toPlumbing.at' x ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    weight β (a.toPlumbing.at' x) z = βa β (HolAtlas.lenAt a.1 x) (logE z).1 := by
  rw [weight, radius_at h0, radius_eq_logE hz]; rfl

/-- The coordinate of the point identified with `p`. -/
lemma RelAt.expPolar_reflect (hr : 𝒟.RelAt a.toPlumbing x p q) :
    expPolar (HolAtlas.lenAt a.1 x - (logE (𝒟.chart x p)).1,
      glTwist (a.1 (nodeOf x)) - (logE (𝒟.chart x p)).2) = 𝒟.chart (partner x) q := by
  have h1 : expPolar (logE (𝒟.chart x p)) * expPolar (HolAtlas.lenAt a.1 x -
      (logE (𝒟.chart x p)).1, glTwist (a.1 (nodeOf x)) - (logE (𝒟.chart x p)).2) =
        a.toPlumbing.at' x := by
    rw [← expPolar_add, at_eq_expPolar hr.1]
    congr 1; ext <;> simp
  rw [expPolar_logE hr.chart_ne_zero, ← hr.2.2.2] at h1
  exact mul_left_cancel₀ hr.chart_ne_zero h1

lemma RelAt.logE_pos (hr : 𝒟.RelAt a.toPlumbing x p q) : 0 < (logE (𝒟.chart x p)).1 :=
  logE_fst_pos hr.chart_ne_zero hr.2.1.2

lemma RelAt.logE_lt (hr : 𝒟.RelAt a.toPlumbing x p q) :
    (logE (𝒟.chart x p)).1 < HolAtlas.lenAt a.1 x := by
  rw [← radius_eq_logE hr.chart_ne_zero, radius_lt_iff hr.chart_ne_zero]
  have h1 := hr.lt_norm
  rwa [at_eq_expPolar hr.1, norm_expPolar] at h1

lemma RelAt.logE_mem (hr : 𝒟.RelAt a.toPlumbing x p q) :
    (logE (𝒟.chart x p)).1 ∈ Icc 0 (HolAtlas.lenAt a.1 x) := ⟨hr.logE_pos.le, hr.logE_lt.le⟩

/-- Points of `S°` in a glued disc are identified with a point of the partner disc. -/
lemma relAt_of_mem_dom {c : PlumbingPar X} (hp : p ∈ 𝒟.dom c) (h0 : c.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) : 𝒟.RelAt c x p (𝒟.trans c x p) :=
  relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)

/-! ## 3. The formulas in the disc coordinates -/

include h in
/-- **The gluing `⊕_a η` at identified points `p`, `q`**: `β η(p) + (1 - β) η(q)`, read in the chart
of `Q`. -/
theorem RelAt.totalGlue_read (hr : 𝒟.RelAt a.toPlumbing x p q) (β : ℝ → ℝ) (η : Section E X) :
    (A.totalGlue β a.1 η).2 x (logE (𝒟.chart x p)) =
      weight β (a.toPlumbing.at' x) (𝒟.chart x p) • rd (A.neckQ x) (u p) (η p) +
        (1 - weight β (a.toPlumbing.at' x) (𝒟.chart x p)) • rd (A.neckQ x) (u q) (η q) := by
  have e1 : A.neckPt x (logE (𝒟.chart x p)) = p := by
    rw [h.neckPt_eq, expPolar_logE hr.chart_ne_zero, pt_chart hr.2.1.1]
  have e2 : A.neckPt (partner x) (HolAtlas.lenAt a.1 x - (logE (𝒟.chart x p)).1,
      glTwist (a.1 (nodeOf x)) - (logE (𝒟.chart x p)).2) = q := by
    rw [h.neckPt_eq, hr.expPolar_reflect, pt_chart hr.2.2.1.1]
  rw [HolAtlas.totalGlue_neck (at_ne_zero_iff.1 hr.1) hr.logE_mem, glueVal,
    weight_eq_βa β hr.1 hr.chart_ne_zero, HolAtlas.nv, HolAtlas.nv, e1, e2, neckQ_partner]

include h in
/-- **The hat gluing `⊕̂_a ξ` at identified points `p`, `q`**: `β ξ(p)(∂_s) - (1 - β) ξ(q)(∂_s)`,
read in the chart of `Q`, the vectors `∂_s` in the positive polar coordinates at `x` and at its
partner. -/
theorem RelAt.hatTotalGlue_read (hr : 𝒟.RelAt a.toPlumbing x p q) (β : ℝ → ℝ) (ξ : Form E X) :
    (A.hatTotalGlue β a.1 ξ).2 x (logE (𝒟.chart x p)) =
      weight β (a.toPlumbing.at' x) (𝒟.chart x p) • A.nval ξ x p +
        (1 - weight β (a.toPlumbing.at' x) (𝒟.chart x p)) • -A.nval ξ (partner x) q := by
  have e1 : A.neckPt x (logE (𝒟.chart x p)) = p := by
    rw [h.neckPt_eq, expPolar_logE hr.chart_ne_zero, pt_chart hr.2.1.1]
  have e2 : A.neckPt (partner x) (HolAtlas.lenAt a.1 x - (logE (𝒟.chart x p)).1,
      glTwist (a.1 (nodeOf x)) - (logE (𝒟.chart x p)).2) = q := by
    rw [h.neckPt_eq, hr.expPolar_reflect, pt_chart hr.2.2.1.1]
  have e3 := HolAtlas.nval_neckPt (A := A) ξ x (p := logE (𝒟.chart x p)) hr.logE_pos.le
  have e4 := HolAtlas.nval_neckPt (A := A) ξ (partner x)
    (p := (HolAtlas.lenAt a.1 x - (logE (𝒟.chart x p)).1,
      glTwist (a.1 (nodeOf x)) - (logE (𝒟.chart x p)).2)) (sub_nonneg.2 hr.logE_lt.le)
  rw [e1] at e3
  rw [e2] at e4
  rw [HolAtlas.hatTotalGlue_neck (at_ne_zero_iff.1 hr.1) hr.logE_mem, glueVal,
    weight_eq_βa β hr.1 hr.chart_ne_zero, ← e3, ← e4]

/-- **The interpolation of two functions on a neck** is of class `H^k_loc`. -/
theorem hloc_weight_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {β : ℝ → ℝ} (hβ : IsCutoff β) {c : PlumbingPar X} (hr : 𝒟.RelAt c x p q) {g₁ g₂ : X.S → V}
    (h1 : SobInvHloc k g₁ p) (h2 : SobInvHloc k g₂ q) :
    SobInvHloc k (fun p => weight β (c.at' x) (𝒟.chart x p) • g₁ p +
      (1 - weight β (c.at' x) (𝒟.chart x p)) • g₂ (𝒟.trans c x p)) p := by
  have hw : SmoothNear (fun p' => weight β (c.at' x) (𝒟.chart x p')) p := by
    filter_upwards [eventually_relAt_trans hr] with p' h'
    exact (contDiffAt_weight hβ h'.chart_ne_zero).contMDiffAt.comp p' (contMDiffAt_chart h'.2.1.1)
  have hM : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → SmoothNear (fun p' =>
      f (weight β (c.at' x) (𝒟.chart x p')) • ContinuousLinearMap.id ℝ V) p := fun f hf => by
    filter_upwards [hw] with p' h'
    have h3 : ContDiff ℝ ∞ fun r : ℝ => f r • ContinuousLinearMap.id ℝ V := hf.smul contDiff_const
    exact h3.contDiffAt.contMDiffAt.comp p' h'
  exact LocClass.add (sobInvHloc_mul (hM id contDiff_id) h1)
    (sobInvHloc_mul (hM (fun r => 1 - r) (contDiff_const.sub contDiff_id)) (hloc_trans hr h2))

/-- Near a point of `S°` off the glued open discs one stays in the part `s ≤ R/2 - 1` of the
necks. -/
lemma eventually_near (hp : p ∈ 𝒟.dom a.toPlumbing)
    (hn : ∀ x, a.toPlumbing.at' x ≠ 0 → p ∉ 𝒟.disk x 1) :
    ∀ᶠ p' in 𝓝 p, p' ∈ 𝒟.dom a.toPlumbing ∧ ∀ x, a.toPlumbing.at' x ≠ 0 → p' ∈ 𝒟.disk x 1 →
      (logE (𝒟.chart x p')).1 ≤ HolAtlas.lenAt a.1 x / 2 - 1 := by
  filter_upwards [isOpen_dom.mem_nhds hp, eventually_radius_le (longNecks_toPlumbing a) hn]
    with p' h1 h2
  refine ⟨h1, fun x h0 hx => ?_⟩
  have h3 := h2 x h0 hx
  rwa [radius_at h0, radius_eq_logE (relAt_of_mem_dom h1 h0 hx).chart_ne_zero] at h3

end SmallDiskStructure

namespace HolAtlas

open SmallDiskStructure

variable (A : HolAtlas (E := E) X u) (JJ : ComplexAlong (E := E) u) (a : X.nodes → ℂ)

/-! ## 4. The section and the form over `S°` -/

open Classical in
/-- **The section over `S°` along `u`** whose readings on the necks are those of `ζ`. -/
def liftSec (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) : Section E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x then
    rdInv (A.neckQ h.choose) (u z) (ζ.2 h.choose (logE (A.neck h.choose z))) else ζ.1 z

open Classical in
/-- **The form over `S°` along `u`** whose values on `∂_s` on the necks are those of `ζ`. -/
def liftForm (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Form E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x then
    A.capForm JJ (ζ.2 h.choose) h.choose z else ζ.1 z

variable {A JJ a}

lemma liftSec_of_mem (hA : A.DisjointNecks) (ζ : Section E X × (nodalPts X → ℝ × ℝ → E))
    {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) :
    A.liftSec a ζ z = rdInv (A.neckQ x) (u z) (ζ.2 x (logE (A.neck x z))) := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x := ⟨x, ha, hz⟩
  have hx : h.choose = x :=
    hA.eq_of_mem (openDisc_subset _ h.choose_spec.2) (openDisc_subset _ hz)
  rw [liftSec, dif_pos h, hx]

lemma liftSec_core (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) {z : X.S}
    (hz : z ∈ A.glueCore a) : A.liftSec a ζ z = ζ.1 z := dif_neg fun ⟨x, h1, h2⟩ => hz x h1 h2

lemma rd_liftSec (hA : A.DisjointNecks) (ζ : Section E X × (nodalPts X → ℝ × ℝ → E))
    {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) :
    rd (A.neckQ x) (u z) (A.liftSec a ζ z) = ζ.2 x (logE (A.neck x z)) := by
  rw [liftSec_of_mem hA ζ ha hz, rd_rdInv (A.neckQ_mem x) (A.neck_image x z hz.1)]

lemma liftForm_of_mem (hA : A.DisjointNecks) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E))
    {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) :
    A.liftForm JJ a ζ z = A.capForm JJ (ζ.2 x) x z := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x := ⟨x, ha, hz⟩
  have hx : h.choose = x :=
    hA.eq_of_mem (openDisc_subset _ h.choose_spec.2) (openDisc_subset _ hz)
  rw [liftForm, dif_pos h, hx]

lemma liftForm_core (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) {z : X.S}
    (hz : z ∈ A.glueCore a) : A.liftForm JJ a ζ z = ζ.1 z := dif_neg fun ⟨x, h1, h2⟩ => hz x h1 h2

lemma nval_liftForm (hA : A.DisjointNecks) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E))
    {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) (hzx : z ≠ x.1) :
    A.nval (A.liftForm JJ a ζ) x z = ζ.2 x (logE (A.neck x z)) :=
  nval_of_cap hz.1 hzx (liftForm_of_mem hA ζ ha hz)

lemma isAnti_liftForm (hA : A.DisjointNecks) {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : ∀ z ∈ A.glueCore a, z ∉ nodalPts X → JJ.IsAnti ζ.1 z) {z : X.S} (hn : z ∉ nodalPts X) :
    JJ.IsAnti (A.liftForm JJ a ζ) z := by
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    intro v
    rw [liftForm_of_mem hA ζ hx hz]; exact capForm_anti hz.1 v
  · have hz : z ∈ A.glueCore a := fun x hx h' => h ⟨x, hx, h'⟩
    intro v
    rw [liftForm_core ζ hz]; exact hζ z hz hn v

lemma liftSec_add (hA : A.DisjointNecks) (ζ ζ' : Section E X × (nodalPts X → ℝ × ℝ → E)) :
    A.liftSec a (ζ + ζ') = A.liftSec a ζ + A.liftSec a ζ' := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    simp only [Pi.add_apply, liftSec_of_mem hA _ hx hz, Prod.snd_add, map_add]
  · simp only [Pi.add_apply, liftSec, dif_neg h, Prod.fst_add]

lemma liftSec_smul (hA : A.DisjointNecks) (c : ℝ) (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) :
    A.liftSec a (c • ζ) = c • A.liftSec a ζ := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    simp only [Pi.smul_apply, liftSec_of_mem hA _ hx hz, Prod.smul_snd, map_smul]
  · simp only [Pi.smul_apply, liftSec, dif_neg h, Prod.smul_fst]

lemma liftForm_add (hA : A.DisjointNecks) (ζ ζ' : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.liftForm JJ a (ζ + ζ') = A.liftForm JJ a ζ + A.liftForm JJ a ζ' := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    ext v
    simp only [Pi.add_apply, add_apply, liftForm_of_mem hA _ hx hz, Prod.snd_add, capForm,
      map_add, antiExt_apply, cmat_apply]
  · simp only [Pi.add_apply, liftForm, dif_neg h, Prod.fst_add]

lemma liftForm_smul (hA : A.DisjointNecks) (c : ℝ) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.liftForm JJ a (c • ζ) = c • A.liftForm JJ a ζ := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    ext v
    simp only [Pi.smul_apply, smul_apply, liftForm_of_mem hA _ hx hz, Prod.smul_snd, capForm,
      map_smul, antiExt_apply, cmat_apply]
  · simp only [Pi.smul_apply, liftForm, dif_neg h, Prod.smul_fst]

/-- **The class `H^k_loc` of an anti-linear form** on a coordinate disc is that of its value on
`∂_s`. -/
theorem formReg_iff_nval (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X} {x : nodalPts X}
    {z : X.S} (hz : z ∈ (A.neck x).source) (hzx : z ≠ x.1) (hξ : ∀ᶠ y in 𝓝 z, JJ.IsAnti ξ y) :
    FormReg u k ξ z ↔ SobInvHloc k (A.nval ξ x) z :=
  formReg_iff_dsVal hu (A.neck_hol x) (A.neckQ_mem x) hz (neck_ne_zero hz hzx)
    (A.neck_image x z hz) hξ

/-! ## 5. The classes over the glued surface -/

variable (𝒟 : SmallDiskStructure X) {b : GluingPar X} {β : ℝ → ℝ}

variable (A) in
/-- **The class `(k, δ)` of a section over `S_a`**: `H^k_loc` at every point of `S_a` off the
remaining nodal points and `(k, δ)` there, read at the points of `S°`. -/
def GluedSecClass (b : GluingPar X) (k : ℕ) (δ : ℝ)
    (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) : Prop :=
  ∀ p ∈ 𝒟.dom b.toPlumbing, SecClassAt u k δ (A.liftSec b.1 ζ) p

variable (A JJ) in
/-- **The class `(k, δ)` of a `(0,1)`-form over `S_a`.** -/
def GluedFormClass (b : GluingPar X) (k : ℕ) (δ : ℝ)
    (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Prop :=
  ∀ p ∈ 𝒟.dom b.toPlumbing, FormClassAt u k δ (A.liftForm JJ b.1 ζ) p

variable {𝒟} (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)

include h in
lemma mem_glueCore_iff_disk {z : X.S} :
    z ∈ A.glueCore b.1 ↔ ∀ x, b.toPlumbing.at' x ≠ 0 → z ∉ 𝒟.disk x 1 :=
  forall_congr' fun x => by rw [at_ne_zero_iff, h.openDisc_eq]

include h hβ in
/-- Off the middle parts of the necks the section over `S°` given by `⊕_a η` is `η`. -/
lemma liftSec_totalGlue_near {η : Section E X} {p : X.S} (hp : p ∈ 𝒟.dom b.toPlumbing)
    (hn : ∀ x, b.toPlumbing.at' x ≠ 0 → p ∈ 𝒟.disk x 1 →
      (logE (𝒟.chart x p)).1 ≤ lenAt b.1 x / 2 - 1) :
    A.liftSec b.1 (A.totalGlue β b.1 η) p = η p := by
  by_cases hx : ∃ x, b.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    have hx' : p ∈ A.openDisc x := by rwa [h.openDisc_eq]
    have hr := relAt_of_mem_dom hp h0 hx
    refine rd_injective (A.neckQ_mem x) (A.neck_image x p hx'.1) ?_
    rw [rd_liftSec h.disjointNecks _ (at_ne_zero_iff.1 h0) hx', h.neck, hr.totalGlue_read h,
      weight_eq_βa β h0 hr.chart_ne_zero, Neck.βa_one hβ (hn x h0 hx)]
    simp
  · have hz : p ∈ A.glueCore b.1 := (mem_glueCore_iff_disk h).2 fun x h0 h' => hx ⟨x, h0, h'⟩
    rw [liftSec_core _ hz, totalGlue_core hz]

include h hβ in
/-- Off the middle parts of the necks the form over `S°` given by `⊕̂_a ξ` is `ξ`. -/
lemma liftForm_hatTotalGlue_near {ξ : Form E X} (hξ : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) {p : X.S}
    (hp : p ∈ 𝒟.dom b.toPlumbing) (hn : ∀ x, b.toPlumbing.at' x ≠ 0 → p ∈ 𝒟.disk x 1 →
      (logE (𝒟.chart x p)).1 ≤ lenAt b.1 x / 2 - 1) :
    A.liftForm JJ b.1 (A.hatTotalGlue β b.1 ξ) p = ξ p := by
  by_cases hx : ∃ x, b.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    have hx' : p ∈ A.openDisc x := by rwa [h.openDisc_eq]
    have hr := relAt_of_mem_dom hp h0 hx
    have hpn := nodal_notMem_disk h0 hp hx
    have hpx : p ≠ x.1 := fun e => hpn (e ▸ x.2)
    refine eq_of_nval (JJ := JJ) hx'.1 hpx (fun v => ?_) (hξ p hpn) ?_
    · rw [liftForm_of_mem h.disjointNecks _ (at_ne_zero_iff.1 h0) hx']
      exact capForm_anti hx'.1 v
    · rw [nval_liftForm h.disjointNecks _ (at_ne_zero_iff.1 h0) hx' hpx, h.neck,
        hr.hatTotalGlue_read h, weight_eq_βa β h0 hr.chart_ne_zero, Neck.βa_one hβ (hn x h0 hx)]
      simp
  · have hz : p ∈ A.glueCore b.1 := (mem_glueCore_iff_disk h).2 fun x h0 h' => hx ⟨x, h0, h'⟩
    rw [liftForm_core _ hz, hatTotalGlue_core hz]

include h hβ in
/-- **`⊕_a η` is of class `(k, δ)`** if `η` is. -/
theorem gluedSecClass_totalGlue (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η : Section E X}
    (hη : SecClass k δ u η) : A.GluedSecClass 𝒟 b k δ (A.totalGlue β b.1 η) := by
  intro p hp
  by_cases hx : ∃ x, b.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    have hr := relAt_of_mem_dom hp h0 hx
    have hx' : p ∈ A.openDisc x := by rwa [h.openDisc_eq]
    have hq : 𝒟.trans b.toPlumbing x p ∈ (A.neck (partner x)).source := by
      rw [h.neck]; exact hr.2.2.1.1
    refine ⟨A.neckQ x, A.neckQ_mem x, A.neck_image x p hx'.1, fun _ => ?_,
      fun hn => absurd hn (nodal_notMem_disk h0 hp hx)⟩
    have h1 := (hη.read hk hu (A.neckQ_mem x) (A.neck_image x p hx'.1)).1
      (nodal_notMem_disk h0 hp hx)
    have h2 := (hη.read hk hu (A.neckQ_mem x)
      (by rw [← neckQ_partner]; exact A.neck_image _ _ hq)).1
      (nodal_notMem_disk hr.symm.1 hr.symm.mem_dom hr.symm.2.1)
    refine sobInvHloc_congr (hloc_weight_sum hβ hr h1 h2) ?_
    filter_upwards [eventually_relAt_trans hr] with p' hr'
    rw [rd_liftSec h.disjointNecks _ (at_ne_zero_iff.1 h0) (by rw [h.openDisc_eq]; exact hr'.2.1),
      h.neck, hr'.totalGlue_read h]
  · refine SecClassAt.congr (hη p) ?_
    filter_upwards [eventually_near hp fun x h0 h' => hx ⟨x, h0, h'⟩] with p' ⟨h1, h2⟩
      using (liftSec_totalGlue_near h hβ h1 h2).symm

/-- `F₃(β(s - R/2))` as a smooth function near a point of a disc other than its centre. -/
lemma smoothNear_F3 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hβ : IsCutoff β)
    {x : nodalPts X} {p : X.S} (hp : p ∈ (𝒟.chart x).source) (h0 : 𝒟.chart x p ≠ 0) (c : ℂ) :
    SmoothNear (fun p' => F3 (weight β c (𝒟.chart x p')) • ContinuousLinearMap.id ℝ V) p := by
  filter_upwards [(𝒟.chart x).open_source.mem_nhds hp,
    ((𝒟.chart x).continuousAt hp).eventually_ne h0] with p' h1 h2
  have h3 : ContDiffAt ℝ ∞ (fun z => F3 (weight β c z) • ContinuousLinearMap.id ℝ V)
      (𝒟.chart x p') :=
    (Neck.contDiff_F3.contDiffAt.comp _ (contDiffAt_weight hβ h2)).smul contDiffAt_const
  exact h3.contMDiffAt.comp p' (contMDiffAt_chart h1)

/-- Points of a disc near the part `|z| ≤ |c|` have a coordinate `s ≥ R/2 + 1`, or are the
centre. -/
lemma eventually_far {x : nodalPts X} (h0 : b.toPlumbing.at' x ≠ 0) {p : X.S}
    (hp : p ∈ (𝒟.chart x).source) (hc : ‖𝒟.chart x p‖ ≤ ‖b.toPlumbing.at' x‖) :
    ∀ᶠ p' in 𝓝 p, 𝒟.chart x p' ≠ 0 → lenAt b.1 x / 2 + 1 ≤ (logE (𝒟.chart x p')).1 := by
  have hR := four_lt_lenAt b.2 (at_ne_zero_iff.1 h0)
  have h1 : ‖𝒟.chart x p‖ < Real.exp (-2 * Real.pi * (lenAt b.1 x / 2 + 1)) := by
    refine hc.trans_lt ?_
    rw [at_eq_expPolar h0, norm_expPolar, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  filter_upwards [((𝒟.chart x).continuousAt hp).norm.eventually (gt_mem_nhds h1)] with p' h2 h3
  exact (lt_of_norm_expPolar_lt (by rw [expPolar_logE h3]; exact h2)).le

section Fixed

variable {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ b.1)

include h hβ in
/-- **The inverse of the gluing is of class `(k, δ)`** if the section over `S_a` is. -/
theorem secClass_unglueSec (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    {ζ : Section E X × (nodalPts X → ℝ × ℝ → E)} (hζ : A.IsGluedSection b.1 ζ)
    (hc : A.GluedSecClass 𝒟 b k δ ζ) : SecClass k δ u (A.unglueSec β b.1 ζ) := by
  have hA := h.disjointNecks
  intro y
  by_cases hx : ∃ x, b.toPlumbing.at' x ≠ 0 ∧ y ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    have h0' := at_ne_zero_iff.1 h0
    have hR := four_lt_lenAt b.2 h0'
    have hyo : y ∈ A.openDisc x := by rwa [h.openDisc_eq]
    refine ⟨A.neckQ x, A.neckQ_mem x, A.neck_image x y hyo.1, ?_⟩
    have hcap : ∀ᶠ y' in 𝓝 y, rd (A.neckQ x) (u y') (A.unglueSec β b.1 ζ y') =
        A.unglueCap β b.1 ζ x y' := by
      filter_upwards [(isOpen_openDisc x).mem_nhds hyo] with y' hy'
      exact rd_unglueSec hA b.2 hβ hζ h0' (openDisc_subset x hy')
    rcases le_or_gt ‖𝒟.chart x y‖ ‖b.toPlumbing.at' x‖ with hy | hy
    · -- the reading is constant
      refine (PtClass.const hδ (glueMean b.1 ζ x)).congr ?_
      filter_upwards [hcap, eventually_far h0 hx.1 hy, (isOpen_openDisc x).mem_nhds hyo]
        with y' h1 h2 h3
      rw [h1, unglueCap]
      split_ifs with h4
      · rfl
      · have h5 := h2 (by rw [← h.neck]; exact neck_ne_zero h3.1 h4)
        rw [unglueNeck, unglueVal, h.neck, Neck.βa_zero hβ h5, Neck.F3_zero]; simp
    · have hyd : y ∈ 𝒟.dom b.toPlumbing := (mem_dom_iff (disk_subset_cdisk _ _ hx)).2 fun _ => hy
      have hr := relAt_of_mem_dom hyd h0 hx
      have hyn := nodal_notMem_disk h0 hyd hx
      refine ⟨fun _ => ?_, fun hn => absurd hn hyn⟩
      have h1 := ((hc y hyd).read hk hu (A.neckQ_mem x) (A.neck_image x y hyo.1)).1 hyn
      have h2 := LocClass.add (sobInvHloc_mul (smoothNear_F3 (V := E) hβ hx.1 hr.chart_ne_zero
        (b.toPlumbing.at' x)) h1) (LocClass.add (LocClass.const (glueMean b.1 ζ x)) (sobInvHloc_mul
          (smoothNear_F3 (V := E) hβ hx.1 hr.chart_ne_zero (b.toPlumbing.at' x))
          (LocClass.const (-glueMean b.1 ζ x))))
      refine sobInvHloc_congr h2 ?_
      filter_upwards [hcap, eventually_relAt_trans hr] with y' h3 hr'
      have h4 : y' ∈ A.openDisc x := by rw [h.openDisc_eq]; exact hr'.2.1
      have h5 : y' ≠ x.1 := fun e => nodal_notMem_disk h0 hr'.mem_dom hr'.2.1 (e ▸ x.2)
      rw [h3, unglueCap, if_neg h5, unglueNeck, unglueVal, h.neck, stripExt_of_mem hr'.logE_mem,
        rd_liftSec hA ζ h0' h4, h.neck, weight_eq_βa β h0 hr'.chart_ne_zero]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      module
  · have hn : ∀ x, b.toPlumbing.at' x ≠ 0 → y ∉ 𝒟.disk x 1 := fun x h0 h' => hx ⟨x, h0, h'⟩
    have hyd : y ∈ 𝒟.dom b.toPlumbing := fun x h0 h' =>
      hn x h0 (cdisk_subset_disk (b.toPlumbing.norm_lt x) h')
    refine SecClassAt.congr (hc y hyd) ?_
    filter_upwards [eventually_near hyd hn] with y' ⟨h1, h2⟩
    conv_lhs => rw [← totalGlue_unglueSec hA b.2 hβ hζ]
    exact liftSec_totalGlue_near h hβ h1 h2

include h hβ hD hs in
/-- **Levels of the gluing**: a section `η` with `π_a η = η` is of class `(k, δ)` if and only if
`⊕_a η` is. -/
theorem secClass_iff_glued (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    {η : Section E X} (hη : η ∈ fixedSections hD hs hβ hu.continuous) :
    SecClass k δ u η ↔ A.GluedSecClass 𝒟 b k δ (A.totalGlue β b.1 η) := by
  refine ⟨gluedSecClass_totalGlue h hβ hk hu, fun hc => ?_⟩
  have h1 := secClass_unglueSec h hβ hk hδ hu
    (isGluedSection_totalGlue hβ h.disjointNecks b.2 hu.continuous hη.1 hη.2.1) hc
  rwa [← projSec_eq_unglue h.disjointNecks b.2 hβ hD hs hu.continuous hη.1, hη.2.2] at h1

include h hβ in
/-- **`⊕̂_a ξ` is of class `(k, δ)`** if `ξ` is. -/
theorem gluedFormClass_hatTotalGlue (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X}
    (ha : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (hξ : FormClass u k δ ξ) :
    A.GluedFormClass JJ 𝒟 b k δ (A.hatTotalGlue β b.1 ξ) := by
  intro p hp
  by_cases hx : ∃ x, b.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    have hr := relAt_of_mem_dom hp h0 hx
    have hx' : p ∈ A.openDisc x := by rwa [h.openDisc_eq]
    have hq : 𝒟.trans b.toPlumbing x p ∈ (A.neck (partner x)).source := by
      rw [h.neck]; exact hr.2.2.1.1
    have hpn := nodal_notMem_disk h0 hp hx
    have hqn := nodal_notMem_disk hr.symm.1 hr.symm.mem_dom hr.symm.2.1
    refine ⟨fun _ => ?_, fun hn => absurd hn hpn⟩
    have hanti : ∀ y ∉ nodalPts X, JJ.IsAnti (A.liftForm JJ b.1 (A.hatTotalGlue β b.1 ξ)) y :=
      fun y hy => isAnti_liftForm h.disjointNecks (fun z hz hz' v => by
        rw [hatTotalGlue_core hz]; exact ha z hz' v) hy
    rw [formReg_iff_nval hu hx'.1 (fun e => hpn (e ▸ x.2)) (eventually_anti hanti hpn)]
    have h1 := (formReg_iff_nval hu hx'.1 (fun e => hpn (e ▸ x.2)) (eventually_anti ha hpn)).1
      (hξ.1 p hpn)
    have h2 := (formReg_iff_nval hu hq (fun e => hqn (e ▸ (partner x).2))
      (eventually_anti ha hqn)).1 (hξ.1 _ hqn)
    refine sobInvHloc_congr (hloc_weight_sum hβ hr h1
      (LocClass.clm h2 (-ContinuousLinearMap.id ℝ E))) ?_
    filter_upwards [eventually_relAt_trans hr] with p' hr'
    have h3 : p' ≠ x.1 := fun e => nodal_notMem_disk h0 hr'.mem_dom hr'.2.1 (e ▸ x.2)
    rw [nval_liftForm h.disjointNecks _ (at_ne_zero_iff.1 h0)
      (by rw [h.openDisc_eq]; exact hr'.2.1) h3, h.neck, hr'.hatTotalGlue_read h]
    rfl
  · refine FormClassAt.congr (formClass_iff_forall.1 hξ p) ?_
    filter_upwards [eventually_near hp fun x h0 h' => hx ⟨x, h0, h'⟩] with p' ⟨h1, h2⟩
      using (liftForm_hatTotalGlue_near h hβ ha h1 h2).symm

include h hβ in
/-- **The inverse of the hat gluing is of class `(k, δ)`** if the form over `S_a` is. -/
theorem formClass_hatUnglue (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ)
    {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)} (hζ : A.IsGluedForm JJ b.1 ζ)
    (hc : A.GluedFormClass JJ 𝒟 b k δ ζ) : FormClass u k δ (A.hatUnglue JJ β b.1 ζ) := by
  have hA := h.disjointNecks
  have hanti : ∀ y ∉ nodalPts X, JJ.IsAnti (A.hatUnglue JJ β b.1 ζ) y := fun y hy =>
    isAnti_hatUnglue hA hζ.core_anti hy
  have hanti' : ∀ y ∉ nodalPts X, JJ.IsAnti (A.liftForm JJ b.1 ζ) y := fun y hy =>
    isAnti_liftForm hA hζ.core_anti hy
  rw [formClass_iff_forall]
  intro y
  by_cases hx : ∃ x, b.toPlumbing.at' x ≠ 0 ∧ y ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    have h0' := at_ne_zero_iff.1 h0
    have hR := four_lt_lenAt b.2 h0'
    have hyo : y ∈ A.openDisc x := by rwa [h.openDisc_eq]
    rcases le_or_gt ‖𝒟.chart x y‖ ‖b.toPlumbing.at' x‖ with hy | hy
    · -- the form vanishes near `y`
      refine FormClassAt.congr (formClass_iff_forall.1 (FormClass.zero (u := u) hδ) y) ?_
      filter_upwards [eventually_far h0 hx.1 hy, (isOpen_openDisc x).mem_nhds hyo] with y' h2 h3
      by_cases h4 : y' = x.1
      · subst h4
        rw [hatUnglue_node hA]; exact (hζ.core_node _ x.2).symm
      · have h5 := h2 (by rw [← h.neck]; exact neck_ne_zero h3.1 h4)
        rw [hatUnglue_of_mem hA ζ h0' h3 h4]
        ext v
        rw [capForm, h.neck, hatUnglueNeck, unglueVal, Neck.βa_zero hβ h5, Neck.F3_zero,
          antiExt_apply]
        simp [cmat_apply]
    · have hyd : y ∈ 𝒟.dom b.toPlumbing := (mem_dom_iff (disk_subset_cdisk _ _ hx)).2 fun _ => hy
      have hr := relAt_of_mem_dom hyd h0 hx
      have hyn := nodal_notMem_disk h0 hyd hx
      have hyx : y ≠ x.1 := fun e => hyn (e ▸ x.2)
      refine ⟨fun _ => ?_, fun hn => absurd hn hyn⟩
      rw [formReg_iff_nval hu hyo.1 hyx (eventually_anti hanti hyn)]
      have h1 := (formReg_iff_nval hu hyo.1 hyx (eventually_anti hanti' hyn)).1 ((hc y hyd).1 hyn)
      refine sobInvHloc_congr (sobInvHloc_mul (smoothNear_F3 (V := E) hβ hx.1 hr.chart_ne_zero
        (b.toPlumbing.at' x)) h1) ?_
      filter_upwards [eventually_relAt_trans hr] with y' hr'
      have h4 : y' ∈ A.openDisc x := by rw [h.openDisc_eq]; exact hr'.2.1
      have h5 : y' ≠ x.1 := fun e => nodal_notMem_disk h0 hr'.mem_dom hr'.2.1 (e ▸ x.2)
      rw [nval_hatUnglue hA b.2 hβ hζ h0' (openDisc_subset x h4) h5, nval_liftForm hA ζ h0' h4 h5,
        hatUnglueNeck, unglueVal, h.neck, stripExt_of_mem hr'.logE_mem,
        weight_eq_βa β h0 hr'.chart_ne_zero]
      simp
  · have hn : ∀ x, b.toPlumbing.at' x ≠ 0 → y ∉ 𝒟.disk x 1 := fun x h0 h' => hx ⟨x, h0, h'⟩
    have hyd : y ∈ 𝒟.dom b.toPlumbing := fun x h0 h' =>
      hn x h0 (cdisk_subset_disk (b.toPlumbing.norm_lt x) h')
    refine FormClassAt.congr (hc y hyd) ?_
    filter_upwards [eventually_near hyd hn] with y' ⟨h1, h2⟩
    conv_lhs => rw [← hatTotalGlue_hatUnglue (JJ := JJ) hA b.2 hβ hζ]
    exact liftForm_hatTotalGlue_near h hβ hanti h1 h2

include h hβ hD hs in
/-- **Levels of the hat gluing**: a form `ξ` with `ρ_a ξ = ξ` is of class `(k, δ)` if and only if
`⊕̂_a ξ` is. -/
theorem formClass_iff_glued (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
    (hδ : 0 ≤ δ) {ξ : Form E X}
    (hξ : ξ ∈ fixedForms JJ h.disjointNecks hD hs hβ hu) :
    FormClass u k δ ξ ↔ A.GluedFormClass JJ 𝒟 b k δ (A.hatTotalGlue β b.1 ξ) := by
  refine ⟨gluedFormClass_hatTotalGlue h hβ hu hξ.1.anti, fun hc => ?_⟩
  have h1 := formClass_hatUnglue h hβ hu hδ
    (isGluedForm_hatTotalGlue hβ h.disjointNecks b.2 hu hS hξ.1) hc
  rwa [← projForm_eq_unglue h.disjointNecks b.2 hβ hD hs hξ.1, hξ.2] at h1

/-! ## 6. The bijections on the levels -/

/-- The sections `η` with `π_a η = η` of class `(k, δ)`. -/
def fixedSectionLevel (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u) :
    Submodule ℝ (fixedSections hD hs hβ hu.continuous) where
  carrier := {η | SecClass k δ u η.1}
  zero_mem' := SecClass.zero hδ
  add_mem' h h' := SecClass.add hk hu h h'
  smul_mem' c _ h := SecClass.smul h c

include h in
/-- The sections over `S_a` of class `(k, δ)`. -/
def gluedSectionLevel (b : GluingPar X) (hk : 3 ≤ k) (hδ : 0 ≤ δ)
    (hu : MapClass (E := E) k δ u) : Submodule ℝ (A.gluedSections b.1) where
  carrier := {ζ | A.GluedSecClass 𝒟 b k δ ζ.1}
  zero_mem' p _ := by
    have h0 := liftSec_smul (a := b.1) h.disjointNecks 0
      (0 : Section E X × (nodalPts X → ℝ × ℝ → E))
    rw [zero_smul, zero_smul] at h0
    change SecClassAt u k δ (A.liftSec b.1 0) p
    rw [h0]; exact SecClass.zero hδ p
  add_mem' {ζ ζ'} hζ hζ' p hp := by
    change SecClassAt u k δ (A.liftSec b.1 (ζ.1 + ζ'.1)) p
    rw [liftSec_add h.disjointNecks]; exact (hζ p hp).add hk hu (hζ' p hp)
  smul_mem' c ζ hζ p hp := by
    change SecClassAt u k δ (A.liftSec b.1 (c • ζ.1)) p
    rw [liftSec_smul h.disjointNecks]; exact (hζ p hp).smul c

/-- **`⊕_a` is a linear bijection** from the sections `η` of class `(k, δ)` with equal values at the
nodal pairs and `π_a η = η` onto the sections of class `(k, δ)` over `S_a`; for `k = 3 + n` and
`δ = δ_n` this is the level `n`. -/
def totalGlueClassEquiv (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    fixedSectionLevel hβ hD hs hk hδ hu ≃ₗ[ℝ] gluedSectionLevel h b hk hδ hu :=
  (totalGlueEquiv h.disjointNecks hD hs hβ hu.continuous hun).ofSubmodules _ _ (by
    ext ζ
    constructor
    · rintro ⟨η, hη, rfl⟩
      exact (secClass_iff_glued h hβ hD hs hk hδ hu η.2).1 hη
    · intro hζ
      obtain ⟨η, rfl⟩ :=
        (totalGlueEquiv h.disjointNecks hD hs hβ hu.continuous hun).surjective ζ
      exact ⟨η, (secClass_iff_glued h hβ hD hs hk hδ hu η.2).2 hζ, rfl⟩)

/-- The forms `ξ` with `ρ_a ξ = ξ` of class `(k, δ)`. -/
def fixedFormLevel (JJ : ComplexAlong (E := E) u) (hA : A.DisjointNecks) (k : ℕ) (hδ : 0 ≤ δ)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) : Submodule ℝ (fixedForms JJ hA hD hs hβ hu) where
  carrier := {ξ | FormClass u k δ ξ.1}
  zero_mem' := FormClass.zero hδ
  add_mem' {ξ ξ'} h h' := formClass_iff_forall.2 fun y =>
    (formClass_iff_forall.1 h y).add hu ξ'.2.1.anti (formClass_iff_forall.1 h' y)
  smul_mem' c _ h := formClass_iff_forall.2 fun y => (formClass_iff_forall.1 h y).smul c

include h in
/-- The `(0,1)`-forms over `S_a` of class `(k, δ)`. -/
def gluedFormLevel (JJ : ComplexAlong (E := E) u) (b : GluingPar X) (k : ℕ) (hδ : 0 ≤ δ)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) : Submodule ℝ (A.gluedForms JJ b.1) where
  carrier := {ζ | A.GluedFormClass JJ 𝒟 b k δ ζ.1}
  zero_mem' p _ := by
    have h0 := liftForm_smul (JJ := JJ) (a := b.1) h.disjointNecks 0
      (0 : Form E X × (nodalPts X → ℝ × ℝ → E))
    rw [zero_smul, zero_smul] at h0
    change FormClassAt u k δ (A.liftForm JJ b.1 0) p
    rw [h0]; exact formClass_iff_forall.1 (FormClass.zero hδ) p
  add_mem' {ζ ζ'} hζ hζ' p hp := by
    change FormClassAt u k δ (A.liftForm JJ b.1 (ζ.1 + ζ'.1)) p
    rw [liftForm_add h.disjointNecks]
    exact (hζ p hp).add (JJ := JJ) hu
      (fun y hy => isAnti_liftForm h.disjointNecks ζ'.2.core_anti hy) (hζ' p hp)
  smul_mem' c ζ hζ p hp := by
    change FormClassAt u k δ (A.liftForm JJ b.1 (c • ζ.1)) p
    rw [liftForm_smul h.disjointNecks]; exact (hζ p hp).smul c

/-- **`⊕̂_a` is a linear bijection** from the `(0,1)`-forms `ξ` of class `(k, δ)` with `ρ_a ξ = ξ`
onto the `(0,1)`-forms of class `(k, δ)` over `S_a`; for `k = 2 + n` and `δ = δ_n` this is the level
`n`. -/
def hatTotalGlueClassEquiv (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
    (hδ : 0 ≤ δ) :
    fixedFormLevel hβ hD hs JJ h.disjointNecks k hδ hu ≃ₗ[ℝ] gluedFormLevel h JJ b k hδ hu :=
  (hatTotalGlueEquiv JJ h.disjointNecks hD hs hβ hu hS).ofSubmodules _ _ (by
    ext ζ
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact (formClass_iff_glued h hβ hD hs hu hS hδ ξ.2).1 hξ
    · intro hζ
      obtain ⟨ξ, rfl⟩ := (hatTotalGlueEquiv JJ h.disjointNecks hD hs hβ hu hS).surjective ζ
      exact ⟨ξ, (formClass_iff_glued h hβ hD hs hu hS hδ ξ.2).2 hζ, rfl⟩)

end Fixed

end HolAtlas

end GWMemoir.General
