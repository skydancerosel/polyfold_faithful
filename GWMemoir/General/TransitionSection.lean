import GWMemoir.General.TransitionLogarithm

/-!
# The section determined by a map near the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13, Lemma 3.17: the
section `η'` with `⊕_a exp_u(η') = v` is determined by `v` and by `π_a η' = η'`.

Let `u : S → Q` be a map on the noded surface, `a` a gluing parameter, and `V : S → Q` a map with `V(p) = V(q)` for
the points `p`, `q` which are identified in the glued surface `S_a`.  The section

  `η(y) = Tψ(u(y))⁻¹ (κ ψ(V(y)) + (1 - κ) γ_x - ψ(u(y)))`   on the discs `D_x`,
  `η(y) = exp_{u(y)}⁻¹(V(y))`                              elsewhere,

with the cut-off `κ` of the necks and vectors `γ_x`, `x ∈ |D|`, is a continuous section along `u` with equal values
at the nodal pairs, and `⊕_a exp_u(π_a η) = V`.

## Main results

* `NearSec.IsReadable`: the conditions on `(a, V, γ)`; `NearSec.nearSec`: the section `η`;
* `NearSec.isContSection_nearSec`, `NearSec.isMatchingSection_nearSec`;
* **`NearSec.preGlue_projSec`**: `⊕_a exp_u(π_a η) = V` on `S°_a`;
* **`NearSec.projSec_eq_of_preGlue`**: `π_a η = ξ` if `π_a ξ = ξ` and `⊕_a exp_u(ξ) = V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {u : S.S → Q}

namespace NearSec

/-- The radius of the gluing parameter of a node. -/
lemma four_lt_radius {a : GluingPar S} {x : nodalPts S} (h0 : a.toPlumbing.at' x ≠ 0) :
    4 < radius (a.toPlumbing.at' x) := by
  rw [radius_at h0]; exact four_lt_lenAt a.2 (at_ne_zero_iff.1 h0)

lemma norm_eq_exp_radius {z : ℂ} (hz : z ≠ 0) : ‖z‖ = Real.exp (-2 * Real.pi * radius z) :=
  (radius_eq_iff hz).1 rfl

lemma norm_lt_of_radius_lt {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (h : radius z < radius c) : ‖c‖ < ‖z‖ := by
  rw [norm_eq_exp_radius hc]; exact (radius_lt_iff hz).1 h

/-- `|z| ≥ 1/4` gives `s < 1`. -/
lemma radius_lt_one {z : ℂ} (h : 1 / 4 ≤ ‖z‖) : radius z < 1 := by
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  refine (radius_lt_iff hz).2 (lt_of_lt_of_le ?_ h)
  have h1 : (4 : ℝ) < Real.exp (2 * Real.pi) := by
    have := Real.add_one_le_exp (2 * Real.pi); linarith [Real.pi_gt_three]
  have h2 : Real.exp (-2 * Real.pi * 1) = (Real.exp (2 * Real.pi))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h2, one_div]; exact inv_strictAnti₀ (by norm_num) h1

variable (𝒟 : SmallDiskStructure S) (A : HolAtlas (E := E) S u) {L : LocalAddition E Q} {g : RiemMetric E Q}
  (ρ : ExpRadius L g)

/-- **The conditions on `(a, V, γ)`**: `V` is on the core, with the discs `{|z_x| < 1/4}` removed, near `u`, in the
sense of the exponential map; it maps the ends of the necks into the domains of the charts, and it defines a
continuous map on the noded surface `S_a`. -/
structure IsReadable (a : GluingPar S) (V : S.S → Q) (γ : nodalPts S → E) : Prop where
  far : ∀ y, (∀ x, y ∉ 𝒟.disk x (1 / 4)) → (u y, V y) ∈ ρ.pair.target
  ann : ∀ x, ∀ y ∈ 𝒟.cdisk x 1, 1 / 4 ≤ ‖𝒟.chart x y‖ → (u y, V y) ∈ ρ.affineSet (A.neckQ x)
  near : ∀ x, ∀ y ∈ 𝒟.cdisk x 1, y ∈ 𝒟.dom a.toPlumbing → (a.toPlumbing.at' x ≠ 0 →
    radius (𝒟.chart x y) ≤ radius (a.toPlumbing.at' x) / 2 + 7 / 4) → V y ∈ (A.neckQ x).source
  cont : ∀ y ∈ 𝒟.dom a.toPlumbing, ContinuousAt V y
  rel : ∀ x p q, 𝒟.RelAt a.toPlumbing x p q → V p = V q
  node : ∀ x : nodalPts S, a.toPlumbing.at' x = 0 → V x = V (partner x)
  partner : ∀ x, γ (partner x) = γ x

variable {𝒟 A ρ} {a : GluingPar S} {V : S.S → Q} {γ : nodalPts S → E}

variable (𝒟 A a V γ) in
/-- The reading `κ ψ(V) + (1 - κ) γ_x` on the disc `D_x`. -/
def capRead (x : nodalPts S) (y : S.S) : E :=
  capAtNeck (a.toPlumbing.at' x) (𝒟.chart x y) • A.neckQ x (V y) +
    (1 - capAtNeck (a.toPlumbing.at' x) (𝒟.chart x y)) • γ x

open Classical in
variable (𝒟 A ρ a V γ) in
/-- **The section `η`.** -/
def nearSec : Section E S := fun y =>
  if h : ∃ x, y ∈ 𝒟.disk x 1 then
    rdInv (A.neckQ h.choose) (u y) (capRead 𝒟 A a V γ h.choose y - A.neckQ h.choose (u y))
  else (show E from (ρ.log (u y, V y)).2)

section Values

variable (h : 𝒟.IsGluingData A) (hr : IsReadable 𝒟 A ρ a V γ) {x : nodalPts S} {y : S.S}

lemma nearSec_disk (hy : y ∈ 𝒟.disk x 1) :
    nearSec 𝒟 A ρ a V γ y = rdInv (A.neckQ x) (u y) (capRead 𝒟 A a V γ x y - A.neckQ x (u y)) := by
  have h : ∃ x, y ∈ 𝒟.disk x 1 := ⟨x, hy⟩
  have hx : h.choose = x := eq_of_mem (disk_subset_cdisk _ _ h.choose_spec) (disk_subset_cdisk _ _ hy)
  rw [nearSec, dif_pos h, hx]

include h in
/-- The reading of the section on the disc. -/
lemma rd_nearSec (hy : y ∈ 𝒟.disk x 1) : rd (A.neckQ x) (u y) (nearSec 𝒟 A ρ a V γ y) =
    capRead 𝒟 A a V γ x y - A.neckQ x (u y) := by
  rw [nearSec_disk hy]
  exact rd_rdInv (A.neckQ_mem x) (h.glueCharts.maps x y (disk_subset_cdisk _ _ hy)) _

/-- The cut-off is `1` on the outer half of the neck. -/
lemma cap_one (hz : 𝒟.chart x y ≠ 0) (hs : a.toPlumbing.at' x ≠ 0 →
    radius (𝒟.chart x y) ≤ radius (a.toPlumbing.at' x) / 2 + 1) :
    capAtNeck (a.toPlumbing.at' x) (𝒟.chart x y) = 1 := capAtNeck_one hz hs

lemma capRead_of_one (hκ : capAtNeck (a.toPlumbing.at' x) (𝒟.chart x y) = 1) :
    capRead 𝒟 A a V γ x y = A.neckQ x (V y) := by rw [capRead, hκ, one_smul, sub_self, zero_smul, add_zero]

lemma cap_far (hz : 1 / 4 ≤ ‖𝒟.chart x y‖) : capAtNeck (a.toPlumbing.at' x) (𝒟.chart x y) = 1 :=
  cap_one (norm_pos_iff.1 (by linarith)) fun h0 => by linarith [radius_lt_one hz, four_lt_radius h0]

include hr in
/-- **Off the discs `{|z_x| < 1/4}`** the section is the logarithm. -/
lemma nearSec_far (hL : ∀ x, L.IsAffineIn (A.neckQ x)) (hy : ∀ x, y ∉ 𝒟.disk x (1 / 4)) :
    nearSec 𝒟 A ρ a V γ y = (ρ.log (u y, V y)).2 := by
  by_cases h1 : ∃ x, y ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h1
    have hz : 1 / 4 ≤ ‖𝒟.chart x y‖ := not_lt.1 fun h2 => hy x ⟨hx.1, h2⟩
    rw [nearSec_disk hx, capRead_of_one (cap_far hz),
      (ρ.log_of_mem_affineSet (A.neckQ_mem x) (hL x) (hr.ann x y (disk_subset_cdisk _ _ hx) hz)).2]
  · exact dif_neg h1

end Values

/-! ## 1. Continuity and the nodal pairs -/

section Cont

variable (h : 𝒟.IsGluingData A) (hr : IsReadable 𝒟 A ρ a V γ) (hu : Continuous u)
  (hL : ∀ x, L.IsAffineIn (A.neckQ x)) {x : nodalPts S} {y : S.S}

lemma eventually_disk (hy : y ∈ 𝒟.disk x 1) : ∀ᶠ p in 𝓝 y, p ∈ 𝒟.disk x 1 := (isOpen_disk x 1).mem_nhds hy

include hr in
/-- The capped reading is continuous on the disc. -/
lemma continuousAt_capRead (hy : y ∈ 𝒟.disk x 1) : ContinuousAt (capRead 𝒟 A a V γ x) y := by
  have hch : ContinuousAt (𝒟.chart x) y := (𝒟.chart x).continuousAt hy.1
  have hκ : ContinuousAt (fun p => capAtNeck (a.toPlumbing.at' x) (𝒟.chart x p)) y :=
    ContinuousAt.comp (g := capAtNeck (a.toPlumbing.at' x)) (continuousAt_capAtNeck _ _) hch
  by_cases hs : a.toPlumbing.at' x ≠ 0 → 𝒟.chart x y ≠ 0 ∧
      radius (𝒟.chart x y) ≤ radius (a.toPlumbing.at' x) / 2 + 7 / 4
  · have hd : y ∈ 𝒟.dom a.toPlumbing := (mem_dom_iff (disk_subset_cdisk _ _ hy)).2 fun h0 =>
      norm_lt_of_radius_lt h0 (hs h0).1 (by linarith [(hs h0).2, four_lt_radius h0])
    have hV := hr.near x y (disk_subset_cdisk _ _ hy) hd fun h0 => (hs h0).2
    have h1 : ContinuousAt (fun p => A.neckQ x (V p)) y :=
      ((A.neckQ x).continuousAt hV).comp (hr.cont y hd)
    exact (hκ.smul h1).add ((continuousAt_const.sub hκ).smul continuousAt_const)
  · obtain ⟨h0, h2⟩ := Classical.not_imp.1 hs
    have h3 : ∀ᶠ z in 𝓝 (𝒟.chart x y), z ≠ 0 → radius (a.toPlumbing.at' x) / 2 + 3 / 2 < radius z := by
      by_cases hz : 𝒟.chart x y = 0
      · rw [hz]; exact eventually_radius_gt _
      · have h4 : radius (a.toPlumbing.at' x) / 2 + 7 / 4 < radius (𝒟.chart x y) :=
          not_le.1 fun h5 => h2 ⟨hz, h5⟩
        filter_upwards [(contDiffAt_radius hz).continuousAt.eventually_const_lt
          (show radius (a.toPlumbing.at' x) / 2 + 3 / 2 < radius (𝒟.chart x y) by linarith)] with z hz _ using hz
    refine (continuousAt_const (y := γ x)).congr ?_
    filter_upwards [hch.eventually h3] with p hp
    rw [capRead, capAtNeck_zero h0 fun h => (hp h).le, zero_smul, sub_zero, one_smul, zero_add]

include h hr hu hL in
/-- **`η` is a continuous section along `u`.** -/
theorem isContSection_nearSec : IsContSection u (nearSec 𝒟 A ρ a V γ) := by
  refine isContSection_of_rd hu fun y => ?_
  by_cases hy : ∃ x, y ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := hy
    have hs := h.glueCharts.maps x y (disk_subset_cdisk _ _ hx)
    refine ⟨A.neckQ x, A.neckQ_mem x, hs, ?_⟩
    have h2 : ContinuousAt (fun p => A.neckQ x (u p)) y := ((A.neckQ x).continuousAt hs).comp hu.continuousAt
    refine ((continuousAt_capRead hr hx).sub h2).congr ?_
    filter_upwards [eventually_disk hx] with p hp using (rd_nearSec h hp).symm
  · have h1 : ∀ x, y ∉ 𝒟.cdisk x (1 / 4) := fun x hx => hy ⟨x, cdisk_subset_disk (by norm_num) hx⟩
    have h2 : ∀ᶠ p in 𝓝 y, ∀ x, p ∉ 𝒟.disk x (1 / 4) := by
      refine eventually_all.2 fun x => ?_
      filter_upwards [(isClosed_cdisk (𝒟 := 𝒟) x (by norm_num : (1 / 4 : ℝ) ≤ 1)).isOpen_compl.mem_nhds (h1 x)]
        with p hp hp' using hp (disk_subset_cdisk _ _ hp')
    have hm := hr.far y h2.self_of_nhds
    have hd : y ∈ 𝒟.dom a.toPlumbing := fun x h0 hx => h1 x (cdisk_mono (by
      have h3 := norm_eq_exp_radius h0
      have h4 := radius_lt_one (z := (1 / 4 : ℂ)) (by norm_num)
      have h5 := norm_lt_of_radius_lt (z := (1 / 4 : ℂ)) h0 (by norm_num) (by linarith [four_lt_radius h0])
      norm_num at h5 ⊢
      exact h5.le) hx)
    set ψ := chartAt E (u y)
    have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
    have hs : u y ∈ ψ.source := mem_chart_source E (u y)
    refine ⟨ψ, hψ, hs, ?_⟩
    have h3 : ContinuousAt (fun p => (u p, V p)) y := hu.continuousAt.prodMk (hr.cont y hd)
    have h4 : ContinuousAt (fun p => vecCoord ψ (ρ.log (u p, V p))) y :=
      ContinuousAt.comp (g := fun w => vecCoord ψ (ρ.log w)) (f := fun p => (u p, V p))
        (ρ.contMDiffAt_rd_log hψ hm hs).continuousAt h3
    refine h4.congr ?_
    filter_upwards [h3.eventually (ρ.pair.open_target.mem_nhds hm), h2] with p hp hp'
    rw [ρ.vecCoord_log hp, nearSec_far hr hL hp']

include h hr in
/-- **`η` has equal values at the nodal pairs**, if `u` has. -/
theorem isMatchingSection_nearSec (hun : ∀ x y, s(x, y) ∈ S.nodes → u x = u y) :
    IsMatchingSection S (nearSec 𝒟 A ρ a V γ) := by
  intro x y hxy
  let x' : nodalPts S := ⟨x, _, hxy, Sym2.mem_mk_left _ _⟩
  let y' : nodalPts S := ⟨y, _, hxy, Sym2.mem_mk_right _ _⟩
  have hy : y' = partner x' := mem_nodes_iff.1 hxy
  have h1 : 𝒟.chart x' x = 0 := 𝒟.zero x'
  have h2 : 𝒟.chart y' y = 0 := 𝒟.zero y'
  have e : u x = u y := hun x y hxy
  have e2 : A.neckQ y' = A.neckQ x' := by rw [hy]; exact h.glueCharts.partner x'
  have e3 : γ y' = γ x' := by rw [hy]; exact hr.partner x'
  have e4 : a.toPlumbing.at' y' = a.toPlumbing.at' x' := by rw [hy]; exact a.toPlumbing.at_partner x'
  have e5 : a.toPlumbing.at' x' = 0 → V x = V y := fun h0 => (hr.node x' h0).trans (by rw [← hy])
  have key : capRead 𝒟 A a V γ x' x = capRead 𝒟 A a V γ y' y := by
    rw [capRead, capRead, h1, h2, e2, e3, e4]
    by_cases h0 : a.toPlumbing.at' x' = 0
    · rw [e5 h0]
    · rw [capAtNeck_z_zero h0, zero_smul, zero_smul]
  change nearSec 𝒟 A ρ a V γ x = nearSec 𝒟 A ρ a V γ y
  rw [nearSec_disk (x := x') (self_mem_disk x' one_pos), nearSec_disk (x := y') (self_mem_disk y' one_pos), key, e2, e]

end Cont

/-! ## 2. The glued map -/

section Glue

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (h : 𝒟.IsGluingData A) (hr : IsReadable 𝒟 A ρ a V γ)
  {x : nodalPts S} {y : S.S}

/-- The weight of a point beyond `s = R/2 + 1` vanishes. -/
lemma smul_congr_weight (hβ : IsCutoff β) {c z : ℂ} (hz : z ≠ 0) {v w : E}
    (hvw : capAtNeck c z = 1 → v = w) : weight β c z • v = weight β c z • w := by
  by_cases h1 : radius z ≤ radius c / 2 + 1
  · rw [hvw (capAtNeck_one hz fun _ => h1)]
  · rw [weight, hβ.zero_of_ge (by linarith), zero_smul, zero_smul]

include hβ h hr in
/-- **On the necks** the glued section `⊕_a η` is read as `ψ(V) - ψ(⊕_a u)`. -/
theorem glueRead_nearSec (h0 : a.toPlumbing.at' x ≠ 0) (hx : y ∈ 𝒟.disk x 1) (hy : y ∈ 𝒟.dom a.toPlumbing) :
    A.neckQ x (𝒟.preGlue a.toPlumbing β A.neckQ u y) + 𝒟.glueRead a.toPlumbing β A.neckQ u
      (nearSec 𝒟 A ρ a V γ) x y = A.neckQ x (V y) := by
  have hR := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hy h0)
  set q := 𝒟.trans a.toPlumbing x y with hq
  have hR' := hR.symm
  have p1 : A.neckQ (partner x) = A.neckQ x := h.glueCharts.partner x
  have w1 : weight β (a.toPlumbing.at' x) (𝒟.chart (partner x) q) =
      1 - weight β (a.toPlumbing.at' x) (𝒟.chart x y) := weight_partner hβ h0 hR.2.2.2
  have r1 : rd (A.neckQ x) (u y) (nearSec 𝒟 A ρ a V γ y) = capRead 𝒟 A a V γ x y - A.neckQ x (u y) :=
    rd_nearSec h hx
  have r2 : rd (A.neckQ x) (u q) (nearSec 𝒟 A ρ a V γ q) =
      capRead 𝒟 A a V γ (partner x) q - A.neckQ x (u q) := by
    have := rd_nearSec (ρ := ρ) (a := a) (V := V) (γ := γ) h hR'.2.1
    rwa [p1] at this
  have s1 := smul_congr_weight hβ (c := a.toPlumbing.at' x) hR.chart_ne_zero (v := capRead 𝒟 A a V γ x y) (w := A.neckQ x (V y))
    fun hκ => capRead_of_one hκ
  have s2 := smul_congr_weight hβ (c := a.toPlumbing.at' x) hR'.chart_ne_zero (v := capRead 𝒟 A a V γ (partner x) q)
    (w := A.neckQ x (V y)) fun hκ => by
      rw [capRead_of_one (by rw [a.toPlumbing.at_partner]; exact hκ), p1, hr.rel x y q hR]
  rw [w1] at s2
  rw [preGlue_of_mem h0 hx, (A.neckQ x).right_inv (by rw [h.onto]; trivial), glueRead, ← hq, r1, r2, smul_sub,
    smul_sub, s1, s2]
  module

variable {σ : ℝ} {T : Set S.S} (hD : A.DeepNecks σ T) (hs : HolAtlas.SmallFor σ a.1) (hu : Continuous u)
  (hun : ∀ x y, s(x, y) ∈ S.nodes → u x = u y) (hL : ∀ x, L.IsAffineIn (A.neckQ x))

include hβ h hD hs hu in
/-- `⊕_a (π_a η) = ⊕_a η`, for the readings on the necks. -/
lemma glueRead_projSec {η : Section E S} (hc : IsContSection u η) (hm : IsMatchingSection S η)
    (hun : ∀ x y, s(x, y) ∈ S.nodes → u x = u y)
    (h0 : a.toPlumbing.at' x ≠ 0) (hx : y ∈ 𝒟.disk x 1) (hy : y ∈ 𝒟.dom a.toPlumbing) :
    𝒟.glueRead a.toPlumbing β A.neckQ u (HolAtlas.projSec A β a.1 η) x y =
      𝒟.glueRead a.toPlumbing β A.neckQ u η x y := by
  rw [← rd_glueSection h hβ hu hc hm h0 hx hy, ← rd_glueSection h hβ hu
    (isContSection_projSec hD hs hβ hu hc) (isMatchingSection_projSec hD hs hun hm) h0 hx hy,
    glueSection, glueSection, totalGlue_projSec h.disjointNecks hβ hD hs hu hc hm]

include hβ h hD hs hu in
/-- `π_a η = η` on the core. -/
lemma projSec_core {η : Section E S} (hc : IsContSection u η) (hm : IsMatchingSection S η)
    (hun : ∀ x y, s(x, y) ∈ S.nodes → u x = u y) (hy : ∀ x, a.toPlumbing.at' x ≠ 0 → y ∉ 𝒟.disk x 1) :
    HolAtlas.projSec A β a.1 η y = η y := by
  have hy' : y ∈ A.glueCore a.1 := (mem_glueCore_iff_disk h).2 hy
  rw [← glueSection_core h hβ hu hc hm hy', ← glueSection_core h hβ hu
    (isContSection_projSec hD hs hβ hu hc) (isMatchingSection_projSec hD hs hun hm) hy',
    glueSection, glueSection, totalGlue_projSec h.disjointNecks hβ hD hs hu hc hm]

include hβ h hD hs hu in
/-- `π_a` is a projection. -/
lemma projSec_projSec {η : Section E S} (hc : IsContSection u η) (hm : IsMatchingSection S η) :
    HolAtlas.projSec A β a.1 (HolAtlas.projSec A β a.1 η) = HolAtlas.projSec A β a.1 η := by
  rw [projSec_eq_unglue h.disjointNecks a.2 hβ hD hs hu (isContSection_projSec hD hs hβ hu hc),
    totalGlue_projSec h.disjointNecks hβ hD hs hu hc hm, ← projSec_eq_unglue h.disjointNecks a.2 hβ hD hs hu hc]

include hβ h hr hD hs hu hun hL in
/-- **`⊕_a exp_u(π_a η) = V` on `S°_a`**, if `π_a η` is small on the discs. -/
theorem preGlue_projSec
    (hsm : 𝒟.SmallOnDisks L A.neckQ u (HolAtlas.projSec A β a.1 (nearSec 𝒟 A ρ a V γ)))
    (hy : y ∈ 𝒟.dom a.toPlumbing) : 𝒟.preGlue a.toPlumbing β A.neckQ
      (expMap L u (HolAtlas.projSec A β a.1 (nearSec 𝒟 A ρ a V γ))) y = V y := by
  have hc := isContSection_nearSec h hr hu hL
  have hm := isMatchingSection_nearSec h hr hun
  by_cases h1 : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ y ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h1
    have hR := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hy h0)
    have e := chart_gluedMap_expMap hβ hsm h0 hx hy
    rw [gluedMap_proj hβ (glueCharts_expMap hsm) hy, gluedMap_proj hβ hsm.charts hy,
      glueRead_projSec hβ h hD hs hu hc hm hun h0 hx hy, glueRead_nearSec hβ h hr h0 hx hy] at e
    refine (A.neckQ x).injOn ?_ ?_ e
    · rw [preGlue_of_mem h0 hx]; exact (A.neckQ x).map_target (by rw [h.onto]; trivial)
    · by_cases h2 : radius (𝒟.chart x y) ≤ radius (a.toPlumbing.at' x) / 2 + 7 / 4
      · exact hr.near x y (disk_subset_cdisk _ _ hx) hy fun _ => h2
      · have h3 := radius_mul hR.chart_ne_zero hR.symm.chart_ne_zero
        rw [hR.2.2.2] at h3
        have h4 := hr.near (partner x) _ (disk_subset_cdisk _ _ hR.symm.2.1) hR.symm.mem_dom fun _ => by
          rw [a.toPlumbing.at_partner]; linarith [four_lt_radius h0]
        rw [hr.rel x _ _ hR, ← h.glueCharts.partner x]; exact h4
  · have h2 : ∀ x, a.toPlumbing.at' x ≠ 0 → y ∉ 𝒟.disk x 1 := fun x h0 hx => h1 ⟨x, h0, hx⟩
    rw [preGlue_of_notMem h2]
    have e := projSec_core (β := β) hβ h hD hs hu hc hm hun h2
    by_cases h3 : ∃ x, y ∈ 𝒟.disk x (1 / 4)
    · obtain ⟨x, hx⟩ := h3
      have hx1 : y ∈ 𝒟.disk x 1 := disk_mono (by norm_num) hx
      have h0 : a.toPlumbing.at' x = 0 := by_contra fun h0 => h2 x h0 hx1
      obtain ⟨k1, k2⟩ := hsm.chart_expMap (disk_subset_cdisk _ _ hx1)
      refine (A.neckQ x).injOn k1 (hr.near x y (disk_subset_cdisk _ _ hx1) hy fun h => absurd h0 h) ?_
      rw [k2, e, rd_nearSec h hx1, capRead_of_one (by rw [h0, capAtNeck_c_zero])]
      abel
    · have h4 : ∀ x, y ∉ 𝒟.disk x (1 / 4) := fun x hx => h3 ⟨x, hx⟩
      have h5 := hr.far y h4
      rw [expMap, vecAt, e, nearSec_far hr hL h4]
      have h6 := ρ.ex_log h5
      have h7 : (⟨u y, (ρ.log (u y, V y)).2⟩ : TangentBundle 𝓘(ℝ, E) Q) = ρ.log (u y, V y) := by
        conv_rhs => rw [show ρ.log (u y, V y) = ⟨(ρ.log (u y, V y)).1, (ρ.log (u y, V y)).2⟩ from rfl]
        have h8 : (ρ.log (u y, V y)).1 = u y := ρ.log_proj h5
        rw [h8]
      rw [h7]; exact h6

include hβ h hr hD hs hu hun hL in
/-- **Uniqueness**: `π_a η = ξ` if `π_a ξ = ξ`, `ξ` is short and `⊕_a exp_u(ξ) = V`. -/
theorem projSec_eq_of_preGlue {ξ : Section E S} (hξ : ξ ∈ HolAtlas.fixedSections hD hs hβ hu)
    (hsm : 𝒟.SmallOnDisks L A.neckQ u ξ) (hn : ∀ z, metricNorm g (vecAt u ξ z) < ρ.ε)
    (hV : ∀ y ∈ 𝒟.dom a.toPlumbing, 𝒟.preGlue a.toPlumbing β A.neckQ (expMap L u ξ) y = V y) :
    HolAtlas.projSec A β a.1 (nearSec 𝒟 A ρ a V γ) = ξ := by
  have hc := isContSection_nearSec h hr hu hL
  have hm := isMatchingSection_nearSec h hr hun
  have hκ : 𝒟.AgreesOn S.j := agreesOn_j
  have h1 : HolAtlas.projSec A β a.1 (nearSec 𝒟 A ρ a V γ) ∈ HolAtlas.fixedSections hD hs hβ hu :=
    ⟨isContSection_projSec hD hs hβ hu hc, isMatchingSection_projSec hD hs hun hm,
      projSec_projSec hβ h hD hs hu hc hm⟩
  refine congrArg Subtype.val (a₁ := (⟨_, h1⟩ : HolAtlas.fixedSections hD hs hβ hu)) (a₂ := ⟨ξ, hξ⟩)
    ((glueSectionEquiv h hβ hD hs hκ hu hun).injective (Subtype.ext ?_))
  rw [glueSectionEquiv_apply, glueSectionEquiv_apply]
  funext P
  obtain ⟨y, hy, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) P
  by_cases h2 : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ y ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h2
    have hs1 : 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing y) ∈ (A.neckQ x).source := by
      rw [gluedMap_proj hβ hsm.charts hy, preGlue_of_mem h0 hx]
      exact (A.neckQ x).map_target (by rw [h.onto]; trivial)
    refine rd_injective (A.neckQ_mem x) hs1 ?_
    rw [rd_glueSection h hβ hu h1.1 h1.2.1 h0 hx hy, rd_glueSection h hβ hu hξ.1 hξ.2.1 h0 hx hy,
      glueRead_projSec hβ h hD hs hu hc hm hun h0 hx hy]
    have e := chart_gluedMap_expMap hβ hsm h0 hx hy
    rw [gluedMap_proj hβ (glueCharts_expMap hsm) hy, gluedMap_proj hβ hsm.charts hy, hV y hy,
      ← glueRead_nearSec hβ h hr h0 hx hy] at e
    exact add_left_cancel e
  · have h3 : ∀ x, a.toPlumbing.at' x ≠ 0 → y ∉ 𝒟.disk x 1 := fun x h0 hx => h2 ⟨x, h0, hx⟩
    have h4 : y ∈ A.glueCore a.1 := (mem_glueCore_iff_disk h).2 h3
    rw [glueSection_core h hβ hu h1.1 h1.2.1 h4, glueSection_core h hβ hu hξ.1 hξ.2.1 h4,
      projSec_core hβ h hD hs hu hc hm hun h3]
    have e : expMap L u ξ y = V y := by rw [← hV y hy, preGlue_of_notMem h3]
    by_cases h5 : ∃ x, y ∈ 𝒟.disk x (1 / 4)
    · obtain ⟨x, hx⟩ := h5
      have hx1 : y ∈ 𝒟.disk x 1 := disk_mono (by norm_num) hx
      have h0 : a.toPlumbing.at' x = 0 := by_contra fun h0 => h3 x h0 hx1
      refine rd_injective (A.neckQ_mem x) (h.glueCharts.maps x y (disk_subset_cdisk _ _ hx1)) ?_
      rw [rd_nearSec h hx1, capRead_of_one (by rw [h0, capAtNeck_c_zero]), ← e,
        (hsm.chart_expMap (disk_subset_cdisk _ _ hx1)).2]
      abel
    · rw [nearSec_far hr hL fun x hx => h5 ⟨x, hx⟩, ← e]
      have h6 := ρ.log_ex (x := vecAt u ξ y) (hn y)
      exact eq_of_heq (Bundle.TotalSpace.mk.inj h6).2

end Glue

end NearSec

end GWMemoir.General
