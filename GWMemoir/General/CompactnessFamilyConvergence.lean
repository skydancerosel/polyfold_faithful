import GWMemoir.General.CompactnessNeckEstimates
import GWMemoir.General.CompactnessGluedInverse
import GWMemoir.General.GoodFamilyLimits

/-!
# Convergence in the coordinates of a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Proposition 4.9, Remark 4.10.

Let `D` be good data centred at the stable map `α = (S, j, M, D, u)` with smooth `u`, and `α_n` stable maps.

* **`FamilyConvergence`**: the domains of the `α_n` are the surfaces of the parameters `(a_n, v_n) → 0` of the good family,
  the maps converge in `C^∞` off the nodal points, no energy is lost in the necks, and the added points `z ∈ Σ` are mapped
  into the slices `M_{u(z)}`.
* `FamilyConvergence.toGeometric`: this is geometric convergence.
* **`FamilyConvergence.neckMaps`**: for `J`-holomorphic maps the assumptions of the estimates on the necks.
* **`FamilyConvergence.eventually_close`**: the maps are uniformly close to the glued maps `⊕_{a_n} u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)
open GWMemoir.General.HolAtlas (rd rdInv rd_rdInv rdInv_rd rd_injective)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {δ : ℕ → ℝ}
  {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

/-- The gluing parameter `a` of a parameter `(a, v)` of the family of surfaces. -/
def gluePar {b : D.family.Param} (hb : b ∈ D.family.O) : GluingPar α.dom := ⟨b.1, (D.family.subset hb).1⟩

lemma agreesOn_par {b : D.family.Param} (hb : b ∈ D.family.O) : D.𝒟.AgreesOn (D.family.𝔡.j b.2) :=
  D.family.agreesOn ⟨b, hb⟩

end GoodData

/-- **Convergence of the stable maps `α_n` to `α` in the coordinates of the good family** defined by `D`. -/
structure FamilyConvergence (J : AlmostComplexStructure E Q) (D : GoodData α) (αs : ℕ → StableMap om m 3 (δ 0)) where
  /-- the parameters `(a_n, v_n)` -/
  b : ℕ → D.family.Param
  mem : ∀ n, b n ∈ D.family.O
  lim : Tendsto b atTop (𝓝 0)
  /-- isomorphisms of the noded surfaces of the family onto the domains of the `α_n` -/
  iso : ∀ n, (D.𝒟.glueC (D.gluePar (mem n)).toPlumbing (D.family.𝔡.j (b n).2) (D.agreesOn_par (mem n))).Iso (αs n).dom
  conv : ∀ p, p ∉ nodalPts α.dom → SmoothConvAt E2 E atTop
    (fun n p => (αs n).u ((iso n).φ (D.𝒟.proj (D.gluePar (mem n)).toPlumbing p))) α.u p
  /-- no energy is lost in the necks -/
  neck : ∀ x : nodalPts α.dom, LimMass (fun ρ n => energy om J
    (fun z => (αs n).u ((iso n).φ (D.𝒟.proj (D.gluePar (mem n)).toPlumbing ((D.𝒟.chart x).symm z))))
      (annulus (‖(D.gluePar (mem n)).toPlumbing.at' x‖ / ρ) ρ)) 0
  /-- the points of `Σ` are mapped into the slices -/
  slice : ∀ z ∈ D.stabSet, ∀ᶠ n in atTop,
    (αs n).u ((iso n).φ (D.𝒟.proj (D.gluePar (mem n)).toPlumbing z)) ∈ D.T.slice (α.u z)

namespace FamilyConvergence

variable {D : GoodData α} {αs : ℕ → StableMap om m 3 (δ 0)} (C : FamilyConvergence J D αs)

/-- The gluing parameters `a_n`. -/
def a (n : ℕ) : GluingPar α.dom := D.gluePar (C.mem n)

/-- The maps `u_n` on the glued surfaces `S_{a_n}`. -/
def map (n : ℕ) (ζ : D.𝒟.Glued (C.a n).toPlumbing) : Q := (αs n).u ((C.iso n).φ ζ)

/-- The maps `u_n` read on `S`. -/
def pull (n : ℕ) (p : α.dom.S) : Q := C.map n (D.𝒟.proj (C.a n).toPlumbing p)

lemma tendsto_a : Tendsto (fun n => (C.a n).1) atTop (𝓝 0) :=
  (continuous_fst.tendsto (0 : D.family.Param)).comp C.lim

lemma tendsto_toPlumbing : Tendsto (fun n => (C.a n).toPlumbing) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => C.a n) atTop (𝓝 (0 : GluingPar α.dom)) := tendsto_subtype_rng.2 C.tendsto_a
  have h2 := (GluingPar.continuous_toPlumbing.tendsto (0 : GluingPar α.dom)).comp h1
  rwa [GluingPar.toPlumbing_zero] at h2

lemma tendsto_at (x : nodalPts α.dom) : Tendsto (fun n => (C.a n).toPlumbing.at' x) atTop (𝓝 0) :=
  (((continuous_apply (nodeOf x)).comp continuous_subtype_val).tendsto (0 : PlumbingPar α.dom)).comp C.tendsto_toPlumbing

/-- **Convergence in the coordinates of the family is geometric convergence.** -/
def toGeometric : GeometricConvergence J αs α where
  𝒟 := D.𝒟
  c n := (C.a n).toPlumbing
  k n := D.family.𝔡.j (C.b n).2
  agrees n := D.agreesOn_par (C.mem n)
  iso := C.iso
  c_lim := C.tendsto_at
  k_lim := by
    have h1 : Tendsto (fun n => (C.b n).2) atTop (𝓝 0) := (continuous_snd.tendsto (0 : D.family.Param)).comp C.lim
    have h2 := (D.family.𝔡.smooth 0 D.family.𝔡.zero_mem).continuousAt.tendsto.comp h1
    have h3 : D.family.𝔡.j 0 = α.dom.j := D.family.𝔡.j_zero
    rwa [h3] at h2
  conv := C.conv
  neck x := by
    have h1 : ∀ n, parAt x.1 (C.a n).toPlumbing = (C.a n).toPlumbing.at' x := fun n => parAt_of_eq x.1 _ rfl
    simp only [h1]
    exact C.neck x

lemma pull_toGeometric : C.toGeometric.gluedSeq.pull (fun n => (αs n).u) = C.pull := rfl

lemma eventually_smallFor : ∀ᶠ n in atTop, ‖(C.a n).1‖ < HolAtlas.neckRadius D.σ := by
  have h1 : Tendsto (fun n => ‖(C.a n).1‖) atTop (𝓝 0) := by simpa using C.tendsto_a.norm
  exact h1.eventually (gt_mem_nhds (HolAtlas.neckRadius_pos _))

/-- The gluing lengths tend to infinity. -/
lemma eventually_lt_lenAt (x : nodalPts α.dom) (K : ℝ) :
    ∀ᶠ n in atTop, (C.a n).toPlumbing.at' x ≠ 0 → K < HolAtlas.lenAt (C.a n).1 x := by
  filter_upwards [eventually_lt_radLog (C.tendsto_at x) K] with n h1 h0
  have h2 := h1 h0
  rwa [SmallDiskStructure.at_eq_expPolar h0, norm_expPolar_eq, radLog_exp] at h2

lemma radLog_at {n : ℕ} {x : nodalPts α.dom} (h0 : (C.a n).toPlumbing.at' x ≠ 0) :
    radLog ‖(C.a n).toPlumbing.at' x‖ = HolAtlas.lenAt (C.a n).1 x := by
  rw [SmallDiskStructure.at_eq_expPolar h0, norm_expPolar_eq, radLog_exp]

lemma neckPt_eq (x : nodalPts α.dom) (p : ℝ × ℝ) : D.A.neckPt x p = (D.𝒟.chart x).symm (expPolar p) :=
  D.isGluingData.neckPt_eq x p

/-- **The maps on the necks.** -/
theorem neckMaps {K : ℝ≥0∞} (hU : IsHolSeq om J (fun n => (αs n).u) K) (x : nodalPts α.dom) :
    NeckMaps om J (fun n => (C.a n).toPlumbing.at' x) (fun n z => C.pull n ((D.𝒟.chart x).symm z))
      (fun z => α.u ((D.𝒟.chart x).symm z)) where
  lim := C.tendsto_at x
  hol := .of_forall fun n => by
    have h1 := AttachDisk.hol_pull (D := C.toGeometric.gluedSeq) hU (attachDisk_nodal x) (n := n) (fun q hq =>
      D.agreesOn_par (C.mem n) x q (by rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact hq))
      (O := annulus ‖(C.a n).toPlumbing.at' x‖ 1) (isOpen_annulus _ _) (fun z hz => mem_ball_zero_iff.2 hz.2)
      (fun z hz => Or.inl (by
        change ‖parAt x.1 (C.a n).toPlumbing‖ < _
        rw [parAt_of_eq x.1 (C.a n).toPlumbing (y := x) rfl]; exact hz.1))
    exact h1.1
  mass := C.neck x
  conv z hz h0 := by
    have hz1 := mem_closedBall_zero_iff.1 hz
    have hA : AttachDisk D.𝒟 x.1 (D.𝒟.chart x) := attachDisk_nodal x
    exact smoothConvAt_symm_chart (D.𝒟.hol x) (hA.target hz)
      (C.conv _ (hA.notMem_nodalPts (mem_unit_disc _ hz1) (hA.symm_ne hz1 h0)))
  smooth z hz := D.centre.smooth.contMDiffAt.comp z ((D.𝒟.hol x).smooth_symm z (D.𝒟.target x hz))

/-- **The maps `u_n` satisfy the estimates on the necks.** -/
def Estimates : Prop := ∀ x : nodalPts α.dom, NeckEstimates E (fun n => (C.a n).toPlumbing.at' x)
  (fun n z => C.pull n ((D.𝒟.chart x).symm z)) (fun z => α.u ((D.𝒟.chart x).symm z))

/-- `J`-holomorphic maps satisfy the estimates on the necks. -/
theorem estimates [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {K : ℝ≥0∞}
    (hU : IsHolSeq om J (fun n => (αs n).u) K) : C.Estimates := fun x => (C.neckMaps hU x).estimates hJ

lemma chart_symm_zero (x : nodalPts α.dom) : (D.𝒟.chart x).symm 0 = x.1 := (attachDisk_nodal x).symm_zero

lemma sliceValues_nodal (x : nodalPts α.dom) : α.u x.1 ∈ sliceValues α D.stabSet :=
  mem_image_of_mem _ (Or.inl x.2)

/-- The chart `ψ_x` has the value `0` at `u(x)`. -/
lemma neckQ_center (x : nodalPts α.dom) : D.A.neckQ x (α.u x.1) = 0 := by
  rw [D.neckQ_eq]; exact D.T.center _ (sliceValues_nodal x)

/-- `u(D_x)` lies in the ball of radius `1` of the chart. -/
lemma norm_neckQ_lt (x : nodalPts α.dom) {p : α.dom.S} (hp : p ∈ D.𝒟.cdisk x 1) : ‖D.A.neckQ x (α.u p)‖ < 1 := by
  rw [D.neckQ_eq]; exact mem_ball_zero_iff.1 (D.nodal_image x hp.1).2

lemma u_mem_source (x : nodalPts α.dom) {p : α.dom.S} (hp : p ∈ D.𝒟.cdisk x 1) : α.u p ∈ (D.A.neckQ x).source :=
  D.isGluingData.glueCharts.maps x p hp

lemma symm_mem_cdisk (x : nodalPts α.dom) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : (D.𝒟.chart x).symm z ∈ D.𝒟.cdisk x 1 := by
  rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact ⟨z, hz, rfl⟩

lemma mapsTo_source (x : nodalPts α.dom) : ∀ z ∈ closedBall (0 : ℂ) 1, α.u ((D.𝒟.chart x).symm z) ∈ (D.A.neckQ x).source :=
  fun _ hz => u_mem_source x (symm_mem_cdisk x hz)

/-! ## The maps are uniformly close to the glued maps -/

section Close

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The points of `S°` which lie in the first half of the necks. -/
def Half (n : ℕ) (p : α.dom.S) : Prop := p ∈ D.𝒟.dom (C.a n).toPlumbing ∧
  ∀ x, (C.a n).toPlumbing.at' x ≠ 0 → p ∈ D.𝒟.disk x 1 → (logE (D.𝒟.chart x p)).1 ≤ HolAtlas.lenAt (C.a n).1 x / 2

/-- Every point of `S_a` is represented by a point in the first half of a neck, or off the necks. -/
lemma exists_half (n : ℕ) (ζ : D.𝒟.Glued (C.a n).toPlumbing) :
    ∃ p, C.Half n p ∧ D.𝒟.proj (C.a n).toPlumbing p = ζ := by
  obtain ⟨p, hp, rfl⟩ := SmallDiskStructure.lifts_nonempty ζ
  by_cases h : ∃ x, (C.a n).toPlumbing.at' x ≠ 0 ∧ p ∈ D.𝒟.disk x 1 ∧
      HolAtlas.lenAt (C.a n).1 x / 2 < (logE (D.𝒟.chart x p)).1
  · obtain ⟨x, h0, hx, hl⟩ := h
    have hr := SmallDiskStructure.relAt_of_mem_dom hp h0 hx
    set q := D.𝒟.trans (C.a n).toPlumbing x p with hq
    have hr' := hr.symm
    have hqd : q ∈ D.𝒟.dom (C.a n).toPlumbing := hr'.mem_dom
    refine ⟨q, ⟨hqd, fun y hy hqy => ?_⟩, ((SmallDiskStructure.proj_eq_iff hp hqd).2 (Or.inr ⟨x, hr⟩)).symm⟩
    have hyx : y = partner x := SmallDiskStructure.eq_of_mem (disk_subset_cdisk' hqy) (disk_subset_cdisk' hr.2.2.1)
    subst hyx
    have h2 : (logE (D.𝒟.chart (partner x) q)).1 = HolAtlas.lenAt (C.a n).1 x - (logE (D.𝒟.chart x p)).1 := by
      rw [← hr.expPolar_reflect, ← SmallDiskStructure.radius_eq_logE (expPolar_ne_zero_all _), radius_expPolar]
    rw [h2, HolAtlas.lenAt_partner]; linarith
  · push Not at h
    exact ⟨p, ⟨hp, h⟩, rfl⟩
where
  disk_subset_cdisk' {x : nodalPts α.dom} {p : α.dom.S} (h : p ∈ D.𝒟.disk x 1) : p ∈ D.𝒟.cdisk x 1 :=
    SmallDiskStructure.disk_subset_cdisk _ _ h

lemma continuous_map (n : ℕ) : Continuous (C.map n) := (αs n).continuous.comp (C.iso n).φ.continuous

variable [CompactSpace Q] [T2Space Q]

/-- **The first halves of the necks are mapped near `u(x)`.** -/
theorem eventually_neck (he : C.Estimates) (x : nodalPts α.dom) {V : Set Q} (hV : V ∈ 𝓝 (α.u x.1)) :
    ∀ᶠ q : ℕ × α.dom.S in atTop ×ˢ 𝓝 x.1, C.Half q.1 q.2 → C.pull q.1 q.2 ∈ V := by
  obtain ⟨V', hV', hVc, hVV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨S, hS, h1⟩ := (he x).exists_values (O := V') (by simpa only [chart_symm_zero] using hV')
  have h2 : D.𝒟.disk x (Real.exp (-(2 * Real.pi) * S)) ∈ 𝓝 x.1 :=
    (SmallDiskStructure.isOpen_disk x _).mem_nhds (SmallDiskStructure.self_mem_disk x (Real.exp_pos _))
  refine Filter.mem_of_superset (prod_mem_prod h1 h2) ?_
  rintro ⟨n, p⟩ ⟨h3, h4⟩ hh
  have h3 : ∀ p : ℝ × ℝ, S ≤ p.1 → p.1 ∈ NeckMaps.range (fun n => (C.a n).toPlumbing.at' x) n →
    C.pull n ((D.𝒟.chart x).symm (expPolar p)) ∈ V' := h3
  have hr1 : Real.exp (-(2 * Real.pi) * S) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h5 : p ∈ D.𝒟.disk x 1 := SmallDiskStructure.disk_mono hr1 h4
  refine hVV ?_
  by_cases hpx : D.𝒟.chart x p = 0
  · -- the nodal point
    have hp : p = x.1 := by
      rw [← (D.𝒟.chart x).left_inv h5.1, hpx, chart_symm_zero]
    subst hp
    have h0 : (C.a n).toPlumbing.at' x = 0 := (SmallDiskStructure.nodal_mem_dom_iff x).1 hh.1
    have h6 : ContinuousAt (fun z => C.pull n ((D.𝒟.chart x).symm z)) 0 := by
      have h7 : ContinuousAt (D.𝒟.proj (C.a n).toPlumbing) ((D.𝒟.chart x).symm 0) := by
        rw [chart_symm_zero]
        exact (GluingRel.continuousOn_proj (G := D.𝒟.plumb (C.a n).toPlumbing)).continuousAt
          (SmallDiskStructure.isOpen_dom.mem_nhds hh.1)
      exact (C.continuous_map n).continuousAt.comp (h7.comp
        ((D.𝒟.chart x).continuousAt_symm (D.𝒟.target x (mem_closedBall_self zero_le_one))))
    have h8 : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_expPolar_eq]
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show 0 < 2 * Real.pi by positivity))
      exact this.congr fun s => by simp only [comp_apply, id, neg_mul]
    have h9 := h6.tendsto.comp h8
    have h10 := hVc.mem_of_tendsto h9 (by
      filter_upwards [eventually_ge_atTop S] with s hs
      exact h3 (s, 0) hs ⟨hS.le.trans hs, fun h => absurd h0 h⟩)
    simpa only [chart_symm_zero] using h10
  · set q := logE (D.𝒟.chart x p) with hq
    have h6 : expPolar q = D.𝒟.chart x p := expPolar_logE hpx
    have h7 : (D.𝒟.chart x).symm (expPolar q) = p := by rw [h6]; exact (D.𝒟.chart x).left_inv h5.1
    have h8 : S ≤ q.1 := by
      have : ‖expPolar q‖ < Real.exp (-(2 * Real.pi) * S) := by rw [h6]; exact h4.2
      rw [norm_expPolar_eq, Real.exp_lt_exp] at this
      nlinarith [Real.pi_pos]
    have h9 := h3 q h8 ⟨hS.le.trans h8, fun h0 => by
      simp only
      rw [C.radLog_at h0]
      have := hh.2 x h0 h5; linarith⟩
    rwa [h7] at h9

include hβ in
/-- The same for the glued maps `⊕_{a_n} u`. -/
theorem eventually_neck_glued (x : nodalPts α.dom) {V : Set Q} (hV : V ∈ 𝓝 (α.u x.1)) :
    ∀ᶠ q : ℕ × α.dom.S in atTop ×ˢ 𝓝 x.1, C.Half q.1 q.2 →
      D.𝒟.gluedMap (C.a q.1).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (C.a q.1).toPlumbing q.2) ∈ V := by
  have hx1 : α.u x.1 ∈ (D.A.neckQ x).source := u_mem_source x (SmallDiskStructure.self_mem_cdisk x zero_le_one)
  have hV1 : (D.A.neckQ x).symm ⁻¹' V ∈ 𝓝 (0 : E) := by
    rw [← neckQ_center x]
    refine ((D.A.neckQ x).continuousAt_symm ((D.A.neckQ x).map_source hx1)).preimage_mem_nhds ?_
    rwa [(D.A.neckQ x).left_inv hx1]
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV1
  -- both discs are mapped into the ball of radius `r` near the nodal points
  have h1 : ∀ y : nodalPts α.dom, D.A.neckQ y = D.A.neckQ x → α.u y.1 = α.u x.1 →
      ∃ S : ℝ, 0 < S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖D.A.neckU y p‖ < r := fun y hy hyx => by
    have h2 : Tendsto (fun z => D.A.neckQ x (α.u ((D.𝒟.chart y).symm z))) (𝓝 0) (𝓝 0) := by
      have h3 : ContinuousAt (fun z => D.A.neckQ x (α.u ((D.𝒟.chart y).symm z))) 0 := by
        refine ContinuousAt.comp (g := D.A.neckQ x) ?_ (α.continuous.continuousAt.comp
          ((D.𝒟.chart y).continuousAt_symm (D.𝒟.target y (mem_closedBall_self zero_le_one))))
        rw [chart_symm_zero, hyx]
        exact (D.A.neckQ x).continuousAt hx1
      have h4 := h3.tendsto
      rwa [chart_symm_zero, hyx, neckQ_center] at h4
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (h2.eventually (ball_mem_nhds 0 hr))
    refine ⟨max 1 (radLog (s / 2)), by positivity, fun p hp => ?_⟩
    have h5 : expPolar p ∈ ball (0 : ℂ) s := by
      rw [mem_ball_zero_iff, norm_expPolar_eq]
      have h6 : Real.exp (-(2 * Real.pi) * p.1) ≤ Real.exp (-(2 * Real.pi) * radLog (s / 2)) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, (le_max_right 1 (radLog (s / 2))).trans hp])
      rw [exp_radLog (by positivity)] at h6
      linarith
    have h7 := hs' h5
    rw [HolAtlas.neckU, hy, neckPt_eq]
    exact mem_ball_zero_iff.1 h7
  obtain ⟨S, hS, h2⟩ := h1 x rfl rfl
  obtain ⟨S', hS', h2'⟩ := h1 (partner x) (SmallDiskStructure.neckQ_partner D.A x)
    (α.matching _ _ (by rw [Sym2.eq_swap]; exact pair_mem x))
  set T := max S S' with hT
  have h3 : D.𝒟.disk x (Real.exp (-(2 * Real.pi) * T)) ∈ 𝓝 x.1 :=
    (SmallDiskStructure.isOpen_disk x _).mem_nhds (SmallDiskStructure.self_mem_disk x (Real.exp_pos _))
  have h4 : {p | α.u p ∈ V} ∈ 𝓝 x.1 := α.continuous.continuousAt.preimage_mem_nhds hV
  refine Filter.mem_of_superset (prod_mem_prod univ_mem (inter_mem h3 h4)) ?_
  rintro ⟨n, p⟩ ⟨-, h5, h6⟩ hh
  have hr1 : Real.exp (-(2 * Real.pi) * T) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, hS.le.trans (le_max_left S S')])
  have h7 : p ∈ D.𝒟.disk x 1 := SmallDiskStructure.disk_mono hr1 h5
  by_cases h0 : (C.a n).toPlumbing.at' x = 0
  · change D.𝒟.gluedMap _ _ _ _ _ ∈ V
    rw [SmallDiskStructure.gluedMap_near D.isGluingData hβ hh.1 fun y hy hpy => absurd
      (by rwa [SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _ hpy)
        (SmallDiskStructure.disk_subset_cdisk _ _ h7)]) hy]
    exact h6
  · have hrel := SmallDiskStructure.relAt_of_mem_dom hh.1 h0 h7
    set q := logE (D.𝒟.chart x p) with hq
    have e1 : expPolar q = D.𝒟.chart x p := expPolar_logE hrel.chart_ne_zero
    have e2 : D.A.neckPt x q = p := by rw [neckPt_eq, e1]; exact (D.𝒟.chart x).left_inv h7.1
    have h8 : T ≤ q.1 := by
      have : ‖expPolar q‖ < Real.exp (-(2 * Real.pi) * T) := by rw [e1]; exact h5.2
      rw [norm_expPolar_eq, Real.exp_lt_exp] at this
      nlinarith [Real.pi_pos]
    have h9 := hh.2 x h0 h7
    obtain ⟨-, h10, h11⟩ := SmallDiskStructure.chart_gluedMap_neckMap D.isGluingData hβ (u := α.u) h0 hrel.logE_pos.le hrel.logE_lt
    rw [← hq, e2] at h10 h11
    have h12 : glueVal β (HolAtlas.lenAt (C.a n).1 x) (glTwist ((C.a n).1 (nodeOf x))) (D.A.neckU x)
        (D.A.neckU (partner x)) q ∈ ball (0 : E) r :=
      convex_ball (0 : E) r (mem_ball_zero_iff.2 (h2 q ((le_max_left _ _).trans h8)))
        (mem_ball_zero_iff.2 (h2' _ (by
          change S' ≤ HolAtlas.lenAt (C.a n).1 x - q.1
          have := (le_max_right S S').trans h8
          have h13 : q.1 ≤ HolAtlas.lenAt (C.a n).1 x / 2 := h9
          linarith))) (hβ.mem _).1
        (sub_nonneg.2 (hβ.mem _).2) (add_sub_cancel (β (q.1 - HolAtlas.lenAt (C.a n).1 x / 2)) 1)
    rw [← h11] at h12
    have h14 := hrV h12
    rwa [mem_preimage, (D.A.neckQ x).left_inv h10] at h14

include hβ in
/-- **The maps `u_n` are uniformly close to the glued maps `⊕_{a_n} u`.** -/
theorem eventually_close (he : C.Estimates) {N : Set (Q × Q)} (hN : ∀ q : Q, N ∈ 𝓝 (q, q)) : ∀ᶠ n in atTop, ∀ ζ : D.𝒟.Glued (C.a n).toPlumbing,
      (D.𝒟.gluedMap (C.a n).toPlumbing β D.A.neckQ α.u ζ, C.map n ζ) ∈ N := by
  have key : ∀ p₀ : α.dom.S, ∀ᶠ q : ℕ × α.dom.S in atTop ×ˢ 𝓝 p₀, C.Half q.1 q.2 →
      (D.𝒟.gluedMap (C.a q.1).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (C.a q.1).toPlumbing q.2), C.pull q.1 q.2) ∈ N := by
    intro p₀
    obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 (hN (α.u p₀))
    by_cases hp : p₀ ∈ nodalPts α.dom
    · filter_upwards [C.eventually_neck he ⟨p₀, hp⟩ hV', C.eventually_neck_glued hβ ⟨p₀, hp⟩ hV] with q h1 h2 h3
      exact hVV ⟨h2 h3, h1 h3⟩
    · have hd : p₀ ∈ D.𝒟.dom (0 : PlumbingPar α.dom) := fun x hx => absurd rfl hx
      have h0 : LongNecks (0 : PlumbingPar α.dom) := fun x hx => absurd rfl hx
      have h1 := core_gluedMap (𝒟 := D.𝒟) (ψ := D.A.neckQ) (ff := fun _ : ℕ => α.u) (f := α.u) C.tendsto_toPlumbing
        (fun p => (α.continuous.tendsto p).comp tendsto_snd) hβ (fun _ => D.isGluingData.glueCharts)
        D.isGluingData.glueCharts h0 hd hp
      rw [SmallDiskStructure.gluedMap_core hβ D.isGluingData.glueCharts fun x hx => absurd rfl hx] at h1
      filter_upwards [h1.eventually hV, (C.conv p₀ hp).tendsto.eventually hV'] with q h2 h3 _
      exact hVV ⟨h2, h3⟩
  have h1 := eventually_forall_compact (l := (atTop : Filter ℕ)) (isCompact_univ (X := α.dom.S)) (P := fun n p => C.Half n p →
    (D.𝒟.gluedMap (C.a n).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (C.a n).toPlumbing p), C.pull n p) ∈ N)
    fun p _ => key p
  filter_upwards [h1] with n hn ζ
  obtain ⟨p, hp, rfl⟩ := C.exists_half n ζ
  exact hn p trivial hp

end Close

end FamilyConvergence

end GWMemoir.General
