import GWMemoir.General.GluedClass
import GWMemoir.General.HomotopyClass
import GWMemoir.General.GluedStableMap

/-!
# The homology class of the glued maps `⊕_a exp_u(η)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1 and §3.1: the stable maps
`α_{(a, v, η)} = (S_a, j(a, v), M_a, D_a, ⊕_a exp_u(η))` represent the class of `u`.

A map `f : S → Q` which maps the discs of a nodal pair into the domain of one chart `ψ_x` onto `E` is
homotopic to a map which is constant on slightly smaller discs, by the contraction `v ↦ (1 - t)v` of
`E` (`discContract`).  The gluing construction commutes with this homotopy, and for the new map the
necks have constant values in the middle, so that the discs can be replaced by cylinders.

* **`homologyClass_glueC_of_discs`**: the class of a map on `S_a` which is `u` off the discs
  `|z_x| ≤ r`, if these discs and the middle parts of the necks are mapped into a chart ball.
* `discContract`, `continuous_discContract`, `mapClass_discContract`.
* **`homologyClass_gluedMap`**: `[⊕_a f] = [f]`.
* **`homologyClass_gluedStableMap`**: `[⊕_a exp_u(η)] = [u]`.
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m}

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}

/-! ## 1. Replacing the discs `|z_x| ≤ r` by cylinders -/

/-- **The class of a map on a glued surface.**  Let `|c_x| ≤ r²`, `r < 1`, and let `w : S_a → Q` be
equal to `u` on `S \ ⋃ {|z_x| ≤ r}`, the union over the glued nodal points.  If for every glued nodal
pair `{x, y}` the images of the discs `|z_x| ≤ r`, `|z_y| ≤ r` under `u` and the image of the middle part
`|z_x|, |z_y| ≤ r` of the neck under `w` lie in one ball of a chart of `Q`, then `[w] = [u]`. -/
theorem homologyClass_glueC_of_discs {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) (hc : ∀ x, ‖c.at' x‖ ≤ r ^ 2) {P : Finset X.S}
    {P' : Finset (𝒟.Glued c)} {u : X.S → Q} {w : 𝒟.Glued c → Q} (hu : PunctAdm E (withJ X k) P u)
    (hw : PunctAdm E (𝒟.glueC c k hk) P' w) (h : ∀ p ∈ 𝒟.outer c r, w (𝒟.proj c p) = u p)
    (hball : ∀ x, c.at' x ≠ 0 → ∃ (q : Q) (e : E) (R : ℝ), 0 < R ∧
      ball e R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧
        (∀ p ∈ 𝒟.cdisk x r ∪ 𝒟.cdisk (partner x) r, u p ∈ coordBall E q e R) ∧
          ∀ p p', 𝒟.RelAt c x p p' → p ∈ 𝒟.cdisk x r → p' ∈ 𝒟.cdisk (partner x) r →
            w (𝒟.proj c p) ∈ coordBall E q e R) :
    hw.homologyClass = hu.homologyClass := by
  classical
  let ι := {e : X.nodes // ∃ x, nodeOf x = e ∧ c.at' x ≠ 0}
  have hball' : ∀ i : ι, ∃ (q : Q) (e : E) (R : ℝ), 0 < R ∧
      ball e R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧ ∀ y, nodeOf y = i.1 →
        (∀ p ∈ 𝒟.cdisk y r, u p ∈ coordBall E q e R) ∧
          ∀ p p', 𝒟.RelAt c y p p' → p ∈ 𝒟.cdisk y r → p' ∈ 𝒟.cdisk (partner y) r →
            w (𝒟.proj c p) ∈ coordBall E q e R := by
    rintro ⟨_, x, rfl, h0⟩
    obtain ⟨q, e, R, h1, h2, h3, h4⟩ := hball x h0
    refine ⟨q, e, R, h1, h2, fun y hy => ?_⟩
    rcases nodeOf_eq_iff.1 hy.symm with rfl | rfl
    · exact ⟨fun p hp => h3 p (Or.inl hp), h4⟩
    · refine ⟨fun p hp => h3 p (Or.inr hp), fun p p' hr' hp hp' => ?_⟩
      have h5 := hr'.symm
      have hpd := hr'.mem_dom
      have hpd' := h5.mem_dom
      rw [(proj_eq_iff hpd hpd').2 (Or.inr ⟨_, hr'⟩)]
      rw [partner_partner] at h5 hp'
      exact h4 p' p h5 hp' hp
  choose q e R hR0 hR hb using hball'
  set M : ι → Set X.S := fun i => ⋃ y ∈ {y | nodeOf y = i.1}, 𝒟.disk y 1 with hM
  have hMo : ∀ i, IsOpen (M i) := fun i => isOpen_biUnion fun y _ => isOpen_disk y 1
  have hmem : ∀ {i : ι} {p : X.S} {y : nodalPts X}, p ∈ M i → p ∈ 𝒟.disk y 1 → nodeOf y = i.1 := by
    intro i p y hp hy
    obtain ⟨y', hy', hp'⟩ := mem_iUnion₂.1 hp
    rw [eq_of_mem (disk_subset_cdisk _ _ hy) (disk_subset_cdisk _ _ hp')]
    exact hy'
  have hidx : ∀ {i : ι} {p : X.S}, p ∈ M i → ∃ y, p ∈ 𝒟.disk y 1 ∧ nodeOf y = i.1 := fun hp => by
    obtain ⟨y, hy, hp⟩ := mem_iUnion₂.1 hp
    exact ⟨y, hp, hy⟩
  set B : ι → Set Q := fun i => coordBall E (q i) (e i) (R i) with hB
  have hBo : ∀ i, IsOpen (B i) := fun i => isOpen_coordBall _ _ _
  set N : ι → Set X.S := fun i => M i ∩ u ⁻¹' B i with hN
  set N' : ι → Set (𝒟.Glued c) := fun i => 𝒟.proj c '' (𝒟.dom c ∩ M i) ∩ w ⁻¹' B i with hN'
  have hout : ∀ p ∉ 𝒟.outer c r, ∃ (x : nodalPts X), c.at' x ≠ 0 ∧ p ∈ 𝒟.cdisk x r := fun p hp => by
    simp only [outer, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨x, h0, hx⟩ := hp
    exact ⟨x, h0, hx⟩
  have hsub : 𝒟.outer c r ⊆ 𝒟.dom c := outer_subset_dom fun x => (hc x).trans (by nlinarith)
  refine (homologyClass_eq_of_necks (outerBihol hk hr0 hr.le hc) hu hw (fun p hp => (h p hp).symm)
    (N := N) (N' := N') (fun i => (hMo i).inter ((hBo i).preimage hu.continuous)) (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_) (fun p hp => ?_)
    (fun y hy => ?_) (fun p hp i hi => ?_) q e R hR0 hR (fun i p hp => hp.2) fun i y hy => hy.2).symm
  · exact (GluingRel.isOpen_image (G := 𝒟.plumb c) (isOpen_dom.inter (hMo i)) inter_subset_left).inter
      ((hBo i).preimage hw.continuous)
  · refine Set.disjoint_left.2 fun p hp hp' => hij (Subtype.ext ?_)
    obtain ⟨y, hy, hyi⟩ := hidx hp.1
    rw [← hyi, hmem hp'.1 hy]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨p, ⟨hpd, hp⟩, rfl⟩, -⟩ ⟨⟨p', ⟨hpd', hp'⟩, he⟩, -⟩
    refine hij (Subtype.ext ?_)
    rcases (proj_eq_iff hpd' hpd).1 he with rfl | ⟨x, hx⟩
    · obtain ⟨y, hy, hyi⟩ := hidx hp
      rw [← hyi, hmem hp' hy]
    · rw [← hmem hp hx.2.2.1, ← hmem hp' hx.2.1, nodeOf_partner]
  · obtain ⟨x, h0, hx⟩ := hout p hp
    exact ⟨⟨nodeOf x, x, rfl, h0⟩, mem_iUnion₂.2 ⟨x, rfl, cdisk_subset_disk hr hx⟩,
      (hb ⟨nodeOf x, x, rfl, h0⟩ x rfl).1 p hx⟩
  · obtain ⟨p, hpd, rfl⟩ := GluingRel.exists_rep y
    have hpo : p ∉ 𝒟.outer c r := fun hp => hy ((outerBihol hk hr0 hr.le hc).e.map_source hp)
    obtain ⟨x, h0, hx⟩ := hout p hpo
    have hx1 := cdisk_subset_disk hr hx
    have hrel := relAt_trans h0 hx1 ((mem_dom_iff (disk_subset_cdisk _ _ hx1)).1 hpd h0)
    have he : 𝒟.proj c p = 𝒟.proj c (𝒟.trans c x p) :=
      (proj_eq_iff hpd hrel.symm.mem_dom).2 (Or.inr ⟨x, hrel⟩)
    have hpo' : 𝒟.trans c x p ∉ 𝒟.outer c r := fun hp => hy (by
      have := (outerBihol hk hr0 hr.le hc).e.map_source hp
      change 𝒟.proj c (𝒟.trans c x p) ∈ _ at this
      rwa [← he] at this)
    obtain ⟨x', h0', hx'⟩ := hout _ hpo'
    obtain rfl := eq_of_mem (cdisk_mono hr.le hx') (disk_subset_cdisk _ _ hrel.2.2.1)
    exact ⟨⟨nodeOf x, x, rfl, h0⟩, ⟨p, ⟨hpd, mem_iUnion₂.2 ⟨x, rfl, hx1⟩⟩, rfl⟩,
      (hb ⟨nodeOf x, x, rfl, h0⟩ x rfl).2 p _ hrel hx hx'⟩
  · refine ⟨⟨p, ⟨hsub hp, hi.1⟩, rfl⟩, ?_⟩
    change w (𝒟.proj c p) ∈ B i
    rw [h p hp]
    exact hi.2

/-! ## 2. The contraction of the discs -/

/-- A smooth function of `z ∈ ℂ` which is `0` for `|z| ≤ s` and `1` for `|z|² ≥ (1 + s²)/2`. -/
def discCut (s : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - s ^ 2) / ((1 - s ^ 2) / 2))

variable {s : ℝ}

lemma contDiff_discCut (s : ℝ) : ContDiff ℝ ∞ (discCut s) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

lemma discCut_eq_zero (hs1 : s < 1) (hs0 : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ s) : discCut s z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · nlinarith [norm_nonneg z]
  · nlinarith

lemma discCut_eq_one (hs1 : s < 1) (hs0 : 0 < s) {z : ℂ} (hz : √((1 + s ^ 2) / 2) ≤ ‖z‖) :
    discCut s z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 ?_)
  have := Real.sq_sqrt (show 0 ≤ (1 + s ^ 2) / 2 by positivity)
  nlinarith [Real.sqrt_nonneg ((1 + s ^ 2) / 2)]

lemma cutRadius_lt (hs1 : s < 1) (hs0 : 0 < s) : √((1 + s ^ 2) / 2) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  nlinarith

variable (𝒟) in
open Classical in
/-- **The contraction of the discs**: `f_t(p) = ψ_x⁻¹((1 - t(1 - χ(z_x(p)))) ψ_x(f(p)))` on `D_x`, and
`f_t = f` off the discs. -/
def discContract (s : ℝ) (ψ : nodalPts X → OpenPartialHomeomorph Q E) (f : X.S → Q) (t : ℝ)
    (p : X.S) : Q :=
  if h : ∃ x, p ∈ 𝒟.disk x 1 then
    (ψ h.choose).symm ((1 - t * (1 - discCut s (𝒟.chart h.choose p))) • ψ h.choose (f p))
  else f p

variable {ψ : nodalPts X → OpenPartialHomeomorph Q E} {f : X.S → Q} {t : ℝ} {x : nodalPts X} {p : X.S}

lemma discContract_of_mem (hp : p ∈ 𝒟.disk x 1) : 𝒟.discContract s ψ f t p =
    (ψ x).symm ((1 - t * (1 - discCut s (𝒟.chart x p))) • ψ x (f p)) := by
  have h : ∃ x, p ∈ 𝒟.disk x 1 := ⟨x, hp⟩
  rw [discContract, dif_pos h]
  rw [eq_of_mem (disk_subset_cdisk _ _ h.choose_spec) (disk_subset_cdisk _ _ hp)]

lemma discContract_of_notMem (hp : ∀ x, p ∉ 𝒟.disk x 1) : 𝒟.discContract s ψ f t p = f p := by
  rw [discContract, dif_neg fun ⟨x, hx⟩ => hp x hx]

/-- Near the boundary of the discs nothing is changed. -/
lemma discContract_of_notMem_cdisk (hs1 : s < 1) (hs0 : 0 < s) (hψ : 𝒟.GlueCharts ψ f)
    (hp : ∀ x, p ∉ 𝒟.cdisk x (√((1 + s ^ 2) / 2))) : 𝒟.discContract s ψ f t p = f p := by
  by_cases h : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h
    have h1 : √((1 + s ^ 2) / 2) ≤ ‖𝒟.chart x p‖ :=
      (not_le.1 fun h => hp x ⟨hx.1, h⟩).le
    rw [discContract_of_mem hx, discCut_eq_one hs1 hs0 h1, sub_self, mul_zero, sub_zero, one_smul,
      (ψ x).left_inv (hψ.maps x p (disk_subset_cdisk _ _ hx))]
  · exact discContract_of_notMem fun x hx => h ⟨x, hx⟩

lemma isOpen_offCdisks (hs1 : s < 1) (hs0 : 0 < s) :
    IsOpen {p | ∀ x, p ∉ 𝒟.cdisk x (√((1 + s ^ 2) / 2))} := by
  have : {p | ∀ x, p ∉ 𝒟.cdisk x (√((1 + s ^ 2) / 2))} =
      ⋂ x, (𝒟.cdisk x (√((1 + s ^ 2) / 2)))ᶜ := by ext p; simp
  rw [this]
  exact isOpen_iInter_of_finite fun x => (isClosed_cdisk x (cutRadius_lt hs1 hs0).le).isOpen_compl

lemma offCdisks_of_notMem (hs1 : s < 1) (hs0 : 0 < s) (hp : ∀ x, p ∉ 𝒟.disk x 1) (x : nodalPts X) :
    p ∉ 𝒟.cdisk x (√((1 + s ^ 2) / 2)) := fun h =>
  hp x (cdisk_subset_disk (cutRadius_lt hs1 hs0) h)

@[simp] lemma discContract_zero (hψ : 𝒟.GlueCharts ψ f) : 𝒟.discContract s ψ f 0 = f := by
  funext p
  by_cases h : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h
    rw [discContract_of_mem hx, zero_mul, sub_zero, one_smul,
      (ψ x).left_inv (hψ.maps x p (disk_subset_cdisk _ _ hx))]
  · exact discContract_of_notMem fun x hx => h ⟨x, hx⟩

/-- **At the time `1` the discs `|z_x| ≤ s` are mapped to one point.** -/
lemma discContract_one (hs1 : s < 1) (hs0 : 0 < s) (hp : p ∈ 𝒟.cdisk x s) :
    𝒟.discContract s ψ f 1 p = (ψ x).symm 0 := by
  rw [discContract_of_mem (cdisk_subset_disk hs1 hp), discCut_eq_zero hs1 hs0 hp.2]
  simp

lemma glueCharts_discContract (hψ : 𝒟.GlueCharts ψ f) :
    𝒟.GlueCharts ψ (𝒟.discContract s ψ f t) := by
  refine ⟨hψ.atlas, hψ.onto, hψ.partner, fun x p hp => ?_⟩
  by_cases h : ∃ y, p ∈ 𝒟.disk y 1
  · obtain ⟨y, hy⟩ := h
    obtain rfl := eq_of_mem hp (disk_subset_cdisk _ _ hy)
    rw [discContract_of_mem hy]
    exact (ψ x).map_target (by rw [hψ.onto]; trivial)
  · rw [discContract_of_notMem fun x hx => h ⟨x, hx⟩]
    exact hψ.maps x p hp

/-- **The contraction is a homotopy.** -/
theorem continuous_discContract (hs1 : s < 1) (hs0 : 0 < s) (hψ : 𝒟.GlueCharts ψ f)
    (hf : Continuous f) : Continuous fun q : ℝ × X.S => 𝒟.discContract s ψ f q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, p⟩ => ?_
  by_cases h : ∃ y, p ∈ 𝒟.disk y 1
  · obtain ⟨x, hx⟩ := h
    have h1 : ContinuousAt (fun q : ℝ × X.S =>
        (1 - q.1 * (1 - discCut s (𝒟.chart x q.2))) • ψ x (f q.2)) (t, p) := by
      have a1 : ContinuousAt (fun q : ℝ × X.S => 𝒟.chart x q.2) (t, p) :=
        ContinuousAt.comp (g := 𝒟.chart x) ((𝒟.chart x).continuousAt hx.1) continuousAt_snd
      have a2 : ContinuousAt (fun q : ℝ × X.S => ψ x (f q.2)) (t, p) :=
        ContinuousAt.comp (g := ψ x) ((ψ x).continuousAt (hψ.maps x p (disk_subset_cdisk _ _ hx)))
          (hf.continuousAt.comp continuousAt_snd)
      have a3 : ContinuousAt (fun q : ℝ × X.S => discCut s (𝒟.chart x q.2)) (t, p) :=
        ContinuousAt.comp (g := discCut s) (contDiff_discCut s).continuous.continuousAt a1
      exact (continuousAt_const.sub (continuousAt_fst.mul (continuousAt_const.sub a3))).smul a2
    have h2 := ContinuousAt.comp (g := (ψ x).symm) (f := fun q : ℝ × X.S =>
        (1 - q.1 * (1 - discCut s (𝒟.chart x q.2))) • ψ x (f q.2)) (x := (t, p))
      ((ψ x).continuousAt_symm (by rw [hψ.onto]; trivial)) h1
    refine h2.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_disk (𝒟 := 𝒟) x 1).mem_nhds hx)]
      with q hq
    exact (discContract_of_mem hq).symm
  · have h0 := offCdisks_of_notMem hs1 hs0 fun x hx => h ⟨x, hx⟩
    refine (hf.continuousAt.comp continuousAt_snd :
      ContinuousAt (fun q : ℝ × X.S => f q.2) (t, p)).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_offCdisks (𝒟 := 𝒟) hs1 hs0).mem_nhds h0)] with q hq
    exact (discContract_of_notMem_cdisk hs1 hs0 hψ hq).symm

/-- **The contraction preserves the class `(k, δ)`**, `0 ≤ δ < 2π`. -/
theorem mapClass_discContract (hs1 : s < 1) (hs0 : 0 < s) (hψ : 𝒟.GlueCharts ψ f) {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (hf : MapClass (E := E) k δ f) :
    MapClass (E := E) k δ (𝒟.discContract s ψ f t) := by
  refine ⟨(continuous_discContract hs1 hs0 hψ hf.continuous).comp (Continuous.prodMk_right t),
    fun p => ?_⟩
  by_cases h : ∃ y, p ∈ 𝒟.disk y 1
  · obtain ⟨x, hx⟩ := h
    refine ⟨ψ x, hψ.atlas x, (glueCharts_discContract hψ).maps x p (disk_subset_cdisk _ _ hx), ?_⟩
    have h1 : PtClass k δ (fun p' => 1 - t * (1 - discCut s (𝒟.chart x p'))) p := by
      refine PtClass.of_smooth hk hδ hδ' ?_
      filter_upwards [(isOpen_disk (𝒟 := 𝒟) x 1).mem_nhds hx] with p' hp'
      exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
        (contDiff_discCut s)))).contDiffAt.contMDiffAt.comp p' (contMDiffAt_chart hp'.1)
    refine (h1.smul hk (hf.read hk (hψ.atlas x) (hψ.maps x p (disk_subset_cdisk _ _ hx)))).congr ?_
    filter_upwards [(isOpen_disk (𝒟 := 𝒟) x 1).mem_nhds hx] with p' hp'
    rw [discContract_of_mem hp', (ψ x).right_inv (by rw [hψ.onto]; trivial)]
  · have h0 := offCdisks_of_notMem hs1 hs0 fun x hx => h ⟨x, hx⟩
    obtain ⟨ψ', h1, h2, h3⟩ := hf.cls p
    refine ⟨ψ', h1, by rwa [discContract_of_notMem_cdisk hs1 hs0 hψ h0], h3.congr ?_⟩
    filter_upwards [(isOpen_offCdisks (𝒟 := 𝒟) hs1 hs0).mem_nhds h0] with p' hp'
    rw [discContract_of_notMem_cdisk hs1 hs0 hψ hp']

/-! ## 3. The glued maps -/

/-- The maps of class `(k, δ)` are admissible for the homology class. -/
theorem punctAdm_of_mapClass {m' : ℕ} {Y : NodalSurface m'} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) {u : Y.S → Q} (hu : MapClass (E := E) k δ u) :
    PunctAdm E Y (nodalFinset Y) u :=
  have h := (mapClass_iff hk hδ.le).1 hu
  punctAdm_of_regular hk hδ hδ' h.1 h.2.1 h.2.2

/-- The admissible maps do not depend on the complex structure. -/
lemma punctAdm_withJ (k : AlmostComplexStructure E2 X.S) {P : Finset X.S} {u : X.S → Q}
    (hu : PunctAdm E X P u) : PunctAdm E (withJ X k) P u := ⟨hu.1, hu.2, hu.3⟩

/-- A radius `s < 1` such that the gluing takes place in the discs `|z_x| ≤ s`. -/
lemma exists_neckRadius (hc : LongNecks c) : ∃ s, 0 < s ∧ s < 1 ∧ (∀ x, ‖c.at' x‖ ≤ s ^ 2) ∧
    ∀ x, c.at' x ≠ 0 → ∀ z : ℂ, s < ‖z‖ → radius z ≤ radius (c.at' x) / 2 - 1 := by
  have hx : ∀ x : nodalPts X, ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖c.at' x‖ ≤ s ^ 2 ∧
      (c.at' x ≠ 0 → ∀ z : ℂ, s < ‖z‖ → radius z ≤ radius (c.at' x) / 2 - 1) := fun x => by
    have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖c.at' x‖ < s ^ 2 := by
      have : Tendsto (fun s : ℝ => s ^ 2) (𝓝[<] 1) (𝓝 (1 ^ 2)) :=
        ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds
      exact this.eventually (lt_mem_nhds (by rw [one_pow]; exact c.norm_lt x))
    by_cases h0 : c.at' x = 0
    · exact h1.mono fun s hs => ⟨hs.le, fun h => absurd h0 h⟩
    · have h2 : Real.exp (-2 * Real.pi * (radius (c.at' x) / 2 - 1)) < 1 := by
        rw [Real.exp_lt_one_iff]
        have := hc x h0
        nlinarith [Real.pi_pos]
      filter_upwards [h1, nhdsWithin_le_nhds (lt_mem_nhds h2)] with s hs hs2
      refine ⟨hs.le, fun _ z hz => ?_⟩
      have hz0 : z ≠ 0 := norm_pos_iff.1 (((Real.exp_pos _).trans hs2).trans hz)
      exact ((radius_lt_iff hz0).2 (hs2.trans hz)).le
  have hall := eventually_all.2 hx
  have h3 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨s, h4, h5, h6⟩ := (hall.and (h3.and self_mem_nhdsWithin)).exists
  exact ⟨s, h5, h6, fun x => (h4 x).1, fun x => (h4 x).2⟩

variable {β : ℝ → ℝ}

/-- **`[⊕_a f] = [f]`**: the class of the glued map is that of `f`, for every map `f` of class `(k, δ)`,
`k ≥ 3`, `0 < δ < 2π`, which can be glued. -/
theorem homologyClass_gluedMap {κ : AlmostComplexStructure E2 X.S} (hκ : 𝒟.AgreesOn κ)
    (hβ : IsCutoff β) (hψ : 𝒟.GlueCharts ψ f) (hc : LongNecks c) {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) (hf : MapClass (E := E) k δ f)
    {P : Finset X.S} (hu : PunctAdm E (withJ X κ) P f) {P' : Finset (𝒟.Glued c)}
    (hw : PunctAdm E (𝒟.glueC c κ hκ) P' (𝒟.gluedMap c β ψ f)) :
    hw.homologyClass = hu.homologyClass := by
  obtain ⟨s, hs0, hs1, hcs, hrad⟩ := exists_neckRadius hc
  set F : ℝ → X.S → Q := 𝒟.discContract s ψ f with hF
  have hF0 : F 0 = f := discContract_zero hψ
  have hFc := continuous_discContract hs1 hs0 hψ hf.continuous
  have hψF : ∀ t, 𝒟.GlueCharts ψ (F t) := fun t => glueCharts_discContract hψ
  have hF1 : MapClass (E := E) k δ (F 1) := mapClass_discContract hs1 hs0 hψ hk hδ.le hδ' hf
  -- the admissible maps at the time `1`
  have hu1 : PunctAdm E (withJ X κ) _ (F 1) := punctAdm_withJ κ (punctAdm_of_mapClass hk hδ hδ'.le hF1)
  have hw1 : PunctAdm E (𝒟.glueC c κ hκ) _ (𝒟.gluedMap c β ψ (F 1)) :=
    punctAdm_of_mapClass hk hδ hδ'.le (mapClass_gluedMap hκ hβ (hψF 1) hc hk hF1)
  -- the homotopies
  have e1 : hu.homologyClass = hu1.homologyClass := by
    refine homologyClass_eq_of_homotopic (X := withJ X κ) (u := ⟨f, hf.continuous⟩)
      (w := ⟨F 1, hF1.continuous⟩) hu hu1 ⟨⟨⟨fun z => F (z.1 : ℝ) z.2, ?_⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · exact congrFun hF0 p
    · rfl
  have hGc : Continuous fun q : ℝ × 𝒟.Glued c => 𝒟.gluedMap c β ψ (F q.1) q.2 :=
    continuous_gluedMap_family hβ hψF hc hFc
  have e2 : hw.homologyClass = hw1.homologyClass := by
    refine homologyClass_eq_of_homotopic (X := 𝒟.glueC c κ hκ)
      (u := ⟨𝒟.gluedMap c β ψ f, hw.continuous⟩)
      (w := ⟨𝒟.gluedMap c β ψ (F 1), hw1.continuous⟩) hw hw1
      ⟨⟨⟨fun z => 𝒟.gluedMap c β ψ (F (z.1 : ℝ)) z.2, ?_⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact hGc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · change 𝒟.gluedMap c β ψ (F ((0 : unitInterval) : ℝ)) p = 𝒟.gluedMap c β ψ f p
      rw [Set.Icc.coe_zero, hF0]
    · rfl
  rw [e1, e2]
  refine homologyClass_glueC_of_discs hκ hs0.le hs1 hcs hu1 hw1 (fun p hp => ?_) fun x h0 => ?_
  · by_cases h : ∃ y, c.at' y ≠ 0 ∧ p ∈ 𝒟.disk y 1
    · obtain ⟨y, h0, hy⟩ := h
      have hns : s < ‖𝒟.chart y p‖ := not_le.1 fun h => hp y h0 ⟨hy.1, h⟩
      have hpd : p ∈ 𝒟.dom c := outer_subset_dom (fun x => (hcs x).trans (by nlinarith)) hp
      rw [gluedMap_proj hβ (hψF 1) hpd, preGlue_of_mem h0 hy,
        weight_eq_one hβ (hrad y h0 _ hns), one_smul, sub_self, zero_smul, add_zero,
        (ψ y).left_inv ((hψF 1).maps y p (disk_subset_cdisk _ _ hy))]
    · exact gluedMap_core hβ (hψF 1) fun y h0 hy => h ⟨y, h0, hy⟩
  · set q : Q := (ψ x).symm 0 with hq
    obtain ⟨R, hR, hRb⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q) _
      (mem_extChartAt_target q)
    have hqb : q ∈ coordBall E q (extChartAt 𝓘(ℝ, E) q q) R :=
      ⟨mem_extChartAt_source q, mem_ball_self hR⟩
    have hp1 : ∀ p ∈ 𝒟.cdisk (partner x) s, F 1 p = q := fun p hp => by
      rw [hF, discContract_one hs1 hs0 hp, hψ.partner]
    refine ⟨q, _, R, hR, hRb, fun p hp => ?_, fun p p' hr hp hp' => ?_⟩
    · rcases hp with hp | hp
      · rw [hF, discContract_one hs1 hs0 hp]; exact hqb
      · rw [hp1 p hp]; exact hqb
    · have hpd := hr.mem_dom
      have ht : 𝒟.trans c x p = p' := by
        have h1 := relAt_trans h0 hr.2.1 ((mem_dom_iff (disk_subset_cdisk _ _ hr.2.1)).1 hpd h0)
        refine (𝒟.chart (partner x)).injOn h1.2.2.1.1 hr.2.2.1.1 ?_
        exact mul_left_cancel₀ hr.chart_ne_zero (h1.2.2.2.trans hr.2.2.2.symm)
      rw [gluedMap_proj hβ (hψF 1) hpd, preGlue_of_mem h0 hr.2.1, ht, hp1 p' hp', hF,
        discContract_one hs1 hs0 hp, ← hq, ← add_smul, add_sub_cancel, one_smul,
        (ψ x).left_inv (by rw [hq]; exact (ψ x).map_target (by rw [hψ.onto]; trivial))]
      exact hqb

end SmallDiskStructure

/-! ## 4. The glued stable maps -/

section Glued

variable {om : SymplecticForm E Q} {δ₀ : ℝ} {α : StableMap om m 3 δ₀}
  {𝒟 : SmallDiskStructure α.dom} {L : LocalAddition E Q} {ψ : nodalPts α.dom → OpenPartialHomeomorph Q E}
  {c : PlumbingPar α.dom} {k : AlmostComplexStructure E2 α.dom.S} {η : Section E α.dom} {β : ℝ → ℝ}

/-- **The glued stable map represents the class of `u`**: `[⊕_a exp_u(η)] = [u]`. -/
theorem homologyClass_gluedStableMap (h0 : 0 < δ₀) (h1 : δ₀ < 2 * Real.pi) (hβ : IsCutoff β)
    (hT : SmallDiskStructure.TorusConstituents α.dom) (h : GlueAdmissible α 𝒟 L ψ c k η) :
    StableMap.homologyClass le_rfl h0 h1.le (gluedStableMap h0 h1 hβ hT h) =
      StableMap.homologyClass le_rfl h0 h1.le α := by
  have hf := h.mapClass h0 h1
  have hP := SmallDiskStructure.punctAdm_of_mapClass le_rfl h0 h1.le hf
  have hcs : IsContSection α.u η := h.sec.isContSection le_rfl α.continuous
  have e1 := SmallDiskStructure.homologyClass_gluedMap h.agrees hβ
    (SmallDiskStructure.glueCharts_expMap h.small) h.long le_rfl h0 h1 hf
    (SmallDiskStructure.punctAdm_withJ k hP)
    (StableMap.punctAdm le_rfl h0 h1.le (gluedStableMap h0 h1 hβ hT h))
  have e2 := homologyClass_congr_orientation hP k h.orient (SmallDiskStructure.punctAdm_withJ k hP)
  have e3 := homologyClass_exp L (StableMap.punctAdm le_rfl h0 h1.le α) hP
    (continuous_vecAt α.continuous hcs) h.inDomain fun _ => rfl
  exact e1.trans (e2.trans e3)

end Glued

end GWMemoir.General
