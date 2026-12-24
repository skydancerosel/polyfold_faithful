import GWMemoir.General.GenusCohomology
import GWMemoir.General.GenusAnnulus
import GWMemoir.General.GluedCharts
import GWMemoir.General.GluedStability

/-!
# Closed 1-forms on a noded surface and on the glued surface

Let `S_a` be the surface glued from the noded surface `S` with the gluing constants `c_x` (Memoir,
Section 2.1).  A closed `1`-form `F` on `S_a` and a closed `1`-form `f` on `S` are *related* if the
pull back of `F` to `S°` is `f + dg` for a function `g`.  We show:

* every closed form on `S` is related to one on `S_a`;
* a closed form on `S_a` is related to one on `S` if and only if it is exact on the necks;
* the forms on `S_a` related to `0` are, up to exact forms, those obtained from a function on `S`
  which is constant on one disc of every glued pair and `0` elsewhere.

All forms are given by local primitives, for which no smoothness is needed.

## Main results

* `glueCocycle`, `glueCocycle_proj`, `glueCocycle_mem`: gluing of local primitives.
* `exists_extension`: a primitive on `S°` of a closed form on `S` extends to `S`.
* `PullsBackTo`; `exists_glued_form`, `exists_form_of_exact_on_necks`, `exact_on_neck_of_pullsBackTo`.
* `jumpClass`: the closed form on `S_a` with given jumps; `jumpClass_exact_iff`,
  `exists_jumpClass_of_pullsBackTo_zero`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

namespace SmallDiskStructure

variable (𝒟 : SmallDiskStructure X) (c : PlumbingPar X)

/-- The glued surface with the complex structure of `S`. -/
abbrev gluedSurf : NodalSurface m := 𝒟.glueC c X.j 𝒟.agreesOn_j

/-! ## 1. Gluing of local primitives -/

/-- Local primitives on `S_a` from local primitives on `S`. -/
def glueCocycle (h : X.S → X.S → ℝ) (ζ η : 𝒟.Glued c) : ℝ :=
  h ((𝒟.plumb c).rep ζ) ((GluingRel.loc (G := 𝒟.plumb c) (GluingRel.rep_mem ζ)).symm η)

/-- The local primitives are compatible with the identification of the annuli. -/
def TransInvariant (h : X.S → X.S → ℝ) : Prop :=
  ∀ x p q, 𝒟.RelAt c x p q → ∀ᶠ r in 𝓝 p, h q (𝒟.trans c x r) - h p r = h q q - h p p

variable {𝒟 c}
variable {h : X.S → X.S → ℝ} {p q : X.S} {x : nodalPts X}

lemma glueCocycle_proj (hi : 𝒟.TransInvariant c h) (hp : p ∈ 𝒟.dom c) : ∀ᶠ r in 𝓝 p,
    𝒟.glueCocycle c h (𝒟.proj c p) (𝒟.proj c r) - h p r =
      𝒟.glueCocycle c h (𝒟.proj c p) (𝒟.proj c p) - h p p := by
  have hr := GluingRel.rep_mem (G := 𝒟.plumb c) (𝒟.proj c p)
  rcases eventually_lift hp hr (GluingRel.proj_rep (G := 𝒟.plumb c) _).symm with ⟨h1, h2⟩ | ⟨x, h1, h2⟩
  · have h3 : ∀ᶠ r in 𝓝 p, 𝒟.glueCocycle c h (𝒟.proj c p) (𝒟.proj c r) = h p r := by
      filter_upwards [h2] with r hr
      rw [glueCocycle, hr, ← h1]
    filter_upwards [h3] with r e
    rw [e, h3.self_of_nhds, sub_self, sub_self]
  · filter_upwards [h2, hi x _ _ h1] with r e1 e2
    rw [glueCocycle, glueCocycle, e1, h2.self_of_nhds, e2, ← h1.eq_trans]

theorem glueCocycle_mem (hh : P1utCo h) (hi : 𝒟.TransInvariant c h) : P1utCo (𝒟.glueCocycle c h) := by
  intro ζ
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_
  filter_upwards [hh p, eventually_eventually_nhds.2 (glueCocycle_proj hi hp), isOpen_dom.mem_nhds hp]
    with q h1 h2 hq
  refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hq).2 ?_
  filter_upwards [h1, h2, glueCocycle_proj hi hq] with r e1 e2 e3
  have e4 := h2.self_of_nhds
  change 𝒟.glueCocycle c h (𝒟.proj c p) (𝒟.proj c r) - 𝒟.glueCocycle c h (𝒟.proj c q) (𝒟.proj c r) =
    𝒟.glueCocycle c h (𝒟.proj c p) (𝒟.proj c q) - 𝒟.glueCocycle c h (𝒟.proj c q) (𝒟.proj c q)
  linarith

/-- **A closed form on `S_a` is exact** if its pull back is `du` with a function `u` which takes the
same value at identified points. -/
theorem exact_of_invariant_primitive {F : 𝒟.Glued c → 𝒟.Glued c → ℝ} {u : X.S → ℝ}
    (hu : ∀ x p q, 𝒟.RelAt c x p q → u p = u q)
    (hF : ∀ p ∈ 𝒟.dom c, ∀ᶠ q in 𝓝 p, F (𝒟.proj c p) (𝒟.proj c q) - u q =
      F (𝒟.proj c p) (𝒟.proj c p) - u p) : ∃ G : 𝒟.Glued c → ℝ, P1utLift F id G := by
  have hG : ∀ p ∈ 𝒟.dom c, u ((𝒟.plumb c).rep (𝒟.proj c p)) = u p := fun p hp => by
    rcases (proj_eq_iff hp (GluingRel.rep_mem (G := 𝒟.plumb c) _)).1
      (GluingRel.proj_rep (G := 𝒟.plumb c) (𝒟.proj c p)).symm with h1 | ⟨x, h1⟩
    · rw [← h1]
    · exact (hu x _ _ h1).symm
  refine ⟨fun ζ => u ((𝒟.plumb c).rep ζ), fun ζ => ?_⟩
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_
  filter_upwards [hF p hp, isOpen_dom.mem_nhds hp] with q h1 hq
  have e1 := hG p hp
  have e2 := hG q hq
  change u ((𝒟.plumb c).rep (𝒟.proj c q)) - F (𝒟.proj c p) (𝒟.proj c q) =
    u ((𝒟.plumb c).rep (𝒟.proj c p)) - F (𝒟.proj c p) (𝒟.proj c p)
  linarith

/-! ## 2. Extension over the discs -/

/-- A function which is locally constant on the annulus at a glued point is constant there. -/
lemma const_on_annulus (h0 : c.at' x ≠ 0) {v : X.S → ℝ}
    (hv : ∀ p ∈ 𝒟.dom c ∩ 𝒟.disk x 1, ∀ᶠ q in 𝓝 p, v q = v p) {p q : X.S}
    (hp : p ∈ 𝒟.dom c ∩ 𝒟.disk x 1) (hq : q ∈ 𝒟.dom c ∩ 𝒟.disk x 1) : v p = v q := by
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_dom_inter (𝒟 := 𝒟) (c := c) h0)
  have hl : IsLocallyConstant fun t : ↥(𝒟.dom c ∩ 𝒟.disk x 1) => v t.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      continuous_subtype_val.continuousAt.eventually (hv t.1 t.2)
  exact hl.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩

lemma mem_dom_of_notMem_disk (hp : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : p ∈ 𝒟.dom c :=
  fun x h0 hx => hp x h0 (cdisk_subset_disk (c.norm_lt x) hx)

/-- **A primitive on `S°` of a closed form on `S` extends to `S`.** -/
theorem exists_extension (hh : P1utCo h) {g : X.S → ℝ}
    (hg : ∀ p ∈ 𝒟.dom c, ∀ᶠ q in 𝓝 p, h p q - g q = h p p - g p) :
    ∃ u : X.S → ℝ, (∀ p ∈ 𝒟.dom c, u p = g p) ∧ ∀ p, ∀ᶠ q in 𝓝 p, h p q - u q = h p p - u p := by
  classical
  obtain ⟨B, hB⟩ := exists_primitive_near_discs 𝒟 hh
  choose b b' hb using fun x : {x : nodalPts X // c.at' x ≠ 0} => exists_relAt (𝒟 := 𝒟) x.2
  let u : X.S → ℝ := fun p => if H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 then
    B p + (g (b H.choose) - B (b H.choose)) else g p
  have hu1 : ∀ (x : {x : nodalPts X // c.at' x ≠ 0}) (p), p ∈ 𝒟.disk x.1 1 →
      u p = B p + (g (b x) - B (b x)) := fun x p hp => by
    have H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 := ⟨x, hp⟩
    have hx : H.choose = x := Subtype.ext
      (eq_of_mem (disk_subset_cdisk _ _ H.choose_spec) (disk_subset_cdisk _ _ hp))
    simp only [u, dif_pos H, hx]
  have hug : ∀ p ∈ 𝒟.dom c, u p = g p := fun p hp => by
    by_cases H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
    · obtain ⟨x, hx⟩ := H
      have h1 : g p - B p = g (b x) - B (b x) := const_on_annulus (𝒟 := 𝒟) (v := fun p => g p - B p) x.2
        (fun p hp => by
          filter_upwards [hg p hp.1, hB x.1 p (disk_subset_cdisk _ _ hp.2)] with q e1 e2
          linarith) ⟨hp, hx⟩ ⟨(hb x).mem_dom, (hb x).2.1⟩
      rw [hu1 x p hx]; linarith
    · simp only [u, dif_neg H]
  refine ⟨u, hug, fun p => ?_⟩
  by_cases H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
  · obtain ⟨x, hx⟩ := H
    filter_upwards [(isOpen_disk x.1 1).mem_nhds hx, hB x.1 p (disk_subset_cdisk _ _ hx)] with q h1 h2
    rw [hu1 x q h1, hu1 x p hx]; linarith
  · have hpd : p ∈ 𝒟.dom c := mem_dom_of_notMem_disk fun x h0 hx => H ⟨⟨x, h0⟩, hx⟩
    filter_upwards [hg p hpd, isOpen_dom.mem_nhds hpd] with q h1 h2
    rw [hug q h2, hug p hpd, h1]

/-! ## 3. Related forms -/

variable (𝒟 c) in
/-- **The closed forms `F` on `S_a` and `f` on `S` are related**: the pull back of `F` to `S°` is
`f + dg`. -/
def PullsBackTo (F : 𝒟.Glued c → 𝒟.Glued c → ℝ) (f : X.S → X.S → ℝ) : Prop :=
  ∃ g : X.S → ℝ, ∀ p ∈ 𝒟.dom c, ∀ᶠ q in 𝓝 p, F (𝒟.proj c p) (𝒟.proj c q) - f p q - g q =
    F (𝒟.proj c p) (𝒟.proj c p) - f p p - g p

/-- A form on `S` related to an exact form is exact. -/
lemma PullsBackTo.exact {F : 𝒟.Glued c → 𝒟.Glued c → ℝ} {f : X.S → X.S → ℝ}
    (H : 𝒟.PullsBackTo c F f) (hf : P1utCo f) (hF : ∃ G : 𝒟.Glued c → ℝ, P1utLift F id G) :
    ∃ G : X.S → ℝ, P1utLift f id G := by
  obtain ⟨g, hg⟩ := H
  obtain ⟨G, hG⟩ := hF
  obtain ⟨u, -, hu⟩ := exists_extension (𝒟 := 𝒟) (c := c) hf (g := fun p => G (𝒟.proj c p) - g p)
    fun p hp => by
      filter_upwards [hg p hp, (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).1 (hG _)]
        with q h1 h2
      simp only [id] at h2
      change G (𝒟.proj c q) - F (𝒟.proj c p) (𝒟.proj c q) =
        G (𝒟.proj c p) - F (𝒟.proj c p) (𝒟.proj c p) at h2
      linarith
  refine ⟨u, fun p => ?_⟩
  filter_upwards [hu p] with q h1
  simp only [id]; linarith

/-- **Every closed form on `S` is related to a closed form on `S_a`.** -/
theorem exists_glued_form {f : X.S → X.S → ℝ} (hf : P1utCo f) :
    ∃ F : 𝒟.Glued c → 𝒟.Glued c → ℝ, P1utCo F ∧ 𝒟.PullsBackTo c F f := by
  obtain ⟨B, hB⟩ := exists_primitive_near_discs 𝒟 hf
  have hco : P1utCo fun p q => f p q - B q := fun p => by
    filter_upwards [hf p] with z hz
    filter_upwards [hz] with w hw
    linarith
  have hi : 𝒟.TransInvariant c fun p q => f p q - B q := fun x p q hr => by
    have ht : ContinuousAt (𝒟.trans c x) p := (contMDiffAt_trans hr).continuousAt
    rw [ContinuousAt, ← hr.eq_trans] at ht
    filter_upwards [ht.eventually (hB _ q (disk_subset_cdisk _ _ hr.2.2.1)),
      hB _ p (disk_subset_cdisk _ _ hr.2.1)] with r e1 e2
    rw [e1, e2]
  refine ⟨_, glueCocycle_mem hco hi, fun q => -B q, fun p hp => ?_⟩
  filter_upwards [glueCocycle_proj hi hp] with q h1
  linarith

/-- **A closed form on `S_a` which is exact on the necks** is related to a closed form on `S`. -/
theorem exists_form_of_exact_on_necks {F : 𝒟.Glued c → 𝒟.Glued c → ℝ} (hF : P1utCo F)
    (hN : ∀ x, c.at' x ≠ 0 → ∃ G : X.S → ℝ, ∀ p ∈ 𝒟.dom c ∩ 𝒟.disk x 1, ∀ᶠ q in 𝓝 p,
      F (𝒟.proj c p) (𝒟.proj c q) - G q = F (𝒟.proj c p) (𝒟.proj c p) - G p) :
    ∃ f : X.S → X.S → ℝ, P1utCo f ∧ 𝒟.PullsBackTo c F f := by
  classical
  choose G hG using fun x : {x : nodalPts X // c.at' x ≠ 0} => hN x.1 x.2
  let g : X.S → ℝ := fun p => if H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 then
    G H.choose p else 0
  have hg1 : ∀ (x : {x : nodalPts X // c.at' x ≠ 0}) (p), p ∈ 𝒟.disk x.1 1 → g p = G x p :=
    fun x p hp => by
      have H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 := ⟨x, hp⟩
      have hx : H.choose = x := Subtype.ext
        (eq_of_mem (disk_subset_cdisk _ _ H.choose_spec) (disk_subset_cdisk _ _ hp))
      simp only [g, dif_pos H, hx]
  have hgN : ∀ (x : {x : nodalPts X // c.at' x ≠ 0}), ∀ p ∈ 𝒟.dom c ∩ 𝒟.disk x.1 1, ∀ᶠ q in 𝓝 p,
      F (𝒟.proj c p) (𝒟.proj c q) - g q = F (𝒟.proj c p) (𝒟.proj c p) - g p := fun x p hp => by
    filter_upwards [hG x p hp, (isOpen_disk x.1 1).mem_nhds hp.2] with q h1 h2
    rw [hg1 x q h2, hg1 x p hp.2, h1]
  have hFp : ∀ p ∈ 𝒟.dom c, ∀ᶠ q in 𝓝 p, ∀ᶠ r in 𝓝 q, F (𝒟.proj c p) (𝒟.proj c r) -
      F (𝒟.proj c q) (𝒟.proj c r) = F (𝒟.proj c p) (𝒟.proj c q) - F (𝒟.proj c q) (𝒟.proj c q) :=
    fun p hp => by
      filter_upwards [(GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).1 (hF _),
        isOpen_dom.mem_nhds hp] with q h1 hq
      exact (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hq).1 h1
  let f : X.S → X.S → ℝ := fun p q =>
    if ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 then 0
      else F (𝒟.proj c p) (𝒟.proj c q) - g q
  refine ⟨f, fun p => ?_, g, fun p hp => ?_⟩
  · by_cases H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
    · obtain ⟨x, hx⟩ := H
      filter_upwards [(isOpen_disk x.1 1).mem_nhds hx] with q hq
      refine Eventually.of_forall fun r => ?_
      simp only [f, if_pos (⟨x, hx⟩ : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1),
        if_pos (⟨x, hq⟩ : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, q ∈ 𝒟.disk x.1 1)]
    · have hpd : p ∈ 𝒟.dom c := mem_dom_of_notMem_disk fun x h0 hx => H ⟨⟨x, h0⟩, hx⟩
      filter_upwards [hFp p hpd, isOpen_dom.mem_nhds hpd] with q h1 hq
      by_cases K : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, q ∈ 𝒟.disk x.1 1
      · obtain ⟨x, hx⟩ := K
        filter_upwards [h1, hgN x q ⟨hq, hx⟩] with r e1 e2
        simp only [f, if_neg H, if_pos (⟨x, hx⟩ : ∃ x : {x : nodalPts X // c.at' x ≠ 0},
          q ∈ 𝒟.disk x.1 1)]
        linarith
      · filter_upwards [h1] with r e1
        simp only [f, if_neg H, if_neg K]
        linarith
  · by_cases H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
    · obtain ⟨x, hx⟩ := H
      filter_upwards [hgN x p ⟨hp, hx⟩] with q h1
      simp only [f, if_pos (⟨x, hx⟩ : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1)]
      linarith
    · refine Eventually.of_forall fun q => ?_
      simp only [f, if_neg H]; ring

/-- **A form related to a closed form on `S` is exact on the necks.** -/
theorem exact_on_neck_of_pullsBackTo {F : 𝒟.Glued c → 𝒟.Glued c → ℝ} {f : X.S → X.S → ℝ}
    (hf : P1utCo f) (H : 𝒟.PullsBackTo c F f) (x : nodalPts X) :
    ∃ G : 𝒟.Glued c → ℝ, ∀ ζ ∈ (𝒟.annulusChart c x).source, ∀ᶠ η in 𝓝 ζ,
      F ζ η - G η = F ζ ζ - G ζ := by
  obtain ⟨g, hg⟩ := H
  obtain ⟨B, hB⟩ := exists_primitive_near_discs 𝒟 hf
  let s : 𝒟.Glued c → X.S := fun ζ => 𝒟.pt x (𝒟.annulusChart c x ζ)
  have hs : ∀ p ∈ 𝒟.dom c ∩ 𝒟.disk x 1, s (𝒟.proj c p) = p := fun p hp => by
    change 𝒟.pt x (𝒟.annulusChart c x (𝒟.proj c p)) = p
    rw [annulusChart_proj hp.1 hp.2, pt_chart hp.2.1]
  refine ⟨fun ζ => g (s ζ) + B (s ζ), fun ζ hζ => ?_⟩
  rw [annulusChart_source] at hζ
  obtain ⟨p, hp, rfl⟩ := hζ
  refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp.1).2 ?_
  filter_upwards [hg p hp.1, hB x p (disk_subset_cdisk _ _ hp.2),
    (isOpen_dom.inter (isOpen_disk x 1)).mem_nhds hp] with q h1 h2 h3
  change F (𝒟.proj c p) (𝒟.proj c q) - (g (s (𝒟.proj c q)) + B (s (𝒟.proj c q))) =
    F (𝒟.proj c p) (𝒟.proj c p) - (g (s (𝒟.proj c p)) + B (s (𝒟.proj c p)))
  rw [hs q h3, hs p hp]
  linarith

/-! ## 4. The forms with prescribed jumps -/

variable (c) in
/-- The glued nodal pairs. -/
abbrev GluedPair : Type := {N : X.nodes // c.1 N ≠ 0}

/-- One of the two points of a glued nodal pair. -/
def pairPt (N : GluedPair c) : nodalPts X := (exists_nodeOf N.1).choose

lemma nodeOf_pairPt (N : GluedPair c) : nodeOf (pairPt N) = N.1 := (exists_nodeOf N.1).choose_spec

lemma pairPt_ne_zero (N : GluedPair c) : c.at' (pairPt N) ≠ 0 := by
  rw [PlumbingPar.at', nodeOf_pairPt]; exact N.2

lemma pairPt_injective : Injective (pairPt (c := c)) := fun N M h =>
  Subtype.ext (by rw [← nodeOf_pairPt, h, nodeOf_pairPt])

lemma pairPt_ne_partner (N M : GluedPair c) : pairPt N ≠ partner (pairPt M) := fun h => by
  have h1 : N = M := Subtype.ext (by rw [← nodeOf_pairPt, h, nodeOf_partner, nodeOf_pairPt])
  subst h1
  exact partner_ne _ h.symm

lemma exists_pairPt (h0 : c.at' x ≠ 0) :
    ∃ N : GluedPair c, x = pairPt N ∨ x = partner (pairPt N) :=
  ⟨⟨nodeOf x, h0⟩, nodeOf_eq_iff.1 (nodeOf_pairPt _)⟩

open Classical in
variable (𝒟) in
/-- The function which is `J_N` on the disc of the chosen point of `N`, and `0` elsewhere. -/
def jumpFun (J : GluedPair c → ℝ) (p : X.S) : ℝ :=
  if H : ∃ N : GluedPair c, p ∈ 𝒟.disk (pairPt N) 1 then J H.choose else 0

variable (𝒟) in
/-- `jumpFun` as a linear map. -/
def jumpFunction : (GluedPair c → ℝ) →ₗ[ℝ] (X.S → ℝ) where
  toFun J := 𝒟.jumpFun J
  map_add' J J' := by
    funext p
    change 𝒟.jumpFun _ p = 𝒟.jumpFun _ p + 𝒟.jumpFun _ p
    by_cases H : ∃ N : GluedPair c, p ∈ 𝒟.disk (pairPt N) 1
    · simp only [jumpFun, dif_pos H, Pi.add_apply]
    · simp only [jumpFun, dif_neg H, add_zero]
  map_smul' a J := by
    funext p
    change 𝒟.jumpFun _ p = a * 𝒟.jumpFun _ p
    by_cases H : ∃ N : GluedPair c, p ∈ 𝒟.disk (pairPt N) 1
    · simp only [jumpFun, dif_pos H, Pi.smul_apply, smul_eq_mul]
    · simp only [jumpFun, dif_neg H, mul_zero]

lemma jumpFunction_of_mem (J : GluedPair c → ℝ) (N : GluedPair c) (hp : p ∈ 𝒟.disk (pairPt N) 1) :
    𝒟.jumpFunction J p = J N := by
  have H : ∃ N : GluedPair c, p ∈ 𝒟.disk (pairPt N) 1 := ⟨N, hp⟩
  have hx : H.choose = N := pairPt_injective
    (eq_of_mem (disk_subset_cdisk _ _ H.choose_spec) (disk_subset_cdisk _ _ hp))
  change 𝒟.jumpFun J p = _
  rw [jumpFun, dif_pos H, hx]

lemma jumpFunction_of_notMem (J : GluedPair c → ℝ) (hp : ∀ N : GluedPair c, p ∉ 𝒟.disk (pairPt N) 1) :
    𝒟.jumpFunction J p = 0 := dif_neg fun ⟨N, h⟩ => hp N h

lemma jumpFunction_partner (J : GluedPair c → ℝ) (N : GluedPair c)
    (hp : p ∈ 𝒟.disk (partner (pairPt N)) 1) : 𝒟.jumpFunction J p = 0 :=
  jumpFunction_of_notMem J fun M hM => pairPt_ne_partner M N
    (eq_of_mem (disk_subset_cdisk _ _ hM) (disk_subset_cdisk _ _ hp))

lemma jumpFunction_const (J : GluedPair c → ℝ) (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1)
    (hq : q ∈ 𝒟.disk x 1) : 𝒟.jumpFunction J p = 𝒟.jumpFunction J q := by
  obtain ⟨N, rfl | rfl⟩ := exists_pairPt h0
  · rw [jumpFunction_of_mem J N hp, jumpFunction_of_mem J N hq]
  · rw [jumpFunction_partner J N hp, jumpFunction_partner J N hq]

lemma jumpFunction_invariant (J : GluedPair c → ℝ) :
    𝒟.TransInvariant c fun _ q => 𝒟.jumpFunction J q := fun x p q hr => by
  filter_upwards [eventually_relAt_trans hr] with r h1
  rw [jumpFunction_const J hr.1 h1.2.1 hr.2.1,
    jumpFunction_const J hr.symm.1 h1.2.2.1 hr.2.2.1]

variable (𝒟 c) in
/-- **The closed form on `S_a` with the jumps `J`.** -/
def jumpClass : (GluedPair c → ℝ) →ₗ[ℝ] cocycles (𝒟.gluedSurf c).S where
  toFun J := ⟨𝒟.glueCocycle c fun _ q => 𝒟.jumpFunction J q,
    glueCocycle_mem (fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simp only [sub_self]) (jumpFunction_invariant J)⟩
  map_add' J J' := Subtype.ext (funext fun ζ => funext fun η => by
    change 𝒟.jumpFunction (J + J') _ = _
    rw [map_add]; rfl)
  map_smul' a J := Subtype.ext (funext fun ζ => funext fun η => by
    change 𝒟.jumpFunction (a • J) _ = _
    rw [map_smul]; rfl)

lemma jumpClass_apply (J : GluedPair c → ℝ) (ζ η : 𝒟.Glued c) :
    (𝒟.jumpClass c J).1 ζ η = 𝒟.glueCocycle c (fun _ q => 𝒟.jumpFunction J q) ζ η := rfl

lemma jumpClass_proj (J : GluedPair c → ℝ) (hp : p ∈ 𝒟.dom c) : ∀ᶠ q in 𝓝 p,
    (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c q) - 𝒟.jumpFunction J q =
      (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c p) - 𝒟.jumpFunction J p := by
  have h1 := glueCocycle_proj (h := fun _ q => 𝒟.jumpFunction J q) (jumpFunction_invariant J) hp
  filter_upwards [h1] with q h2
  rw [jumpClass_apply, jumpClass_apply]; exact h2

/-- **The closed forms on `S_a` related to `0`** are, up to exact forms, those with given jumps. -/
theorem exists_jumpClass_of_pullsBackTo_zero {F : 𝒟.Glued c → 𝒟.Glued c → ℝ}
    (H : 𝒟.PullsBackTo c F fun _ _ => 0) : ∃ J : GluedPair c → ℝ, ∃ G : 𝒟.Glued c → ℝ,
      P1utLift (fun ζ η => F ζ η - (𝒟.jumpClass c J).1 ζ η) id G := by
  obtain ⟨g, hg⟩ := H
  simp only [sub_zero] at hg
  choose b b' hb using fun N : GluedPair c => exists_relAt (𝒟 := 𝒟) (pairPt_ne_zero N)
  let J : GluedPair c → ℝ := fun N => g (b N) - g (b' N)
  -- the jump of `g` is constant on the annulus
  have hjump : ∀ N p q, 𝒟.RelAt c (pairPt N) p q → g p - g q = J N := fun N p q hr => by
    have h1 := const_on_annulus (𝒟 := 𝒟) (c := c) (pairPt_ne_zero N)
      (v := fun p => g p - g (𝒟.trans c (pairPt N) p)) (fun p hp => by
        have hr := relAt_trans (pairPt_ne_zero N) hp.2
          ((mem_dom_iff (disk_subset_cdisk _ _ hp.2)).1 hp.1 (pairPt_ne_zero N))
        have ht : ContinuousAt (𝒟.trans c (pairPt N)) p := (contMDiffAt_trans hr).continuousAt
        filter_upwards [hg p hp.1, ht.eventually (hg _ hr.symm.mem_dom), eventually_relAt_trans hr]
          with q e1 e2 e3
        rw [← hr.proj_eq, ← e3.proj_eq] at e2
        linarith) ⟨hr.mem_dom, hr.2.1⟩ ⟨(hb N).mem_dom, (hb N).2.1⟩
    simp only [← hr.eq_trans, ← (hb N).eq_trans] at h1
    exact h1
  refine ⟨J, exact_of_invariant_primitive (u := fun p => g p - 𝒟.jumpFunction J p) ?_ fun p hp => ?_⟩
  · intro x p q hr
    obtain ⟨N, rfl | rfl⟩ := exists_pairPt hr.1
    · rw [jumpFunction_of_mem J N hr.2.1, jumpFunction_partner J N hr.2.2.1, ← hjump N p q hr]
      ring
    · have hr' := hr.symm
      rw [partner_partner] at hr'
      rw [jumpFunction_of_mem J N hr'.2.1, jumpFunction_partner J N hr.2.1, ← hjump N q p hr']
      ring
  · filter_upwards [hg p hp, jumpClass_proj J hp] with q h1 h2
    linarith

/-- The form with given jumps is related to `0`. -/
lemma pullsBackTo_jumpClass (J : GluedPair c → ℝ) :
    𝒟.PullsBackTo c (𝒟.jumpClass c J).1 fun _ _ => 0 :=
  ⟨𝒟.jumpFunction J, fun p hp => by
    filter_upwards [jumpClass_proj J hp] with q h1
    simp only [sub_zero]; exact h1⟩

/-- **The form with the jumps `J` is exact** if and only if `J_N = e(x) - e(x')`, `N = {x, x'}`, for a
locally constant function `e` on `S`. -/
theorem jumpClass_exact_iff (J : GluedPair c → ℝ) :
    (∃ G : 𝒟.Glued c → ℝ, P1utLift (𝒟.jumpClass c J).1 id G) ↔
      ∃ e : X.S → ℝ, IsLocallyConstant e ∧
        ∀ N : GluedPair c, e (pairPt N).1 - e (partner (pairPt N)).1 = J N := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨u, hu, hue⟩ := exists_extension (𝒟 := 𝒟) (c := c) (h := fun _ _ => 0)
      (fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl)
      (g := fun p => 𝒟.jumpFunction J p - G (𝒟.proj c p)) fun p hp => by
        filter_upwards [jumpClass_proj J hp,
          (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).1 (hG _)] with q h1 h2
        change G (𝒟.proj c q) - (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c q) =
          G (𝒟.proj c p) - (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c p) at h2
        linarith
    have huc : IsLocallyConstant u := (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      filter_upwards [hue p] with q h1; linarith
    refine ⟨u, huc, fun N => ?_⟩
    obtain ⟨p, q, hr⟩ := exists_relAt (𝒟 := 𝒟) (pairPt_ne_zero N)
    have e1 := huc.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (pairPt N))
      (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.1)
    have e2 := huc.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (partner (pairPt N)))
      (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.2.1)
    rw [e1, e2, hu p hr.mem_dom, hu q hr.symm.mem_dom, hr.proj_eq, jumpFunction_of_mem J N hr.2.1,
      jumpFunction_partner J N hr.2.2.1]
    ring
  · rintro ⟨e, he, hJ⟩
    refine exact_of_invariant_primitive (u := fun p => 𝒟.jumpFunction J p - e p) ?_ fun p hp => ?_
    · have key : ∀ N p q, 𝒟.RelAt c (pairPt N) p q →
          𝒟.jumpFunction J p - e p = 𝒟.jumpFunction J q - e q := fun N p q hr => by
        have e1 := he.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (pairPt N))
          (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.1)
        have e2 := he.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (partner (pairPt N)))
          (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.2.1)
        rw [jumpFunction_of_mem J N hr.2.1, jumpFunction_partner J N hr.2.2.1, ← hJ N, e1, e2]
        ring
      intro x p q hr
      obtain ⟨N, rfl | rfl⟩ := exists_pairPt hr.1
      · exact key N p q hr
      · have hr' := hr.symm
        rw [partner_partner] at hr'
        exact (key N q p hr').symm
    · filter_upwards [jumpClass_proj J hp, (IsLocallyConstant.iff_eventually_eq _).1 he p] with q h1 h2
      rw [h2]; linarith

end SmallDiskStructure

end GWMemoir.General
