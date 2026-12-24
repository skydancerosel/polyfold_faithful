import GWMemoir.General.GluedArea
import GWMemoir.P1UnT4

/-!
# Closed `1`-forms on a simply connected component of the glued surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surface) and
Definition 1.5 (the stability condition); used for the stability of the glued stable maps of
Definition 3.9.

A closed real `1`-form on a surface is given by its local primitives `h_p` (`GWMemoir.P1utCo`).  Let `h`
be such data on `S`, locally constant on the discs of the glued nodal points, and let `J_x` be
numbers with `J_y = -J_x` for the nodal pairs.  On the glued surface `S_a` there is the closed form
which is `h` on the core and which has the integral `±J_x` across the neck at `x`.  If the component
of `ζ` in `S_a` is simply connected, this form has a primitive there.

* `exists_primitive_of_simplyConnected`: closed `1`-forms on simply connected spaces are exact.
* `SmallDiskStructure.neckPrim`: the local primitives on `S°`; `neckPrim_compare`: they fit together.
* `SmallDiskStructure.exists_gluedPrim`: the primitive on the component of the glued surface.
* **`SmallDiskStructure.exists_primitive_with_jumps`**: read on `S`, it is a primitive of `h` with the
  jumps `J_x` at the glued nodal pairs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-- **Closed `1`-forms on a simply connected space are exact.** -/
theorem exists_primitive_of_simplyConnected {C : Type*} [TopologicalSpace C]
    [SimplyConnectedSpace C] [LocallyPathConnectedSpace C] {F : C → C → ℝ} (h : P1utCo F) :
    ∃ G : C → ℝ, P1utLift F id G := by
  obtain ⟨x⟩ : Nonempty C := inferInstance
  refine p1ut_primitive h x fun q => ?_
  have h1 : FundamentalGroup.toPath q = Path.Homotopic.Quotient.refl x := Subsingleton.elim _ _
  change p1utInc h (FundamentalGroup.toPath q) = 0
  rw [h1, p1ut_inc_refl]

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {x y : nodalPts X} {p q : X.S}
  {h : X.S → X.S → ℝ} {J : nodalPts X → ℝ} {β : ℝ → ℝ}

open Classical in
/-- The local primitives on `S°`: `h_p`, and `-w_x J_x` for `p` in the disc of a glued point `x`. -/
def neckPrim (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) (β : ℝ → ℝ) (h : X.S → X.S → ℝ)
    (J : nodalPts X → ℝ) (p q : X.S) : ℝ :=
  if H : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 then
    -weight β (c.at' H.choose) (𝒟.chart H.choose q) * J H.choose else h p q

lemma neckPrim_of_mem (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) (q : X.S) :
    𝒟.neckPrim c β h J p q = -weight β (c.at' x) (𝒟.chart x q) * J x := by
  have H : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 := ⟨x, h0, hp⟩
  have hx : H.choose = x := eq_of_mem (disk_subset_cdisk _ _ H.choose_spec.2)
    (disk_subset_cdisk _ _ hp)
  rw [neckPrim, dif_pos H, hx]

lemma neckPrim_of_notMem (hp : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) (q : X.S) :
    𝒟.neckPrim c β h J p q = h p q := dif_neg fun ⟨x, h0, hx⟩ => hp x h0 hx

/-- The lift near `q'` of a point `[r]` near `[q'] = [q]`. -/
lemma eventually_lift {q' : X.S} (hq : q ∈ 𝒟.dom c) (hq' : q' ∈ 𝒟.dom c)
    (e : 𝒟.proj c q = 𝒟.proj c q') :
    (q = q' ∧ ∀ᶠ r in 𝓝 q, (GluingRel.loc (G := 𝒟.plumb c) hq').symm (𝒟.proj c r) = r) ∨
      ∃ x, 𝒟.RelAt c x q q' ∧ ∀ᶠ r in 𝓝 q,
        (GluingRel.loc (G := 𝒟.plumb c) hq').symm (𝒟.proj c r) = 𝒟.trans c x r := by
  rcases (proj_eq_iff hq hq').1 e with rfl | ⟨x, hx⟩
  · refine Or.inl ⟨rfl, ?_⟩
    filter_upwards [(GluingRel.loc (G := 𝒟.plumb c) hq').open_source.mem_nhds
      (GluingRel.mem_loc_source hq')] with r hr
      using (GluingRel.loc (G := 𝒟.plumb c) hq').left_inv hr
  · refine Or.inr ⟨x, hx, ?_⟩
    have ht : ContinuousAt (𝒟.trans c x) q := (contMDiffAt_trans hx).continuousAt
    filter_upwards [eventually_relAt_trans hx, ht.preimage_mem_nhds
      ((GluingRel.loc (G := 𝒟.plumb c) hq').open_source.mem_nhds
        (by rw [← hx.eq_trans]; exact GluingRel.mem_loc_source hq'))] with r h1 h2
    rw [h1.proj_eq]
    exact (GluingRel.loc (G := 𝒟.plumb c) hq').left_inv h2

/-- A disc whose centre lies in the part of `ζ` is contained in it. -/
lemma cdisk_subset_part (ζ : 𝒟.Glued c) (hx : x.1 ∈ 𝒟.part c ζ) :
    𝒟.cdisk x 1 ⊆ 𝒟.part c ζ :=
  (isPreconnected_cdisk x).subset_isClopen (isClopen_part ζ)
    ⟨x.1, self_mem_cdisk x zero_le_one, hx⟩

lemma mem_part_of_relAt {ζ : 𝒟.Glued c} (h1 : 𝒟.RelAt c x p q) (hp : p ∈ 𝒟.part c ζ) :
    q ∈ 𝒟.part c ζ :=
  (mem_part_iff h1.symm.mem_dom).2 (by rw [← h1.proj_eq]; exact (mem_part_iff h1.mem_dom).1 hp)

section Compare

variable (hβ : IsCutoff β) (hc : LongNecks c) (hh : P1utCo h)
  (hd : ∀ x, c.at' x ≠ 0 → ∀ p ∈ 𝒟.cdisk x 1, ∀ᶠ q in 𝓝 p, h p q = h p p)
  (hJ : ∀ x, J (partner x) = -J x)

include hβ hc hh hd hJ

/-- **The local primitives on `S°` fit together** on the glued surface. -/
lemma neckPrim_compare (p : X.S) (hp : p ∈ 𝒟.dom c) : ∀ᶠ q in 𝓝 p, ∀ q' (hq' : q' ∈ 𝒟.dom c),
    𝒟.proj c q = 𝒟.proj c q' → ∀ᶠ r in 𝓝 q, 𝒟.neckPrim c β h J p r -
      𝒟.neckPrim c β h J q' ((GluingRel.loc (G := 𝒟.plumb c) hq').symm (𝒟.proj c r)) =
        𝒟.neckPrim c β h J p q - 𝒟.neckPrim c β h J q' q' := by
  have hw : ∀ {x r r'}, 𝒟.RelAt c x r r' → weight β (c.at' x) (𝒟.chart (partner x) r') =
      1 - weight β (c.at' x) (𝒟.chart x r) := fun h1 => weight_partner hβ h1.1 h1.2.2.2
  by_cases H : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := H
    filter_upwards [(isOpen_disk x 1).mem_nhds hx, isOpen_dom.mem_nhds hp] with q hqx hqd q' hq' e
    simp only [neckPrim_of_mem h0 hx]
    rcases eventually_lift hqd hq' e with ⟨rfl, h1⟩ | ⟨y, hy, h1⟩
    · filter_upwards [h1] with r hr
      rw [hr, neckPrim_of_mem h0 hqx, neckPrim_of_mem h0 hqx]; ring
    · obtain rfl : y = x := eq_of_mem (disk_subset_cdisk _ _ hy.2.1) (disk_subset_cdisk _ _ hqx)
      have h0' : c.at' (partner y) ≠ 0 := by rwa [c.at_partner]
      filter_upwards [h1, eventually_relAt_trans hy] with r hr hr'
      rw [hr, neckPrim_of_mem h0' hy.2.2.1, neckPrim_of_mem h0' hy.2.2.1, c.at_partner, hw hr',
        hw hy, hJ]
      ring
  · have H' : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1 := fun x h0 hx => H ⟨x, h0, hx⟩
    have hconst : ∀ᶠ q in 𝓝 p, ∀ x, c.at' x ≠ 0 → q ∈ 𝒟.disk x 1 →
        (∀ᶠ r in 𝓝 q, h p r = h p q) ∧ ∀ᶠ r in 𝓝 q, weight β (c.at' x) (𝒟.chart x r) = 1 := by
      filter_upwards [hh p, eventually_eventually_nhds.2 (eventually_radius_le hc H')]
        with q h1 h2 x h0 hx
      refine ⟨?_, ?_⟩
      · filter_upwards [h1, hd x h0 q (disk_subset_cdisk _ _ hx)] with r e1 e2
        linear_combination e1 + e2
      · filter_upwards [h2, (isOpen_disk x 1).mem_nhds hx] with r e1 e2
        exact weight_eq_one hβ (e1 x h0 e2)
    filter_upwards [hconst, hh p, isOpen_dom.mem_nhds hp] with q h1 h2 hqd q' hq' e
    simp only [neckPrim_of_notMem H']
    rcases eventually_lift hqd hq' e with ⟨rfl, h3⟩ | ⟨x, hx, h3⟩
    · by_cases K : ∃ x, c.at' x ≠ 0 ∧ q ∈ 𝒟.disk x 1
      · obtain ⟨x, h0, hx⟩ := K
        obtain ⟨h4, h5⟩ := h1 x h0 hx
        have h6 := h5.self_of_nhds
        filter_upwards [h3, h4, h5] with r e1 e2 e3
        rw [e1, neckPrim_of_mem h0 hx, neckPrim_of_mem h0 hx, e2, e3, h6]
      · have K' : ∀ x, c.at' x ≠ 0 → q ∉ 𝒟.disk x 1 := fun x h0 hx => K ⟨x, h0, hx⟩
        filter_upwards [h3, h2] with r e1 e2
        rw [e1, neckPrim_of_notMem K', neckPrim_of_notMem K', e2]
    · obtain ⟨h4, h5⟩ := h1 x hx.1 hx.2.1
      have h0' : c.at' (partner x) ≠ 0 := by rw [c.at_partner]; exact hx.1
      have h6 := h5.self_of_nhds
      filter_upwards [h3, h4, h5, eventually_relAt_trans hx] with r e1 e2 e3 e4
      rw [e1, neckPrim_of_mem h0' hx.2.2.1, neckPrim_of_mem h0' hx.2.2.1, c.at_partner, hw e4,
        hw hx, e2, e3, h6]

/-- **The primitive on a simply connected component** of the glued surface, extended by `0`. -/
theorem exists_gluedPrim (ζ : 𝒟.Glued c) [SimplyConnectedSpace (connectedComponent ζ)] :
    ∃ g : 𝒟.Glued c → ℝ, ∀ p ∈ 𝒟.dom c, 𝒟.proj c p ∈ connectedComponent ζ →
      ∀ᶠ r in 𝓝 p, g (𝒟.proj c r) - 𝒟.neckPrim c β h J p r =
        g (𝒟.proj c p) - 𝒟.neckPrim c β h J p p := by
  classical
  let G := 𝒟.plumb c
  let F : G.Space → G.Space → ℝ := fun z w =>
    𝒟.neckPrim c β h J (G.rep z) ((GluingRel.loc (G := G) (GluingRel.rep_mem z)).symm w)
  have hself : ∀ z, F z z = 𝒟.neckPrim c β h J (G.rep z) (G.rep z) := fun z => by
    have h1 := GluingRel.loc_symm_proj (G := G) (GluingRel.rep_mem z)
    rw [GluingRel.proj_rep] at h1
    exact congrArg (𝒟.neckPrim c β h J (G.rep z)) h1
  have hF : P1utCo F := by
    intro z₀
    have hp := GluingRel.rep_mem (G := G) z₀
    have hs : ContinuousAt (GluingRel.loc (G := G) hp).symm z₀ := by
      have := (GluingRel.contMDiffAt_loc_symm (G := G) hp).continuousAt
      rwa [GluingRel.proj_rep] at this
    have hs0 : (GluingRel.loc (G := G) hp).symm z₀ = G.rep z₀ := by
      have := GluingRel.loc_symm_proj (G := G) hp
      rwa [GluingRel.proj_rep] at this
    have ht : z₀ ∈ (GluingRel.loc (G := G) hp).target := by
      have := GluingRel.mem_loc_target (G := G) hp
      rwa [GluingRel.proj_rep] at this
    have h1 := neckPrim_compare (𝒟 := 𝒟) hβ hc hh hd hJ (G.rep z₀) hp
    rw [← hs0] at h1
    filter_upwards [hs.eventually h1, (GluingRel.loc (G := G) hp).open_target.mem_nhds ht]
      with z hz hzt
    have h2 := hz (G.rep z) (GluingRel.rep_mem z)
      ((GluingRel.proj_loc_symm hp hzt).trans (GluingRel.proj_rep z).symm)
    rw [hs0] at h2
    have hs' : ContinuousAt (GluingRel.loc (G := G) hp).symm z :=
      (GluingRel.loc (G := G) hp).continuousAt_symm hzt
    filter_upwards [hs'.eventually h2, (GluingRel.loc (G := G) hp).open_target.mem_nhds hzt]
      with w hw hwt
    have e1 : 𝒟.proj c ((GluingRel.loc (G := G) hp).symm w) = w :=
      GluingRel.proj_loc_symm hp hwt
    rw [e1] at hw
    rw [hself z]
    exact hw
  let F' : connectedComponent ζ → connectedComponent ζ → ℝ := fun a b => F a.1 b.1
  have hF' : P1utCo F' := fun a => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hF a.1)] with b hb
    exact continuous_subtype_val.continuousAt.eventually hb
  have hopen : IsOpen (connectedComponent ζ) :=
    (isClopen_component (X := 𝒟.glueC c X.j 𝒟.agreesOn_j) ζ).isOpen
  have : LocallyPathConnectedSpace G.Space := ChartedSpace.locallyPathConnectedSpace E2 G.Space
  have : LocallyPathConnectedSpace (connectedComponent ζ) :=
    hopen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨g, hg⟩ := exists_primitive_of_simplyConnected hF'
  refine ⟨fun z => if hz : z ∈ connectedComponent ζ then g ⟨z, hz⟩ else 0, fun p hp hpC => ?_⟩
  have h1 := hg ⟨𝒟.proj c p, hpC⟩
  have h2 : ∀ᶠ z in 𝓝 (𝒟.proj c p), ∀ hz : z ∈ connectedComponent ζ,
      g ⟨z, hz⟩ - F (𝒟.proj c p) z = g ⟨𝒟.proj c p, hpC⟩ - F (𝒟.proj c p) (𝒟.proj c p) := by
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1] with z hz hzC using hz ⟨z, hzC⟩ rfl
  have hpc : ContinuousAt (𝒟.proj c) p := GluingRel.continuousAt_proj (G := G) hp
  have h3 := (neckPrim_compare (𝒟 := 𝒟) hβ hc hh hd hJ p hp).self_of_nhds (G.rep (𝒟.proj c p))
    (GluingRel.rep_mem (G := G) _) (GluingRel.proj_rep (G := G) _).symm
  filter_upwards [hpc.eventually h2, hpc.preimage_mem_nhds (hopen.mem_nhds hpC), h3]
    with r e1 e2 e3
  have e2' : 𝒟.proj c r ∈ connectedComponent ζ := e2
  rw [dif_pos e2', dif_pos hpC]
  have e4 := e1 e2'
  rw [hself] at e4
  have e5 : F (𝒟.proj c p) (𝒟.proj c r) = 𝒟.neckPrim c β h J (G.rep (𝒟.proj c p))
    ((GluingRel.loc (G := G) (GluingRel.rep_mem (𝒟.proj c p))).symm (𝒟.proj c r)) := rfl
  rw [e5] at e4
  linear_combination e4 - e3

/-- **The primitive read on `S`**: if the component of `ζ` in `S_a` is simply connected, there is a
function `G` on `S` which on the part of `ζ` is a primitive of `h`, with the jump `J_x` at the glued
nodal pairs. -/
theorem exists_primitive_with_jumps (ζ : 𝒟.Glued c) [SimplyConnectedSpace (connectedComponent ζ)] :
    ∃ G : X.S → ℝ, (∀ p ∈ 𝒟.part c ζ, ∀ᶠ q in 𝓝 p, G q - h p q = G p - h p p) ∧
      ∀ x : nodalPts X, c.at' x ≠ 0 → x.1 ∈ 𝒟.part c ζ → G (partner x).1 - G x.1 = J x := by
  classical
  obtain ⟨g, hg⟩ := exists_gluedPrim (𝒟 := 𝒟) hβ hc hh hd hJ ζ
  choose b b' hb using fun x : {x : nodalPts X // c.at' x ≠ 0} => exists_relAt (𝒟 := 𝒟) x.2
  -- the value on the disc of a glued nodal point
  set g₀ : nodalPts X → X.S → ℝ := fun x p =>
    g (𝒟.proj c p) + weight β (c.at' x) (𝒟.chart x p) * J x - J x with hg₀
  have hloc : ∀ x, c.at' x ≠ 0 → x.1 ∈ 𝒟.part c ζ → ∀ p ∈ 𝒟.dom c ∩ 𝒟.disk x 1,
      ∀ᶠ r in 𝓝 p, g₀ x r = g₀ x p := by
    intro x h0 hx p hp
    have hpW := cdisk_subset_part ζ hx (disk_subset_cdisk _ _ hp.2)
    filter_upwards [hg p hp.1 ((mem_part_iff hp.1).1 hpW)] with r hr
    rw [neckPrim_of_mem h0 hp.2, neckPrim_of_mem h0 hp.2] at hr
    simp only [hg₀]; linear_combination hr
  have hconst : ∀ (x : {x : nodalPts X // c.at' x ≠ 0}), x.1.1 ∈ 𝒟.part c ζ →
      ∀ p ∈ 𝒟.dom c ∩ 𝒟.disk x.1 1, g₀ x.1 p = g₀ x.1 (b x) := by
    intro x hx p hp
    have hpre := isPreconnected_dom_inter (𝒟 := 𝒟) (c := c) x.2
    have := isPreconnected_iff_preconnectedSpace.1 hpre
    have hl : IsLocallyConstant fun t : ↥(𝒟.dom c ∩ 𝒟.disk x.1 1) => g₀ x.1 t.1 :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
        continuous_subtype_val.continuousAt.eventually (hloc x.1 x.2 hx t.1 t.2)
    exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨p, hp⟩)
      (mem_univ ⟨b x, (hb x).mem_dom, (hb x).2.1⟩)
  set G : X.S → ℝ := fun p => if H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 then
    g₀ H.choose.1 (b H.choose) else g (𝒟.proj c p) with hG
  have hG1 : ∀ (x : {x : nodalPts X // c.at' x ≠ 0}) (p), p ∈ 𝒟.disk x.1 1 →
      G p = g₀ x.1 (b x) := by
    intro x p hp
    have H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1 := ⟨x, hp⟩
    have hx : H.choose = x := Subtype.ext
      (eq_of_mem (disk_subset_cdisk _ _ H.choose_spec) (disk_subset_cdisk _ _ hp))
    simp only [hG, dif_pos H, hx]
  refine ⟨G, fun p hp => ?_, fun x h0 hx => ?_⟩
  · by_cases H : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, p ∈ 𝒟.disk x.1 1
    · obtain ⟨x, hx⟩ := H
      filter_upwards [(isOpen_disk x.1 1).mem_nhds hx, hd x.1 x.2 p (disk_subset_cdisk _ _ hx)]
        with q h1 h2
      rw [hG1 x q h1, hG1 x p hx, h2]
    · have H' : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1 := fun x h0 hx => H ⟨⟨x, h0⟩, hx⟩
      have hpd : p ∈ 𝒟.dom c := fun x h0 hx => H' x h0 (cdisk_subset_disk (c.norm_lt x) hx)
      have hGe : ∀ᶠ q in 𝓝 p, G q = g (𝒟.proj c q) := by
        filter_upwards [isOpen_dom.mem_nhds hpd, eventually_radius_le hc H',
          (isClopen_part ζ).isOpen.mem_nhds hp] with q h1 h2 h3
        by_cases K : ∃ x : {x : nodalPts X // c.at' x ≠ 0}, q ∈ 𝒟.disk x.1 1
        · obtain ⟨x, hx⟩ := K
          have hxW : x.1.1 ∈ 𝒟.part c ζ :=
            (isPreconnected_cdisk x.1).subset_isClopen (isClopen_part ζ)
              ⟨q, disk_subset_cdisk _ _ hx, h3⟩ (self_mem_cdisk x.1 zero_le_one)
          rw [hG1 x q hx, ← hconst x hxW q ⟨h1, hx⟩]
          simp only [hg₀]
          rw [weight_eq_one hβ (h2 x.1 x.2 hx)]; ring
        · simp only [hG, dif_neg K]
      have h4 := hg p hpd ((mem_part_iff hpd).1 hp)
      rw [neckPrim_of_notMem H'] at h4
      filter_upwards [hGe, h4] with q h1 h2
      rw [neckPrim_of_notMem H'] at h2
      rw [h1, hGe.self_of_nhds, h2]
  · have h0' : c.at' (partner x) ≠ 0 := by rwa [c.at_partner]
    have hr := hb ⟨x, h0⟩
    have hbW := cdisk_subset_part ζ hx (disk_subset_cdisk _ _ hr.2.1)
    have hb'W := mem_part_of_relAt hr hbW
    have hyW : (partner x).1 ∈ 𝒟.part c ζ :=
      (isPreconnected_cdisk (partner x)).subset_isClopen (isClopen_part ζ)
        ⟨_, disk_subset_cdisk _ _ hr.2.2.1, hb'W⟩ (self_mem_cdisk _ zero_le_one)
    rw [hG1 ⟨x, h0⟩ _ (self_mem_disk x one_pos),
      hG1 ⟨partner x, h0'⟩ _ (self_mem_disk _ one_pos),
      ← hconst ⟨partner x, h0'⟩ hyW _ ⟨hr.symm.mem_dom, hr.2.2.1⟩]
    simp only [hg₀]
    rw [c.at_partner, weight_partner hβ h0 hr.2.2.2, ← hr.proj_eq, hJ]
    ring

end Compare

end SmallDiskStructure

end GWMemoir.General
