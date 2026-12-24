import GWMemoir.General.GluedNecks

/-!
# Holomorphic charts of the glued surface, and its small disk structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 13–19.

The holomorphic charts of the glued surface `(S_a, k_a)` come from those of `(S, k)`, since the
projection `S° → S_a` is a holomorphic local diffeomorphism.

* **`pushChart φ`**: a chart `φ` of `S` whose domain lies in `S°` and contains no two identified
  points, as a chart of `S_a`; `pushChart_proj`, `pushChart_symm`; **`pushChart_hol`**: it is
  holomorphic for `k_a` if `φ` is holomorphic for `k`.
* **`annulusChart x`**: the coordinate `z` of the open neck at a glued nodal point `x`, a
  holomorphic chart with image `{|c_x| < |z| < 1}`, inverse to `neckMap`.
* **`remaining 𝒟 c`**: the small disk structure of the glued surface at the remaining nodal pairs
  `D_a`, given by the discs of the unglued nodal points: `S_a` with this structure can be glued
  again.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-- A chart that is holomorphic for `j` is holomorphic for `k` if `k = j` on its domain. -/
lemma holChart_withJ {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ)
    {k : AlmostComplexStructure E2 X.S} (hk : ∀ p ∈ φ.source, k.J p = X.j.J p) :
    P1soHolChart (withJ X k) φ where
  smooth := h.smooth
  smooth_symm := h.smooth_symm
  holo y hy v := by
    change X.areaMD φ y (k.J y v) = _
    rw [hk y hy]; exact h.holo y hy v

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}
  {k : AlmostComplexStructure E2 X.S} {x y : nodalPts X} {p q : X.S} {z : ℂ}

/-! ## 1. Charts of `S` as charts of `S_a` -/

section Push

variable (φ : OpenPartialHomeomorph X.S ℂ) (hd : φ.source ⊆ 𝒟.dom c)
  (hi : InjOn (𝒟.proj c) φ.source)

/-- **A chart of `S` as a chart of `S_a`.** -/
def pushChart : OpenPartialHomeomorph (𝒟.Glued c) ℂ :=
  (GluingRel.locOf (G := 𝒟.plumb c) φ.source φ.open_source hd hi).symm ≫ₕ φ

variable {φ}

lemma locOf_symm_proj (hp : p ∈ φ.source) :
    (GluingRel.locOf (G := 𝒟.plumb c) φ.source φ.open_source hd hi).symm (𝒟.proj c p) = p :=
  (GluingRel.locOf (G := 𝒟.plumb c) φ.source φ.open_source hd hi).left_inv hp

/-- The value of the chart at `[p]` is `φ p`. -/
@[simp] lemma pushChart_proj (hp : p ∈ φ.source) : pushChart φ hd hi (𝒟.proj c p) = φ p :=
  congrArg φ (locOf_symm_proj hd hi hp)

lemma pushChart_symm (z : ℂ) : (pushChart φ hd hi).symm z = 𝒟.proj c (φ.symm z) := rfl

lemma pushChart_target : (pushChart φ hd hi).target = φ.target := by
  rw [pushChart, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun z hz => φ.map_target hz

lemma pushChart_source : (pushChart φ hd hi).source = 𝒟.proj c '' φ.source := by
  rw [← OpenPartialHomeomorph.symm_image_target_eq_source, pushChart_target]
  ext ζ
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨φ.symm z, φ.map_target hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨φ p, φ.map_source hp, by rw [pushChart_symm, φ.left_inv hp]⟩

/-- **The pushed chart is holomorphic** for `k_a`. -/
theorem pushChart_hol (hk : 𝒟.AgreesOn k) (hφ : P1soHolChart (withJ X k) φ) :
    P1soHolChart (𝒟.glueC c k hk) (pushChart φ hd hi) where
  smooth := by
    intro ζ hζ
    rw [pushChart_source] at hζ
    obtain ⟨p, hp, rfl⟩ := hζ
    refine (GluingRel.contMDiffAt_iff_comp_proj (G := 𝒟.plumb c) (n := ⊤) (hd hp)).2 ?_
    refine ContMDiffAt.congr_of_eventuallyEq (hφ.smooth p hp) ?_
    filter_upwards [φ.open_source.mem_nhds hp] with q hq using pushChart_proj hd hi hq
  smooth_symm := by
    intro z hz
    rw [pushChart_target] at hz
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := hφ.smooth_symm z hz
    exact (GluingRel.contMDiffAt_proj (G := 𝒟.plumb c) (hd (φ.map_target hz))).comp z h3
  holo := by
    intro ζ hζ v
    rw [pushChart_source] at hζ
    obtain ⟨p, hp, rfl⟩ := hζ
    have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (pushChart φ hd hi) (𝒟.proj c p) := by
      refine (GluingRel.contMDiffAt_iff_comp_proj (G := 𝒟.plumb c) (n := ⊤) (hd hp)).2 ?_
      refine ContMDiffAt.congr_of_eventuallyEq (hφ.smooth p hp) ?_
      filter_upwards [φ.open_source.mem_nhds hp] with q hq using pushChart_proj hd hi hq
    have key : ∀ w, (𝒟.glueC c k hk).areaMD (pushChart φ hd hi) (𝒟.proj c p)
        ((𝒟.plumb c).dproj p w) = X.areaMD φ p w := fun w => by
      have a1 := mfderiv_comp p (hs.mdifferentiableAt (by simp))
        (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) (hd hp))
      have a2 : (pushChart φ hd hi ∘ 𝒟.proj c) =ᶠ[𝓝 p] φ := by
        filter_upwards [φ.open_source.mem_nhds hp] with q hq using pushChart_proj hd hi hq
      rw [a2.mfderiv_eq] at a1
      exact (congrArg (fun T : E2 →L[ℝ] ℂ => T w) a1).symm
    obtain ⟨w, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) (hd hp)).2 v
    change (𝒟.glueC c k hk).areaMD (pushChart φ hd hi) (𝒟.proj c p)
      ((gluedJ hk).J (𝒟.proj c p) ((𝒟.plumb c).dproj p w)) = _
    rw [← proj_holo hk (hd hp), key, key]
    exact hφ.holo p hp w

end Push

/-! ## 2. The coordinate of the open neck -/

section Annulus

variable (c x) in
/-- The open annulus `S° ∩ {|z_x| < 1}` with its coordinate `z_x`. -/
def annulusS (𝒟 : SmallDiskStructure X) : OpenPartialHomeomorph X.S ℂ :=
  (𝒟.chart x).restrOpen (𝒟.dom c ∩ 𝒟.disk x 1) (isOpen_dom.inter (isOpen_disk x 1))

lemma annulusS_source : (𝒟.annulusS c x).source = 𝒟.dom c ∩ 𝒟.disk x 1 := by
  rw [annulusS, OpenPartialHomeomorph.restrOpen_source]
  exact inter_eq_right.2 fun p hp => hp.2.1

lemma injOn_annulus : InjOn (𝒟.proj c) (𝒟.dom c ∩ 𝒟.disk x 1) := fun _ hp _ hq h =>
  lift_unique_in_disk (mem_lifts_proj hp.1) ⟨hq.1, h.symm⟩ (disk_subset_cdisk _ _ hp.2)
    (disk_subset_cdisk _ _ hq.2)

variable (𝒟 c x) in
/-- **The holomorphic coordinate `z` of the open neck** at the nodal point `x`. -/
def annulusChart : OpenPartialHomeomorph (𝒟.Glued c) ℂ :=
  pushChart (𝒟.annulusS c x) (by rw [annulusS_source]; exact inter_subset_left)
    (by rw [annulusS_source]; exact injOn_annulus)

lemma annulusChart_source :
    (𝒟.annulusChart c x).source = 𝒟.proj c '' (𝒟.dom c ∩ 𝒟.disk x 1) := by
  rw [annulusChart, pushChart_source, annulusS_source]

lemma annulusChart_proj (hp : p ∈ 𝒟.dom c) (hx : p ∈ 𝒟.disk x 1) :
    𝒟.annulusChart c x (𝒟.proj c p) = 𝒟.chart x p :=
  pushChart_proj _ _ (by rw [annulusS_source]; exact ⟨hp, hx⟩)

/-- The image of the coordinate of a glued neck is `{|c_x| < |z| < 1}`. -/
lemma annulusChart_target (h0 : c.at' x ≠ 0) :
    (𝒟.annulusChart c x).target = {z | ‖c.at' x‖ < ‖z‖ ∧ ‖z‖ < 1} := by
  rw [annulusChart, pushChart_target, ← OpenPartialHomeomorph.image_source_eq_target,
    annulusS_source]
  ext z
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨(mem_dom_iff (disk_subset_cdisk _ _ h2)).1 h1 h0, h2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨𝒟.pt x z, ⟨pt_mem_dom h1 h2.le, pt_mem_disk h2.le h2⟩, chart_pt h2.le⟩

/-- The coordinate is inverse to `neckMap`. -/
lemma annulusChart_neckMap (h1 : ‖c.at' x‖ < ‖z‖) (h2 : ‖z‖ < 1) :
    𝒟.annulusChart c x (𝒟.neckMap c x z) = z := by
  rw [neckMap_of_lt h1, annulusChart_proj (pt_mem_dom h1 h2.le) (pt_mem_disk h2.le h2),
    chart_pt h2.le]

theorem annulusChart_hol (hk : 𝒟.AgreesOn k) :
    P1soHolChart (𝒟.glueC c k hk) (𝒟.annulusChart c x) := by
  refine pushChart_hol _ _ hk (holChart_withJ (P1soHolChart_restrOpen (𝒟.hol x) _) fun p hp => ?_)
  have hp' : p ∈ (𝒟.annulusS c x).source := hp
  rw [annulusS_source] at hp'
  exact hk x p (disk_subset_cdisk _ _ hp'.2)

end Annulus

/-! ## 3. The small disk structure at the remaining nodal pairs -/

section Remaining

variable (𝒟) in
/-- The complement of the other closed discs, an open set which contains `D_x`. -/
def away (x : nodalPts X) : Set X.S := ⋂ y : {y // y ≠ x}, (𝒟.cdisk y.1 1)ᶜ

lemma isOpen_away (x : nodalPts X) : IsOpen (𝒟.away x) :=
  isOpen_iInter_of_finite fun y => (isClosed_cdisk y.1 le_rfl).isOpen_compl

lemma cdisk_subset_away (x : nodalPts X) : 𝒟.cdisk x 1 ⊆ 𝒟.away x := fun _ hp =>
  mem_iInter.2 fun y hy => y.2 (eq_of_mem hy hp)

/-- A point of `S° \ ⋃_{y ≠ x} D_y`, for an unglued `x`, is not identified with another point. -/
lemma away_spec (h0 : c.at' x = 0) (hp : p ∈ 𝒟.away x) :
    p ∈ 𝒟.dom c ∧ ∀ y q, ¬ 𝒟.RelAt c y p q := by
  have key : ∀ y, c.at' y ≠ 0 → p ∉ 𝒟.cdisk y 1 := fun y hy h =>
    mem_iInter.1 hp ⟨y, fun h' => hy (h' ▸ h0)⟩ h
  exact ⟨fun y hy h => key y hy (cdisk_mono (c.norm_lt y).le h),
    fun y q h => key y h.1 (disk_subset_cdisk _ _ h.2.1)⟩

lemma injOn_away (h0 : c.at' x = 0) : InjOn (𝒟.proj c) (𝒟.away x) := fun p hp q hq h =>
  ((proj_eq_iff (p := p) (away_spec h0 hp).1 (away_spec h0 hq).1).1 h).resolve_right
    fun ⟨y, h⟩ => (away_spec h0 hp).2 y q h

variable (𝒟) in
/-- The coordinate at `x` on the complement of the other discs. -/
def awayChart (x : nodalPts X) : OpenPartialHomeomorph X.S ℂ :=
  (𝒟.chart x).restrOpen (𝒟.away x) (isOpen_away x)

lemma awayChart_source (x : nodalPts X) :
    (𝒟.awayChart x).source = (𝒟.chart x).source ∩ 𝒟.away x :=
  OpenPartialHomeomorph.restrOpen_source _ _ _

variable (hk : 𝒟.AgreesOn k)

/-- The unglued nodal point of `S` below a nodal point of `S_a`. -/
def unglued (ξ : nodalPts (𝒟.glueC c k hk)) : nodalPts X :=
  ((mem_nodalPts_glueC hk).1 ξ.2).choose

lemma unglued_at (ξ : nodalPts (𝒟.glueC c k hk)) : c.at' (unglued hk ξ) = 0 :=
  ((mem_nodalPts_glueC hk).1 ξ.2).choose_spec.1

lemma proj_unglued (ξ : nodalPts (𝒟.glueC c k hk)) : 𝒟.proj c (unglued hk ξ).1 = ξ.1 :=
  ((mem_nodalPts_glueC hk).1 ξ.2).choose_spec.2

lemma unglued_injective : Injective (unglued (𝒟 := 𝒟) (c := c) hk) := fun ξ ξ' h =>
  Subtype.ext ((proj_unglued hk ξ).symm.trans ((congrArg (fun x => 𝒟.proj c x.1) h).trans
    (proj_unglued hk ξ')))

/-- The coordinate of `S_a` at an unglued nodal point `x`. -/
def ungluedChart (h0 : c.at' x = 0) : OpenPartialHomeomorph (𝒟.Glued c) ℂ :=
  pushChart (𝒟.awayChart x)
    (by rw [awayChart_source]; exact fun p hp => (away_spec h0 hp.2).1)
    (by rw [awayChart_source]; exact (injOn_away h0).mono inter_subset_right)

lemma ungluedChart_symm_image (h0 : c.at' x = 0) :
    (ungluedChart (𝒟 := 𝒟) h0).symm '' closedBall 0 1 = 𝒟.proj c '' 𝒟.cdisk x 1 := by
  rw [cdisk_eq_image le_rfl, image_image]; rfl

variable (c) in
/-- **The small disk structure of the glued surface** at the remaining nodal pairs `D_a`: the discs
`D_x` of the unglued nodal points.  The almost complex structure `k` is assumed to agree with `j`
on the domains of the coordinates. -/
def remaining (hk' : ∀ x, ∀ p ∈ (𝒟.chart x).source, k.J p = X.j.J p) :
    SmallDiskStructure (𝒟.glueC c k hk) where
  chart ξ := ungluedChart (𝒟 := 𝒟) (unglued_at hk ξ)
  hol ξ := pushChart_hol _ _ hk (holChart_withJ (P1soHolChart_restrOpen (𝒟.hol _) _)
    fun p hp => hk' _ p hp.1)
  mem ξ := by
    rw [ungluedChart, pushChart_source, awayChart_source]
    exact ⟨(unglued hk ξ).1, ⟨𝒟.mem _, cdisk_subset_away _ (self_mem_cdisk _ zero_le_one)⟩,
      proj_unglued hk ξ⟩
  zero ξ := by
    have h := pushChart_proj (𝒟 := 𝒟) (c := c) (φ := 𝒟.awayChart (unglued hk ξ))
      (by rw [awayChart_source]; exact fun p hp => (away_spec (unglued_at hk ξ) hp.2).1)
      (by rw [awayChart_source]; exact (injOn_away (unglued_at hk ξ)).mono inter_subset_right)
      (p := (unglued hk ξ).1) (by
        rw [awayChart_source]
        exact ⟨𝒟.mem _, cdisk_subset_away _ (self_mem_cdisk _ zero_le_one)⟩)
    rw [proj_unglued hk ξ] at h
    exact h.trans (𝒟.zero _)
  target ξ z hz := by
    rw [ungluedChart, pushChart_target]
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    exact ⟨𝒟.target _ hz, cdisk_subset_away _ (pt_mem_cdisk hz' hz')⟩
  disjoint ξ ξ' h := by
    rw [ungluedChart_symm_image, ungluedChart_symm_image, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have h1 := away_spec (unglued_at hk ξ) (cdisk_subset_away _ hp)
    have h2 := away_spec (unglued_at hk ξ') (cdisk_subset_away _ hq)
    have h3 : q = p := ((proj_eq_iff h2.1 h1.1).1 hqp).resolve_right fun ⟨y, h⟩ => h2.2 y p h
    exact h (unglued_injective hk (eq_of_mem hp (h3 ▸ hq)))
  marked ξ i := by
    rw [ungluedChart_symm_image]
    rintro ⟨p, hp, hpi⟩
    have h1 := away_spec (unglued_at hk ξ) (cdisk_subset_away _ hp)
    have h3 : p = X.marked i := ((proj_eq_iff h1.1 (marked_mem_dom i)).1 hpi).resolve_right
      fun ⟨y, h⟩ => h1.2 y _ h
    exact marked_not_mem _ i (h3 ▸ hp)

/-- The disc of `S_a` at a remaining nodal point is the image of the disc of `S`. -/
lemma remaining_cdisk (hk' : ∀ x, ∀ p ∈ (𝒟.chart x).source, k.J p = X.j.J p)
    (ξ : nodalPts (𝒟.glueC c k hk)) :
    (remaining c hk hk').cdisk ξ 1 = 𝒟.proj c '' 𝒟.cdisk (unglued hk ξ) 1 := by
  rw [cdisk_eq_image le_rfl]; exact ungluedChart_symm_image (unglued_at hk ξ)

end Remaining

end SmallDiskStructure

end GWMemoir.General
