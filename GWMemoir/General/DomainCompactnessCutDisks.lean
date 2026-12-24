import GWMemoir.General.DomainCompactnessCutSurface
import GWMemoir.General.BubbleTreeShrink
import GWMemoir.General.BubbleTreeAttach

/-!
# The small disk structure of a surface cut along annuli

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* `NeckSystem.outerChart`, `NeckSystem.innerChart`: holomorphic charts of the new surface.
* **`NeckSystem.cutDisks`**: the small disk structure of the new surface: the old discs, and the discs
  `{|w| ≤ 1/2}` with the coordinate `2 w` at the new nodal points.
* `NeckSystem.cutJ_agrees`: the structures `cutJ κ` are equal to that of the new surface on these discs.
* **`NeckSystem.tendsto_cutJ`**: `κ_n → j` implies `cutJ κ_n → cutJ j`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m n : ℕ} {Y : NodalSurface m} {𝔑 : NeckSystem Y n}

namespace NeckSystem

variable {i i' : NeckEnd n} {w w' : ℂ} {e : Fin n} {p q : Y.S}

/-! ## 1. The charts -/

section Charts

variable {φ : OpenPartialHomeomorph Y.S ℂ}

private lemma outer_dom (h : φ.source ⊆ 𝔑.core) :
    (chartInl φ : OpenPartialHomeomorph (Y.S ⊕ S2) ℂ).source ⊆ 𝔑.capData.glue.dom := by
  rintro _ ⟨p, hp, rfl⟩; exact inl_mem_dom.2 (h hp)

private lemma outer_injOn (h : φ.source ⊆ 𝔑.core) :
    InjOn 𝔑.capData.glue.proj (chartInl φ : OpenPartialHomeomorph (Y.S ⊕ S2) ℂ).source := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  exact congrArg _ (outer_inj (h hp) (h hq) hpq)

/-- A chart of `S` off the circles as a chart of the new surface. -/
def outerChart (φ : OpenPartialHomeomorph Y.S ℂ) (h : φ.source ⊆ 𝔑.core) :
    OpenPartialHomeomorph 𝔑.CutSpace ℂ := GluingRel.pushC (chartInl φ) (outer_dom h) (outer_injOn h)

lemma outerChart_outer (h : φ.source ⊆ 𝔑.core) (hp : p ∈ φ.source) :
    outerChart φ h (𝔑.outer p) = φ p :=
  (GluingRel.pushC_proj _ _ (mem_image_of_mem _ hp)).trans (chartInl_apply p)

lemma outerChart_symm (h : φ.source ⊆ 𝔑.core) (z : ℂ) :
    (outerChart φ h).symm z = 𝔑.outer (φ.symm z) := rfl

lemma outerChart_target (h : φ.source ⊆ 𝔑.core) : (outerChart φ h).target = φ.target :=
  GluingRel.pushC_target _ _

lemma outer_mem_source (h : φ.source ⊆ 𝔑.core) (hp : p ∈ φ.source) :
    𝔑.outer p ∈ (outerChart φ h).source := by
  rw [outerChart, GluingRel.pushC_source]; exact mem_image_of_mem _ (mem_image_of_mem _ hp)

lemma holChart_outerChart (h : φ.source ⊆ 𝔑.core) {κ : AlmostComplexStructure E2 Y.S}
    (hκ : 𝔑.AgreesOn κ) (hφ : HolChart κ φ) : HolChart (cutJ hκ) (outerChart φ h) :=
  GluingRel.holChart_pushC _ _ (invariant_sum hκ) (holChart_chartInl hφ)

private lemma inner_dom (i : NeckEnd n) :
    (chartInr (capChart i) : OpenPartialHomeomorph (Y.S ⊕ S2) ℂ).source ⊆ 𝔑.capData.glue.dom := by
  rintro _ ⟨p, hp, rfl⟩; exact inr_mem_dom hp

private lemma inner_injOn (i : NeckEnd n) :
    InjOn 𝔑.capData.glue.proj (chartInr (capChart i) : OpenPartialHomeomorph (Y.S ⊕ S2) ℂ).source := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  rw [capChart_source] at hp hq
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨w', hw', rfl⟩ := hq
  rw [(inner_inj (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hw') hpq).2]

variable (𝔑) in
/-- The coordinate `w` of the disc number `i` as a chart of the new surface. -/
def innerChart (i : NeckEnd n) : OpenPartialHomeomorph 𝔑.CutSpace ℂ :=
  GluingRel.pushC (chartInr (capChart i)) (inner_dom i) (inner_injOn i)

lemma innerChart_inner (hw : ‖w‖ < 1) : 𝔑.innerChart i (𝔑.inner i w) = w :=
  (GluingRel.pushC_proj _ _ (mem_image_of_mem _ (capPt_mem hw))).trans
    ((chartInr_apply _).trans (capChart_capPt hw))

lemma innerChart_symm (z : ℂ) : (𝔑.innerChart i).symm z = 𝔑.inner i z :=
  congrArg (fun q => 𝔑.capData.glue.proj (Sum.inr q)) (capChart_symm i z)

lemma innerChart_target : (𝔑.innerChart i).target = ball 0 1 :=
  (GluingRel.pushC_target _ _).trans (capChart_target i)

lemma inner_mem_source (hw : ‖w‖ < 1) : 𝔑.inner i w ∈ (𝔑.innerChart i).source := by
  rw [innerChart, GluingRel.pushC_source]; exact mem_image_of_mem _ (mem_image_of_mem _ (capPt_mem hw))

lemma holChart_innerChart {κ : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) (i : NeckEnd n) :
    HolChart (cutJ hκ) (𝔑.innerChart i) :=
  GluingRel.holChart_pushC _ _ (invariant_sum hκ) (holChart_chartInr (capChart_hol i))

/-- The restriction of a chart of `S` to the complement of the circles. -/
def coreChart (𝔑 : NeckSystem Y n) (φ : OpenPartialHomeomorph Y.S ℂ) : OpenPartialHomeomorph Y.S ℂ :=
  φ.restrOpen 𝔑.core isOpen_core

lemma coreChart_source_subset : (𝔑.coreChart φ).source ⊆ 𝔑.core := by
  rw [coreChart, OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_right

lemma mem_coreChart_source (h1 : p ∈ φ.source) (h2 : p ∈ 𝔑.core) : p ∈ (𝔑.coreChart φ).source := by
  rw [coreChart, OpenPartialHomeomorph.restrOpen_source]; exact ⟨h1, h2⟩

lemma holChart_coreChart {κ : AlmostComplexStructure E2 Y.S} (h : HolChart κ φ) :
    HolChart κ (𝔑.coreChart φ) := by
  have h1 : (𝔑.coreChart φ).source ⊆ φ.source := by
    rw [coreChart, OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left
  exact ⟨fun x hx => h.smooth x (h1 hx), fun z hz => h.smooth_symm z hz.1, fun x hx => h.holo x (h1 hx)⟩

end Charts

/-! ## 2. The small disk structure -/

private lemma cdisk_subset_core (x : nodalPts Y) : 𝔑.𝒟.cdisk x 1 ⊆ 𝔑.core := fun _ hp =>
  mem_core_of_not fun e he => disjoint_left.1 (𝔑.off_disks x e) hp he

variable (𝔑) in
/-- The nodal points of the new surface. -/
def nodeEquiv : nodalPts Y ⊕ NeckEnd n ≃ nodalPts 𝔑.cut :=
  Equiv.ofBijective (Sum.elim 𝔑.oldNode 𝔑.newNode) ⟨by
    rintro (x | i) (y | i') h
    · exact congrArg _ (oldNode_injective h)
    · exact absurd h (oldNode_ne_newNode x i')
    · exact absurd h.symm (oldNode_ne_newNode y i)
    · exact congrArg _ (newNode_injective h), fun ξ => by
    rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr i, rfl⟩]⟩

variable (𝔑) in
/-- The coordinates at the nodal points of the new surface. -/
def cutChart (ξ : nodalPts 𝔑.cut) : OpenPartialHomeomorph 𝔑.CutSpace ℂ :=
  Sum.elim (fun x => outerChart (𝔑.coreChart (𝔑.𝒟.chart x)) coreChart_source_subset)
    (fun i => scl twoScale (𝔑.innerChart i)) (𝔑.nodeEquiv.symm ξ)

lemma cutChart_old (x : nodalPts Y) : 𝔑.cutChart (𝔑.oldNode x) =
    outerChart (𝔑.coreChart (𝔑.𝒟.chart x)) coreChart_source_subset := by
  have : 𝔑.nodeEquiv.symm (𝔑.oldNode x) = Sum.inl x := (Equiv.symm_apply_eq _).2 rfl
  rw [cutChart, this]; rfl

lemma cutChart_new (i : NeckEnd n) : 𝔑.cutChart (𝔑.newNode i) = scl twoScale (𝔑.innerChart i) := by
  have : 𝔑.nodeEquiv.symm (𝔑.newNode i) = Sum.inr i := (Equiv.symm_apply_eq _).2 rfl
  rw [cutChart, this]; rfl

private lemma two_eq : (twoScale.1 : ℂ) = 2 := by norm_num [twoScale]

lemma cutChart_new_symm (i : NeckEnd n) (z : ℂ) :
    (𝔑.cutChart (𝔑.newNode i)).symm z = 𝔑.inner i (z / 2) := by
  rw [cutChart_new, scl_symm, innerChart_symm, two_eq]

lemma cutChart_new_inner (hw : ‖w‖ < 1) : 𝔑.cutChart (𝔑.newNode i) (𝔑.inner i w) = 2 * w := by
  rw [cutChart_new, scl_two_apply, innerChart_inner hw]

lemma cutChart_old_outer {x : nodalPts Y} (hp : p ∈ (𝔑.𝒟.chart x).source) (hc : p ∈ 𝔑.core) :
    𝔑.cutChart (𝔑.oldNode x) (𝔑.outer p) = 𝔑.𝒟.chart x p := by
  rw [cutChart_old, outerChart_outer _ (mem_coreChart_source hp hc)]; rfl

/-- The closed unit disc at an old nodal point. -/
lemma cutChart_old_image (x : nodalPts Y) :
    (𝔑.cutChart (𝔑.oldNode x)).symm '' closedBall 0 1 = 𝔑.outer '' 𝔑.𝒟.cdisk x 1 := by
  rw [SmallDiskStructure.cdisk_eq_image le_rfl, image_image, cutChart_old]; rfl

/-- The closed unit disc at a new nodal point. -/
lemma cutChart_new_image (i : NeckEnd n) :
    (𝔑.cutChart (𝔑.newNode i)).symm '' closedBall 0 1 = 𝔑.inner i '' closedBall 0 (1 / 2) := by
  ext ζ
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / 2, ?_, (cutChart_new_symm i z).symm⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_div, Complex.norm_ofNat]; linarith
  · rintro ⟨w, hw, rfl⟩
    refine ⟨2 * w, ?_, by rw [cutChart_new_symm, mul_div_cancel_left₀ _ two_ne_zero]⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_ofNat]; linarith

private lemma lt_one_of_half (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) : ‖w‖ < 1 :=
  (mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)

private lemma old_new_disjoint (x : nodalPts Y) (i : NeckEnd n) :
    Disjoint (𝔑.outer '' 𝔑.𝒟.cdisk x 1) (𝔑.inner i '' closedBall 0 (1 / 2)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨w, hw, h⟩
  have h1 := outer_eq_inner (cdisk_subset_core x hp) (lt_one_of_half hw) h.symm
  refine disjoint_left.1 (𝔑.off_disks x i.1) hp ?_
  rw [h1.2]
  exact endPt_mem ((𝔑.sq_lt _).trans h1.1) (lt_one_of_half hw)

private lemma cutChart_hol (ξ : nodalPts 𝔑.cut) : HolChart (cutJ 𝔑.agreesOn_j) (𝔑.cutChart ξ) := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [cutChart_old]
    have h1 := 𝔑.𝒟.hol x
    exact holChart_outerChart _ _ (holChart_coreChart ⟨h1.smooth, h1.smooth_symm, h1.holo⟩)
  · rw [cutChart_new]
    exact holChart_scl_chart (X := 𝔑.cut) (holChart_innerChart 𝔑.agreesOn_j i) twoScale

private lemma cutChart_mem (ξ : nodalPts 𝔑.cut) : ξ.1 ∈ (𝔑.cutChart ξ).source := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [cutChart_old]
    exact outer_mem_source _ (mem_coreChart_source (𝔑.𝒟.mem x) (nodal_mem_core x.2))
  · rw [cutChart_new, scl_source]; exact inner_mem_source (by simp)

private lemma cutChart_zero (ξ : nodalPts 𝔑.cut) : 𝔑.cutChart ξ ξ.1 = 0 := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · exact (cutChart_old_outer (𝔑.𝒟.mem x) (nodal_mem_core x.2)).trans (𝔑.𝒟.zero x)
  · exact (cutChart_new_inner (by simp)).trans (mul_zero _)

private lemma cutChart_target (ξ : nodalPts 𝔑.cut) : closedBall 0 1 ⊆ (𝔑.cutChart ξ).target := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [cutChart_old, outerChart_target]
    intro z hz
    refine ⟨𝔑.𝒟.target x hz, cdisk_subset_core x ?_⟩
    rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact ⟨z, hz, rfl⟩
  · intro z hz
    have h1 : z / (twoScale.1 : ℂ) ∈ ball (0 : ℂ) 1 := by
      have := mem_closedBall_zero_iff.1 hz
      rw [mem_ball_zero_iff, two_eq, norm_div, Complex.norm_ofNat]; linarith
    have h2 : z / (twoScale.1 : ℂ) ∈ (𝔑.innerChart i).target := by rw [innerChart_target]; exact h1
    have h3 : z ∈ (scl twoScale (𝔑.innerChart i)).target :=
      mem_scl_target (X := 𝔑.cut) h2
    rw [cutChart_new]; exact h3

private lemma cutChart_disjoint (ξ η : nodalPts 𝔑.cut) (h : ξ ≠ η) :
    Disjoint ((𝔑.cutChart ξ).symm '' closedBall 0 1) ((𝔑.cutChart η).symm '' closedBall 0 1) := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases cut_nodal_cases η with ⟨y, rfl⟩ | ⟨i', rfl⟩
  · rw [cutChart_old_image, cutChart_old_image]
    have h1 := 𝔑.𝒟.disjoint x y fun h' => h (congrArg _ h')
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h2⟩
    obtain rfl := outer_inj (cdisk_subset_core y hq) (cdisk_subset_core x hp) h2
    rw [SmallDiskStructure.cdisk_eq_image le_rfl] at hp hq
    exact disjoint_left.1 h1 hp hq
  · rw [cutChart_old_image, cutChart_new_image]; exact old_new_disjoint x i'
  · rw [cutChart_old_image, cutChart_new_image]; exact (old_new_disjoint y i).symm
  · rw [cutChart_new_image, cutChart_new_image]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h2⟩
    exact h (congrArg _ (inner_inj (lt_one_of_half hw') (lt_one_of_half hw) h2).1.symm)

private lemma cutChart_marked (ξ : nodalPts 𝔑.cut) (l : Fin m) :
    𝔑.outer (Y.marked l) ∉ (𝔑.cutChart ξ).symm '' closedBall 0 1 := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [cutChart_old_image]
    rintro ⟨p, hp, h⟩
    obtain rfl := outer_inj (cdisk_subset_core x hp) (marked_mem_core l) h
    rw [SmallDiskStructure.cdisk_eq_image le_rfl] at hp
    exact 𝔑.𝒟.marked x l hp
  · rw [cutChart_new_image]
    rintro ⟨w, hw, h⟩
    have h1 := outer_eq_inner (marked_mem_core l) (lt_one_of_half hw) h.symm
    refine 𝔑.off_marked l i.1 ?_
    rw [h1.2]
    exact endPt_mem ((𝔑.sq_lt _).trans h1.1) (lt_one_of_half hw)

variable (𝔑) in
/-- **The small disk structure of the new surface.** -/
def cutDisks : SmallDiskStructure 𝔑.cut where
  chart := 𝔑.cutChart
  hol ξ := ⟨(cutChart_hol ξ).smooth, (cutChart_hol ξ).smooth_symm, (cutChart_hol ξ).holo⟩
  mem := cutChart_mem
  zero := cutChart_zero
  target := cutChart_target
  disjoint := cutChart_disjoint
  marked := cutChart_marked

lemma cutDisks_cdisk_old (x : nodalPts Y) :
    𝔑.cutDisks.cdisk (𝔑.oldNode x) 1 = 𝔑.outer '' 𝔑.𝒟.cdisk x 1 := by
  rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact cutChart_old_image x

lemma cutDisks_cdisk_new (i : NeckEnd n) :
    𝔑.cutDisks.cdisk (𝔑.newNode i) 1 = 𝔑.inner i '' closedBall 0 (1 / 2) := by
  rw [SmallDiskStructure.cdisk_eq_image le_rfl]; exact cutChart_new_image i

/-! ## 3. The structures -/

/-- The structures `cutJ κ` do not vary on the discs. -/
theorem cutJ_agrees {κ : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) (hκ' : 𝔑.𝒟.AgreesOn κ) :
    𝔑.cutDisks.AgreesOn (cutJ hκ) := by
  intro ξ ζ hζ
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [cutDisks_cdisk_old] at hζ
    obtain ⟨p, hp, rfl⟩ := hζ
    exact cutJ_outer hκ 𝔑.agreesOn_j (cdisk_subset_core x hp) (hκ' x p hp)
  · rw [cutDisks_cdisk_new] at hζ
    obtain ⟨w, hw, rfl⟩ := hζ
    exact cutJ_inner hκ 𝔑.agreesOn_j (lt_one_of_half hw)

/-- The structure `cutJ κ` in a chart of `S`. -/
lemma readE_cutJ {φ : OpenPartialHomeomorph Y.S ℂ} (h : φ.source ⊆ 𝔑.core) (hφ : HolChart Y.j φ)
    {κ : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) {z : ℂ} (hz : z ∈ φ.target) :
    readE (outerChart φ h) (cutJ hκ).J z = readE φ κ.J z := by
  have hΦ := holChart_outerChart h 𝔑.agreesOn_j hφ
  have hzt : z ∈ (outerChart φ h).target := by rwa [outerChart_target]
  have hp : φ.symm z ∈ φ.source := φ.map_target hz
  have hd := inl_mem_dom.2 (h hp)
  set T : E2 →L[ℝ] E2 := 𝔑.capData.glue.dproj (Sum.inl (φ.symm z)) with hT
  have hTb : Bijective T := GluingRel.mfderiv_proj_bijective hd
  -- the chart rule
  have hdc : (dc (outerChart φ h) (𝔑.outer (φ.symm z))).comp T = dc φ (φ.symm z) := by
    have a0 := hΦ.smooth _ (outer_mem_source h hp)
    have a1 := mfderiv_comp (f := 𝔑.outer) (φ.symm z) (a0.mdifferentiableAt (by simp))
      ((GluingRel.mdifferentiableAt_proj hd).comp (φ.symm z)
        (contMDiff_sumInl.mdifferentiableAt (by simp)))
    have a3 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) 𝔑.capData.glue.proj (φ.symm z)
    have a2 : (outerChart φ h ∘ 𝔑.outer) =ᶠ[𝓝 (φ.symm z)] φ := by
      filter_upwards [φ.open_source.mem_nhds hp] with q hq using outerChart_outer h hq
    rw [a2.mfderiv_eq] at a1
    exact (a1.trans (congrArg (fun L : E2 →L[ℝ] E2 =>
      (dc (outerChart φ h) (𝔑.outer (φ.symm z))).comp L) a3.symm)).symm
  have hΦs := hΦ.smoothChart
  have hφs := hφ.smoothChart
  have hz' : (outerChart φ h).symm z ∈ (outerChart φ h).source := (outerChart φ h).map_target hzt
  refine ContinuousLinearMap.ext fun u => ?_
  have e1 : dci (outerChart φ h) ((outerChart φ h).symm z) u = T (dci φ (φ.symm z) u) := by
    have b1 := hΦs.dci_dc hz' (T (dci φ (φ.symm z) u))
    have b2 := congrArg (fun L => L (dci φ (φ.symm z) u)) hdc
    have b3 : dc (outerChart φ h) ((outerChart φ h).symm z) (T (dci φ (φ.symm z) u)) = u :=
      b2.trans (hφs.dc_dci hp u)
    rw [b3] at b1
    exact b1
  have e2 : (cutJ hκ).J ((outerChart φ h).symm z) (T (dci φ (φ.symm z) u)) =
      T (κ.J (φ.symm z) (dci φ (φ.symm z) u)) :=
    GluingRel.descend_proj (invariant_sum hκ) hd _
  have e3 := congrArg (fun L => L (κ.J (φ.symm z) (dci φ (φ.symm z) u))) hdc
  change dc (outerChart φ h) ((outerChart φ h).symm z) ((cutJ hκ).J ((outerChart φ h).symm z)
    (dci (outerChart φ h) ((outerChart φ h).symm z) u)) = _
  rw [e1, e2]
  exact e3

/-- **Convergence of the structures**: `κ_n → j` implies `cutJ κ_n → cutJ j`. -/
theorem tendsto_cutJ {ι : Type*} {l : Filter ι} {κ : ι → AlmostComplexStructure E2 Y.S}
    (hκ : ∀ a, 𝔑.AgreesOn (κ a)) (h : Tendsto κ l (𝓝 Y.j)) :
    Tendsto (fun a => cutJ (hκ a)) l (𝓝 (cutJ 𝔑.agreesOn_j)) := by
  refine tendsto_acs_of_pointJetConv fun x => ?_
  rcases cut_cases x with ⟨p, hp, rfl⟩ | ⟨i, w, hw, rfl⟩
  · obtain ⟨φ₀, hφ₀, hp₀⟩ := exists_holChart Y Y.j p
    have hφ := holChart_coreChart (𝔑 := 𝔑) hφ₀
    have hpφ := mem_coreChart_source hp₀ hp
    set φ := 𝔑.coreChart φ₀
    have hs : φ.source ⊆ 𝔑.core := coreChart_source_subset
    refine pointJetConv_readE_change (holChart_outerChart hs 𝔑.agreesOn_j hφ).smoothChart
      (smoothChart_chartAt _) (outer_mem_source hs hpφ) (mem_chart_source _ _) ?_
    rw [outerChart_outer hs hpφ]
    refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE h hφ.smoothChart (φ.map_source hpφ))).congr
      ?_ ?_
    · filter_upwards [eventually_snd (l := l) (φ.open_target.mem_nhds (φ.map_source hpφ))] with a ha
      exact readE_cutJ hs hφ (hκ a.1) ha
    · filter_upwards [φ.open_target.mem_nhds (φ.map_source hpφ)] with z hz
      exact readE_cutJ hs hφ 𝔑.agreesOn_j hz
  · have hΦ := (holChart_innerChart 𝔑.agreesOn_j i).smoothChart
    refine pointJetConv_readE_change hΦ (smoothChart_chartAt _) (inner_mem_source hw)
      (mem_chart_source _ _) ?_
    have ht := (𝔑.innerChart i).map_source (inner_mem_source (𝔑 := 𝔑) hw)
    refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE (l := l)
      (kk := fun _ => cutJ 𝔑.agreesOn_j) tendsto_const_nhds hΦ ht)).congr ?_
      (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_snd (l := l) ((𝔑.innerChart i).open_target.mem_nhds ht)] with a ha
    have ha' : ‖a.2‖ < 1 := by rwa [← mem_ball_zero_iff, ← innerChart_target (𝔑 := 𝔑) (i := i)]
    have : (cutJ (hκ a.1)).J ((𝔑.innerChart i).symm a.2) =
        (cutJ 𝔑.agreesOn_j).J ((𝔑.innerChart i).symm a.2) := by
      rw [innerChart_symm]; exact cutJ_inner _ _ ha'
    rw [readE, readE, this]

end NeckSystem

end GWMemoir.General
