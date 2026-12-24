import GWMemoir.General.DomainCompactnessCutting

/-!
# The noded surface obtained by cutting along annuli

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  A noded surface is cut along disjoint annuli and the
ends are closed by discs (`NeckSystem.capData`); the two centres of the discs of an annulus are a new nodal
pair.

* `NeckSystem.outer`, `NeckSystem.inner`: the points of the old surface off the circles, and of the discs, in
  the new surface.
* `NeckSystem.cutJ`: the almost complex structure of the new surface for a structure on `S` which is
  equal to `j` on the annuli.
* **`NeckSystem.cut`**: the new noded surface.
* `NeckSystem.nodal_cases`, `NeckSystem.partner_old`, `NeckSystem.partner_new`: its nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m n : ℕ} {Y : NodalSurface m} (𝔑 : NeckSystem Y n)

namespace NeckSystem

/-- The new surface as a space. -/
abbrev CutSpace : Type := 𝔑.capData.glue.Space

/-- The point of the new surface given by a point of `S` off the circles. -/
def outer (p : Y.S) : 𝔑.CutSpace := 𝔑.capData.glue.proj (Sum.inl p)

/-- The point with the coordinate `w` in the disc number `i`. -/
def inner (i : NeckEnd n) (w : ℂ) : 𝔑.CutSpace := 𝔑.capData.glue.proj (Sum.inr (capPt i w))

variable {𝔑} {i i' : NeckEnd n} {w w' : ℂ} {e : Fin n} {p q : Y.S}

lemma inl_mem_dom : (Sum.inl p : Y.S ⊕ S2) ∈ 𝔑.capData.glue.dom ↔ p ∈ 𝔑.core := by
  constructor
  · rintro (⟨q, hq, h⟩ | h)
    · exact Sum.inl_injective h ▸ hq
    · obtain ⟨i, q, -, h⟩ := mem_iUnion.1 h
      exact absurd h Sum.inr_ne_inl
  · exact fun h => Or.inl ⟨p, h, rfl⟩

lemma inr_mem_dom {q : S2} (h : q ∈ (capChart i).source) :
    (Sum.inr q : Y.S ⊕ S2) ∈ 𝔑.capData.glue.dom := Or.inr (mem_iUnion.2 ⟨i, q, h, rfl⟩)

lemma capPt_mem_dom (h : ‖w‖ < 1) : (Sum.inr (capPt i w) : Y.S ⊕ S2) ∈ 𝔑.capData.glue.dom :=
  inr_mem_dom (capPt_mem h)

lemma end_iff {x : Y.S ⊕ S2} {y : Y.S ⊕ S2} : 𝔑.capData.End i x y ↔
    ∃ w, 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1 ∧ x = Sum.inl (𝔑.endPt i w) ∧ y = Sum.inr (capPt i w) := by
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, h⟩
    have h' : 𝔑.endChart i p = capChart i q := by
      have := h
      change chartInl (𝔑.endChart i) (Sum.inl p) = chartInr (capChart i) (Sum.inr q) at this
      rwa [chartInl_apply, chartInr_apply] at this
    have h1 := (𝔑.endChart i).map_source hp
    rw [endChart_target] at h1
    refine ⟨_, h1.1, h1.2, ?_, ?_⟩
    · rw [← endChart_symm, (𝔑.endChart i).left_inv hp]
    · rw [h', ← capChart_symm, (capChart i).left_inv hq]
  · rintro ⟨w, h1, h2, rfl, rfl⟩
    refine ⟨⟨_, by rw [endChart_source]; exact ⟨w, ⟨h1, h2⟩, rfl⟩, rfl⟩, ⟨_, capPt_mem h2, rfl⟩, ?_⟩
    change chartInl (𝔑.endChart i) (Sum.inl _) = chartInr (capChart i) (Sum.inr _)
    rw [chartInl_apply, chartInr_apply, endChart_endPt h1 h2, capChart_capPt h2]

/-- **The identification** of the ends with the discs. -/
lemma outer_endPt (h1 : 𝔑.s i.1 < ‖w‖) (h2 : ‖w‖ < 1) : 𝔑.outer (𝔑.endPt i w) = 𝔑.inner i w :=
  GluingRel.proj_eq_of_rel (G := 𝔑.capData.glue) ⟨i, Or.inl (end_iff.2 ⟨w, h1, h2, rfl, rfl⟩)⟩

lemma outer_inj (hp : p ∈ 𝔑.core) (hq : q ∈ 𝔑.core) (h : 𝔑.outer p = 𝔑.outer q) : p = q := by
  rcases (GluingRel.proj_eq_iff (inl_mem_dom.2 hp) (inl_mem_dom.2 hq)).1 h with h | ⟨i, h | h⟩
  · exact Sum.inl_injective h
  · obtain ⟨w, -, -, -, h⟩ := end_iff.1 h; exact absurd h Sum.inl_ne_inr
  · obtain ⟨w, -, -, -, h⟩ := end_iff.1 h; exact absurd h Sum.inl_ne_inr

lemma inner_inj (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (h : 𝔑.inner i w = 𝔑.inner i' w') :
    i = i' ∧ w = w' := by
  rcases (GluingRel.proj_eq_iff (capPt_mem_dom hw) (capPt_mem_dom hw')).1 h with h | ⟨j, h | h⟩
  · exact capPt_disc hw.le hw'.le (Sum.inr_injective h)
  · obtain ⟨w, -, -, h, -⟩ := end_iff.1 h; exact absurd h Sum.inr_ne_inl
  · obtain ⟨w, -, -, h, -⟩ := end_iff.1 h; exact absurd h Sum.inr_ne_inl

lemma outer_eq_inner (hp : p ∈ 𝔑.core) (hw : ‖w‖ < 1) (h : 𝔑.outer p = 𝔑.inner i w) :
    𝔑.s i.1 < ‖w‖ ∧ p = 𝔑.endPt i w := by
  rcases (GluingRel.proj_eq_iff (inl_mem_dom.2 hp) (capPt_mem_dom hw)).1 h with h | ⟨j, h | h⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨w', h1, h2, h3, h4⟩ := end_iff.1 h
    obtain ⟨rfl, rfl⟩ := capPt_disc hw.le h2.le (Sum.inr_injective h4)
    exact ⟨h1, Sum.inl_injective h3⟩
  · obtain ⟨w', -, -, h, -⟩ := end_iff.1 h; exact absurd h Sum.inr_ne_inl

/-- Every point of the new surface is a point of `S` or of a disc. -/
lemma cut_cases (x : 𝔑.CutSpace) :
    (∃ p ∈ 𝔑.core, 𝔑.outer p = x) ∨ ∃ i w, ‖w‖ < 1 ∧ 𝔑.inner i w = x := by
  obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep x
  rcases ha with ⟨p, hp, rfl⟩ | h
  · exact Or.inl ⟨p, hp, rfl⟩
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    rw [capChart_source] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    exact Or.inr ⟨i, w, mem_ball_zero_iff.1 hw, rfl⟩

lemma continuousAt_outer (hp : p ∈ 𝔑.core) : ContinuousAt 𝔑.outer p :=
  ContinuousAt.comp (g := 𝔑.capData.glue.proj) (GluingRel.continuousAt_proj (inl_mem_dom.2 hp))
    continuous_inl.continuousAt

lemma continuousOn_inner (i : NeckEnd n) : ContinuousOn (𝔑.inner i) (ball 0 1) := fun w hw => by
  have h1 : ContinuousAt (capPt i) w :=
    ContinuousAt.comp (g := zetaS.symm) (f := fun w : ℂ => w + 3 * endNo i) (x := w)
      (zetaS.continuousAt_symm (mem_univ _)) (by fun_prop)
  have h2 : ContinuousAt (𝔑.inner i) w :=
    ContinuousAt.comp (g := 𝔑.capData.glue.proj)
      (GluingRel.continuousAt_proj (capPt_mem_dom (mem_ball_zero_iff.1 hw)))
      (continuous_inr.continuousAt.comp h1)
  exact h2.continuousWithinAt

/-! ## 1. Compactness -/

instance : CompactSpace 𝔑.CutSpace := by
  -- the complement of the middle parts of the annuli
  let O : Set Y.S := ⋃ e, (𝔑.v e).source ∩ 𝔑.v e ⁻¹' {z | 𝔑.s e ^ 2 * 2 < ‖z‖ ∧ ‖z‖ < 1 / 2}
  have hO : IsOpen O := isOpen_iUnion fun e => (𝔑.v e).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hsq : ∀ e, 𝔑.s e ^ 2 * 2 < 𝔑.s e := fun e => by nlinarith [𝔑.s_pos e, 𝔑.s_lt e]
  refine CapData.compactSpace (C := 𝔑.capData) (K := Sum.inl '' Oᶜ)
    (hO.isClosed_compl.isCompact.image continuous_inl) ?_ (r := fun _ => 1 / 2) (fun _ => by norm_num)
    ?_ ?_ fun i => 𝔑.s_lt i.1
  · rintro _ ⟨p, hp, rfl⟩
    refine Or.inl ⟨p, fun e he h => hp (mem_iUnion.2 ⟨e, he, ?_⟩), rfl⟩
    exact ⟨by rw [h]; exact hsq e, by rw [h]; exact 𝔑.s_lt e⟩
  · rintro x (⟨p, hp, rfl⟩ | h)
    · by_cases h : p ∈ O
      · obtain ⟨e, he, h1, h2⟩ := mem_iUnion.1 h
        obtain ⟨b, hb⟩ := mem_core_cases he hp
        refine Or.inr (Or.inl ⟨(e, b), ⟨p, hb, rfl⟩, ?_⟩)
        change ‖chartInl (𝔑.endChart (e, b)) (Sum.inl p)‖ < _
        rw [chartInl_apply, endChart_apply hb]
        cases b
        · have h0 : 0 < ‖𝔑.v e p‖ := (by have := pow_pos (𝔑.s_pos e) 2; linarith)
          have : 𝔑.flip (e, false) (𝔑.v e p) = ((𝔑.s e ^ 2 : ℝ) : ℂ) / 𝔑.v e p := by simp [flip]
          change ‖𝔑.flip (e, false) (𝔑.v e p)‖ < _
          rw [this, norm_sq_div, div_lt_iff₀ h0]; linarith
        · simpa [flip] using h2
      · exact Or.inl ⟨p, h, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inr ⟨i, hi⟩)
  · rintro i _ ⟨p, hp, rfl⟩ h
    refine ⟨p, fun hO => ?_, rfl⟩
    obtain ⟨e, he, h1, h2⟩ := mem_iUnion.1 hO
    have h3 := endChart_source_subset i hp
    obtain rfl : i.1 = e := by
      by_contra hne; exact disjoint_left.1 (𝔑.disjoint _ _ hne) h3 he
    change (1 / 2 : ℝ) ≤ ‖chartInl (𝔑.endChart i) (Sum.inl p)‖ at h
    rw [chartInl_apply, endChart_apply hp] at h
    unfold flip at h
    split_ifs at h
    · exact absurd h2 (not_lt.2 h)
    · have h0 : 0 < ‖𝔑.v i.1 p‖ := (by have := pow_pos (𝔑.s_pos i.1) 2; linarith)
      rw [norm_sq_div, le_div_iff₀ h0] at h
      linarith

/-! ## 2. The almost complex structures -/

variable (𝔑) in
/-- Structures which are equal to `j` on the annuli. -/
def AgreesOn (κ : AlmostComplexStructure E2 Y.S) : Prop := ∀ e, ∀ p ∈ (𝔑.v e).source, κ.J p = Y.j.J p

lemma agreesOn_j : 𝔑.AgreesOn Y.j := fun _ _ _ => rfl

lemma invariant_sum {κ : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) :
    𝔑.capData.glue.Invariant (κ.sum jStd) := by
  refine CapData.invariant (C := 𝔑.capData) (fun i => ?_) fun i => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact hκ _ p (endChart_source_subset i hp)
  · rintro _ ⟨p, hp, rfl⟩; rfl

/-- **The almost complex structure on the new surface.** -/
def cutJ {κ : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) :
    AlmostComplexStructure E2 𝔑.CutSpace := GluingRel.descend _ (invariant_sum hκ)

/-- The structure at a point depends only on the structure at the point of `S`. -/
lemma cutJ_outer {κ κ' : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) (hκ' : 𝔑.AgreesOn κ')
    (hp : p ∈ 𝔑.core) (h : κ.J p = κ'.J p) : (cutJ hκ).J (𝔑.outer p) = (cutJ hκ').J (𝔑.outer p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (GluingRel.mfderiv_proj_bijective (inl_mem_dom.2 hp)).2 v
  refine (GluingRel.descend_proj (invariant_sum hκ) (inl_mem_dom.2 hp) u).trans
    (Eq.trans ?_ (GluingRel.descend_proj (invariant_sum hκ') (inl_mem_dom.2 hp) u).symm)
  exact congrArg _ (congrArg (fun T : E2 →L[ℝ] E2 => T u) h)

lemma cutJ_inner {κ κ' : AlmostComplexStructure E2 Y.S} (hκ : 𝔑.AgreesOn κ) (hκ' : 𝔑.AgreesOn κ')
    (hw : ‖w‖ < 1) : (cutJ hκ).J (𝔑.inner i w) = (cutJ hκ').J (𝔑.inner i w) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (GluingRel.mfderiv_proj_bijective (capPt_mem_dom (𝔑 := 𝔑) (i := i) hw)).2 v
  exact (GluingRel.descend_proj (invariant_sum hκ) (capPt_mem_dom hw) u).trans
    (GluingRel.descend_proj (invariant_sum hκ') (capPt_mem_dom hw) u).symm

/-! ## 3. The nodal pairs -/

variable (𝔑) in
/-- The nodal pairs of the new surface. -/
def cutNodes : Set (Sym2 𝔑.CutSpace) :=
  Sym2.map 𝔑.outer '' Y.nodes ∪ range fun e : Fin n => s(𝔑.inner (e, true) 0, 𝔑.inner (e, false) 0)

lemma nodal_mem_core {x : Y.S} (hx : x ∈ nodalPts Y) : x ∈ 𝔑.core := mem_core_of_not fun e he =>
  disjoint_left.1 (𝔑.off_disks ⟨x, hx⟩ e)
    (SmallDiskStructure.self_mem_cdisk ⟨x, hx⟩ zero_le_one) he

lemma marked_mem_core (l : Fin m) : Y.marked l ∈ 𝔑.core := mem_core_of_not fun e => 𝔑.off_marked l e

private lemma norm_zero_lt : ‖(0 : ℂ)‖ < 1 := by simp

lemma outer_ne_center (hp : p ∈ 𝔑.core) : 𝔑.outer p ≠ 𝔑.inner i 0 := fun h => by
  have := (outer_eq_inner hp norm_zero_lt h).1
  rw [norm_zero] at this
  exact lt_asymm this (𝔑.s_pos i.1)

lemma mem_new_iff {x : 𝔑.CutSpace} : x ∈ s(𝔑.inner (e, true) 0, 𝔑.inner (e, false) 0) ↔
    ∃ b, x = 𝔑.inner (e, b) 0 := by
  rw [Sym2.mem_iff]
  constructor
  · rintro (h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩]
  · rintro ⟨_ | _, h⟩
    exacts [Or.inr h, Or.inl h]

private lemma isPreconnected_disc (i : NeckEnd n) : IsPreconnected (𝔑.inner i '' ball 0 1) :=
  (convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_inner i)

open Classical in
/-- **The new surface is connected** after the nodal pairs are identified. -/
theorem cut_connected : ConnectedSpace (Quot fun x y : 𝔑.CutSpace => s(x, y) ∈ 𝔑.cutNodes) := by
  set R : 𝔑.CutSpace → 𝔑.CutSpace → Prop := fun x y => s(x, y) ∈ 𝔑.cutNodes with hR
  set R₀ : Y.S → Y.S → Prop := fun x y => s(x, y) ∈ Y.nodes with hR₀
  have hY : ConnectedSpace (Quot R₀) := Y.connected
  obtain ⟨p₀, hp₀⟩ := 𝔑.core_nonempty
  have : Nonempty (Quot R) := ⟨Quot.mk _ (𝔑.outer p₀)⟩
  suffices h : PreconnectedSpace (Quot R) from ⟨this⟩
  refine preconnectedSpace_of_forall_constant fun f hf => ?_
  set F : 𝔑.CutSpace → Bool := fun x => f (Quot.mk R x) with hF
  have hFc : Continuous F := hf.comp continuous_quot_mk
  have hFR : ∀ x y, R x y → F x = F y := fun x y h => congrArg f (Quot.sound h)
  -- the discs
  have hdisc : ∀ i w, ‖w‖ < 1 → F (𝔑.inner i w) = F (𝔑.inner i 0) := fun i w hw =>
    (isPreconnected_disc i).constant hFc.continuousOn ⟨w, mem_ball_zero_iff.2 hw, rfl⟩
      ⟨0, mem_ball_self one_pos, rfl⟩
  have hcen : ∀ e b, F (𝔑.inner (e, b) 0) = F (𝔑.inner (e, true) 0) := fun e b => by
    cases b
    · exact (hFR _ _ (Or.inr ⟨e, rfl⟩)).symm
    · rfl
  have hann : ∀ e, ∀ p ∈ (𝔑.v e).source, p ∈ 𝔑.core → F (𝔑.outer p) = F (𝔑.inner (e, true) 0) := by
    intro e p hp hc
    obtain ⟨b, hb⟩ := mem_core_cases hp hc
    rw [endChart_source] at hb
    obtain ⟨w, hw, rfl⟩ := hb
    rw [outer_endPt hw.1 hw.2, hdisc _ _ hw.2, hcen]
  -- the function on the old surface
  let g : Y.S → Bool := fun p => if h : ∃ e, p ∈ (𝔑.v e).source then
    F (𝔑.inner (h.choose, true) 0) else F (𝔑.outer p)
  have hg1 : ∀ e, ∀ p ∈ (𝔑.v e).source, g p = F (𝔑.inner (e, true) 0) := by
    intro e p hp
    have h : ∃ e, p ∈ (𝔑.v e).source := ⟨e, hp⟩
    have h1 : h.choose = e := by
      by_contra hne; exact disjoint_left.1 (𝔑.disjoint _ _ hne) h.choose_spec hp
    simp only [g, dif_pos h, h1]
  have hg2 : ∀ p ∈ 𝔑.core, g p = F (𝔑.outer p) := by
    intro p hp
    by_cases h : ∃ e, p ∈ (𝔑.v e).source
    · obtain ⟨e, he⟩ := h
      rw [hg1 e p he, hann e p he hp]
    · simp only [g, dif_neg h]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases h : ∃ e, p ∈ (𝔑.v e).source
    · obtain ⟨e, he⟩ := h
      refine (continuousAt_const (y := F (𝔑.inner (e, true) 0))).congr ?_
      filter_upwards [(𝔑.v e).open_source.mem_nhds he] with q hq using (hg1 e q hq).symm
    · push Not at h
      have hp := mem_core_of_not h
      refine (hFc.continuousAt.comp (continuousAt_outer hp)).congr ?_
      filter_upwards [𝔑.isOpen_core.mem_nhds hp] with q hq using (hg2 q hq).symm
  have hgR : ∀ x y, R₀ x y → g x = g y := fun x y h => by
    obtain ⟨hx, hy⟩ := mem_nodalPts_of_mem_nodes h
    rw [hg2 x (nodal_mem_core hx), hg2 y (nodal_mem_core hy)]
    exact hFR _ _ (Or.inl ⟨_, h, rfl⟩)
  have hgconst : ∀ x y, g x = g y := fun x y =>
    PreconnectedSpace.constant (f := Quot.lift g hgR) inferInstance (continuous_quot_lift hgR hgc)
      (x := Quot.mk _ x) (y := Quot.mk _ y)
  have hall : ∀ x, F x = g p₀ := fun x => by
    rcases cut_cases x with ⟨p, hp, rfl⟩ | ⟨i, w, hw, rfl⟩
    · rw [← hg2 p hp]; exact hgconst _ _
    · rw [hdisc i w hw, show i = (i.1, i.2) from rfl, hcen]
      have h2 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have h3 : 𝔑.endPt (i.1, true) ((1 / 2 : ℝ) : ℂ) ∈ (𝔑.v i.1).source :=
        endPt_mem (i := (i.1, true)) (by rw [h2]; exact (𝔑.sq_lt _).trans (𝔑.s_lt _))
          (by rw [h2]; norm_num)
      rw [← hg1 i.1 _ h3]; exact hgconst _ _
  intro x y
  induction x using Quot.inductionOn with
  | h x => induction y using Quot.inductionOn with
    | h y => exact (hall x).trans (hall y).symm

variable (𝔑) in
/-- **The noded surface obtained by cutting along the annuli.** -/
def cut : NodalSurface m where
  S := 𝔑.CutSpace
  j := cutJ 𝔑.agreesOn_j
  marked := ⟨fun l => 𝔑.outer (Y.marked l), fun l l' h =>
    Y.marked.injective (outer_inj (marked_mem_core l) (marked_mem_core l') h)⟩
  nodes := 𝔑.cutNodes
  finite_nodes := (Y.finite_nodes.image _).union (finite_range _)
  not_diag := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨e, rfl⟩)
    · induction a using Sym2.ind with
      | h x y =>
        obtain ⟨hx, hy⟩ := mem_nodalPts_of_mem_nodes ha
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => Y.not_diag _ ha (Sym2.mk_isDiag_iff.2
          (outer_inj (nodal_mem_core hx) (nodal_mem_core hy) h))
    · rw [Sym2.mk_isDiag_iff]
      exact fun h => absurd (congrArg Prod.snd (inner_inj norm_zero_lt norm_zero_lt h).1) (by simp)
  disjoint := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨e, rfl⟩) _ (⟨a', ha', rfl⟩ | ⟨e', rfl⟩) x hx hx'
    · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨y', hy', h⟩ := Sym2.mem_map.1 hx'
      have := outer_inj (nodal_mem_core ⟨a', ha', hy'⟩) (nodal_mem_core ⟨a, ha, hy⟩) h
      rw [Y.disjoint a ha a' ha' y hy (this ▸ hy')]
    · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨b, h⟩ := mem_new_iff.1 hx'
      exact absurd h (outer_ne_center (nodal_mem_core ⟨a, ha, hy⟩))
    · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx'
      obtain ⟨b, h⟩ := mem_new_iff.1 hx
      exact absurd h (outer_ne_center (nodal_mem_core ⟨a', ha', hy⟩))
    · obtain ⟨b, rfl⟩ := mem_new_iff.1 hx
      obtain ⟨b', h⟩ := mem_new_iff.1 hx'
      have := congrArg Prod.fst (inner_inj norm_zero_lt norm_zero_lt h).1
      simp only at this
      rw [this]
  marked_not_nodal := by
    rintro l _ (⟨a, ha, rfl⟩ | ⟨e, rfl⟩) h
    · obtain ⟨y, hy, h⟩ := Sym2.mem_map.1 h
      have := outer_inj (nodal_mem_core ⟨a, ha, hy⟩) (marked_mem_core l) h
      exact Y.marked_not_nodal l a ha (this ▸ hy)
    · obtain ⟨b, h⟩ := mem_new_iff.1 h
      exact outer_ne_center (marked_mem_core l) h
  connected := cut_connected

/-! ## 4. The nodal points -/

variable (𝔑) in
/-- The nodal points which come from `S`. -/
def oldNode (x : nodalPts Y) : nodalPts 𝔑.cut :=
  ⟨𝔑.outer x.1, _, Or.inl ⟨_, pair_mem x, rfl⟩, Sym2.mem_map.2 ⟨x.1, Sym2.mem_mk_left _ _, rfl⟩⟩

variable (𝔑) in
/-- The centres of the discs. -/
def newNode (i : NeckEnd n) : nodalPts 𝔑.cut :=
  ⟨𝔑.inner i 0, _, Or.inr ⟨i.1, rfl⟩, mem_new_iff.2 ⟨i.2, rfl⟩⟩

lemma cut_nodal_cases (ξ : nodalPts 𝔑.cut) : (∃ x, ξ = 𝔑.oldNode x) ∨ ∃ i, ξ = 𝔑.newNode i := by
  obtain ⟨x, _, ⟨a, ha, rfl⟩ | ⟨e, rfl⟩, hx⟩ := ξ
  · obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
    exact Or.inl ⟨⟨y, a, ha, hy⟩, rfl⟩
  · obtain ⟨b, h⟩ := mem_new_iff.1 hx
    exact Or.inr ⟨(e, b), Subtype.ext h⟩

lemma oldNode_injective : Injective 𝔑.oldNode := fun x y h => Subtype.ext
  (outer_inj (nodal_mem_core x.2) (nodal_mem_core y.2) (congrArg Subtype.val h))

lemma newNode_injective : Injective 𝔑.newNode := fun _ _ h =>
  (inner_inj norm_zero_lt norm_zero_lt (congrArg Subtype.val h)).1

lemma oldNode_ne_newNode (x : nodalPts Y) (i : NeckEnd n) : 𝔑.oldNode x ≠ 𝔑.newNode i := fun h =>
  outer_ne_center (nodal_mem_core x.2) (congrArg Subtype.val h)

lemma partner_oldNode (x : nodalPts Y) : partner (𝔑.oldNode x) = 𝔑.oldNode (partner x) :=
  (mem_nodes_iff.1 (show s((𝔑.oldNode x).1, (𝔑.oldNode (partner x)).1) ∈ 𝔑.cut.nodes from
    Or.inl ⟨_, pair_mem x, rfl⟩)).symm

lemma partner_newNode (i : NeckEnd n) : partner (𝔑.newNode i) = 𝔑.newNode i.other := by
  refine (mem_nodes_iff.1 (show s((𝔑.newNode i).1, (𝔑.newNode i.other).1) ∈ 𝔑.cut.nodes from
    Or.inr ⟨i.1, ?_⟩)).symm
  obtain ⟨e, b⟩ := i
  cases b
  · exact Sym2.eq_swap
  · rfl

end NeckSystem

end GWMemoir.General
