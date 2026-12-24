import GWMemoir.General.GluedTransport
import GWMemoir.General.BundleOverStableMaps
import GWMemoir.General.SplicingSymmetry

/-!
# The form `Ξ(a, v, η, ξ)` and isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 93–94.

Let `g : (S, j, M, D) → (S', j', M', D')` be an isomorphism with `u' ∘ g = u` which maps the discs of a
small disk structure `𝒟` onto those of `𝒟'`, let `a' = g ∗ a`, and let `g` be holomorphic for the
structures `κ` and `κ'`.  Then for the canonical isomorphism `g_a : S_a → S'_{a'}`

`Ξ(a', κ', η ∘ g⁻¹, ξ ∘ Tg⁻¹) ∘ Tg_a = Ξ(a, κ, η, ξ)`.

## Main results

* `SmallDiskStructure.T_glueCIso`: `Tg_a ∘ Tπ = Tπ ∘ Tg` for the projections `π : S° → S_a`.
* **`SmallDiskStructure.glueSection_glueCIso`**: `⊕_{a'}(η ∘ g⁻¹) ∘ g_a = ⊕_a η`.
* `NeckMap.hatTotalGlue_pushForm_neck`, **`SmallDiskStructure.glueForm_glueCIso`**:
  `⊕̂_{a'}(ξ ∘ Tg⁻¹) ∘ Tg_a = ⊕̂_a ξ`.
* `shiftJ_iso`: `δ(κ') ∘ Tg = Tg ∘ δ(κ)`.
* **`SmallDiskStructure.pullbackForm_liftedForm`**: the formula above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {X Y : NodalSurface n} {u : X.S → Q} {u' : Y.S → Q}

/-- `ξ ∘ Tg⁻¹`, in the two notations. -/
lemma pushForm_eq (g : X.Iso Y) (ξ : Form E X) : pushForm g ξ = g.symm.pullbackForm ξ := rfl

lemma pushForm_T (g : X.Iso Y) (ξ : Form E X) (z : X.S) (v : E2) :
    pushForm g ξ (g.φ z) (g.T z v) = ξ z v := pushForm_apply g ξ z v

/-- **`δ(κ') ∘ Tg = Tg ∘ δ(κ)`** if `g` is holomorphic for `j`, `j'` and for `κ`, `κ'`. -/
lemma shiftJ_iso {g : X.Iso Y} {κ : AlmostComplexStructure E2 X.S}
    {κ' : AlmostComplexStructure E2 Y.S} (hκ : IsHolo g κ κ') (z : X.S) (v : E2) :
    shiftJ Y.j κ' (g.φ z) (g.T z v) = g.T z (shiftJ X.j κ z v) := by
  have h1 : g.T z (κ.J z v) = κ'.J (g.φ z) (g.T z v) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (hκ z)
  rw [shiftJ_apply, shiftJ_apply, ← h1, ← g.T_j, map_smul, map_sub]

/-! ## 1. The hat gluing on the necks -/

namespace NeckMap

variable {g : X.Iso Y} {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) Y u'}
  {ρ : nodalPts X → ℂ} (hg : NeckMap g A A' ρ) {a : X.nodes → ℂ} {b : Y.nodes → ℂ}
  (hab : Twisted g ρ a b) {β : ℝ → ℝ}

include hg hab in
/-- **The hat gluing `⊕̂_a` on the necks is equivariant.** -/
theorem hatTotalGlue_pushForm_neck (ξ : Form E X) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0)
    {p : ℝ × ℝ} (hp0 : 0 < p.1) (hp : p.1 < HolAtlas.lenAt a x) :
    (A'.hatTotalGlue β b (pushForm g ξ)).2 (nodalMap g x) (p.1, p.2 + turn (ρ x)) =
      (A.hatTotalGlue β a ξ).2 x p := by
  obtain ⟨n, hn⟩ := hg.exists_twist hab x ha
  rw [HolAtlas.hatTotalGlue_neck ha ⟨hp0.le, hp.le⟩, HolAtlas.hatTotalGlue_neck
    ((hg.b_ne_zero_iff hab x).2 ha) (by rw [hg.lenAt_map hab]; exact ⟨hp0.le, hp.le⟩),
    hg.lenAt_map hab, ← nodalMap_partner]
  simp only [glueVal]
  have h1 := reflect_shift (Gy' := fun q => -A'.formVal (pushForm g ξ) (nodalMap g (partner x)) q)
    (fun s t => congrArg Neg.neg (A'.formVal_periodic _ _ s t)) hn (HolAtlas.lenAt a x - p.1) p.2
  have h2 := hg.formVal_pushForm ξ (partner x)
    (p := (HolAtlas.lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) (sub_pos.2 hp)
  rw [hg.formVal_pushForm ξ x hp0]
  refine congrArg (fun e => _ + _ • e) (h1.trans (congrArg Neg.neg h2))

end NeckMap

/-! ## 2. The glued surfaces -/

namespace SmallDiskStructure

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {g : X.Iso Y}

/-- **`Tg_a ∘ Tπ = Tπ ∘ Tg`.** -/
lemma T_glueCIso {c : PlumbingPar X} {c' : PlumbingPar Y} {k : AlmostComplexStructure E2 X.S}
    {k' : AlmostComplexStructure E2 Y.S} {hk : 𝒟.AgreesOn k} {hk' : 𝒟'.AgreesOn k'}
    (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c') (hgk : IsHolo g k k') {p : X.S}
    (hp : p ∈ 𝒟.dom c) (v : E2) :
    (glueCIso hk hk' hg hc hgk).T (𝒟.proj c p) ((𝒟.plumb c).dproj p v) =
      (𝒟'.plumb c').dproj (g.φ p) (g.T p v) := by
  have hp' := (hc.mem_dom_iff hg p).2 hp
  have a1 := mfderiv_comp p (((hc.carries hg).diffeo).contMDiffAt.mdifferentiableAt (by simp))
    (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hp)
  have a2 := mfderiv_comp p (GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb c') hp')
    (g.φ.contMDiffAt.mdifferentiableAt (by simp))
  have a3 : ((hc.carries hg).diffeo ∘ GluingRel.proj (𝒟.plumb c)) =ᶠ[𝓝 p]
      (GluingRel.proj (𝒟'.plumb c') ∘ g.φ) := by
    filter_upwards [(GluingRel.isOpen_dom (𝒟.plumb c)).mem_nhds hp] with q hq
    exact (hc.carries hg).diffeo_proj hq
  rw [a3.mfderiv_eq, a2] at a1
  exact (congrArg (fun L => L v) a1).symm

variable {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) Y u'} {β : ℝ → ℝ} {a : GluingPar X}
  {a' : GluingPar Y} (h : 𝒟.IsGluingData A) (h' : 𝒟'.IsGluingData A') (hβ : IsCutoff β)
  (hg : MapsDisks g 𝒟 𝒟') (hN : NeckMap g A A' (rot g 𝒟 𝒟'))
  (hc : Transports g 𝒟 𝒟' a.toPlumbing a'.toPlumbing) {p : X.S}

include h h' hβ hg hN hc in
/-- The glued maps of `u` and `u'` at corresponding points. -/
lemma gluedMap_proj_iso (hp : p ∈ 𝒟.dom a.toPlumbing) :
    𝒟'.gluedMap a'.toPlumbing β A'.neckQ u' (𝒟'.proj a'.toPlumbing (g.φ p)) =
      𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p) := by
  have h1 := gluedMap_glueCIso (hk := agreesOn_j (𝒟 := 𝒟)) (hk' := agreesOn_j (𝒟 := 𝒟')) hg hc
    (isHolo_j g) hβ h.glueCharts h'.glueCharts hN.map_u hN.neckQ (𝒟.proj a.toPlumbing p)
  have h2 := glueCIso_proj (hk := agreesOn_j (𝒟 := 𝒟)) (hk' := agreesOn_j (𝒟 := 𝒟')) hg hc
    (isHolo_j g) hp
  exact (congrArg (𝒟'.gluedMap a'.toPlumbing β A'.neckQ u') h2).symm.trans h1

include h h' hg hc in
lemma mem_glueCore_iso : g.φ p ∈ A'.glueCore a'.1 ↔ p ∈ A.glueCore a.1 := by
  rw [HolAtlas.mem_glueCore_iff_disk h, HolAtlas.mem_glueCore_iff_disk h']
  constructor
  · intro H x h0 hx
    exact H _ (mt (hc.at_eq_zero hg x).1 h0) ((hg.apply_mem_disk_iff x).2 hx)
  · intro H y h0 hy
    obtain ⟨x, rfl⟩ := nodalMap_surjective g y
    exact H x (mt (hc.at_eq_zero hg x).2 h0) ((hg.apply_mem_disk_iff x).1 hy)

include h h' hβ hg hN hc in
/-- **`⊕_{a'} η' ∘ g_a = ⊕_a η`** if `η' ∘ g = η`. -/
theorem glueSection_glueCIso (hu : Continuous u) (hu' : Continuous u') {η : Section E X}
    {η' : Section E Y} (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hη' : IsContSection u' η') (hm' : IsMatchingSection Y η')
    (e : ∀ z, (η' (g.φ z) : E) = η z) (hp : p ∈ 𝒟.dom a.toPlumbing) :
    (𝒟'.glueSection A' β a' η' (𝒟'.proj a'.toPlumbing (g.φ p)) : E) =
      𝒟.glueSection A β a η (𝒟.proj a.toPlumbing p) := by
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [glueSection_core h hβ hu hη hm hz,
      glueSection_core h' hβ hu' hη' hm' ((mem_glueCore_iso h h' hg hc).2 hz), e]
  · have hr := relAt_of_mem_dom hp h0 hx
    have hr' := (hc.relAt_iff hg x _ _).2 hr
    have h1 := glueSection_neck h hβ hu hη hm hr
    have h2 := glueSection_neck h' hβ hu' hη' hm' hr'
    rw [hN.neckQ, hN.map_u, hN.map_u, e, e, hg.chart_apply x (disk_subset_cdisk _ _ hx), hc x,
      weight_mul_left β (hg.norm_rot x) (hg.norm_twist x),
      gluedMap_proj_iso h h' hβ hg hN hc hp, ← h1] at h2
    exact HolAtlas.rd_injective (A.neckQ_mem x) (gluedMap_mem_source h hβ h0 hp hx) h2

variable (hab : Twisted g (rot g 𝒟 𝒟') a.1 a'.1) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u') (hS : A.IsSeparated) (hS' : A'.IsSeparated)
  {J : AlmostComplexStructure E Q} {ξ : Form E X}

include hg hN hc hab hS hS' in
/-- **`⊕̂_{a'}(ξ ∘ Tg⁻¹) ∘ Tg_a = ⊕̂_a ξ`**, read on `S°`. -/
theorem glueForm_glueCIso (hξ : IsForm (ComplexAlong.of J hu) ξ)
    (hξ' : IsForm (ComplexAlong.of J hu') (pushForm g ξ)) (hp : p ∈ 𝒟.dom a.toPlumbing) (v : E2) :
    glueForm (ComplexAlong.of (X := 𝒟'.glue a' Y.j agreesOn_j) J (contMDiff_gluedMap_of h' hβ hu'))
        (pushForm g ξ) (𝒟'.proj a'.toPlumbing (g.φ p))
        ((𝒟'.plumb a'.toPlumbing).dproj (g.φ p) (g.T p v)) =
      glueForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu)) ξ
        (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v) := by
  have hp' := (hc.mem_dom_iff hg p).2 hp
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [glueForm_core h hβ hu hS hξ hz,
      glueForm_core h' hβ hu' hS' hξ' ((mem_glueCore_iso h h' hg hc).2 hz), pushForm_T]
  · have hG := HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks a.2 hu hS hξ
    have hG' := HolAtlas.isGluedForm_hatTotalGlue hβ h'.disjointNecks a'.2 hu' hS' hξ'
    have h1 := congrArg (fun L : E2 →L[ℝ] E => L v) (pullForm_descForm (JW := ComplexAlong.of
      (X := 𝒟.glue a X.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu)) hG hp)
    have h2 := congrArg (fun L : E2 →L[ℝ] E => L (g.T p v)) (pullForm_descForm (JW :=
      ComplexAlong.of (X := 𝒟'.glue a' Y.j agreesOn_j) J (contMDiff_gluedMap_of h' hβ hu')) hG' hp')
    refine h2.trans (Eq.trans ?_ h1.symm)
    have hr := relAt_of_mem_dom hp h0 hx
    have h0' : a'.toPlumbing.at' (nodalMap g x) ≠ 0 := mt (hc.at_eq_zero hg x).1 h0
    have hx' := (hg.apply_mem_disk_iff x).2 hx
    have hw := hr.chart_ne_zero
    -- the values on `∂_s`
    have hF : (A'.hatTotalGlue β a'.1 (pushForm g ξ)).2 (nodalMap g x)
        (logE (𝒟'.chart (nodalMap g x) (g.φ p))) =
          (A.hatTotalGlue β a.1 ξ).2 x (logE (𝒟.chart x p)) := by
      obtain ⟨n, hn⟩ := hN.logE_map hab (x := x) hw
      rw [hg.chart_apply x (disk_subset_cdisk _ _ hx), hn,
        ← hN.hatTotalGlue_pushForm_neck hab ξ (at_ne_zero_iff.1 h0) hr.logE_pos hr.logE_lt]
      have hper : Function.Periodic (fun t => (A'.hatTotalGlue β a'.1 (pushForm g ξ)).2
          (nodalMap g x) ((logE (𝒟.chart x p)).1, t)) 1 := fun t => hG'.periodic _ _ t
      simpa using hper.int_mul n ((logE (𝒟.chart x p)).2 + turn (rot g 𝒟 𝒟' x))
    have hD : Y.areaMD (𝒟'.chart (nodalMap g x)) (g.φ p) (g.T p v) =
        rot g 𝒟 𝒟' x * X.areaMD (𝒟.chart x) p v := by
      have h3 := hN.areaMD_map (x := x) (z := p) (by rwa [h.openDisc_eq]) v
      rw [h.neck, h'.neck] at h3
      exact h3
    have hM := gluedMap_proj_iso h h' hβ hg hN hc hp
    have hK : (ComplexAlong.of (X := 𝒟'.glue a' Y.j agreesOn_j) J
        (contMDiff_gluedMap_of h' hβ hu')).J (𝒟'.proj a'.toPlumbing (g.φ p)) =
          (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
            (contMDiff_gluedMap_of h hβ hu)).J (𝒟.proj a.toPlumbing p) := congrArg J.J hM
    change preForm _ _ (g.φ p) (g.T p v) = preForm _ _ p v
    rw [preForm_of_mem h0 hx, preForm_of_mem h0' hx', antiExt_apply, antiExt_apply, hF, hD, hK, hM,
      hN.neckQ, hg.chart_apply x (disk_subset_cdisk _ _ hx)]
    congr 1
    have hρ := hg.rot_ne_zero x
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp

variable {κ : AlmostComplexStructure E2 X.S} {κ' : AlmostComplexStructure E2 Y.S}
  (hκ : 𝒟.AgreesOn κ) (hκ' : 𝒟'.AgreesOn κ') (hgκ : IsHolo g κ κ') {L : LocalAddition E Q}
  {η : Section E X} {η' : Section E Y}

include hN hab hS hS' in
/-- **`Ξ(a', κ', η', ξ ∘ Tg⁻¹) ∘ Tg_a = Ξ(a, κ, η, ξ)`** for `a' = g ∗ a` and `η' = η ∘ g⁻¹`. -/
theorem pullbackForm_liftedForm (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hη' : IsContSection u' η') (hm' : IsMatchingSection Y η') (e : ∀ z, (η' (g.φ z) : E) = η z)
    (hξ : IsForm (ComplexAlong.of J hu) ξ) (hξ' : IsForm (ComplexAlong.of J hu') (pushForm g ξ)) :
    (glueCIso hκ hκ' hg hc hgκ).pullbackForm (liftedForm J L h' hβ hu' hκ' η' (pushForm g ξ)) =
      liftedForm J L h hβ hu hκ η ξ := by
  funext z
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
  have hp' := (hc.mem_dom_iff hg p).2 hp
  ext v
  obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb a.toPlumbing) hp).2 v
  have h1 := T_glueCIso (hk := hκ) (hk' := hκ') hg hc hgκ hp v
  have h2 := glueCIso_proj (hk := hκ) (hk' := hκ') hg hc hgκ hp
  have h3 : liftedForm J L h' hβ hu' hκ' η' (pushForm g ξ) (𝒟'.proj a'.toPlumbing (g.φ p))
      ((𝒟'.plumb a'.toPlumbing).dproj (g.φ p) (g.T p v)) =
        liftedForm J L h hβ hu hκ η ξ (𝒟.proj a.toPlumbing p)
          ((𝒟.plumb a.toPlumbing).dproj p v) := by
    rw [liftedForm_apply, liftedForm_apply]
    have h4 : glueFormShift (ComplexAlong.of (X := 𝒟'.glue a' Y.j agreesOn_j) J
        (contMDiff_gluedMap_of h' hβ hu')) hκ' (pushForm g ξ) (𝒟'.proj a'.toPlumbing (g.φ p))
          ((𝒟'.plumb a'.toPlumbing).dproj (g.φ p) (g.T p v)) =
        glueFormShift (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
          (contMDiff_gluedMap_of h hβ hu)) hκ ξ (𝒟.proj a.toPlumbing p)
            ((𝒟.plumb a.toPlumbing).dproj p v) := by
      rw [glueFormShift, glueFormShift, shiftForm_apply, shiftForm_apply, shiftJ_proj hκ' hp',
        shiftJ_proj hκ hp, shiftJ_iso hgκ]
      exact glueForm_glueCIso h h' hβ hg hN hc hab hu hu' hS hS' hξ hξ' hp _
    rw [h4]
    refine transport_congr (Bundle.TotalSpace.ext (gluedMap_proj_iso h h' hβ hg hN hc hp)
      (heq_of_eq ?_)) _
    exact glueSection_glueCIso h h' hβ hg hN hc hu.continuous hu'.continuous hη hm hη' hm' e hp
  have key : ∀ (y y' : 𝒟'.Glued a'.toPlumbing) (w w' : E2), y = y' → w = w' →
      liftedForm J L h' hβ hu' hκ' η' (pushForm g ξ) y w =
        liftedForm J L h' hβ hu' hκ' η' (pushForm g ξ) y' w' := by
    rintro y _ w _ rfl rfl; rfl
  exact (key _ _ _ _ h2 h1).trans h3

end SmallDiskStructure

end GWMemoir.General
