import GWMemoir.NTOnto2

/-!
# The operator along the centre of a tree chart is onto: the transfer to the main component

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = ntD C` along the centre `c = NTCentre.std T {v₀} hmn` of a tree
chart with one main component `v₀`; the generalization of `GWMemoir.P1NCWMain` §2 from
`twoSpheres` to trees.

Let `f` be an element of the fibre `F_c` on level `0` representing a form `ξ` which vanishes on the
ghost components and above the height `43/50` of `v₀`, and `ξ₁` an anti-linear form represented by
`f`.  With the cut-off `χ' = ntMnCut` (the transition in the height from `e₂` between `22/25` and
`9/10`), the form `ntMnForm v₀ ξ₁ = (1 − χ') ξ₁` on `v₀` is anti-linear along `c.u v₀`, and the
transfer `ntPFB f` of the disc blocks of `f` to the atlas `ntCompAtlas` of the component `v₀`
represents it: on the discs of `C.A` centred on `v₀` where `χ' ≠ 0` both `ξ` and the block vanish,
and on the disc of scale `1` at `e₂` (height `> 31/33 > 9/10` on its core) the block and the form
vanish.

## Main results

* `nt_ht_discPt_gt`: on the core of the disc of scale `1` at `±e₂` the height exceeds `31/33`;
  **`nt_cover_high`**: above the height `31/33` a point lies in that core;
* `ntMnCut`, `ntMnForm`, **`ntMnForm_anti`**;
* **`nt_mnForm_isFormRep`**: `ntPFB f` represents `ntMnForm v₀ ξ₁` in the atlas of `v₀`;
  **`nt_pfb_mem`**: it lies in the fibre of that atlas.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Heights on the disc of scale `1` at `±e₂` -/

/-- On the core `r² < 1/8` of the disc of scale `1` at `±e₂` the height exceeds `31/33`. -/
theorem nt_ht_discPt_gt (b : Bool) {p : ℝ × ℝ} (hp : p ∈ discD) :
    31 / 33 < ntHt b (sphere3.discPt (ntSignPt b) 1 p) := by
  rw [ntHt_discPt, lt_div_iff₀ (by positivity)]
  simp only [discD, mem_ofPred_eq] at hp
  nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

/-- **Above the height `31/33` from `±e₂` a point lies in the core of the disc of scale `1` at
`±e₂`.** -/
theorem nt_cover_high (b : Bool) {y : S2} (h : 31 / 33 < ntHt b y) :
    ∃ p ∈ discD, y = sphere3.discPt (ntSignPt b) 1 p := by
  set c : S2 := ntSignPt b
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source := by
    rw [extChartAt_source]
    change y ∈ (stereographic' 2 (-c)).source
    rw [stereographic'_source]
    intro h'
    have h'' : y = -c := h'
    rw [h'', ntHt_eq_inner, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere c] at h
    norm_num at h
  set w := extChartAt 𝓘(ℝ, E2) c y
  have hyw : (extChartAt 𝓘(ℝ, E2) c).symm w = y := (extChartAt 𝓘(ℝ, E2) c).left_inv hy
  have hpl : sphere3.place c 1 (placeInv (X := sphere3) c 1 w) = w :=
    place_placeInv (X := sphere3) c one_ne_zero w
  refine ⟨placeInv (X := sphere3) c 1 w, ?_, ?_⟩
  · have hn := ntPlace_norm c (placeInv (X := sphere3) c 1 w)
    rw [hpl] at hn
    rw [ntHt_eq_inner, ← hyw, ntInner_chart_symm, lt_div_iff₀ (by positivity)] at h
    simp only [discD, mem_ofPred_eq]
    nlinarith
  · change y = (extChartAt 𝓘(ℝ, E2) c).symm (sphere3.place c 1 _)
    rw [hpl, hyw]

/-! ## 2. The form on the main component -/

section Form

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}

set_option quotPrecheck false in
local notation "cs" => NTCentre.std T {v₀} hmn

/-- The cut-off of the transfer: the transition in the height from `e₂` between `22/25` and
`9/10`. -/
def ntMnCut : S2 → ℝ := ntCutS (22 / 25) (9 / 10) true

variable (T) in
/-- `(1 − χ') ξ`, read on the component `v₀`. -/
def ntMnForm (v₀ : Fin (T.k + 1)) (ξ : Form E2 T.X) : Form E2 sphere3 :=
  fun z => (1 - ntMnCut z) • ξ (NTSph.comp T.k v₀ z)

lemma ntMnCut_one {z : S2} (hz : 9 / 10 ≤ ntHt true z) : ntMnCut z = 1 :=
  ntCutS_one (by norm_num) hz

lemma ntMnCut_ht {z : S2} (hz : ntMnCut z ≠ 0) : 22 / 25 < ntHt true z :=
  ntCutS_pos (by norm_num) hz

lemma ntMnForm_zero {ξ : Form E2 T.X} {z : S2} (hz : 9 / 10 ≤ ntHt true z) :
    ntMnForm T v₀ ξ z = 0 := by
  simp [ntMnForm, ntMnCut_one hz]

include hmn in
/-- **`(1 − χ') ξ` is anti-linear along `c.u v₀`** when `ξ` is anti-linear off the nodes. -/
theorem ntMnForm_anti {ξ : Form E2 T.X} (h : IsAntiOff jStd T.X (cs).fold ξ) :
    IsAntiOff jStd sphere3 ((cs).u v₀) (ntMnForm T v₀ ξ) := by
  intro (z : S2) _
  by_cases hz : NTSph.comp T.k v₀ z ∈ T.X.nodalPts
  · obtain ⟨b, hb, rfl⟩ := ntIsEnd_of_nodal v₀ hz
    cases b
    · exact absurd (ntIsEnd_iff.1 hb) (hmn v₀ (Finset.mem_singleton_self _))
    · rw [ntMnForm_zero (by rw [ntHt_signPt]; norm_num)]
      exact Submodule.zero_mem _
  · have h1 := h (NTSph.comp T.k v₀ z) fun q hq hzq => hz ⟨q, hq, hzq⟩
    change (jStd.J ((cs).u v₀ z)).comp ((1 - ntMnCut z) • ξ (NTSph.comp T.k v₀ z)) =
      -(((1 - ntMnCut z) • ξ (NTSph.comp T.k v₀ z)).comp (jStd.J z))
    have h2 : (jStd.J ((cs).fold (NTSph.comp T.k v₀ z))).comp (ξ (NTSph.comp T.k v₀ z)) =
        -((ξ (NTSph.comp T.k v₀ z)).comp ((NTSph.ntJ T.k).J (NTSph.comp T.k v₀ z))) := h1
    rw [(cs).fold_comp_apply, NTSph.ntJ_comp] at h2
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h2, smul_neg]
    rfl

end Form

/-! ## 3. The transfer to the atlas of the main component -/

section Transfer

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn))

set_option quotPrecheck false in
local notation "cs" => NTCentre.std T {v₀} hmn
set_option quotPrecheck false in
local notation "CA" => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀
local notation "FB" => fibreBlocks C.ntAtlas C.δ C.h0 C.hmono
set_option quotPrecheck false in
local notation "PF" => ntPFB (ntPart_hA C) (ntPart_hs0 C) (ntNodeDiscs_std {v₀} hmn) v₀ C.δ
  C.h0 C.hmono

/-- The form of the tree read on `v₀`, in the charts of `S²`, multiplied by `1 − χ'`. -/
lemma nt_mn_formAt (ξ : Form E2 T.X) (z w : S2) :
    formAt (X := sphere3) ((cs).u v₀) z (ntMnForm T v₀ ξ) w =
      (1 - ntMnCut w) • formAt (cs).fold (NTSph.comp T.k v₀ z) ξ (NTSph.comp T.k v₀ w) := by
  rw [← ntFormAt_comp]
  simp only [formAt, ntMnForm, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]

/-- **The transfer represents `(1 − χ') ξ₁` on `v₀`** for an element `f` of the fibre blocks
representing `ξ₁` and a form `ξ` vanishing on the ghost components and above the height `43/50`
of `v₀`. -/
theorem nt_mnForm_isFormRep {f : FB 0} {ξ ξ₁ : Form E2 T.X}
    (hξ : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ f)
    (hξ0 : ∀ w z, (w ≠ v₀ ∨ 43 / 50 ≤ ntHt true z) → ξ (NTSph.comp T.k w z) = 0)
    (hξ₁ : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ₁ f) :
    IsFormRep (A := CA) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntMnForm T v₀ ξ₁)
      (PF 0 f) := by
  refine ⟨fun n d k => ?_, fun j => j.elim0⟩
  rcases ho : (ntCompEquiv C.ntAtlas v₀).symm n with i' | b
  · have hQ : ntIxQ C.ntAtlas v₀ (n, d, k) = some (i'.1, d, k) := by simp [ntIxQ, ho]
    have e : fDiscBlock (A := CA) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (PF 0 f) n d k =
        f.1 (i'.1, d, k) :=
      p1ncbPull_some _ (f := ntIxQ C.ntAtlas v₀) (k := (n, d, k)) (i := (i'.1, d, k)) hQ 0 f.1
    rw [e]
    have hcen : (CA).center n = ntCompCen (Sum.inl i') := by
      rw [ntCompAtlas_center, ho]
    have hsc : (CA).ε n = C.A.ε i'.1 := by
      rw [ntCompAtlas_ε, ho]
      rfl
    filter_upwards [hξ.1 i'.1 d k, hξ₁.1 i'.1 d k] with p h1 h2
    change H.val (f.1 (i'.1, d, k)) p = formDiscRep C.ntAtlas i'.1 d k ξ p at h1
    change H.val (f.1 (i'.1, d, k)) p = formDiscRep C.ntAtlas i'.1 d k ξ₁ p at h2
    set w := sphere3.discPt (ntCompCen (A := C.ntAtlas) (Sum.inl i'))
      (ntCompSc (A := C.ntAtlas) (Sum.inl i')) p with hw
    have hdp : T.X.discPt (C.A.center i'.1) (C.A.ε i'.1) p = NTSph.comp T.k v₀ w :=
      ntDiscPt_inl (A := C.ntAtlas) i' p
    have hcp : C.A.center i'.1 = NTSph.comp T.k v₀ (ntCompCen (A := C.ntAtlas) (Sum.inl i')) :=
      ntCompCen_inl (A := C.ntAtlas) i'
    have hr : ∀ ζ : Form E2 T.X, formDiscRep C.ntAtlas i'.1 d k ζ p = discCut p *
        crd k (formAt (cs).fold (NTSph.comp T.k v₀ (ntCompCen (A := C.ntAtlas) (Sum.inl i'))) ζ
          (NTSph.comp T.k v₀ w) (EuclideanSpace.single d 1)) := by
      intro ζ
      change discCut p * crd k (formAt (cs).fold (C.A.center i'.1) ζ
        (T.X.discPt (C.A.center i'.1) (C.A.ε i'.1) p) (EuclideanSpace.single d 1)) = _
      rw [hdp, hcp]
    have e1 : formDiscRep (CA) n d k (ntMnForm T v₀ ξ₁) p =
        (1 - ntMnCut w) * formDiscRep C.ntAtlas i'.1 d k ξ₁ p := by
      change discCut p * crd k (formAt ((cs).u v₀) ((CA).center n) (ntMnForm T v₀ ξ₁)
        (sphere3.discPt ((CA).center n) ((CA).ε n) p) (EuclideanSpace.single d 1)) = _
      rw [hcen, hsc, hr]
      change discCut p * crd k (formAt ((cs).u v₀) (ntCompCen (A := C.ntAtlas) (Sum.inl i'))
        (ntMnForm T v₀ ξ₁) w (EuclideanSpace.single d 1)) = _
      erw [nt_mn_formAt]
      simp only [smul_apply, map_smul, smul_eq_mul]
      ring
    change H.val (f.1 (i'.1, d, k)) p = formDiscRep (CA) n d k (ntMnForm T v₀ ξ₁) p
    rw [e1]
    by_cases hχ : ntMnCut w = 0
    · rw [hχ, sub_zero, one_mul, h2]
    · have hz : ξ (NTSph.comp T.k v₀ w) = 0 :=
        hξ0 v₀ w (Or.inr (by have := ntMnCut_ht hχ; linarith))
      have h0 : formDiscRep C.ntAtlas i'.1 d k ξ p = 0 := by
        rw [hr]
        simp [formAt, hz]
      rw [← h2, h1, h0, mul_zero]
  · have hQ : ntIxQ C.ntAtlas v₀ (n, d, k) = none := by simp [ntIxQ, ho]
    have e : fDiscBlock (A := CA) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (PF 0 f) n d k = 0 :=
      p1ncbPull_none _ (f := ntIxQ C.ntAtlas v₀) (k := (n, d, k)) hQ 0 f.1
    rw [e]
    refine val_zero_ae.trans (EventuallyEq.of_eq (funext fun p => ?_))
    have hb : b.1 = true := by
      rcases hb' : b.1
      · exact absurd (ntIsEnd_iff.1 (hb' ▸ b.2)) (hmn v₀ (Finset.mem_singleton_self _))
      · rfl
    have hcen : (CA).center n = ntSignPt true := by
      rw [ntCompAtlas_center, ho]
      change ntSignPt b.1 = _
      rw [hb]
    have hsc : (CA).ε n = 1 := by
      rw [ntCompAtlas_ε, ho]
      rfl
    change (0 : ℝ) = discCut p * crd k (formAt ((cs).u v₀) ((CA).center n) (ntMnForm T v₀ ξ₁)
      (sphere3.discPt ((CA).center n) ((CA).ε n) p) (EuclideanSpace.single d 1))
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul]
    rw [hcen, hsc]
    have hz : ntMnForm T v₀ ξ₁ (sphere3.discPt (ntSignPt true) 1 p) = 0 :=
      ntMnForm_zero (le_of_lt (lt_trans (by norm_num)
        (nt_ht_discPt_gt true (discD_of_discCut_ne hp))))
    simp [formAt, hz]

/-- **The transfer lies in the fibre of the atlas of `v₀`.** -/
theorem nt_pfb_mem {f : FB 0} (hf : f ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono)
    {ξ : Form E2 T.X}
    (hξ : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ f)
    (hξ0 : ∀ w z, (w ≠ v₀ ∨ 43 / 50 ≤ ntHt true z) → ξ (NTSph.comp T.k w z) = 0) :
    PF 0 f ∈ fibreSpace jStd (CA) C.δ C.h0 C.hmono := by
  obtain ⟨ξ₁, ha, hξ₁⟩ := (fibreSpace_eq_formsSub jStd C.ntAtlas C.δ C.h0 C.hmono).le hf
  exact formsSub_le jStd (CA) C.δ C.h0 C.hmono
    ⟨ntMnForm T v₀ ξ₁, ntMnForm_anti (hmn := hmn) ha, nt_mnForm_isFormRep C hξ hξ0 hξ₁⟩

end Transfer

end GWMemoir
