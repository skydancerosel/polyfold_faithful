import GWMemoir.NTBundleG1
import GWMemoir.NTTreeSB
import GWMemoir.P1NCRNeck

/-!
# The reading of the centre as a smooth point of the section space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on a chart
`C : NTChart T c` on a tree of round spheres.

The filled section `f′ = ntFillG C hcap e` (`GWMemoir.NTFillG`) takes at each node a point
`eⱼ` of the section space `SC` along the constant map `e₂`; the glued reading
`⊕_{aⱼ}(eⱼ + R₂ⱼ x)` is the reading of the glued map in the chart `φ` of `S²` at `e₂` when `eⱼ` is
the reading `φ ∘ c` of the centre.  Here that reading, cut off away from `-e₂`, is built as a
smooth point of `SC`.

## The reading

* `ntcCut z = β⁺(4 z₂ + 1)` (`1` on `z₂ ≥ 0`, `0` on `z₂ ≤ -1/4`), `ntcF = ntcCut · φ`:
  smooth on `S²` (`contMDiff_ntcF`), `ntcF = φ` near every point with `z₂ > 0`
  (`ntcF_eventuallyEq`), `ntcF(e₂) = 0`;
* `ntcSec c = ntcF ∘ c.fold`, a smooth section along the constant map `e₂` with matching values
  at the nodes (`contMDiff_ntcSec`, `ntcSec_matching`);
* **`ntcE C`**: its tuple of local representatives, an element of `SC` (`ntcE_isRep`), and a
  smooth point (**`ntcE_smooth`**).

## `D eⱼ` near the discs

`NTCentreUp C`: the centre maps the necks of `C` into the upper hemisphere `z₂ > 0`.  It holds for
the centres `NTCentre.std` (identity on the main components, `ntCentreUp_std`), in particular for
`ntCentre2` and `ntCentre3`.  Under it the form `½ (d ξ + J₀ dξ j)` of `ξ = ntcSec c` vanishes on
the necks, since `φ` and `c` are holomorphic (`ntc_projF_neck`), so:

* **`ntDeNear_ntcE`**: `NTDeNear C (fun _ => ntcE C) s₁` for every `s₁ ≥ 0` (the neck rows of
  `D eⱼ` vanish on the whole of every neck);
* **`nt_fillG_zero_iff_core_centre`**: `GWMemoir.nt_fillG_zero_iff_core` with `eⱼ = ntcE C`, without
  the hypothesis `NTDeNear`;
* **`nt_fillG_zero_iff_core_sphTree2_centre`**, **`nt_fillG_zero_iff_core_chain3_centre`**: the
  hypotheses hold together with `eⱼ = ntcE C` at points `(a, 0)` of `O`.

## The section read by the glued neck

* `ntc_isRep_node`: `eⱼ + R₂ⱼ x` (with `eⱼ = ntcE C`) represents
  `ntcF ∘ c.fold + χ₄ⱼ Γ η_x`, `η_x` the section of `x`; this is the section whose glued neck
  reading enters `NTGlHolMid`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (Van glLength isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The chart at `e₂`, cut off away from `-e₂` -/

/-- `ψ(z) = β⁺(4 z₂ + 1)`: `1` on `z₂ ≥ 0`, `0` on `z₂ ≤ -1/4`. -/
def ntcCut (z : S2) : ℝ := Real.smoothTransition (4 * (z : E3) 2 + 1)

/-- **The chart at `e₂`, cut off away from `-e₂`**: `ntcF = ψ φ`. -/
def ntcF (z : S2) : E2 := ntcCut z • φp z

lemma ntcCut_one {z : S2} (h : 0 ≤ (z : E3) 2) : ntcCut z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma ntcCut_zero {z : S2} (h : (z : E3) 2 ≤ -1 / 4) : ntcCut z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma ntc_contMDiff_coord : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun z : S2 => (z : E3) 2) :=
  contMDiff_ntHt true

lemma contMDiff_ntcCut : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ntcCut := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun z : S2 => 4 * (z : E3) 2 + 1) :=
    ((contMDiff_const (c := (4 : ℝ))).mul ntc_contMDiff_coord).add contMDiff_const
  exact Real.smoothTransition.contDiff.comp_contMDiff h

lemma ntc_neg_pt2_coord : (((-pt 2 : S2) : S2) : E3) 2 = -1 := by
  simp [pt]

lemma ntc_ne_neg_pt2 {z : S2} (h : -1 < (z : E3) 2) : z ≠ -pt 2 := by
  rintro rfl
  rw [ntc_neg_pt2_coord] at h
  exact lt_irrefl _ h

/-- `ntcF = φ` near every point of the upper hemisphere `z₂ > 0`. -/
lemma ntcF_eventuallyEq {z : S2} (h : 0 < (z : E3) 2) : ntcF =ᶠ[𝓝 z] (φp : S2 → E2) := by
  have ho : IsOpen {y : S2 | 0 < (y : E3) 2} :=
    isOpen_lt continuous_const ntc_contMDiff_coord.continuous
  filter_upwards [ho.mem_nhds h] with y hy
  rw [ntcF, ntcCut_one (le_of_lt hy), one_smul]

theorem contMDiff_ntcF : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ntcF := by
  intro z
  by_cases hz : (z : E3) 2 < -1 / 4
  · have ho : IsOpen {y : S2 | (y : E3) 2 < -1 / 4} :=
      isOpen_lt ntc_contMDiff_coord.continuous continuous_const
    have hev : ntcF =ᶠ[𝓝 z] fun _ => (0 : E2) := by
      filter_upwards [ho.mem_nhds hz] with y hy
      rw [ntcF, ntcCut_zero hy.le, zero_smul]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  · have hs : z ∈ (φp).source := p1ng_mem_source (ntc_ne_neg_pt2 (by linarith))
    have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp : S2 → E2) z :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact (contMDiff_ntcCut z).smul hφ

lemma ntcF_pt2 : ntcF (pt 2) = 0 := by
  rw [ntcF, p1ng_phi_pt2, smul_zero]

/-- **`φ` is holomorphic**: `dF(j v) = J₀ dF(v)` for `F = ntcF` at a point with `z₂ > 0`. -/
lemma ntcF_holo {z : S2} (h : 0 < (z : E3) 2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ntcF z (jStdMap z v) =
      p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ntcF z v) := by
  have hs : z ∈ (φp).source := p1ng_mem_source (ntc_ne_neg_pt2 (by linarith))
  rw [(ntcF_eventuallyEq h).mfderiv_eq, mfderiv_extChartAt_eq_tcc (pt 2 : S2) hs]
  exact p1nc_tcc_j hs v

/-! ## 2. The section along the constant map -/

section Sec

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- **The reading of the centre in the chart at `e₂`**, cut off away from `-e₂`:
`ξ_c = ψ(c) φ(c)`, a section along the constant map `e₂`. -/
def ntcSec : Section E2 T.X := fun y => ntcF (c.fold y)

theorem contMDiff_ntcSec : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ntcSec c) :=
  contMDiff_ntcF.comp c.contMDiff_fold

theorem ntcSec_matching : IsMatchingSection T.X (ntcSec c) := fun x y h => by
  change ntcF (c.fold x) = ntcF (c.fold y)
  rw [c.fold_matching h]

/-- The section vanishes at the nodal points. -/
theorem ntcSec_nodal {x : T.X.S} (hx : x ∈ T.X.nodalPts) : ntcSec c x = 0 := by
  change ntcF (c.fold x) = 0
  rw [c.fold_nodal hx, ntcF_pt2]

/-- **The form `½ (dξ + J₀ dξ j)` of `ξ = ntcSec c` vanishes where `c` takes values with
`z₂ > 0`**: `φ` and `c` are holomorphic. -/
theorem ntc_projF_zero {y : T.X.S} (hy : 0 < (c.fold y : E3) 2) :
    projF (jStd.J (pt 2 : S2)) (dForm (ntcSec c)) y = 0 := by
  have hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ntcF (c.fold y) :=
    (contMDiff_ntcF (c.fold y)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold y :=
    (c.contMDiff_fold y).mdifferentiableAt (by simp)
  have hd : dForm (ntcSec c) y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ntcF (c.fold y)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold y) := mfderiv_comp y hF hc
  ext1 v
  set Df : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ntcF (c.fold y) with hDf
  set Dc : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold y with hDc
  have hd' : (dForm (ntcSec c) y : E2 →L[ℝ] E2) = Df.comp Dc := hd
  change (1 / 2 : ℝ) • ((dForm (ntcSec c) y : E2 →L[ℝ] E2) v +
    jStd.J (pt 2 : S2) ((dForm (ntcSec c) y : E2 →L[ℝ] E2) (T.X.j.J y v))) = 0
  rw [hd']
  change (1 / 2 : ℝ) • (Df (Dc v) + jStd.J (pt 2 : S2) (Df (Dc (T.X.j.J y v)))) = 0
  have h1 : Dc (T.X.j.J y v) = jStdMap (c.fold y) (Dc v) := c.fold_holo y v
  have h2 : ∀ w, Df (jStdMap (c.fold y) w) = p1ncJ0 (Df w) := ntcF_holo hy
  rw [h1, h2, ← p1ncs_J0, p1ncJ0_sq, add_neg_cancel, smul_zero]

end Sec

/-! ## 3. The reading as a smooth point of the section space -/

section Elt

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-- The level-`M` blocks of `ξ_c = ntcSec c`. -/
abbrev ntcBlocks (M : ℕ) : (blocks C.A C.δ C.h0 C.hmono) M :=
  ntSmoothBlocksL T.chartsOnto (contMDiff_ntcSec c) (T.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono M
    (C.hδ M)

/-- **The reading of the centre as a point of `SC`**: the local representatives of
`ξ_c = ψ(c) φ(c)`. -/
def ntcE : SC 0 :=
  ⟨ntcBlocks C 0, ntSmoothBlocksL_mem_sectionSpace T.chartsOnto (contMDiff_ntcSec c)
    (T.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono (ntcSec_matching c) (C.hδ 0)⟩

lemma ntcE_val : (ntcE C).1 = ntcBlocks C 0 := rfl

/-- `ntcE C` represents `ξ_c`. -/
theorem ntcE_isRep : IsRep (ntcSec c) (ntcE C).1 :=
  ntIsRep_smoothBlocksL T.chartsOnto (contMDiff_ntcSec c) (T.ntNeckSymmSmooth C.hA) C.δ C.h0
    C.hmono (C.hδ 0)

/-- **`ntcE C` is a smooth point of `SC`.** -/
theorem ntcE_smooth :
    ntcE C ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun M => ?_
  refine (ScBanach.ofSubspace_mem_range_toBase_iff (ntPart_secDense C)).2 ⟨ntcBlocks C M, ?_⟩
  exact ntToBase_smoothBlocksL T.chartsOnto (contMDiff_ntcSec c) (T.ntNeckSymmSmooth C.hA) C.δ
    C.h0 C.hmono M (C.hδ M) (C.hδ 0)

/-- **The centre maps the necks into the upper hemisphere** `z₂ > 0`. -/
def NTCentreUp : Prop :=
  ∀ j (p : ℝ × ℝ), C.A.s0 j ≤ p.1 → 0 < (c.fold (T.X.polar (C.A.hol j) p) : E3) 2

/-- The form `½ (dξ_c + J₀ dξ_c j)` vanishes on the necks under `NTCentreUp`. -/
theorem ntc_projF_neck (hU : NTCentreUp C) (j : Fin C.A.nn) (p : ℝ × ℝ) (hp : C.A.s0 j ≤ p.1) :
    projF (jStd.J (pt 2 : S2)) (dForm (ntcSec c)) (T.X.polar (C.A.hol j) p) = 0 :=
  ntc_projF_zero c (hU j p hp)

/-- `D eⱼ` for `eⱼ = ntcE C` is `linOpN` of the representatives. -/
lemma ntc_T_zero (j : Fin T.k) :
    (((TT j) 0 0 (ntcE C)).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) =
      linOpN T.chartsOnto C.G C.δ C.h0 C.hmono (jStd.J (pt 2 : S2)) (ntcE C).1 := by
  rw [(ntFiMod C j).zero]
  exact toBase_linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 _ _

/-- **`D eⱼ` has no neck rows for `eⱼ = ntcE C`** under `NTCentreUp`: the form
`½ (dξ_c + J₀ dξ_c j)` vanishes on the necks. -/
theorem ntc_De_neck_zero (hU : NTCentreUp C) (j : Fin T.k) (o : Fin C.A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((((TT j) 0 0 (ntcE C)).1).2 (o, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := by
  have hc : IsContSection (fun _ : T.X.S => (pt 2 : S2)) (ntcSec c) :=
    isContSection_of_const (fun _ => rfl) (contMDiff_ntcSec c).continuous
  have hR := isFormRep_linOpN T.chartsOnto (T.neckSmooth_of_isStdNeck C.hA) C.G hc
    (ntcE_isRep C) (jStd.J (pt 2 : S2))
  have hz : formNeckRep C.A o k (projF (jStd.J (pt 2 : S2)) (dForm (ntcSec c))) = 0 :=
    p1ncq_formNeckRep_zero o k fun p hp => ntc_projF_neck C hU o p hp.le
  rw [ntc_T_zero C j]
  have h2 := hR.2 o k
  rw [hz] at h2
  exact h2

/-- **`NTDeNear` for the reading of the centre**: under `NTCentreUp`, for every `s₁ ≥ 0`. -/
theorem ntDeNear_ntcE (hU : NTCentreUp C) (s₁ : ℝ) : NTDeNear C (fun _ => ntcE C) s₁ :=
  fun j k => ⟨Neck.van_of_ae (ntc_De_neck_zero C hU j _ k) fun _ _ => rfl,
    Neck.van_of_ae (ntc_De_neck_zero C hU j _ k) fun _ _ => rfl⟩

end Elt

/-! ## 4. `NTCentreUp` for the centres `NTCentre.std` -/

section Std

variable {m : ℕ} {T : SphTree m} {main : Finset (Fin (T.k + 1))}
  {hm : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts}

/-- **`NTCentreUp` holds for the centres `NTCentre.std`**: on a main component the centre is the
identity and every nodal point is `e₂` (the necks lie at height `≥ 9/10`), on the others it is
`e₂`. -/
theorem ntCentreUp_std (C : NTChart T (NTCentre.std T main hm)) : NTCentreUp C := by
  intro j p hp
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p hp
  rw [hz, NTCentre.fold_comp_apply]
  by_cases hv : vb.1 ∈ main
  · rw [NTCentre.std_u_main hv]
    obtain ⟨v, b⟩ := vb
    cases b
    · exact absurd (hvb ▸ C.node_nodal j) (hm v hv)
    · simp only [ntHt_true] at hh
      change 0 < (z : E3) 2
      linarith
  · rw [NTCentre.u_ghost _ (by exact hv)]
    simp [pt]

theorem ntCentreUp_two (C : NTChart sphTree2 ntCentre2) : NTCentreUp C := ntCentreUp_std C

theorem ntCentreUp_three (C : NTChart chain3 ntCentre3) : NTCentreUp C := ntCentreUp_std C

end Std

/-! ## 5. The zeros of `f′` on `O` with the reading of the centre -/

section Zeros

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The zeros of `f′` on `O` over `a ≠ 0`, with `eⱼ` the reading of the centre**:
`GWMemoir.nt_fillG_zero_iff_core` for `eⱼ = ntcE C`, where `NTDeNear` is `ntDeNear_ntcE`. -/
theorem nt_fillG_zero_iff_core_centre (hU : NTCentreUp C) (hb : NTCapBall C (ntPtdRad C hcap))
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : ∀ j, p.1 j ≠ 0) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁) (hR : ∀ j, s₁ + 1 < glLength (p.1 j) / 2)
    (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ) (hσ2 : ∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') :
    ntFillG C hcap (fun _ => ntcE C) p = 0 ↔
      ntIsFar σ ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) ∧
        NTGlHolMid C (fun _ => ntcE C) p s₁ :=
  nt_fillG_zero_iff_core C hcap hb _ hp hpa hO ha hs₁ hR hσ1 hσ2 (ntDeNear_ntcE C hU s₁)

end Zeros

/-! ## 6. The section read by the glued neck -/

section Rep

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The value of `R₂ⱼ` on `E_c` is the multiplication by `χ₄ⱼ Γ` on representatives. -/
lemma ntc_FiDn_val (j : Fin T.k) (x : (ntEuSc C) 0) :
    (ntFiDn C j 0 x).1 = ntThDown C (ntNChi4_for C j) 0 x.1 := by
  rw [← ntDnB_zero]
  rfl

/-- **The section read by the glued neck at the node `j`**: `eⱼ + R₂ⱼ x` represents
`ntcF ∘ c.fold + χ₄ⱼ Γ η_x`, with `η_x = ntKEta C x` the section of `x`. -/
theorem ntc_isRep_node (j : Fin T.k) (x : (ntEuSc C) 0) :
    IsRep (ntcSec c + ntDown c (ntNChi4 T j) (ntKEta C x)) (ntcE C + ntFiDn C j 0 x).1 := by
  have h := ntDown_isRep C (ntNChi4_for C j) (ntKEta_spec C x).2.2.1
  rw [← ntc_FiDn_val] at h
  exact (ntcE_isRep C).add h

/-- **The glued neck reading of a represented section**: if `v` represents `ζ`, the glued
reading `β_a w⁺ + (1 - β_a) τ w⁻` of `v` at the necks `jx`, `jy` is, almost everywhere,
`β_a(s) ρ_{jx}(s, t) + (1 - β_a(s)) ρ_{jy}(R - s, ϑ - t)` with `ρ` the neck representatives of
`ζ` (`neckRep`). -/
lemma ntc_glueW_val (R ϑ : ℝ) (jx jy : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2))
    {ζ : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hr : IsRep ζ v) :
    (H.val (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 k v) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun x => Neck.βa Neck.stdCutoff R x.1 * neckRep C.A jx k ζ x +
        (1 - Neck.βa Neck.stdCutoff R x.1) * neckRep C.A jy k ζ (Neck.rfT R ϑ x) := by
  have hy : (fun x => H.val (neckBlock v jy k).2 (Neck.rfT R ϑ x)) =ᵐ[cyl]
      fun x => neckRep C.A jy k ζ (Neck.rfT R ϑ x) :=
    (Neck.measurePreserving_rfT R ϑ).quasiMeasurePreserving.ae_eq (hr.2 jy k).2
  filter_upwards [Neck.val_mulHL_add (Neck.m1 isCutoff_stdCutoff R (3 + 0))
      (Neck.m2 isCutoff_stdCutoff R (3 + 0)) (ntWP C.δ C.h0 C.hmono jx 0 k v)
      (ntWN C.δ C.h0 C.hmono R ϑ jy 0 k v),
    Neck.val_reflH R ϑ (neckWL C.δ C.h0 C.hmono 0 (jy, k) v), (hr.2 jx k).2, hy]
    with x h1 h2 h3 h4
  change valCLM _ _ ((Neck.mulHL _ _ (ntWP C.δ C.h0 C.hmono jx 0 k v)) +
    (Neck.mulHL _ _ (ntWN C.δ C.h0 C.hmono R ϑ jy 0 k v))) x = _
  rw [h1]
  change _ * H.val (neckBlock v jx k).2 x + _ * valCLM _ _ (Neck.reflH R ϑ _) x = _
  rw [h3]
  congr 2
  exact h2.trans h4

end Rep

end GWMemoir

/-- **The hypotheses of `nt_fillG_zero_iff_core`, `nt_fillG_zero_dbar` and
`nt_fillG_eq_zero_of_dbar` hold on `sphTree2` with `eⱼ` the reading of the centre**: on the chart
of `nt_exists_chart_sphTree2` (local addition `p1NLoc`), `NTCapBall` and `NTCentreUp` hold and
there is a point `(a, 0)` of `O` with the remaining hypotheses (`NTZeroHyp` included), for
`eⱼ = ntcE C`, a smooth point of the section space. -/
theorem GWMemoir.nt_fillG_zero_iff_core_sphTree2_centre :
    ∃ (C : GWMemoir.NTChart GWMemoir.sphTree2 GWMemoir.ntCentre2)
      (hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre2), C.L = GWMemoir.p1NLoc ∧
      GWMemoir.NTCapBall C (GWMemoir.ntPtdRad C hcap) ∧ GWMemoir.NTCentreUp C ∧
      GWMemoir.ntcE C ∈ (GWMemoir.sectionSc C.A C.δ C.h0 C.hmono
        (GWMemoir.ntPart_secDense C)).smooth ∧
      ∃ (p : (GWMemoir.parDom (Fin GWMemoir.sphTree2.k → ℂ) (GWMemoir.ntEuSc C)) 0) (s₁ σ : ℝ),
        p ∈ GWMemoir.ppDom (Fin GWMemoir.sphTree2.k → ℂ) (GWMemoir.ntEuSc C) (GWMemoir.ntA0 C)
          {x | ‖x‖ < GWMemoir.ntPtdRad C hcap} ∧
        ‖p.1‖ < GWMemoir.ntSpA1 C ∧
        GWMemoir.ntProj C GWMemoir.Neck.isCutoff_stdCutoff p.1 p.2 = p.2 ∧ (∀ j, p.1 j ≠ 0) ∧
        1 ≤ s₁ ∧ (∀ j, s₁ + 1 < GWMemoir.Neck.glLength (p.1 j) / 2) ∧
        (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
        (∀ j j', σ + 2 < GWMemoir.Neck.glLength (p.1 j) / 2 + C.A.s0 j') ∧
        GWMemoir.NTDeNear C (fun _ => GWMemoir.ntcE C) s₁ ∧ GWMemoir.NTZeroHyp C hcap p.2 := by
  obtain ⟨C, hcap, hL, hb, p, s₁, σ, h1, h2, h3, h4, h5, h6, h7, h8, -, hZ⟩ :=
    GWMemoir.nt_fillG_zero_iff_core_sphTree2
  exact ⟨C, hcap, hL, hb, GWMemoir.ntCentreUp_two C, GWMemoir.ntcE_smooth C, p, s₁, σ, h1, h2,
    h3, h4, h5, h6, h7, h8, GWMemoir.ntDeNear_ntcE C (GWMemoir.ntCentreUp_two C) s₁, hZ⟩

/-- **The same on `chain3`.** -/
theorem GWMemoir.nt_fillG_zero_iff_core_chain3_centre :
    ∃ (C : GWMemoir.NTChart GWMemoir.chain3 GWMemoir.ntCentre3)
      (hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre3), C.L = GWMemoir.p1NLoc ∧
      GWMemoir.NTCapBall C (GWMemoir.ntPtdRad C hcap) ∧ GWMemoir.NTCentreUp C ∧
      GWMemoir.ntcE C ∈ (GWMemoir.sectionSc C.A C.δ C.h0 C.hmono
        (GWMemoir.ntPart_secDense C)).smooth ∧
      ∃ (p : (GWMemoir.parDom (Fin GWMemoir.chain3.k → ℂ) (GWMemoir.ntEuSc C)) 0) (s₁ σ : ℝ),
        p ∈ GWMemoir.ppDom (Fin GWMemoir.chain3.k → ℂ) (GWMemoir.ntEuSc C) (GWMemoir.ntA0 C)
          {x | ‖x‖ < GWMemoir.ntPtdRad C hcap} ∧
        ‖p.1‖ < GWMemoir.ntSpA1 C ∧
        GWMemoir.ntProj C GWMemoir.Neck.isCutoff_stdCutoff p.1 p.2 = p.2 ∧ (∀ j, p.1 j ≠ 0) ∧
        1 ≤ s₁ ∧ (∀ j, s₁ + 1 < GWMemoir.Neck.glLength (p.1 j) / 2) ∧
        (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
        (∀ j j', σ + 2 < GWMemoir.Neck.glLength (p.1 j) / 2 + C.A.s0 j') ∧
        GWMemoir.NTDeNear C (fun _ => GWMemoir.ntcE C) s₁ ∧ GWMemoir.NTZeroHyp C hcap p.2 := by
  obtain ⟨C, hcap, hL, hb, p, s₁, σ, h1, h2, h3, h4, h5, h6, h7, h8, -, hZ⟩ :=
    GWMemoir.nt_fillG_zero_iff_core_chain3
  exact ⟨C, hcap, hL, hb, GWMemoir.ntCentreUp_three C, GWMemoir.ntcE_smooth C, p, s₁, σ, h1, h2,
    h3, h4, h5, h6, h7, h8, GWMemoir.ntDeNear_ntcE C (GWMemoir.ntCentreUp_three C) s₁, hZ⟩
