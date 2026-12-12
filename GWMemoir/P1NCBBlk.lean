import GWMemoir.P1NCBOp

/-!
# The section of a ghost-bubble chart over `a = 0`: the blocks on the discs of the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Definition 3.6 (3) (p. 65) and Prop 4.23 (p. 118), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, at the centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`, with
the local addition `p1NLoc`.

Let `A` be an atlas of the constant map `e₂` with the standard neck charts and `s₀ ≥ 1`, and
`B = p1ncbAtlas hA hs0` the atlas of the identity of `S²` made of its discs on the main sphere.

* `p1ncbRS : E_{u₀} → H^{3,δ₀}_c(S², TS²)`, the sc-operator `η ↦ (1 − χ₄) η`;
  `p1ncbRF`, the sc-operator `ξ ↦ (1 − χ₄²) ξ` from the fibre over the identity of `S²` to the
  fibre blocks at `u₀`.
* `p1ncbM = p1ncbRF ∘ S2Q.qF ∘ p1ncbRS`, and `p1ncbRad = qRad / (‖p1ncbRS‖ + 1) > 0`.
* **`p1ncb_blk`**: `P1NCSBlk hA δ h0 hmono hD p1ncbRad p1ncbM`.
* **`p1ncb_discPart`**, **`p1ncb_hasRep`**: the part of the section on the discs of the main
  sphere, and the representatives of `f_{u₀}(η_x)` for `‖x‖ < p1ncbRad`.
* `p1ncbFill e`, **`isScSmooth_p1ncbFill`**, **`p1ncbFill_ext`**, **`p1ncbFill_coe`**: the
  filled section of the chart is sc-smooth on `{|a| < a₀} × {‖x‖ < p1ncbRad}`, extends the
  section over `a = 0`, and is `p1ncgFill e` in the blocks.
* **`p1ncb_exists_chart`**: the statement for an atlas with the standard neck charts starting at
  `s₀ = 1`, gluing charts and the stabilization point in a disc (the atlas of
  `GWMemoir.p1n_exists_atlas`, as in `GWMemoir.p1n_exists_chart` and
  `GWMemoir.p1nf_exists_chart`), with the weights `nodeWeights`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Blk

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "BB" => p1ncbAtlas hA hs0
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FS" => S2Q.qFibSc jStd contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono

/-! ## 1. The operators between the spaces -/

/-- The transfer maps `E_{u₀}` into the sections along the identity of `S²`. -/
lemma p1ncbRSB_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ p1NEu hA δ h0 hmono) :
    p1ncbRSB hA hs0 δ h0 hmono 0 v ∈ sectionSpace BB δ h0 hmono := by
  obtain ⟨η, hc, -, hr, -⟩ := (mem_p1NEu_iff hA δ h0 hmono).1 hv
  rw [S2Q.q_sectionSpace_eq contMDiff_ncMU BB δ h0 hmono]
  exact ⟨p1ncsDiscSec η, p1ncb_cont hc, fun x y hxy => absurd hxy (notMem_empty _),
    p1ncbRSB_rep hA hs0 δ h0 hmono hr⟩

/-- **`η ↦ (1 − χ₄) η`**, from `E_{u₀}` to `H^{3,δ₀}_c(S², TS²)` at the identity. -/
def p1ncbRS : ScOperator EU SB :=
  (p1ncbRSB hA hs0 δ h0 hmono).restrict (p1n_isScSubspace_Eu hA δ h0 hmono hD)
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_ncMU BB
      (p1ncb_discsInCharts hA hs0) δ h0 hmono)
    fun _ hv => p1ncbRSB_mem hA δ h0 hmono hs0 hv

lemma p1ncbRS_coe (x : EU 0) :
    (p1ncbRS hA δ h0 hmono hD hs0 0 x).1 = p1ncbRSB hA hs0 δ h0 hmono 0 x.1 := rfl

/-- **`ξ ↦ (1 − χ₄²) ξ`**, from the fibre over the identity of `S²` to the fibre blocks at
`u₀`. -/
def p1ncbRF : ScOperator FS FB :=
  (p1ncbRFB hA hs0 δ h0 hmono).comp (p1ncbIncl _)

lemma p1ncbRF_apply (y : FS 0) :
    p1ncbRF hA δ h0 hmono hs0 0 y = p1ncbRFB hA hs0 δ h0 hmono 0 y.1 := rfl

/-! ## 2. The map and the radius -/

/-- Glue data of the atlas of `S²`. -/
def p1ncbGlue : GlueData BB := (exists_glueData sphere3_chartsOnto BB rfl).some

/-- **The blocks of the section on the discs of the main sphere**:
`M = (1 − χ₄²) ∘ qF ∘ (1 − χ₄)`. -/
def p1ncbM (x : EU 0) : FB 0 :=
  p1ncbRF hA δ h0 hmono hs0 0
    (S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
      δ h0 hmono (p1ncbRS hA δ h0 hmono hD hs0 0 x))

/-- **The radius**: `qRad / (‖R_S‖ + 1)`. -/
def p1ncbRad : ℝ :=
  S2Q.qRad contMDiff_ncMU (p1ncb_discsInCharts hA hs0) jStd p1NLoc /
    (‖p1ncbRS hA δ h0 hmono hD hs0 0‖ + 1)

lemma p1ncbRad_pos : 0 < p1ncbRad hA δ h0 hmono hD hs0 :=
  div_pos (S2Q.qRad_pos contMDiff_ncMU (p1ncb_discsInCharts hA hs0) jStd p1NLoc)
    (by positivity)

/-- On the ball of radius `p1ncbRad`, `(1 − χ₄) η_x` lies in the ball of radius `qRad`. -/
lemma p1ncbRS_norm_lt {x : EU 0} (hx : ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0) :
    ‖p1ncbRS hA δ h0 hmono hD hs0 0 x‖ <
      S2Q.qRad contMDiff_ncMU (p1ncb_discsInCharts hA hs0) jStd p1NLoc := by
  have h1 := (p1ncbRS hA δ h0 hmono hD hs0 0).le_opNorm x
  have h2 : 0 < ‖p1ncbRS hA δ h0 hmono hD hs0 0‖ + 1 := by positivity
  rw [p1ncbRad, lt_div_iff₀ h2] at hx
  nlinarith [norm_nonneg x, norm_nonneg (p1ncbRS hA δ h0 hmono hD hs0 0)]

/-- **The blocks of the section on the discs of the main sphere**: `p1ncbM` is sc-smooth on
the ball of radius `p1ncbRad` of `E_{u₀}`, and there `p1ncbM x` is the tuple of representatives
of the form `p1ncsDiscForm η_x`, which is anti-linear off the nodes. -/
theorem p1ncb_blk :
    P1NCSBlk hA δ h0 hmono hD (p1ncbRad hA δ h0 hmono hD hs0) (p1ncbM hA δ h0 hmono hD hs0) := by
  have hU : IsScDomain EU {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0} := by
    have h := (isScDomain_univ EU).inter_isOpen (p1ncs_isOpen_ball hA δ h0 hmono hD
      (p1ncbRad hA δ h0 hmono hD hs0))
    rwa [univ_inter] at h
  have key : ∀ x : EU 0, ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0 →
      IsAntiOff jStd twoSpheres p1NFold (p1ncsDiscForm (p1NEta hA δ h0 hmono hD x)) ∧
      IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1ncsDiscForm (p1NEta hA δ h0 hmono hD x)) (p1ncbM hA δ h0 hmono hD hs0 x) := by
    intro x hx
    obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
    have hc' := p1ncb_cont hc
    have hr' : IsRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1ncsDiscSec (p1NEta hA δ h0 hmono hD x)) (p1ncbRS hA δ h0 hmono hD hs0 0 x).1 :=
      p1ncbRSB_rep hA hs0 δ h0 hmono hr
    have hn := p1ncbRS_norm_lt hA δ h0 hmono hD hs0 hx
    have hball : p1ncbRS hA δ h0 hmono hD hs0 0 x ∈
        ball (0 : SB 0) (S2Q.qRad contMDiff_ncMU (p1ncb_discsInCharts hA hs0) jStd p1NLoc) := by
      rw [mem_ball, dist_zero_right]; exact hn
    refine ⟨p1ncb_anti (S2Q.qFu_isAntiOff_of_small jStd p1NLoc contMDiff_ncMU
      (p1ncb_discsInCharts hA hs0) _ fun i p hp =>
        (S2Q.q_small_of_norm_lt contMDiff_ncMU (p1ncb_discsInCharts hA hs0) jStd p1NLoc
          hc' hr' hn i p hp).trans (half_le_self (S2Q.qBlkEps_pos jStd p1NLoc contMDiff_ncMU
            (p1ncb_discsInCharts hA hs0)).le)), ?_⟩
    exact p1ncbRFB_rep hA hs0 δ h0 hmono
      (S2Q.qF_rep_ball jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
        (p1ncbGlue hA hs0) δ h0 hmono hc' hball hr')
  refine ⟨?_, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩
  have h1 := IsScSmooth.comp hU (isScDomain_univ _)
    (S2Q.isScSmooth_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
      (p1ncbGlue hA hs0) δ h0 hmono)
    ((p1ncbRS hA δ h0 hmono hD hs0).isScSmooth hU) (mapsTo_univ _ _)
  exact (IsScSmooth.comp hU (isScDomain_univ _)
    ((p1ncbRF hA δ h0 hmono hs0).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)).congr hU
    fun x _ => rfl

end Blk

/-! ## 3. The section and the filled section -/

section Fill

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- The part of the section on the discs of the main sphere, `(1 − χ₂²) M`. -/
def p1ncbN (x : EU 0) : FU 0 :=
  p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0 0 (p1ncbM hA δ h0 hmono hD hs0 x)

/-- **The part of the section on the discs of the main sphere**, on the ball of radius
`p1ncbRad`. -/
theorem p1ncb_discPart :
    P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 (p1ncbRad hA δ h0 hmono hD hs0)
      (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) :=
  p1ncs_discPart_of_blk hA δ h0 hmono hD hG hδ hδ0 hs0 (p1ncb_blk hA δ h0 hmono hD hs0)

include G hG hδ hδ0 in
/-- **The form `f_{u₀}(η_x)` has representatives** for `‖x‖ < p1ncbRad`. -/
theorem p1ncb_hasRep (x : EU 0) (hx : ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0) :
    P1NCHasRep hA δ h0 hmono hD x :=
  p1ncs_hasRep hA δ h0 hmono hD G hG hδ hδ0 hs0 (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0)
    x hx

/-- **The filled section of the chart**, for a point `e` of the sections along the constant
map. -/
def p1ncbFill (e : SE 0) : (linFamDom EU) 0 → FU 0 :=
  p1ncgFillOf hA δ h0 hmono hD G hG hδ hδ0
    (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0)) e

/-- **The filled section is sc-smooth** on `{|a| < a₀} × {‖x‖ < p1ncbRad}`, for a smooth point
`e`. -/
theorem isScSmooth_p1ncbFill {e : SE 0} (he : e ∈ (SE).smooth) :
    IsScSmooth (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0})
      (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) :=
  isScSmooth_p1ncsFill hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0) he

/-- **The filled section extends the section over `a = 0`.** -/
theorem p1ncbFill_ext (e : SE 0) :
    P1NCExt hA δ h0 hmono hD (p1ncbRad hA δ h0 hmono hD hs0) fun p =>
      (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e p).1 :=
  p1ncsFill_ext hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0) e

/-- **In the blocks the filled section is `p1ncgFill e`** on the ball. -/
theorem p1ncbFill_coe (e : SE 0) (a : ℂ) {x : EU 0}
    (hx : ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0) :
    (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e (a, x)).1 =
      p1ncgFill hA δ h0 hmono hD G hG hδ hδ0 e (a, x) :=
  p1ncsFill_coe hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0) e a hx

end Fill

/-! ## 4. The statement for an atlas that exists -/

/-- **The section of a ghost-bubble chart over `a = 0` and its filling**: there is an atlas of
the constant map `e₂` with the standard neck charts starting at `s₀ = 1`, gluing charts and the
stabilization point in a disc such that, with the weights `nodeWeights` and the density
`p1n_dense`, for some `r > 0`:

* there is a map `M` with `P1NCSBlk … r M`;
* the form `f_{u₀}(η_x)` has representatives for `‖x‖ < r`;
* for all glue data and every smooth point `e` of the sections along the constant map there is
  a map into the fibre at `u₀`, sc-smooth on `{|a| < a₀} × {‖x‖ < r}`, which extends the
  section over `a = 0` and is `p1ncgFill e` in the blocks. -/
theorem p1ncb_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧ ∃ r : ℝ, 0 < r ∧
      (∃ M, P1NCSBlk hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r M) ∧
      (∀ x : (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)) 0, ‖x‖ < r →
        P1NCHasRep hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) x) ∧
      ∀ (G : GlueDataN A)
        (e : (secScN jStd (neckSmooth_of_isStdNeck hA) G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0),
        e ∈ (secScN jStd (neckSmooth_of_isStdNeck hA) G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG).smooth →
        ∃ f : (linFamDom (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1))) 0 →
            (p1ncgFib hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hG
              nodeWeights_spec.2.2 nodeWeights_spec.1) 0,
          IsScSmooth (p1ncgDom hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG
            {x | ‖x‖ < r}) f ∧
          P1NCExt hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r
            (fun p => (f p).1) ∧
          ∀ (a : ℂ) (x : (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)) 0), ‖x‖ < r →
            (f (a, x)).1 = p1ncgFill hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) G hG
              nodeWeights_spec.2.2 nodeWeights_spec.1 e (a, x) := by
  obtain ⟨A, hA, h1, hG, -, ⟨G₀⟩, hσ⟩ := p1n_exists_atlas
  have hs0 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  set hD := p1n_dense hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hG
    nodeWeights_spec.2.2 nodeWeights_spec.1 with hDdef
  refine ⟨A, hA, hG, hσ, h1, p1ncbRad hA _ _ _ hD hs0, p1ncbRad_pos hA _ _ _ hD hs0,
    ⟨_, p1ncb_blk hA _ _ _ hD hs0⟩,
    fun x hx => p1ncb_hasRep hA _ _ _ hD G₀ hG nodeWeights_spec.2.2 nodeWeights_spec.1 hs0 x hx,
    fun G e he => ⟨p1ncbFill hA _ _ _ hD G hG nodeWeights_spec.2.2 nodeWeights_spec.1 hs0 e,
      isScSmooth_p1ncbFill hA _ _ _ hD G hG nodeWeights_spec.2.2 nodeWeights_spec.1 hs0 he,
      p1ncbFill_ext hA _ _ _ hD G hG nodeWeights_spec.2.2 nodeWeights_spec.1 hs0 e,
      fun a x hx => p1ncbFill_coe hA _ _ _ hD G hG nodeWeights_spec.2.2 nodeWeights_spec.1 hs0
        e a hx⟩⟩

end GWMemoir
