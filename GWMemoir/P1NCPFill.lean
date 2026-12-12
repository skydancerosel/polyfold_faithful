import GWMemoir.P1NCPAbs
import GWMemoir.P1NCBBlk
import GWMemoir.GlueNodalProps

/-!
# The filled section of a ghost-bubble chart: Proposition 4.25 and bullet (2) of Proposition 4.23

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`,
for the filled section `f̃ = p1ncbFill e` of the chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of
a stratum `D_{ij}` (`GWMemoir.P1NCBBlk`), on `{|a| < a₀} × {‖x‖ < p1ncbRad} ⊂ ℂ ⊕ E_{u₀}`.

The filled section has the form of `GWMemoir.P1NCPAbs`:

  `f̃(a, x) = S_a x + N(x) + c(a)`,

* `S_a = Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ + Θ⁺ (T_a − T_0) Θ⁻` (`p1ncpS`), sc-operators from `E_{u₀}` to the
  fibre at `u₀`;
* `N = (1 − χ₂²) R_F ∘ qF ∘ R_S` (`p1ncbN`), with `C^∞` level maps (`p1ncp_lacLvl_N`);
* `c(a) = Θ⁺ (T_a − T_0) e` (`p1ncpC e`), smooth points when `e` is smooth.

## Main results

* **`p1ncbFill_eq`**: `p1ncbFill e = p1ncpMap p1ncpS p1ncbN (p1ncpC e)`;
* **`p1ncp_levelDeriv_fill`**: `D f̃(a, x)(0, h) = S_a h + D N(x) h` on every level;
* **`p1ncp_prop_4_25_fill`**: Proposition 4.25 for `f̃`, for a smooth point `e`;
* **`p1ncp_prop_4_23_2_fill`**: bullet (2) of Proposition 4.23 for `f̃`;
* **`p1ncp_prop_4_23_3_fill`**: bullet (3) of Proposition 4.23 for `f̃`, from the compactness
  property of the sequences `S_{a_j} + D N(y₀)`;
* `p1ncp_model_family`: the family `T_a` near the node is sc-Fredholm, sc-smooth and has the
  compactness property;
* **`p1ncp_core_of_data`**: `P1NCFCore … f̃ (d + 2)` from patching data (`P1NCPData`) for
  `S`, `N`, `c(·)` on the domain and the Fredholm property with index `d` of the operators
  `S_a + D N(x)` on level `0`;
* `p1ncpDataGlue`, **`p1ncpDataGlue_core`**: patching data exist, and the Fredholm hypothesis
  holds for them (the family `T_a` near the node itself).

## What is not in this file

Patching data for `S = p1ncpS`, `N = p1ncbN`: the sc-operators `R₁`, `Q₁` (cut-off towards the
discs of the main sphere, with transition in the region where `f_{u₀}` is linear), `R₂`, `Q₂`
(cut-off towards the node) and the sc⁺-operators `K₁`, `K₂` of the derivatives of the cut-offs,
with Proposition 4.7 and the sc-Fredholm property of the linearizations for `qF` on the atlas
of the discs; and the Fredholm property with index `4` of `S_a + D N(x)` on level `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Fill

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "TT" => glueFam jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FS" => S2Q.qFibSc jStd contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
set_option quotPrecheck false in
local notation "WW" => {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}

/-! ## 1. The three parts -/

/-- **The linear family** `S_a = Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ + Θ⁺ (T_a − T_0) Θ⁻`. -/
def p1ncpS (a : ℂ) : ScOperator EU FU where
  lvl m := p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 m +
    (p1ncgUpF hA δ h0 hmono G hG hδ hδ0 m).comp
      ((TT a m - DD m).comp (p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 m))
  incl_comm m x := by
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_add,
      map_sub, ScOperator.incl_comm]

lemma p1ncpS_apply (a : ℂ) (m : ℕ) (x : EU m) :
    p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0 a m x =
      p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 m x +
        p1ncgUpF hA δ h0 hmono G hG hδ hδ0 m
          (TT a m (p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 m x) -
            DD m (p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 m x)) := rfl

/-- **The part of the parameter** `c(a) = Θ⁺ (T_a − T_0) e`. -/
def p1ncpC (e : SE 0) (a : ℂ) : FU 0 :=
  p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0 (TT a 0 e - DD 0 e)

/-- `c(a)` is a smooth point when `e` is. -/
lemma p1ncpC_smooth {e : SE 0} (he : e ∈ (SE).smooth) (a : ℂ) :
    p1ncpC hA δ h0 hmono G hG hδ hδ0 e a ∈ (FU).smooth :=
  (p1ncgUpF hA δ h0 hmono G hG hδ hδ0).map_smooth
    (Submodule.sub_mem _ ((TT a).map_smooth he) ((DD).map_smooth he))

/-- **The filled section is `S_a x + N(x) + c(a)`.** -/
theorem p1ncbFill_eq (e : SE 0) :
    p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e =
      p1ncpMap (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) (p1ncpC hA δ h0 hmono G hG hδ hδ0 e) := by
  funext p
  change (p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 0 p.2 +
      p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0 p.2) +
    p1ncgUpF hA δ h0 hmono G hG hδ hδ0 0
      (TT p.1 0 (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 p.2) -
        DD 0 (e + p1ncgDn hA δ h0 hmono hD G hG hδ hδ0 0 p.2)) = _
  rw [p1ncpMap, p1ncpS_apply, p1ncpC]
  simp only [map_add, map_sub]
  abel

/-- **`N = (1 − χ₂²) R_F ∘ qF ∘ R_S` has `C^∞` level maps.** -/
theorem p1ncp_lacLvl_N : LacLvl (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) := by
  have hq : LacLvl (S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
      (p1ncbGlue hA hs0) δ h0 hmono) :=
    ⟨S2Q.mapsTo_level_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
        (p1ncbGlue hA hs0) δ h0 hmono,
      S2Q.contDiff_levelMap_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
        (p1ncbGlue hA hs0) δ h0 hmono⟩
  exact p1ncp_lacLvl_comp (p1ncp_lacLvl_op (p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0))
    (p1ncp_lacLvl_comp (p1ncp_lacLvl_op (p1ncbRF hA δ h0 hmono hs0))
      (p1ncp_lacLvl_comp hq (p1ncp_lacLvl_op (p1ncbRS hA δ h0 hmono hD hs0))))

/-! ## 2. The domain -/

lemma p1ncp_dom_eq :
    p1ncgDom hA δ h0 hmono hD hG WW = p1ncpDom EU (glA0 hG) WW := rfl

lemma p1ncp_isOpen_dom : IsOpen (p1ncgDom hA δ h0 hmono hD hG WW) :=
  isOpen_p1ncpDom (p1ncs_isOpen_ball hA δ h0 hmono hD _)

/-- The filled section in the form `S_a x + N(x) + c(a)` is sc-smooth on the domain. -/
theorem p1ncp_isScSmooth {e : SE 0} (he : e ∈ (SE).smooth) :
    IsScSmooth (p1ncgDom hA δ h0 hmono hD hG WW)
      (p1ncpMap (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) (p1ncpC hA δ h0 hmono G hG hδ hδ0 e)) := by
  rw [← p1ncbFill_eq]
  exact isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he

/-! ## 3. The derivative along `0 ⊕ E_{u₀}`, Proposition 4.25 and bullets (2), (3) of
Proposition 4.23 -/

/-- **The level operators of the filled section along `0 ⊕ E_{u₀}`**:
`D f̃(a, x)(0, h) = S_a h + D N(x) h`. -/
theorem p1ncp_levelDeriv_fill {e : SE 0} (he : e ∈ (SE).smooth) {m : ℕ}
    {x : (linFamDom EU) (m + 1)}
    (hx : x ∈ (linFamDom EU).lvlSet (p1ncgDom hA δ h0 hmono hD hG WW) (m + 1)) (h : EU m) :
    levelDeriv (scDeriv (p1ncgDom hA δ h0 hmono hD hG WW)
        (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e)) m x ((0 : ℂ), h) =
      p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) m x.1 ((EU).incl m x.2) h := by
  rw [p1ncbFill_eq]
  exact p1ncp_levelDeriv_snd (p1ncp_lacLvl_N hA δ h0 hmono hD hG hδ hδ0 hs0)
    (p1ncp_isOpen_dom hA δ h0 hmono hD hG hs0)
    (p1ncp_isScSmooth hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx h

/-- **Memoir Proposition 4.25, p. 121, for the filled section of the chart**, with
`A = ℂ ⊕ 0` and `H = 0 ⊕ E_{u₀}`, for a smooth point `e`. -/
theorem p1ncp_prop_4_25_fill {e : SE 0} (he : e ∈ (SE).smooth) :
    Prop_4_25 (p1ncgDom hA δ h0 hmono hD hG WW) (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e)
      (linFamA EU) (linFamH EU) := by
  rw [p1ncbFill_eq]
  exact p1ncp_prop_4_25 (p1ncp_lacLvl_N hA δ h0 hmono hD hG hδ hδ0 hs0)
    (p1ncp_isOpen_dom hA δ h0 hmono hD hG hs0)
    (p1ncp_isScSmooth hA δ h0 hmono hD G hG hδ hδ0 hs0 he)

/-- **Bullet (2) of memoir Proposition 4.23, p. 118, for the filled section of the chart**: for
fixed `a`, `x ↦ f̃(a, x)` is `C¹` on every level. -/
theorem p1ncp_prop_4_23_2_fill {e : SE 0} (he : e ∈ (SE).smooth) :
    ∀ m : ℕ, ∃ r > 0, ∀ a : (linFamDom EU) m, (linFamDom EU).toBase m a ∈ linFamA EU →
      ‖(linFamDom EU).toBase m a‖ < r →
      ContDiffOn ℝ 1 (fun η : (linFamDom EU).levelSub (linFamH EU) m =>
        levelMap (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) m (a + η))
        {η | a + (η : (linFamDom EU) m) ∈
          (linFamDom EU).lvlSet (p1ncgDom hA δ h0 hmono hD hG WW) m} := by
  rw [p1ncbFill_eq]
  exact p1ncp_prop_4_23_2 (p1ncp_lacLvl_N hA δ h0 hmono hD hG hδ hδ0 hs0)
    (p1ncpC_smooth hA δ h0 hmono G hG hδ hδ0 he)

/-! ## 4. The model family -/

/-- **The model family `T_a` near the node**: sc-Fredholm, sc-smooth in `(a, ζ)`, with the
compactness property on `{|a| < a₀}`. -/
theorem p1ncp_model_family :
    (∀ a : ℂ, IsScFredholm (TT a)) ∧ IsScSmooth (linFamU SE (glA0 hG)) (linFamMap TT) ∧
      LinFamCompact TT (glA0 hG) :=
  ⟨fun a => (glueFam_isScFredholm jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG a).1,
    isScSmooth_fGlue_std jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG,
    glueCompact_of_kEstimate jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
      (glueKScSmooth_std jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (glueThetaScSmooth_std jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)
      (glueKEstimate_uncond jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG)⟩

/-! ## 5. The propositions from patching data -/

/-- **`P1NCFCore` for the filled section from patching data**: let `D` be patching data
(`P1NCPData`) for `S = p1ncpS`, `N = p1ncbN`, `c = p1ncpC e` on `{|a| < a₀} × {‖x‖ < p1ncbRad}`,
and let the operators `S_a + D N(x)` on level `0` be Fredholm of index `d` at the smooth points.
Then the filled section satisfies `P1NCFCore` with the index `d + 2`: it is sc-smooth,
Propositions 4.7, 4.23 and 4.25 hold, and the linearization at `(0, 0)` has index `d + 2`. -/
theorem p1ncp_core_of_data {E₁ F₁ E₂ F₂ : ScBanach} (e : SE 0)
    (D : P1NCPData EU FU E₁ F₁ E₂ F₂)
    (hS : D.S = p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (hN : D.N = p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0)
    (hc : D.c = p1ncpC hA δ h0 hmono G hG hδ hδ0 e)
    (hr : D.r = glA0 hG) (hW : D.W = WW) {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < glA0 hG → ∀ x : EU 0, ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0 →
      x ∈ (EU).smooth →
      (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x).IsFredholm ∧
      fredholmIndex (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x) = d) :
    P1NCFCore (p1ncgDom hA δ h0 hmono hD hG WW)
      (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) (d + 2) := by
  have h := D.core (d := d) (by
    rw [hS, hN, hr, hW]
    exact fun a ha x hx hxs => HF a ha x hx hxs)
  have hU : D.U = p1ncgDom hA δ h0 hmono hD hG WW := by
    change p1ncpDom EU D.r D.W = _
    rw [hr, hW]; rfl
  have hf : D.f = p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e := by
    change p1ncpMap D.S D.N D.c = _
    rw [hS, hN, hc, p1ncbFill_eq]
  rwa [hU, hf] at h

/-! ## 6. The patching data exist -/

/-- The zero sc-operator. -/
def p1ncpZero (X Y : ScBanach) : ScOperator X Y := ⟨fun _ => 0, fun m x => by simp⟩

/-- The zero sc⁺-operator. -/
def p1ncpZeroPlus (X Y : ScBanach) : ScPlus X Y := ⟨fun _ => 0, fun m x => by simp⟩

/-- **Patching data exist**: for the family `T_a` near the node itself (`S_a = T_a`, `N = 0`,
`c = 0`, `W` the whole space), with the first model `T_0` and `R₁ = 0`, and the second model
`T_a` with `R₂ = S₂ = Q₂ = 1`. -/
def p1ncpDataGlue : P1NCPData SE SF SE SF SE SF where
  S := TT
  N := p1ncpZero SE SF 0
  c := fun _ => 0
  r := glA0 hG
  W := univ
  f₁ := TT 0 0
  U₁ := univ
  T := TT
  R₁ := p1ncpZero SE SE
  R₂ := ScOperator.id SE
  S₁ := p1ncpZero SE SE
  S₂ := ScOperator.id SE
  Q₁ := p1ncpZero SF SF
  Q₂ := ScOperator.id SF
  K₁ := p1ncpZeroPlus SE SF
  K₂ := p1ncpZeroPlus SE SF
  e₂ := 0
  c₁ := 0
  c₂ := 0
  hr := glA0_pos hG
  hW := isOpen_univ
  hW0 := mem_univ _
  hN := p1ncp_lacLvl_op _
  hc := fun _ => (SF).smooth.zero_mem
  hf := by
    have hd : p1ncpDom SE (glA0 hG) univ = linFamU SE (glA0 hG) := by
      ext p; simp [p1ncpDom]
    have hm : p1ncpMap TT (p1ncpZero SE SF 0) (fun _ => 0) = linFamMap TT := by
      funext p
      change TT p.1 0 p.2 + (0 : SF 0) + 0 = TT p.1 0 p.2
      rw [add_zero, add_zero]
    rw [hd, hm]
    exact (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).2.1
  hf₁ := p1ncp_lacLvl_op _
  hU₁ := isOpen_univ
  h47₁ := prop_4_7_scOperator _ isOpen_univ
    ((p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).1 0).isRegularizing
  h423₁ := fun x hx hs => by
    have e : derivOpAt ((p1ncp_lacLvl_op (TT 0)).isScSmooth isOpen_univ) hx hs = TT 0 := by
      refine ScOperator.ext_base ?_
      rw [← (p1ncp_lacLvl_op (TT 0)).fderiv_levelMap isOpen_univ _ hx hs 0
        (p₀ := (SE).toBase 1 x) rfl, funext (levelMap_zero (TT 0 0))]
      exact (TT 0 0).fderiv
    rw [e]
    exact (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).1 0
  hT := fun a _ => (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).1 a
  hTs := (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).2.1
  hTc := (p1ncp_model_family hA δ h0 hmono G hG hδ hδ0).2.2
  he₂ := (SE).smooth.zero_mem
  hc₁ := (SF).smooth.zero_mem
  hc₂ := (SF).smooth.zero_mem
  hS := fun x => by
    change (0 : SE 0) + x = x
    rw [zero_add]
  hW₁ := fun _ _ => mem_univ _
  hI₁ := fun p _ => by
    change TT 0 0 (0 : SE 0) = (0 : SF 0) + (SF).incl 0 0 + 0
    rw [map_zero, map_zero, add_zero, add_zero]
  hI₂ := fun p _ => by
    change TT p.1 0 (0 + p.2) = (TT p.1 0 p.2 + (0 : SF 0) + 0) + (SF).incl 0 0 + 0
    rw [zero_add, map_zero, add_zero, add_zero, add_zero, add_zero]

/-- **The Fredholm hypothesis holds for these data**, with `d` the dimension of the target:
`P1NCFCore` holds for the family `T_a` near the node, with the index `dim + 2`. -/
theorem p1ncpDataGlue_core :
    P1NCFCore (p1ncpDataGlue hA δ h0 hmono G hG hδ hδ0).U
      (p1ncpDataGlue hA δ h0 hmono G hG hδ hδ0).f ((Module.finrank ℝ E2 : ℤ) + 2) := by
  refine (p1ncpDataGlue hA δ h0 hmono G hG hδ hδ0).core fun a _ x _ _ => ?_
  have e : p1ncpOp TT (p1ncpZero SE SF 0) 0 a x = TT a 0 := by
    unfold p1ncpOp
    rw [funext (levelMap_zero (p1ncpZero SE SF 0))]
    change TT a 0 + fderiv ℝ (fun _ : SE 0 => (0 : SF 0)) x = _
    rw [fderiv_const_apply, add_zero]
  change (p1ncpOp TT (p1ncpZero SE SF 0) 0 a x).IsFredholm ∧
    fredholmIndex (p1ncpOp TT (p1ncpZero SE SF 0) 0 a x) = _
  rw [e]
  obtain ⟨h1, h2⟩ := glueFam_isScFredholm jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0
    hG a
  exact ⟨(isScFredholm_iff.1 h1).1, h2⟩

end Fill

end GWMemoir
