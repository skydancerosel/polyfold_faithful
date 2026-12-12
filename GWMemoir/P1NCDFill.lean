import GWMemoir.P1NCBBlk
import GWMemoir.P1NCKKer
import GWMemoir.P1NCDGen

/-!
# The linearization of the filled section of a ghost-bubble chart at the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and (4.2) (p. 102), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at
the centre `(0, 0)` of the chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}`.

The filled section `f̃ = p1ncbFill e` of `GWMemoir.P1NCBBlk` is

  `f̃(a, x) = Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ x + (1 − χ₂²) R_F qF(R_S x) + Θ⁺ (T_a − T_0)(e + Θ⁻ x)`,

with `qF = S2Q.qF` the section of the identity of `S²` for the local addition `p1NLoc`, and
`R_S`, `R_F` the transfers of the blocks.  It vanishes at `(0, 0)` for every `e`.

* `p1ncdQ`: the linearization `D qF(0)` of the section of the identity of `S²` at `0`, as an
  sc-operator (`derivOpAt` of `S2Q.isScSmooth_qF`);
* **`p1ncdD`**: the sc-operator `Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ + (1 − χ₂²) R_F D qF(0) R_S` from `E_{u₀}` to
  the fibre `F_{u₀}`;
* **`p1ncd_scDeriv_g`**: the section over `a = 0` has the linearization `p1ncdD` at `0`;
* `P1NCDFlat e`: for every `b ∈ ℂ` the curve `t ↦ Θ⁺ (T_{tb} − T_0) e` has derivative `0` at
  `t = 0`; **`p1ncdFlat_zero`**: it holds for `e = 0`, where the curve is `0`;
* **`p1ncd_derivOpAt`**: for a smooth point `e` with `P1NCDFlat e`,
  `D f̃(0, 0)(a, v) = p1ncdD v`;
* **`p1ncd_kerHol`**, **`p1ncd_ker_iff`**: if the operator `p1nclD` along `u₀` is `p1ncdD` in
  the fibre blocks (`P1NCDFactor`), the elements `(a, v)` of the kernel of `D f̃(0, 0)` are
  those with `η_v` a holomorphic field along `u₀`; in particular `P1NCKerHol` holds;
* `p1ncd_derivOpAt_zero`, `p1ncd_kerHol_zero`: the statements for `e = 0`.

`P1NCDFlat e` for every smooth point `e` is in `GWMemoir.P1NCDFlat`.

## What is not in this file

`P1NCDFactor N`: on `E_{u₀}`, the blocks of `p1ncdD v` are `p1nclOp N v`.  The part near the
node is `GWMemoir.p1ncsLin_rep` (the blocks of `χ₂² f_{u₀}(η_v)`, linear in `v`); the part on
the discs of the main sphere needs the blocks of `D qF(0) w` for `w` the blocks of a section
`ξ` along the identity of `S²`: the disc row `(i, d, k)` is `β · ½ (dc + J dc j)_{d,k}`, `c`
the reading of `ξ` in the chart at the centre of the disc, as in `GWMemoir.p1nclOp_disc_rep`
(for the radial local addition this is `GWMemoir.coeFn_s2DF_disc` with
`GWMemoir.p1k_hasFDerivAt_s2Pm`).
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
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FS" => S2Q.qFibSc jStd contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono

/-! ## 1. The linearization of the section over `a = 0` -/

/-- **The linearization at `0` of the section of the identity of `S²`** for the local addition
`p1NLoc`, as an sc-operator. -/
def p1ncdQ : ScOperator SB FS :=
  derivOpAt (S2Q.isScSmooth_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
      (p1ncbGlue hA hs0) δ h0 hmono)
    (p1ncd_zero_mem_lvlSet (mem_univ _)) (SB).zero_mem_smoothLvl_one

lemma p1ncdQ_zero :
    p1ncdQ hA δ h0 hmono hs0 0 =
      scDeriv univ (S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
        (p1ncbGlue hA hs0) δ h0 hmono) (0 : (SB) 1) :=
  derivOpAt_zero _ _ _

/-- **The linearization of the section over `a = 0` at the centre**:
`Θ⁺₂ Θ⁻₂ Θ⁺₃ D Θ⁻₃ + (1 − χ₂²) R_F D qF(0) R_S`, from `E_{u₀}` to the fibre at `u₀`. -/
def p1ncdD : ScOperator EU FU :=
  p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 +
    ((p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0).comp (p1ncbRF hA δ h0 hmono hs0)).comp
      ((p1ncdQ hA δ h0 hmono hs0).comp (p1ncbRS hA δ h0 hmono hD hs0))

lemma p1ncdD_apply (v : EU 0) :
    p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 v =
      p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0 0 v +
        p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0 0 (p1ncbRF hA δ h0 hmono hs0 0
          (p1ncdQ hA δ h0 hmono hs0 0 (p1ncbRS hA δ h0 hmono hD hs0 0 v))) := rfl

lemma p1ncd_zero_mem_ball :
    (0 : EU 0) ∈ {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0} := by
  change ‖(0 : EU 0)‖ < p1ncbRad hA δ h0 hmono hD hs0
  rw [norm_zero]; exact p1ncbRad_pos hA δ h0 hmono hD hs0

/-- **The section over `a = 0` has the linearization `p1ncdD` at `0`.** -/
theorem p1ncd_scDeriv_g :
    scDeriv {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}
        (p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0 (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0))
        (0 : (EU) 1) = p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 := by
  have h := p1ncd_scDeriv_lin_comp (p1ncs_isOpen_ball hA δ h0 hmono hD _)
    (p1ncd_zero_mem_ball hA δ h0 hmono hD hs0) isOpen_univ (mem_univ (0 : (SB) 0))
    (isScSmooth_p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0
      (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0)).isSc1
    (S2Q.isScSmooth_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
      (p1ncbGlue hA hs0) δ h0 hmono).isSc1
    (p1ncsLin hA δ h0 hmono hD G hG hδ hδ0 hs0) (p1ncbRS hA δ h0 hmono hD hs0)
    ((p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0).comp (p1ncbRF hA δ h0 hmono hs0))
    (fun x _ => rfl)
  rw [h]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [p1ncdD_apply, p1ncdQ_zero]
  rfl

/-! ## 2. The part of the gluing parameter -/

/-- **The part of the gluing parameter is flat at `a = 0` along `e`**: for every `b ∈ ℂ` the
curve `t ↦ Θ⁺ (T_{tb} − T_0) e` in the fibre at `u₀` has derivative `0` at `t = 0`. -/
def P1NCDFlat (e : SE 0) : Prop :=
  ∀ b : ℂ, HasDerivAt
    (fun t : ℝ => p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e ((t : ℂ) * b, (0 : EU 0))) 0 0

/-- For `e = 0` the part of the gluing parameter vanishes on `ℂ ⊕ 0`. -/
lemma p1ncgGlue_zero_right (a : ℂ) :
    p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 0 (a, (0 : EU 0)) = 0 := by
  unfold p1ncgGlue
  simp only [map_zero, add_zero, sub_zero]
  unfold fGlue linFamMap
  simp only [map_zero]

/-- **`P1NCDFlat 0`.** -/
theorem p1ncdFlat_zero : P1NCDFlat hA δ h0 hmono hD G hG hδ hδ0 0 := fun b => by
  have e : (fun t : ℝ => p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 0 ((t : ℂ) * b, (0 : EU 0))) =
      fun _ => 0 := funext fun t => p1ncgGlue_zero_right hA δ h0 hmono hD G hG hδ hδ0 _
  rw [e]
  exact hasDerivAt_const _ _

/-! ## 3. The linearization of the filled section at the centre -/

lemma p1ncd_zero_mem_dom :
    (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]
  refine ⟨?_, p1ncd_zero_mem_ball hA δ h0 hmono hD hs0⟩
  change ‖(0 : ℂ)‖ < glA0 hG
  rw [norm_zero]; exact glA0_pos hG

/-- **The linearization of the filled section at the centre `(0, 0)`**: for a smooth point `e`
along which the part of the gluing parameter is flat at `a = 0`,
`D f̃(0, 0)(a, v) = p1ncdD v`. -/
theorem p1ncd_derivOpAt {e : SE 0} (he : e ∈ (SE).smooth)
    (hfl : P1NCDFlat hA δ h0 hmono hD G hG hδ hδ0 e)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1)
    (p : (linFamDom EU) 0) :
    derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one 0 p =
      p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 p.2 := by
  rw [derivOpAt_zero, ← p1ncd_scDeriv_g]
  exact p1ncd_scDeriv_fill (glA0_pos hG) (p1ncs_isOpen_ball hA δ h0 hmono hD _)
    (p1ncd_zero_mem_ball hA δ h0 hmono hD hs0)
    (isScSmooth_p1ncsG hA δ h0 hmono hD G hG hδ hδ0 hs0
      (p1ncb_discPart hA δ h0 hmono hD hG hδ hδ0 hs0)).isSc1
    (isScSmooth_p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 he).isSc1
    (p1ncgGlue_zero hA δ h0 hmono hD G hG hδ hδ0 e) hfl
    (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he).isSc1
    (fun _ _ => rfl) hx0 p

/-- The statement for `e = 0`. -/
theorem p1ncd_derivOpAt_zero (p : (linFamDom EU) 0) :
    derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0
        (e := 0) (Submodule.zero_mem _))
        (p1ncd_zero_mem_dom hA δ h0 hmono hD hG hs0)
        (linFamDom EU).zero_mem_smoothLvl_one 0 p =
      p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 p.2 :=
  p1ncd_derivOpAt hA δ h0 hmono hD G hG hδ hδ0 hs0 (Submodule.zero_mem _)
    (p1ncdFlat_zero hA δ h0 hmono hD G hG hδ hδ0) _ p

/-! ## 4. The kernel -/

/-- **The operator along `u₀` is `p1ncdD` in the fibre blocks.** -/
def P1NCDFactor (N : P1NCLData A) : Prop :=
  ∀ v : EU 0, p1nclD N hA δ h0 hmono hD 0 v =
    (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0 0 v).1

variable {hA δ h0 hmono hD G hG hδ hδ0 hs0} in
/-- Under `P1NCDFactor` the kernel of `p1ncdD` is the space of the holomorphic fields along
`u₀`. -/
theorem P1NCDFactor.ker {N : P1NCLData A}
    (hN : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N) :
    P1NCLKer hA δ h0 hmono hD (p1ncdD hA δ h0 hmono hD G hG hδ hδ0 hs0) :=
  p1nck_ker_factor N hA δ h0 hmono hD (Submodule.subtype _) Subtype.val_injective hN

/-- **The kernel of the linearization of the filled section at the centre**: under
`P1NCDFactor`, `D f̃(0, 0)(a, v) = 0` exactly when `η_v` is a holomorphic field along `u₀`. -/
theorem p1ncd_ker_iff {N : P1NCLData A} (hN : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N)
    {e : SE 0} (he : e ∈ (SE).smooth) (hfl : P1NCDFlat hA δ h0 hmono hD G hG hδ hδ0 e)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1)
    (p : (linFamDom EU) 0) :
    derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one 0 p = 0 ↔
      P1NCHol (p1NEta hA δ h0 hmono hD p.2) := by
  rw [p1ncd_derivOpAt hA δ h0 hmono hD G hG hδ hδ0 hs0 he hfl hx0 p]
  exact hN.ker p.2

/-- **`P1NCKerHol` for the linearization of the filled section at the centre**, under
`P1NCDFactor`. -/
theorem p1ncd_kerHol {N : P1NCLData A} (hN : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N)
    {e : SE 0} (he : e ∈ (SE).smooth) (hfl : P1NCDFlat hA δ h0 hmono hD G hG hδ hδ0 e)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet
      (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1ncbRad hA δ h0 hmono hD hs0}) 1) :
    P1NCKerHol hA δ h0 hmono hD
      (derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 he) hx0
        (linFamDom EU).zero_mem_smoothLvl_one) :=
  fun v hv => (p1ncd_ker_iff hA δ h0 hmono hD G hG hδ hδ0 hs0 hN he hfl hx0 ((0 : ℂ), v)).1 hv

/-- The statement for `e = 0`. -/
theorem p1ncd_kerHol_zero {N : P1NCLData A}
    (hN : P1NCDFactor hA δ h0 hmono hD G hG hδ hδ0 hs0 N) :
    P1NCKerHol hA δ h0 hmono hD
      (derivOpAt (isScSmooth_p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0
          (e := 0) (Submodule.zero_mem _))
        (p1ncd_zero_mem_dom hA δ h0 hmono hD hG hs0)
        (linFamDom EU).zero_mem_smoothLvl_one) :=
  p1ncd_kerHol hA δ h0 hmono hD G hG hδ hδ0 hs0 hN (Submodule.zero_mem _)
    (p1ncdFlat_zero hA δ h0 hmono hD G hG hδ hδ0) _

end Fill

end GWMemoir
