import GWMemoir.P1NCSLin
import GWMemoir.S2QSc

/-!
# The section of a ghost-bubble chart over `a = 0`: the part on the discs of the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Definition 3.6 (3) (p. 65), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at
the centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`, with the local addition `p1NLoc`.

On the main sphere `u₀` is the identity of `S²`, and the section `f_{u₀}` is the section
`S2Q.qFu` of the one-sphere theory for the identity and `p1NLoc`:

* **`p1ncs_fu_inl`**: `f_{u₀}(η)(y) = qFu(η')(y)` at a point `y` of the main sphere near which
  `η' = η`.

Let `χ₄ = p1ncsChi4` be the cut-off in the height with transition in `[21/25, 43/50]`, so that
`χ₄ = 0` near the points where `χ₂ ≠ 1`.

* `p1ncsDiscSec η = (1 − χ₄) η` on the main sphere, a section along the identity of `S²` that
  vanishes above the height `43/50`;
* `p1ncsDiscForm η = (1 − χ₄²) qFu((1 − χ₄) η)` on the main sphere and `0` on the ghost sphere;
* **`p1ncs_disc_form`**: `(1 − χ₂²) f_{u₀}(η) = (1 − χ₂²) p1ncsDiscForm η` on `twoSpheres`.

* `p1ncsPart`: multiplication by `1 − χ₂²` on the fibre blocks at `u₀`, as an sc-operator into
  the fibre `F_{u₀}` (from `GWMemoir.p1ncg_exists_part`).
* `P1NCSBlk r M`: `M` is sc-smooth on the ball `‖x‖ < r` of `E_{u₀}` with values in the fibre
  blocks, and `M x` is the tuple of representatives of the form `p1ncsDiscForm η_x`, which is
  anti-linear off the nodes.
* **`p1ncs_discPart_of_blk`**: then `N = p1ncsPart ∘ M` is the part of the section on the discs
  of the main sphere, `P1NCSDiscPart r N`; with `GWMemoir.isScSmooth_p1ncsFill`,
  `GWMemoir.p1ncsFill_ext` and `GWMemoir.p1ncs_hasRep` this gives the sc-smooth filled section
  of the chart and the representatives of `f_{u₀}(η_x)` on the ball.

## What is not in this file

A map `M` with `P1NCSBlk r M` for some `r > 0`.  The form `p1ncsDiscForm η` is `qFu` of a
section supported in the main sphere below the height `43/50`; in the blocks of an atlas of
`S²` made of the discs of `A` on the main sphere and one disc at `e₂`, its representatives are
`S2Q.qBlkL` of the blocks of `(1 − χ₄) η`, sc-smooth by `GWMemoir.S2Q.isScSmooth_qF`.  What is
open is the transfer of the blocks between the atlas `A` of `twoSpheres` and that atlas of
`S²` (multipliers by `1 − χ₄` and `1 − χ₄²` in the disc charts) as sc-operators.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The section on the main sphere -/

section Pt

/-- `∂̄` at a point depends on the germ of the map. -/
lemma p1ncs_dbar_congr {u v : S2 → S2} {y : S2} (h : u =ᶠ[𝓝 y] v) :
    sphere3.dbar jStd u y = sphere3.dbar jStd v y := by
  have h1 : sphere3.Tu u y = sphere3.Tu v y :=
    Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) h
  have h2 : u y = v y := h.self_of_nhds
  unfold NodalSurface.dbar
  rw [h1, h2]

/-- **On the main sphere `f_{u₀}` is the section of the one-sphere theory** for the identity
of `S²`: `f_{u₀}(η)(y) = qFu(η')(y)` when `η' = η` near `y`. -/
theorem p1ncs_fu_inl (η : Section E2 twoSpheres) {η' : Section E2 sphere3} {y : S2}
    (h : ∀ᶠ z in 𝓝 y, η' z = η (Sum.inl z)) :
    p1ncFu p1NLoc η (Sum.inl y) = S2Q.qFu jStd p1NLoc ncMU η' y := by
  have hy : η' y = η (Sum.inl y) := h.self_of_nhds
  have hd : twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y : S22) =
      sphere3.dbar jStd (fun x : S2 => p1NLoc.ex ⟨ncMU x, η' x⟩) y := by
    refine (p1nc_dbar_inl (p1NPre p1NLoc η) y).trans (p1ncs_dbar_congr ?_)
    filter_upwards [h] with z hz
    change p1NLoc.ex ⟨z, η (Sum.inl z)⟩ = p1NLoc.ex ⟨z, η' z⟩
    rw [hz]
  change Ring.inverse (p1NLoc.transport jStd y (η (Sum.inl y))) ∘L
    twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y : S22) =
    Ring.inverse (p1NLoc.transport jStd y (η' y)) ∘L
      sphere3.dbar jStd (fun x : S2 => p1NLoc.ex ⟨ncMU x, η' x⟩) y
  rw [hd, hy]

/-- The cut-off `χ₄`: `0` below the height `21/25`, `1` above `43/50`. -/
def p1ncsChi4 : twoSpheres.S → ℝ := p1ncsCut (21 / 25) (43 / 50)

lemma p1ncsChi4_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ncsChi4 := contMDiff_p1ncsCut _ _

lemma p1ncsCut_zero {a b : ℝ} (hab : a < b) {x : S22} (hx : p1ndHt x ≤ a) :
    p1ncsCut a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- `χ₄ = 0` near the points where `χ₂ ≠ 1`. -/
lemma p1ncsChi4_zero {y : twoSpheres.S} (h : p1ncsChi2 y ≠ 1) :
    ∀ᶠ y' in 𝓝 y, p1ncsChi4 y' = 0 := by
  have h1 : p1ndHt y < 41 / 50 := by
    by_contra hc
    exact h (p1ncsCut_one (by norm_num) (not_lt.1 hc))
  have ho : IsOpen {y' : S22 | p1ndHt y' < (21 / 25 : ℝ)} :=
    isOpen_lt contMDiff_p1ndHt.continuous continuous_const
  filter_upwards [ho.mem_nhds (show p1ndHt y < (21 / 25 : ℝ) by linarith)] with y' hy'
  exact p1ncsCut_zero (by norm_num) (le_of_lt hy')

/-- `(1 − χ₄) η` on the main sphere, a section along the identity of `S²`. -/
def p1ncsDiscSec (η : Section E2 twoSpheres) : Section E2 sphere3 := fun z : S2 =>
  (1 - p1ncsChi4 (Sum.inl z)) • η (Sum.inl z)

/-- `(1 − χ₄²) qFu((1 − χ₄) η)` on the main sphere, `0` on the ghost sphere. -/
def p1ncsDiscForm (η : Section E2 twoSpheres) : Form E2 twoSpheres := fun y =>
  Sum.elim (fun z : S2 => (1 - p1ncsChi4 (Sum.inl z) ^ 2) •
    S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) z) (fun _ => 0) y

/-- **`(1 − χ₂²) f_{u₀}(η) = (1 − χ₂²) p1ncsDiscForm η`** on `twoSpheres`. -/
theorem p1ncs_disc_form (η : Section E2 twoSpheres) :
    (fun y => (1 - p1ncsChi2 y ^ 2) • p1ncFu p1NLoc η y) =
      fun y => (1 - p1ncsChi2 y ^ 2) • p1ncsDiscForm η y := by
  funext y
  by_cases h : p1ncsChi2 y = 1
  · rw [h]; simp
  · rcases y with x | z
    · have h4 := p1ncsChi4_zero h
      have hc : ContinuousAt (Sum.inl : S2 → S22) x := continuous_inl.continuousAt
      have e : p1ncFu p1NLoc η (Sum.inl x) =
          S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) x := by
        refine p1ncs_fu_inl η ?_
        filter_upwards [hc.eventually h4] with z hz
        change (1 - p1ncsChi4 (Sum.inl z)) • η (Sum.inl z) = _
        rw [hz, sub_zero, one_smul]
      have h0 : p1ncsChi4 (Sum.inl x) = 0 := h4.self_of_nhds
      change _ = (1 - p1ncsChi2 (Sum.inl x) ^ 2) • ((1 - p1ncsChi4 (Sum.inl x) ^ 2) •
        S2Q.qFu jStd p1NLoc ncMU (p1ncsDiscSec η) x)
      rw [e, h0]
      simp
    · exact absurd (p1ncsCut_inr (by norm_num) (by norm_num) z) h

end Pt

/-! ## 2. Sc-operators into a subspace -/

/-- An sc-operator with values in an sc-subspace, as an sc-operator into the induced space. -/
def p1ncsCodOp {E F : ScBanach} (T : ScOperator E F) {B : Submodule ℝ (F 0)}
    (hB : F.IsScSubspace B) (h : ∀ x, T 0 x ∈ B) : ScOperator E (F.ofSubspace hB) where
  lvl m := (T m).codRestrict (F.levelSub B m) fun x => by
    rw [ScBanach.mem_levelSub, T.toBase_comm]
    exact h _
  incl_comm m x := Subtype.ext (T.incl_comm m x)

lemma p1ncsCodOp_coe {E F : ScBanach} (T : ScOperator E F) {B : Submodule ℝ (F 0)}
    (hB : F.IsScSubspace B) (h : ∀ x, T 0 x ∈ B) (x : E 0) :
    ((p1ncsCodOp T hB h 0 x).1 : F 0) = T 0 x := rfl

/-! ## 3. The part on the discs from its blocks -/

section Blk

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- Multiplication by `1 − χ₂²` on the fibre blocks at `u₀`, level by level. -/
def p1ncsPartT : ∀ n, (FB) n →L[ℝ] (FB) n :=
  (p1ncg_exists_part hA (p1ncsChi2_cut hA hs0) δ h0 hmono p1ncsChi2_smooth).choose

lemma p1ncsPartT_spec :
    (∀ n v, (FB).toBase n (p1ncsPartT hA δ h0 hmono hs0 n v) =
        p1ncsPartT hA δ h0 hmono hs0 0 ((FB).toBase n v)) ∧
      (∀ w, p1ncsPartT hA δ h0 hmono hs0 0 w ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) ∧
      ∀ (ξ : Form E2 twoSpheres) (v : (FB) 0),
        IsAntiOff jStd twoSpheres p1NFold ξ →
        IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ v →
        IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
          (fun y => (1 - p1ncsChi2 y ^ 2) • ξ y) (p1ncsPartT hA δ h0 hmono hs0 0 v) :=
  (p1ncg_exists_part hA (p1ncsChi2_cut hA hs0) δ h0 hmono p1ncsChi2_smooth).choose_spec

/-- Multiplication by `1 − χ₂²` on the fibre blocks at `u₀`, as an sc-operator. -/
def p1ncsPartB : ScOperator FB FB :=
  IsScOperator.toScOperator (T₀ := p1ncsPartT hA δ h0 hmono hs0 0)
    fun n => ⟨p1ncsPartT hA δ h0 hmono hs0 n, (p1ncsPartT_spec hA δ h0 hmono hs0).1 n⟩

lemma p1ncsPartB_zero (x : (FB) 0) :
    p1ncsPartB hA δ h0 hmono hs0 0 x = p1ncsPartT hA δ h0 hmono hs0 0 x :=
  DFunLike.congr_fun (IsScOperator.toScOperator_zero _) x

/-- **Multiplication by `1 − χ₂²`, from the fibre blocks into the fibre `F_{u₀}`.** -/
def p1ncsPart : ScOperator FB FU :=
  p1ncsCodOp (p1ncsPartB hA δ h0 hmono hs0) (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    fun x => (p1ncsPartB_zero hA δ h0 hmono hs0 x).symm ▸
      (p1ncsPartT_spec hA δ h0 hmono hs0).2.1 x

lemma p1ncsPart_coe (x : (FB) 0) :
    (p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0 0 x).1 = p1ncsPartT hA δ h0 hmono hs0 0 x :=
  p1ncsPartB_zero hA δ h0 hmono hs0 x

/-- **The blocks of the section on the discs of the main sphere**: `M` is sc-smooth on the ball
`‖x‖ < r` of `E_{u₀}` with values in the fibre blocks at `u₀`; there the form
`p1ncsDiscForm η_x` is anti-linear off the nodes and `M x` is its tuple of representatives. -/
structure P1NCSBlk (r : ℝ) (M : EU 0 → (FB) 0) : Prop where
  smooth : IsScSmooth {x : EU 0 | ‖x‖ < r} M
  anti : ∀ x : EU 0, ‖x‖ < r →
    IsAntiOff jStd twoSpheres p1NFold (p1ncsDiscForm (p1NEta hA δ h0 hmono hD x))
  rep : ∀ x : EU 0, ‖x‖ < r →
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncsDiscForm (p1NEta hA δ h0 hmono hD x)) (M x)

/-- **The part of the section on the discs of the main sphere, from its blocks**:
`N = (1 − χ₂²) M`. -/
theorem p1ncs_discPart_of_blk {r : ℝ} {M : EU 0 → (FB) 0}
    (hM : P1NCSBlk hA δ h0 hmono hD r M) :
    P1NCSDiscPart hA δ h0 hmono hD hG hδ hδ0 r
      fun x => p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0 0 (M x) := by
  have hU : IsScDomain EU {x : EU 0 | ‖x‖ < r} := by
    have h := (isScDomain_univ EU).inter_isOpen (p1ncs_isOpen_ball hA δ h0 hmono hD r)
    rwa [univ_inter] at h
  refine ⟨?_, fun x hx => ?_⟩
  · exact IsScSmooth.comp hU (isScDomain_univ _)
      ((p1ncsPart hA δ h0 hmono hG hδ hδ0 hs0).isScSmooth (isScDomain_univ _)) hM.smooth
      (mapsTo_univ _ _)
  · rw [p1ncs_disc_form, p1ncsPart_coe]
    exact (p1ncsPartT_spec hA δ h0 hmono hs0).2.2 _ _ (hM.anti x hx) (hM.rep x hx)

/-- The hypothesis `P1NCSBlk` is consistent: the zero map on the empty ball `r = 0`. -/
theorem p1ncsBlk_witness : P1NCSBlk hA δ h0 hmono hD 0 fun _ => (0 : (FB) 0) :=
  ⟨isScSmooth_const_of_mem_smooth (by
      have h := (isScDomain_univ EU).inter_isOpen (p1ncs_isOpen_ball hA δ h0 hmono hD 0)
      rwa [univ_inter] at h) (Submodule.zero_mem _),
    fun x hx => absurd hx (not_lt.2 (norm_nonneg x)),
    fun x hx => absurd hx (not_lt.2 (norm_nonneg x))⟩

end Blk

end GWMemoir
