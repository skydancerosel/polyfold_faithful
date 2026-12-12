import GWMemoir.P1NCWReg
import GWMemoir.P1NCVNode
import GWMemoir.CompletenessForms

/-!
# A vector field of `S²` holomorphic near `e₂`, as a section along the nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`,
`J = jStd`, at the centre `u₀ = p1NFold` of a ghost-bubble chart, with the atlas
`B = p1ncbAtlas hA hs0` of the identity of `S²` made of the discs of `A` on the main sphere and
discs at `e₂` of scale `1` (`GWMemoir.P1NCBAtlas`).

Let `ζ` be a vector field of `S²` with blocks `s` in `B`, whose reading `c̃` in the chart at `e₂`
is smooth on the image of `r² < 1/8` of the disc at `e₂` of scale `1` (`‖c̃‖² < 1/8`), with
`½ (D c̃ + J₀ D c̃ J₀) = 0` there.  That image contains the points of height `> 31/33`.  Let
`η = p1ncExt ζ` (`ζ` on the main sphere, `ζ(e₂)` on the ghost) and `χ = p1ncwChi` the cut-off
in the height between `19/20` and `24/25` (a cut-off at the node, `p1ncwChi_cut`).

* The disc blocks of `η` are the blocks of `s` on the discs of `A` on the main sphere and the
  constant `ζ(e₂)` (cut off) on the ghost sphere; on the necks `χ Γ⁻¹ η` is smooth
  (`p1ncw_contMDiff_down`), and its neck blocks are those of `η` (`p1ndDown_neckRep`).
  **`p1ncw_isRep`**: these blocks `p1ncwBlk` represent `η`, an element of
  `H^{3,δ₀}_c(u₀*TS²)` for `δ₀ < 2π`.
* `p1ncoForm η` vanishes on the ghost sphere and above the height `31/33` (`p1ncw_form_inr`,
  `p1ncw_form_high`).

For the forms, `p1ncwF` is the transfer of the fibre blocks at `u₀` to those of `B` (the same
block on the discs of `A`, `0` on the last disc), and **`p1ncw_isFormRep`**: for a fibre
element `f` representing the anti-linear form `ξ₁` and a form `ξ` vanishing above the height
`43/50`, `p1ncwF f` represents the anti-linear form `(1 − χ') ξ₁` on the main sphere,
`χ'` the cut-off between `22/25` and `9/10`; hence `p1ncwF f` lies in the fibre of `B`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Heights -/

/-- **Above the height `31/33` the main sphere lies in the image of `r² < 1/8`** of the disc
at `e₂` of scale `1`. -/
lemma p1ncw_ht_disc {y : S2} (h : 31 / 33 < p1ndHt (Sum.inl y)) :
    y ∈ (φp).source ∧ placeInv (X := sphere3) (pt 2 : S2) 1 (φp y) ∈ discD ∧
      sphere3.discPt (pt 2 : S2) 1 (placeInv (X := sphere3) (pt 2 : S2) 1 (φp y)) = y := by
  have hy : y ∈ (φp).source := p1ndHt_source (x := Sum.inl y) (by linarith)
  have hpl : sphere3.place (pt 2 : S2) 1 (placeInv (X := sphere3) (pt 2 : S2) 1 (φp y)) =
      φp y := place_placeInv (X := sphere3) (pt 2 : S2) one_ne_zero (φp y)
  refine ⟨hy, ?_, ?_⟩
  · have h1 := p1ncb_place_norm (placeInv (X := sphere3) (pt 2 : S2) 1 (φp y))
    rw [hpl] at h1
    have h2 : p1ndHt (Sum.inl y) = _ := p1ncb_ht hy
    rw [h2, lt_div_iff₀ (by positivity)] at h
    simp only [discD, mem_ofPred_eq]
    nlinarith
  · change (φp).symm (sphere3.place (pt 2 : S2) 1 _) = y
    rw [hpl]
    exact (φp).left_inv hy

/-- A point of the closed disc at `e₂` of scale `1` has height at least `31/33`. -/
lemma p1ncw_disc_ht {p : ℝ × ℝ} (hp : p ∈ discD) :
    31 / 33 ≤ p1ndHt (Sum.inl (sphere3.discPt (pt 2 : S2) 1 p)) := by
  rw [p1ncb_disc_ht, le_div_iff₀ (by positivity)]
  simp only [discD, mem_ofPred_eq] at hp
  linarith

/-! ## 2. The cut-off at the node -/

/-- The cut-off at the node: the transition in the height between `19/20` and `24/25`. -/
def p1ncwChi : S22 → ℝ := p1ncsCut (19 / 20) (24 / 25)

lemma p1ncwChi_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ncwChi := contMDiff_p1ncsCut _ _

lemma p1ncwChi_ht {x : S22} (hx : x ∈ tsupport p1ncwChi) : 19 / 20 ≤ p1ndHt x :=
  closure_minimal (s := Function.support p1ncwChi) (t := {x | 19 / 20 ≤ p1ndHt x})
    (fun x hx => (p1ncsCut_pos (by norm_num) hx).le)
    (isClosed_le continuous_const contMDiff_p1ndHt.continuous) hx

lemma p1ncwChi_one_ht {x : S22} (hx : p1ncwChi x = 1) : 24 / 25 ≤ p1ndHt x := by
  by_contra h
  have h1 : (p1ndHt x - 19 / 20) / (24 / 25 - 19 / 20) < 1 := by
    rw [div_lt_one (by norm_num)]; linarith
  exact (Real.smoothTransition.lt_one_of_lt_one h1).ne hx

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **`p1ncwChi` is a cut-off at the node**, when `s₀ ≥ 1` (the necks lie above `63/65`). -/
theorem p1ncwChi_cut (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) : IsP1NDCut A p1ncwChi := by
  have hab : (19 / 20 : ℝ) < 24 / 25 := by norm_num
  have hnode : ∀ j, p1ndHt (A.node j) = 1 := fun j => by
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h]; exact p1ndHt_node
    · rw [h]; rfl
  refine ⟨fun j => p1ncsCut_one hab (by rw [hnode j]; norm_num),
    fun j p hp => p1ncsCut_one hab (le_trans (by norm_num) (p1ncb_neck_ht hA hs0 j p hp)),
    fun x hx => p1ndHt_source (lt_of_lt_of_le (by norm_num) (p1ncwChi_ht hx)), fun x hx => ?_⟩
  have hx' : p1ndHt x ≤ 24 / 25 :=
    closure_minimal (s := Function.support fun x => 1 - p1ncwChi x ^ 2)
      (t := {x | p1ndHt x ≤ 24 / 25})
      (fun x hx => by
        by_contra h
        have h' : 24 / 25 ≤ p1ndHt x := by
          have : ¬ p1ndHt x ≤ 24 / 25 := h
          linarith
        exact hx (by simp [p1ncwChi, p1ncsCut_one hab h']))
      (isClosed_le contMDiff_p1ndHt.continuous continuous_const) hx
  rcases A.cover x with ⟨i, p, hp, hxp⟩ | ⟨j, hj | ⟨p, hp, hxp⟩⟩
  · refine ⟨i, ?_⟩
    rw [hxp]
    refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    rw [hj, hnode j] at hx'
    linarith
  · exfalso
    have := p1ncb_neck_ht hA hs0 j p (by linarith)
    rw [← hxp] at this
    linarith

/-! ## 3. The section along `u₀` -/

section Field

variable {ζ : Section E2 sphere3}
  (hsm : ContDiffOn ℝ ∞ (s2C (pt 2 : S2) ζ) (placeInv (X := sphere3) (pt 2 : S2) 1 ⁻¹' discD))

include hsm in
/-- The field read in the chart at `e₂` is smooth above the height `31/33`. -/
lemma p1ncw_contMDiffAt_read {y : S2} (h : 31 / 33 < p1ndHt (Sum.inl y)) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ζ y)) y := by
  obtain ⟨hy, hD, -⟩ := p1ncw_ht_disc h
  have hU : IsOpen (placeInv (X := sphere3) (pt 2 : S2) 1 ⁻¹' discD) :=
    isOpen_discD.preimage (continuous_placeInv _ _)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (s2C (pt 2 : S2) ζ) (φp y) :=
    (hsm.contDiffAt (hU.mem_nhds hD)).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φp y :=
    contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hy)
  refine (h1.comp y h2).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds hy]
    with y' hy'
  simp only [Function.comp_apply, s2C]
  rw [(φp).left_inv hy']

include hsm in
/-- **`χ Γ⁻¹ η` is smooth**, `η = p1ncExt ζ`, `χ = p1ncwChi`. -/
lemma p1ncw_contMDiff_down :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ndDown p1ncwChi (p1ncExt ζ)) := by
  have e : p1ndDown p1ncwChi (p1ncExt ζ) = Sum.elim
      (fun y : S2 => p1ncwChi (Sum.inl y) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2) y (ζ y))
      (fun y : S2 => p1ncwChi (Sum.inr y) •
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ζ (pt 2))) := by
    funext y; rcases y with y | y <;> rfl
  rw [e]
  refine ContMDiff.sumElim ?_ ?_
  · refine contMDiff_of_tsupport fun y hy => ?_
    have hy1 : y ∈ tsupport fun y : S2 => p1ncwChi (Sum.inl y) :=
      tsupport_smul_subset_left _ _ hy
    have hy2 : (Sum.inl y : S22) ∈ tsupport p1ncwChi :=
      closure_minimal (s := Function.support fun y : S2 => p1ncwChi (Sum.inl y))
        (t := (Sum.inl : S2 → S22) ⁻¹' tsupport p1ncwChi) (fun z hz => subset_closure hz)
        ((isClosed_tsupport _).preimage continuous_inl) hy1
    have hy3 := p1ncwChi_ht hy2
    exact ((p1ncwChi_smooth.comp (ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2)
      (M' := S2))).contMDiffAt).smul (p1ncw_contMDiffAt_read hsm (by linarith))
  · exact (p1ncwChi_smooth.comp (ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2))).smul
      contMDiff_const

/-- The field along `u₀` of a continuous vector field is continuous. -/
lemma p1ncw_ext_cont (hc : IsContSection ncMU ζ) : IsContSection p1NFold (p1ncExt ζ) := by
  intro x
  rcases x with x | x
  · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 (hc x)
  · exact (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 continuousAt_const

/-- The constant `ζ(e₂)`, cut off on the disc. -/
def p1ncwG (ζ : Section E2 sphere3) (k : Fin (Module.finrank ℝ E2)) : ℝ × ℝ → ℝ :=
  fun p => discCut p * crd k (ζ (pt 2 : S2))

lemma contDiff_p1ncwG (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1ncwG ζ k) :=
  contDiff_discCut.mul contDiff_const

lemma tsupport_p1ncwG (k : Fin (Module.finrank ℝ E2)) : tsupport (p1ncwG ζ k) ⊆ closedDisc :=
  tsupport_mul_subset_left.trans tsupport_discCut

variable (hA : IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

local notation "BB" => p1ncbAtlas hA hs0

/-- **The blocks of `η = p1ncExt ζ` along `u₀`**: on the discs of `A` on the main sphere the
blocks `s` of `ζ` in the atlas of `S²`, on the ghost sphere the constant `ζ(e₂)`, on the necks
the blocks of the smooth function `χ Γ⁻¹ η`. -/
def p1ncwBlk (s : (blocks BB δ h0 hmono) 0) (hδ0 : δ 0 < 2 * Real.pi) :
    (blocks A δ h0 hmono) 0 :=
  (fun ik => if (A.center ik.1).isLeft then s.1 (ik.1.castSucc, ik.2) else
      toHdisc (contDiff_p1ncwG (ζ := ζ) ik.2) (tsupport_p1ncwG (ζ := ζ) ik.2) (3 + 0)
        (Neck.δ_nonneg δ h0 hmono 0),
    (smoothBlocks2L δ h0 hmono (p1ncw_contMDiff_down hsm) hA 0 hδ0).2)

/-- **The blocks represent `η = p1ncExt ζ` along `u₀`.** -/
theorem p1ncw_isRep {s : (blocks BB δ h0 hmono) 0} (hr : IsRep (A := BB) ζ s)
    (hδ0 : δ 0 < 2 * Real.pi) :
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncExt ζ)
      (p1ncwBlk hsm hA hs0 δ h0 hmono s hδ0) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · rcases hci : A.center i with z | z
    · have hl : (A.center i).isLeft = true := by rw [hci]; rfl
      have e : discBlock (A := p1NAtlas A hA) (p1ncwBlk hsm hA hs0 δ h0 hmono s hδ0) i k =
          s.1 (i.castSucc, k) := if_pos hl
      rw [e]
      have hcen : (BB).center i.castSucc = z := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
      have hsc : (BB).ε i.castSucc = A.ε i := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
      refine (hr.1 i.castSucc k).trans (EventuallyEq.of_eq (funext fun p => ?_))
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p) ((BB).center i.castSucc)
          (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p)
          (ζ (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p))) =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
          (p1ncExt ζ (twoSpheres.discPt (A.center i) (A.ε i) p)))
      rw [hcen, hsc, hci, discPt_inl_two]
      rfl
    · have hl : (A.center i).isLeft = false := by rw [hci]; rfl
      have e : discBlock (A := p1NAtlas A hA) (p1ncwBlk hsm hA hs0 δ h0 hmono s hδ0) i k =
          toHdisc (contDiff_p1ncwG (ζ := ζ) k) (tsupport_p1ncwG (ζ := ζ) k) (3 + 0)
            (Neck.δ_nonneg δ h0 hmono 0) := if_neg (by rw [hl]; decide)
      rw [e]
      refine (val_toHdisc _ _ _ _).trans (EventuallyEq.of_eq (funext fun p => ?_))
      change discCut p * crd k (ζ (pt 2 : S2)) = discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p)) (p1NFold (A.center i))
          (p1NFold (twoSpheres.discPt (A.center i) (A.ε i) p))
          (p1ncExt ζ (twoSpheres.discPt (A.center i) (A.ε i) p)))
      rw [hci, discPt_inr_two]
      change _ = discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
        (pt 2 : S2) (ζ (pt 2 : S2)))
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
  · exact congrArg (crd k) (p1ndDown_nodal (p1ncwChi_cut hA hs0) (p1ncExt ζ) (p1n_node_nodal j))
  · exact (memLp_neckRep (p1ncw_contMDiff_down hsm) hA j k).coeFn_toLp.trans
      (EventuallyEq.of_eq (p1ndDown_neckRep (p1ncwChi_cut hA hs0) hA (p1ncExt ζ) j k))

/-- The blocks lie in `H^{3,δ₀}_c(u₀*TS²)`. -/
theorem p1ncwBlk_mem {s : (blocks BB δ h0 hmono) 0} (hc : IsContSection ncMU ζ)
    (hr : IsRep (A := BB) ζ s) (hδ0 : δ 0 < 2 * Real.pi) :
    p1ncwBlk hsm hA hs0 δ h0 hmono s hδ0 ∈ p1NFu hA δ h0 hmono :=
  (mem_p1NFu_iff hA δ h0 hmono).2 ⟨_, p1ncw_ext_cont hc, p1ncExt_matching _,
    p1ncw_isRep hsm hA hs0 δ h0 hmono hr hδ0⟩

end Field

end GWMemoir
