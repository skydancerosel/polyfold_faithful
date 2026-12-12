import GWMemoir.P1NCWBlk

/-!
# The operator along the nodal centre is onto, and sc-Fredholm of index `4`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`,
`J = jStd`, for the operator `D' = p1ncoD : E_{u₀} → F_{u₀}` along the centre `u₀ = p1NFold` of
a ghost-bubble chart (`GWMemoir.P1NCOOp`).

`GWMemoir.p1ncv_onto_iff_main` reduces ontoness of `D'` on level `0` to `P1NCVMain`: the forms
of `F_{u₀}` vanishing above the height `43/50`.  For such an `f`, representing the anti-linear
form `ξ₁` (`GWMemoir.fibreSpace_eq_formsSub`):

* its transfer `p1ncwF f` to the atlas `B` of `S²` lies in the fibre of `B`
  (`GWMemoir.p1ncw_isFormRep`), and `D f_id(0)` is onto on level `0` (`GWMemoir.p1D_onto`):
  `D f_id(0) s = p1ncwF f` for a section `ζ` of `S²` with blocks `s`;
* the last disc of `B` (at `e₂`, scale `1`) carries the block `0`, so the reading of `ζ` in the
  chart at `e₂` is holomorphic and smooth on `‖x‖² < 1/8` (`GWMemoir.p1ncw_contDiffOn_disc`),
  which contains the points of height `> 31/33`;
* the section `η = p1ncExt ζ` along `u₀` has the blocks `v = p1ncwBlk` in
  `H^{3,δ₀}_c(u₀*TS²)` (`GWMemoir.p1ncw_isRep`), and `p1ncoForm η` is represented by `f`: on
  the discs of `A` on the main sphere by `GWMemoir.p1ncq_s2DF_disc`, and on the ghost sphere and
  the necks both forms vanish.  Hence `p1nclOp v = f`.

## Main results

* **`p1ncw_main`**: `P1NCVMain` (`0 < δ₀`, `δ₀ < 2π`, `s₀ ≥ 1`);
* **`p1ncw_onto`**: `D'` is onto on level `0`;
* **`p1ncw_index`**: `D'` is onto on every level, sc-Fredholm, of index `4`;
* `p1ncw_exists_chart`: for the atlas of `GWMemoir.p1ncb_exists_chart` with the weights
  `δ_m = π − 1/(m+2)`, glue data and data of the operator, these conclusions hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The form of the section along `u₀` -/

/-- `p1ncoForm (p1ncExt ζ)` vanishes on the ghost sphere. -/
lemma p1ncw_form_inr (ζ : Section E2 sphere3) (y : S2) :
    p1ncoForm (p1ncExt ζ) (Sum.inr y) = 0 := by
  rw [p1ncoForm_inr]
  have hd : dForm (p1ncExt ζ) (Sum.inr y : twoSpheres.S) = 0 :=
    p1ncv_mfderiv_inr (p1ncExt ζ) (ζ (pt 2)) (fun _ => rfl) y
  ext1 w
  have h := p1nco_projF_apply p1ncJ0 (dForm (p1ncExt ζ)) (Sum.inr y : twoSpheres.S) w
  rw [hd] at h
  simp only [zero_apply, map_zero, add_zero, smul_zero] at h
  exact h

/-- `p1ncoForm (p1ncExt ζ)` vanishes above the height `31/33` when the twisted derivative of
`ζ` in the chart at `e₂` vanishes on the disc at `e₂` of scale `1`. -/
lemma p1ncw_form_high {ζ : Section E2 sphere3}
    (htw : ∀ p ∈ discD, p1ncoTwS ζ (pt 2 : S2) (sphere3.discPt (pt 2 : S2) 1 p) = 0)
    {y : S2} (h : 31 / 33 < p1ndHt (Sum.inl y)) : p1ncoForm (p1ncExt ζ) (Sum.inl y) = 0 := by
  obtain ⟨hy, hD, he⟩ := p1ncw_ht_disc h
  have hz : p1ncoTwS ζ (pt 2 : S2) y = 0 := by rw [← he]; exact htw _ hD
  have hch := p1ncoTwS_change ζ hy (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  rw [hz, ContinuousLinearMap.comp_zero] at hch
  rw [p1ncoForm_inl]
  change (1 / 2 : ℝ) • p1ncoTwS ζ y y = 0
  ext1 w
  have h1 := congrArg (fun T : E2 →L[ℝ] E2 =>
    T (tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w)) hch
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h1
  rw [s2_tcc_inv (pt 2) y hy] at h1
  simp [h1]

/-! ## 2. The transfer of the forms to the atlas of `S²` -/

/-- A form along `u₀` on the main sphere, read in the charts at `z` and `y`. -/
lemma p1ncw_formAt_inl (ξ : Form E2 twoSpheres) (z y : S2) :
    formAt p1NFold (Sum.inl z) ξ (Sum.inl y) = formAt ncMU z (fun y' => ξ (Sum.inl y')) y := by
  change (tangentCoordChange 𝓘(ℝ, E2) y z y).comp ((ξ (Sum.inl y)).comp
    (tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y))) = _
  rw [tangentCoordChange_inl]
  rfl

/-- The cut-off between the heights `22/25` and `9/10`. -/
def p1ncwChiF : S22 → ℝ := p1ncsCut (22 / 25) (9 / 10)

lemma p1ncwChiF_ht {x : S22} (hx : p1ncwChiF x ≠ 0) : 43 / 50 ≤ p1ndHt x :=
  le_trans (by norm_num) (p1ncsCut_pos (by norm_num) hx).le

/-- `(1 − χ') ξ₁` on the main sphere, a form along the identity of `S²`. -/
def p1ncwXi (ξ₁ : Form E2 twoSpheres) : Form E2 sphere3 :=
  fun y => (1 - p1ncwChiF (Sum.inl y)) • ξ₁ (Sum.inl y)

/-- **`(1 − χ') ξ₁` is anti-linear** when `ξ₁` is anti-linear off the node. -/
lemma p1ncw_anti {ξ₁ : Form E2 twoSpheres} (h : IsAntiOff jStd twoSpheres p1NFold ξ₁) :
    IsAntiOff jStd sphere3 ncMU (p1ncwXi ξ₁) := by
  intro y _
  by_cases hy : p1ncwChiF (Sum.inl y) = 1
  · change (1 - p1ncwChiF (Sum.inl y)) • ξ₁ (Sum.inl y) ∈ _
    rw [hy, sub_self, zero_smul]
    exact Submodule.zero_mem _
  · have hoff : ∀ p ∈ twoSpheres.nodes, (Sum.inl y : twoSpheres.S) ∉ p := by
      intro p hp hyp
      rcases twoSpheres_nodal_cases ⟨p, hp, hyp⟩ with h' | h'
      · apply hy
        rw [h']
        exact p1ncsCut_one (by norm_num) (by rw [p1ndHt_node]; norm_num)
      · exact Sum.inl_ne_inr h'
    exact Submodule.smul_mem _ _ (h _ hoff)

section Transfer

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hs0 : ∀ j, 1 ≤ A.s0 j) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "BB" => p1ncbAtlas hA hs0

/-- **The transfer of the fibre blocks at `u₀` to the fibre blocks of the atlas of `S²`**: the
block of the disc `i` of `A` on the disc `i` of the atlas of `S²`, `0` on the last disc. -/
def p1ncwF (f : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) 0) : (fibreBlocks BB δ h0 hmono) 0 :=
  (p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (p1ncrIxF A) 0 f.1, 0)

lemma p1ncwF_cast (f : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) 0) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    fDiscBlock (p1ncwF hA hs0 δ h0 hmono f) i.castSucc d k = f.1 (i, d, k) :=
  p1ncbPull_some (Neck.scCylOff 2 δ h0 hmono) (f := p1ncrIxF A) (k := (i.castSucc, d, k))
    (i := (i, d, k)) (by simp [p1ncrIxF]) 0 _

lemma p1ncwF_last (f : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) 0) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    fDiscBlock (p1ncwF hA hs0 δ h0 hmono f) (Fin.last A.nd) d k = 0 :=
  p1ncbPull_none (Neck.scCylOff 2 δ h0 hmono) (f := p1ncrIxF A) (k := (Fin.last A.nd, d, k))
    (by simp [p1ncrIxF]) 0 _

/-- The representatives of `(1 − χ') ξ₁` vanish on a disc at `e₂` of scale `1`. -/
lemma p1ncw_far (ξ₁ : Form E2 twoSpheres) {c : S2} {ε : ℝ} (hc : c = pt 2) (hε : ε = 1)
    (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    discCut p * crd k (formAt ncMU c (p1ncwXi ξ₁) (sphere3.discPt c ε p)
      (EuclideanSpace.single d 1)) = 0 := by
  subst hc hε
  by_cases hp : discCut p = 0
  · rw [hp, zero_mul]
  have hχ : p1ncwChiF (Sum.inl (sphere3.discPt (pt 2 : S2) 1 p)) = 1 :=
    p1ncsCut_one (by norm_num)
      (le_trans (by norm_num) (p1ncw_disc_ht (discD_of_discCut_ne hp)))
  have hz : p1ncwXi ξ₁ (sphere3.discPt (pt 2 : S2) 1 p) = 0 := by
    change (1 - p1ncwChiF (Sum.inl (sphere3.discPt (pt 2 : S2) 1 p))) • _ = 0
    rw [hχ, sub_self, zero_smul]
  simp [formAt, hz]

/-- **The transfer represents `(1 − χ') ξ₁`** for a fibre element `f` at `u₀` representing
`ξ₁` and a form `ξ` vanishing above the height `43/50`. -/
theorem p1ncw_isFormRep {f : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) 0}
    {ξ ξ₁ : Form E2 twoSpheres}
    (hξ : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ f)
    (hξ0 : ∀ x, 43 / 50 ≤ p1ndHt x → ξ x = 0)
    (hξ₁ : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ₁ f) :
    IsFormRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncwXi ξ₁)
      (p1ncwF hA hs0 δ h0 hmono f) := by
  refine ⟨fun i d k => ?_, fun j => j.elim0⟩
  induction i using Fin.lastCases with
  | last =>
    rw [p1ncwF_last]
    exact val_zero_ae.trans (EventuallyEq.of_eq (funext fun p =>
      (p1ncw_far ξ₁ p1ncbCen_last p1ncbSc_last d k p).symm))
  | cast i =>
    rw [p1ncwF_cast]
    rcases hci : A.center i with z | z
    · have hcen : (BB).center i.castSucc = z := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
      have hsc : (BB).ε i.castSucc = A.ε i := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
      filter_upwards [hξ.1 i d k, hξ₁.1 i d k] with p h1 h2
      change H.val (f.1 (i, d, k)) p = _ at h1 h2
      have e1 : formDiscRep BB i.castSucc d k (p1ncwXi ξ₁) p =
          (1 - p1ncwChiF (Sum.inl (sphere3.discPt z (A.ε i) p))) *
            formDiscRep (p1NAtlas A hA) i d k ξ₁ p := by
        change discCut p * crd k (formAt ncMU ((BB).center i.castSucc) (p1ncwXi ξ₁)
            (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p)
            (EuclideanSpace.single d 1)) = _ * (discCut p * crd k (formAt p1NFold (A.center i)
              ξ₁ (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)))
        rw [hcen, hsc, hci, discPt_inl_two]
        erw [p1ncw_formAt_inl]
        simp only [formAt, p1ncwXi, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, smul_apply, map_smul,
          smul_eq_mul]
        ring
      change H.val (f.1 (i, d, k)) p = formDiscRep BB i.castSucc d k (p1ncwXi ξ₁) p
      rw [e1]
      by_cases hχ : p1ncwChiF (Sum.inl (sphere3.discPt z (A.ε i) p)) = 0
      · rw [hχ, sub_zero, one_mul, h2]
      · have hz : ξ (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
          rw [hci, discPt_inl_two]
          exact hξ0 _ (p1ncwChiF_ht hχ)
        have hr0 : formDiscRep (p1NAtlas A hA) i d k ξ p = 0 := by
          change discCut p * crd k (formAt p1NFold (A.center i) ξ
            (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)) = 0
          unfold formAt
          rw [hz, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
          simp
        rw [← h2, h1, hr0, mul_zero]
    · have hcen : (BB).center i.castSucc = pt 2 := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
      have hsc : (BB).ε i.castSucc = 1 := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
      have hr0 : formDiscRep (p1NAtlas A hA) i d k ξ = 0 := by
        refine p1ncq_formDiscRep_zero (A := p1NAtlas A hA) i d k fun p => ?_
        change ξ (twoSpheres.discPt (A.center i) (A.ε i) p) = 0
        rw [hci, discPt_inr_two]
        exact hξ0 _ (by change (43 / 50 : ℝ) ≤ 1; norm_num)
      refine (hξ.1 i d k).trans (EventuallyEq.of_eq (funext fun p => ?_))
      rw [hr0]
      exact (p1ncw_far ξ₁ hcen hsc d k p).symm

/-- **The transfer lies in the fibre of the atlas of `S²`.** -/
theorem p1ncwF_mem {f : (fibreBlocks (p1NAtlas A hA) δ h0 hmono) 0}
    (hf : f ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) {ξ : Form E2 twoSpheres}
    (hξ : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ f)
    (hξ0 : ∀ x, 43 / 50 ≤ p1ndHt x → ξ x = 0) :
    p1ncwF hA hs0 δ h0 hmono f ∈ fibreSpace jStd BB δ h0 hmono := by
  obtain ⟨ξ₁, ha, hξ₁⟩ := (fibreSpace_eq_formsSub jStd (p1NAtlas A hA) δ h0 hmono).le hf
  exact formsSub_le jStd BB δ h0 hmono
    ⟨p1ncwXi ξ₁, p1ncw_anti ha, p1ncw_isFormRep hA hs0 δ h0 hmono hξ hξ0 hξ₁⟩

end Transfer

/-! ## 3. `P1NCVMain`, ontoness and the index -/

section Main

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "BB" => p1ncbAtlas hA hs0

include hs0 in
/-- **`P1NCVMain`**: every element of the fibre `F_{u₀}` on level `0` representing a form which
vanishes above the height `43/50` is `p1nclOp v` for some `v ∈ H^{3,δ₀}_c(u₀*TS²)`
(`0 < δ₀ < 2π`, `s₀ ≥ 1`). -/
theorem p1ncw_main (hδ0 : 0 < δ 0) (hδ2 : δ 0 < 2 * Real.pi) : P1NCVMain N hA δ h0 hmono := by
  rintro f hf ⟨ξ, hξ, hξ0⟩
  set hB := p1ncb_discsInCharts hA hs0
  set G := p1ncbGlue hA hs0
  have hf' : p1ncwF hA hs0 δ h0 hmono f ∈
      (fibreBlocks BB δ h0 hmono).levelSub (fibreSpace jStd BB δ h0 hmono) 0 :=
    p1ncwF_mem hA hs0 δ h0 hmono hf hξ hξ0
  obtain ⟨s, hs⟩ := (p1D_onto hB G δ h0 hmono hδ0).1 ⟨_, hf'⟩
  have hs' : (s2DF jStd hB G δ h0 hmono s).1 = p1ncwF hA hs0 δ h0 hmono f := by
    rw [← p1D_zero_eq, hs]
  obtain ⟨ζ, hc, hr⟩ := s2_exists_rep hB δ h0 hmono s
  -- the last disc of the atlas of `S²` carries the block `0`
  have hz : ∀ d k, (H.val ((s2DF jStd hB G δ h0 hmono s).1.1 (Fin.last A.nd, d, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := by
    intro d k
    have e : (s2DF jStd hB G δ h0 hmono s).1.1 (Fin.last A.nd, d, k) = 0 := by
      rw [hs']; exact p1ncwF_last hA hs0 δ h0 hmono f d k
    rw [e]; exact val_zero_ae
  have hcen : (BB).center (Fin.last A.nd) = pt 2 := p1ncbCen_last
  have hsc : (BB).ε (Fin.last A.nd) = 1 := p1ncbSc_last
  have hsm := p1ncw_contDiffOn_disc hB G δ h0 hmono hc hr (Fin.last A.nd) hz
  rw [hcen, hsc] at hsm
  have htw : ∀ p ∈ discD,
      p1ncoTwS ζ (pt 2 : S2) (sphere3.discPt (pt 2 : S2) 1 p) = 0 := by
    intro p hp
    have h := (p1ncw_twS_eq (B := BB) ζ (Fin.last A.nd) p).trans
      (p1ncw_disc_dbar_zero hB G δ h0 hmono hc hr (Fin.last A.nd) hz hp)
    rw [hcen, hsc] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  -- the section along `u₀`
  have hrη := p1ncw_isRep hsm hA hs0 δ h0 hmono hr hδ2
  have hcη := p1ncw_ext_cont hc
  have hF : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncoForm (p1ncExt ζ)) f := by
    refine ⟨fun i d k => ?_, fun j k => ?_⟩
    · rcases hci : A.center i with z | z
      · have hcen' : (BB).center i.castSucc = z := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
        have hsc' : (BB).ε i.castSucc = A.ε i := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
        have e : f.1 (i, d, k) = (s2DF jStd hB G δ h0 hmono s).1.1 (i.castSucc, d, k) := by
          rw [hs']; exact (p1ncwF_cast hA hs0 δ h0 hmono f i d k).symm
        change (H.val (f.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
        rw [e]
        refine (p1ncq_s2DF_disc hB G δ h0 hmono hc hr i.castSucc d k).trans
          (EventuallyEq.of_eq (funext fun p => ?_))
        change _ = discCut p * crd k (formAt p1NFold (A.center i) (p1ncoForm (p1ncExt ζ))
          (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))
        rw [hcen', hsc', hci, discPt_inl_two]
        erw [p1ncoForm_formAt_inl (p1ncExt ζ) (discPt_mem_source sphere3_chartsOnto z (A.ε i) p)]
        rfl
      · have hz1 : formDiscRep (p1NAtlas A hA) i d k ξ = 0 := by
          refine p1ncq_formDiscRep_zero (A := p1NAtlas A hA) i d k fun p => ?_
          change ξ (twoSpheres.discPt (A.center i) (A.ε i) p) = 0
          rw [hci, discPt_inr_two]
          exact hξ0 _ (by change (43 / 50 : ℝ) ≤ 1; norm_num)
        have hz2 : formDiscRep (p1NAtlas A hA) i d k (p1ncoForm (p1ncExt ζ)) = 0 := by
          refine p1ncq_formDiscRep_zero (A := p1NAtlas A hA) i d k fun p => ?_
          change p1ncoForm (p1ncExt ζ) (twoSpheres.discPt (A.center i) (A.ε i) p) = 0
          rw [hci, discPt_inr_two]
          exact p1ncw_form_inr ζ _
        exact (hξ.1 i d k).trans (by rw [hz1, hz2])
    · have hχ := p1ncwChi_cut hA hs0
      have hz1 : formNeckRep (p1NAtlas A hA) j k ξ = 0 :=
        p1ncg_formNeckRep_zero hχ hA
          (fun y hy => hξ0 y (le_trans (by norm_num) (p1ncwChi_one_ht hy))) j k
      have hz2 : formNeckRep (p1NAtlas A hA) j k (p1ncoForm (p1ncExt ζ)) = 0 :=
        p1ncg_formNeckRep_zero hχ hA (fun y hy => by
          rcases y with y | y
          · exact p1ncw_form_high htw (lt_of_lt_of_le (by norm_num) (p1ncwChi_one_ht hy))
          · exact p1ncw_form_inr ζ y) j k
      exact (hξ.2 j k).trans (by rw [hz1, hz2])
  exact ⟨p1ncwBlk hsm hA hs0 δ h0 hmono s.1 hδ2,
    p1ncwBlk_mem hsm hA hs0 δ h0 hmono hc hr hδ2,
    IsFormRep.unique (A := p1NAtlas A hA) (p1ncoForm_isFormRep N hA δ h0 hmono hcη hrη) hF⟩

variable (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hδ0 : 0 < δ 0)

local notation "DU" => p1ncoD N hA δ h0 hmono hD hG hδ hδ0

include hs0 in
/-- **`D'` is onto on level `0`.** -/
theorem p1ncw_onto : Surjective (DU 0) := by
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_target
  exact (p1ncv_onto_iff_main N hA δ h0 hmono hD G hG hδ hδ0 hs0).2
    (p1ncw_main N hA δ h0 hmono hs0 hδ0 (hδ 0))

include hs0 in
/-- **Theorem 1.12 along the nodal centre (Memoir Prop 4.23 (1), p. 118)**: `D'` is onto on
every level, sc-Fredholm, of index `4` (`0 < δ₀`, `δ_m < 2π`, `s₀ ≥ 1`). -/
theorem p1ncw_index : (∀ m, Surjective (DU m)) ∧ IsScFredholm (DU) ∧ scIndex (DU) = 4 := by
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_target
  exact p1ncv_onto_of_main N hA δ h0 hmono hD G hG hδ hδ0 hs0
    (p1ncq_remainders N hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (p1ncw_main N hA δ h0 hmono hs0 hδ0 (hδ 0))

include hs0 in
/-- **Transversality along the nodal centre**: the conclusions of `GWMemoir.p1nco_transversal`
hold; `T(a, v) = D' v` on `ℂ ⊕ E_{u₀}` is sc-Fredholm of index `6`, onto on level `0`, with
kernel of dimension `6`. -/
theorem p1ncw_transversal :
    (∀ m, Surjective (DU m)) ∧ IsScFredholm (p1nclT ℂ (DU)) ∧ scIndex (p1nclT ℂ (DU)) = 6 ∧
      P1NCKerHol hA δ h0 hmono hD (p1nclT ℂ (DU)) ∧ Surjective (p1nclT ℂ (DU) 0) ∧
      Module.finrank ℝ (LinearMap.ker (p1nclT ℂ (DU) 0 :
        ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →ₗ[ℝ]
          (p1ncgFib hA δ h0 hmono hG hδ hδ0) 0)) = 6 ∧
      Module.finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
      (∀ v ∈ p1ncK hA δ h0 hmono hD, p1nclT ℂ (DU) 0 ((0 : ℂ), v) = 0) ∧
      ∀ a : ℂ, ∃ v : (p1NEuSc hA δ h0 hmono hD) 0, p1nclT ℂ (DU) 0 (a, v) = 0 := by
  obtain ⟨-, hF, hi⟩ := p1ncw_index N hA δ h0 hmono hs0 hD hG hδ hδ0
  exact p1nco_transversal N hA δ h0 hmono hD hG hδ hδ0 hF hi

end Main

/-! ## 4. One atlas -/

local notation "δN" => nodeWeights
set_option quotPrecheck false in
local notation "h0N" => nodeWeights_spec.1.le
set_option quotPrecheck false in
local notation "hmN" => nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "hδN" => nodeWeights_spec.2.2
set_option quotPrecheck false in
local notation "hδ0N" => nodeWeights_spec.1

/-- **The setting is not empty**: for the atlas of `GWMemoir.p1ncb_exists_chart` (standard neck
charts starting at `s₀ = 1`, gluing charts, the stabilization point in a disc) with the weights
`δ_m = π − 1/(m+2)` and data `N` of the operator, `D'` is onto on every level, sc-Fredholm, of
index `4`. -/
theorem p1ncw_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hD : P1NDense hA δN h0N hmN) (N : P1NCLData A), P1NSigDisc A ∧
      (∀ m, Surjective (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N m)) ∧
      IsScFredholm (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N) ∧
      scIndex (p1ncoD N hA δN h0N hmN hD hG hδN hδ0N) = 4 := by
  obtain ⟨A, hA, hG, hσ, hs1, -⟩ := p1ncb_exists_chart
  have hD : P1NDense hA δN h0N hmN := p1n_dense hA _ _ _ hG hδN hδ0N
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_target
  obtain ⟨N⟩ := p1ncl_nonempty_data hA ⟨G⟩
  have hs0 : ∀ j, 1 ≤ A.s0 j := fun j => (hs1 j).ge
  exact ⟨A, hA, hG, hD, N, hσ, p1ncw_index N hA _ _ _ hs0 hD hG _ _⟩

end GWMemoir
