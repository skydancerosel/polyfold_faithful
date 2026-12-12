import GWMemoir.P1NCQS2

/-!
# The remainder of the model on the main sphere raises the level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = p1ncoD` along the centre `u₀` of a ghost-bubble chart and the
model `T₁ = D f_{id}(0)` on the main sphere (`GWMemoir.P1NCRgOp`), `R₁ = 1 − χ₄`,
`Q₁ = 1 − χ₄`.

For `η` along `u₀`, `ξ = η` on the main sphere and `ρ = 1 − χ₄`, on a disc of the main sphere
with centre `z`, read in the chart `ψ_z` (`h = ρ ∘ ψ_z⁻¹`, `c` the reading of `ξ`):

  `T₁ R₁ η − Q₁ D' η = ½ (p1ncoTwS (ρ ξ) − ρ p1ncoTwS ξ) = ½ (Dh(e_d) c + Dh(J̃ e_d) J̃ c)`

(`GWMemoir.p1ncq_twS_smul`), an operator of order zero in the blocks of `η` with smooth
coefficients supported in `KP` (`GWMemoir.p1ncqCoef`).  On the discs at `e₂` both sides vanish:
`χ₄ = 1` there.

## Main results

* `p1ncq_twS_far`: the twisted derivative vanishes where the section vanishes near the point;
* **`p1ncq_main_pt`**, `p1ncq_main_blk`, `p1ncq_main_ae`: the pointwise identity on a disc of
  the main sphere;
* `p1ncq_sub_lift`, `p1ncq_sub_zero`: a block `T − c V` equal a.e. to `∑_l a_l w_l`, or to `0`,
  raises the level;
* **`p1ncq_raise1`**: the remainder `T₁ R₁ − Q₁ D'` raises the level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Pointwise statements -/

/-- **The twisted derivative vanishes where the section vanishes near the point.** -/
lemma p1ncq_twS_far {ξ : Section E2 sphere3} {z y : S2} {x : E2}
    (hx : extChartAt 𝓘(ℝ, E2) z y = x)
    (h : ∀ᶠ x' in 𝓝 x, ξ ((extChartAt 𝓘(ℝ, E2) z).symm x') = 0) :
    p1ncoTwS ξ z y = 0 := by
  subst hx
  refine p1ncq_twS_zero ?_
  filter_upwards [h] with x' hx'
  simp only [s2C, Pi.zero_apply]
  rw [hx', map_zero]

/-- A property of the points of a disc holds near each point of the open disc, read in the
chart. -/
lemma p1ncq_eventually_disc {z : S2} {ε : ℝ} (hε : ε ≠ 0) {P : S2 → Prop}
    (h : ∀ p' ∈ discD, P (sphere3.discPt z ε p')) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ∀ᶠ x' in 𝓝 (sphere3.place z ε p), P ((extChartAt 𝓘(ℝ, E2) z).symm x') := by
  have hc : ContinuousAt (placeInv (X := sphere3) z ε) (sphere3.place z ε p) :=
    (continuous_placeInv (X := sphere3) z ε).continuousAt
  have hmem : placeInv (X := sphere3) z ε (sphere3.place z ε p) ∈ discD :=
    (congrArg (· ∈ discD) (placeInv_place (X := sphere3) z hε p)).mpr hp
  filter_upwards [hc.preimage_mem_nhds (isOpen_discD.mem_nhds hmem)] with x hx
  have e : (extChartAt 𝓘(ℝ, E2) z).symm x =
      sphere3.discPt z ε (placeInv (X := sphere3) z ε x) :=
    congrArg (extChartAt 𝓘(ℝ, E2) z).symm (place_placeInv (X := sphere3) z hε x).symm
  rw [e]
  exact h _ hx

/-- The cut-off `1 − χ₄` on the main sphere. -/
def p1ncqRho : S2 → ℝ := fun q => 1 - p1ncsChi4 (Sum.inl q)

lemma p1ncqRho_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1ncqRho :=
  p1ncb_one_sub_smooth.comp ContMDiff.inl

/-- **The pointwise identity on a disc of the main sphere**: at `y` with `ψ_z(y) = P p`, where
the reading `c` of `ξ` is differentiable,
`β e_k*(½ p1ncoTwS (ρ ξ) e_d) − chiP ρ · β e_k*(½ p1ncoTwS ξ e_d) = ∑_l a_{d,k,l} β c_l`. -/
theorem p1ncq_main_pt (η : Section E2 twoSpheres) {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (P : ℝ × ℝ → E2) (p : ℝ × ℝ)
    (hx : extChartAt 𝓘(ℝ, E2) z y = P p)
    (hdiff : DifferentiableAt ℝ (s2C z (p1ncMain η)) (P p)) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η) z y)
        (EuclideanSpace.single d 1)) -
      chiP p * p1ncqRho y *
        (discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) z y)
          (EuclideanSpace.single d 1))) =
      ∑ l, p1ncqCoef (p1ncqRho ∘ (extChartAt 𝓘(ℝ, E2) z).symm) P
          (s2J jStd z) (s2J jStd z) d k l p *
        (discCut p * crd l (s2C z (p1ncMain η) (P p))) := by
  rw [p1ncq_coef_sum, p1ncqM_apply, ← hx]
  rw [← hx] at hdiff
  have L := p1ncq_twS_smul p1ncqRho_smooth (p1ncMain η) hy hdiff
  have L' : p1ncoTwS (p1ncsDiscSec η) z y = _ := L
  rw [L']
  have hχ := p1ncb_discCut_chiP p
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
  linear_combination (-(1 / 2 : ℝ) * p1ncqRho y *
    crd k (p1ncoTwS (p1ncMain η) z y (EuclideanSpace.single d 1))) * hχ

/-- **The pointwise identity on a disc of the main sphere, in the blocks**: for a disc of `A`
with centre `c = z` on the main sphere and the disc of the atlas of `S²` with centre `c' = z`
and the same scale. -/
theorem p1ncq_main_blk (η : Section E2 twoSpheres) {z : S2} {c : twoSpheres.S}
    (hc : c = Sum.inl z) {c' : S2} (hc' : c' = z) {ε ε' : ℝ} (hε' : ε' = ε) (p : ℝ × ℝ)
    (hdiff : DifferentiableAt ℝ (p1nckC c η) (twoSpheres.place c ε p)) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) :
    discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η) c' (sphere3.discPt c' ε' p))
        (EuclideanSpace.single d 1)) -
      chiP p * (1 - p1ncsChi4 (twoSpheres.discPt c ε p)) *
        (discCut p * crd k (formAt p1NFold c (p1ncoForm η) (twoSpheres.discPt c ε p)
          (EuclideanSpace.single d 1))) =
      ∑ l, p1ncqCoef (p1ncqRho ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (sphere3.place z ε)
          (s2J jStd z) (s2J jStd z) d k l p *
        (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt c ε p))
          (p1NFold c) (p1NFold (twoSpheres.discPt c ε p)) (η (twoSpheres.discPt c ε p)))) := by
  subst hc hc' hε'
  rw [p1nckC_inl, p1nck_place_inl] at hdiff
  have hys := discPt_mem_source sphere3_chartsOnto c' ε' p
  have key := p1ncq_main_pt η hys (sphere3.place c' ε') p
    (extChartAt_discPt sphere3_chartsOnto c' ε' p) hdiff d k
  have hF : formAt p1NFold (Sum.inl c') (p1ncoForm η) (twoSpheres.discPt (Sum.inl c') ε' p) =
      (1 / 2 : ℝ) • p1ncoTwS (p1ncMain η) c' (sphere3.discPt c' ε' p) := by
    rw [discPt_inl_two]
    exact p1ncoForm_formAt_inl η hys
  have hR : 1 - p1ncsChi4 (twoSpheres.discPt (Sum.inl c') ε' p) =
      p1ncqRho (sphere3.discPt c' ε' p) := by
    rw [discPt_inl_two]; rfl
  have hT : tangentCoordChange 𝓘(ℝ, E2) (p1NFold (twoSpheres.discPt (Sum.inl c') ε' p))
      (p1NFold (Sum.inl c')) (p1NFold (twoSpheres.discPt (Sum.inl c') ε' p))
      (η (twoSpheres.discPt (Sum.inl c') ε' p)) =
      s2C c' (p1ncMain η) (sphere3.place c' ε' p) := by
    rw [discPt_inl_two]; rfl
  rw [hF, hR, hT]
  exact key

/-- On a disc at `e₂` of scale `1` the twisted derivative of `(1 − χ₄) η` vanishes. -/
lemma p1ncq_T1_far (η : Section E2 twoSpheres) {c : S2} {ε : ℝ} (hc : c = pt 2) (hε : ε = 1)
    {p : ℝ × ℝ} (hp : p ∈ discD) : p1ncoTwS (p1ncsDiscSec η) c (sphere3.discPt c ε p) = 0 := by
  subst hc hε
  refine p1ncq_twS_far (extChartAt_discPt sphere3_chartsOnto _ _ p)
    (p1ncq_eventually_disc one_ne_zero (P := fun q => p1ncsDiscSec η q = 0)
      (fun p' hp' => ?_) hp)
  change (1 - p1ncsChi4 (Sum.inl (sphere3.discPt (pt 2 : S2) 1 p'))) • _ = 0
  rw [p1ncbChi4_far hp', sub_self, zero_smul]

/-- The coefficients of the remainder on a disc of the main sphere are smooth with support in
`KP`. -/
lemma p1ncq_coef_main (z : S2) (ε : ℝ) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (∀ l, ContDiff ℝ ∞ (p1ncqCoef (p1ncqRho ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
      (sphere3.place z ε) (s2J jStd z) (s2J jStd z) d k l)) ∧
    ∀ l, tsupport (p1ncqCoef (p1ncqRho ∘ (extChartAt 𝓘(ℝ, E2) z).symm)
      (sphere3.place z ε) (s2J jStd z) (s2J jStd z) d k l) ⊆ KP :=
  ⟨fun l => contDiff_p1ncqCoef (p1ncq_contDiff_read p1ncqRho_smooth z)
    (contDiff_place (X := sphere3) z ε) (contDiff_s2J jStd z) (contDiff_s2J jStd z) d k l,
   fun l => tsupport_p1ncqCoef d k l⟩

/-! ## 2. The remainder of the model on the main sphere -/

section Close

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **A difference `T − c V` equal a.e. to `∑_l a_l w_l` raises the level**, for smooth `a_l`
with support in `KP` and blocks `w_l` of level `m`. -/
lemma p1ncq_sub_lift {ι : Type} [Fintype ι] (m : ℕ) (a : ι → ℝ × ℝ → ℝ)
    (ha : ∀ l, ContDiff ℝ ∞ (a l)) (hs : ∀ l, tsupport (a l) ⊆ KP)
    (w : ι → H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) (T S V : H 2 (Neck.δ_nonneg δ h0 hmono 0))
    (c fT fV : ℝ × ℝ → ℝ) (g : ι → ℝ × ℝ → ℝ)
    (hT : (H.val T : ℝ × ℝ → ℝ) =ᵐ[cyl] fT)
    (hS : (H.val S : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => c p * H.val V p)
    (hV : (H.val V : ℝ × ℝ → ℝ) =ᵐ[cyl] fV) (hw : ∀ l, (H.val (w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] g l)
    (hpt : ∀ᵐ p ∂cyl, fT p - c p * fV p = ∑ l, a l p * g l p) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (T - S) := by
  refine p1ncq_block_lift (h0 := h0) (hmono := hmono) m a ha hs w (T - S) ?_
  filter_upwards [val_sub_ae T S, hT, hS, hV, ae_all_iff.2 hw, hpt] with p h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h6]
  exact Finset.sum_congr rfl fun l _ => by rw [h5 l]

/-- **A difference `T − c V` with `T = 0` a.e. and `c = 0` raises the level.** -/
lemma p1ncq_sub_zero (m : ℕ) (T S V : H 2 (Neck.δ_nonneg δ h0 hmono 0)) (c fT : ℝ × ℝ → ℝ)
    (hT : (H.val T : ℝ × ℝ → ℝ) =ᵐ[cyl] fT)
    (hS : (H.val S : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => c p * H.val V p)
    (hpt : ∀ᵐ p ∂cyl, fT p = 0) (hc : ∀ p, c p = 0) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (T - S) := by
  refine p1ncq_block_zero (h0 := h0) (hmono := hmono) m (T - S) ?_
  filter_upwards [val_sub_ae T S, hT, hS, hpt] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, hc, zero_mul, sub_zero]; rfl

end Close

section Raise

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hδ0 : 0 < δ 0) (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "BB" => p1ncbAtlas hA hs0
local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "DU" => p1ncoD N hA δ h0 hmono hD hG hδ hδ0

/-- `T₁` on level `0` is `D f_{id}(0)` read in the fibre blocks. -/
lemma p1ncq_T1_eq (y : (SB) 0) :
    p1ncrT1 hA δ h0 hmono hs0 0 y =
      (s2DF jStd (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono y).1 := by
  change ((s2LinOp (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono) 0 y).1 = _
  rw [derivOpAt_s2F_zero]

lemma p1ncq_Q1_cast (w : (FU) 0) (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0 0 w).1 (i.castSucc, d, k) =
      (p1ncrMF hA δ h0 hmono 0 w.1).1 (i, d, k) :=
  p1ncbPull_some (Neck.scCylOff 2 δ h0 hmono) (f := p1ncrIxF A) (k := (i.castSucc, d, k))
    (i := (i, d, k)) (by simp [p1ncrIxF]) 0 _

lemma p1ncq_Q1_last (w : (FU) 0) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0 0 w).1 (Fin.last A.nd, d, k) = 0 :=
  p1ncbPull_none (Neck.scCylOff 2 δ h0 hmono) (f := p1ncrIxF A) (k := (Fin.last A.nd, d, k))
    (by simp [p1ncrIxF]) 0 _

/-- The pointwise identity of the remainder on a disc of `A` centred on the main sphere. -/
lemma p1ncq_main_ae {x : (EU) 0} {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x.1) (i : Fin A.nd)
    {z : S2} (hci : A.center i = Sum.inl z) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    ∀ᵐ p ∂cyl, discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η)
        ((BB).center i.castSucc) (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p))
        (EuclideanSpace.single d 1)) -
      p1ncbC (p1NAtlas A hA) (fun y => 1 - p1ncsChi4 y) i p *
        formDiscRep (p1NAtlas A hA) i d k (p1ncoForm η) p =
      ∑ l, p1ncqCoef (p1ncqRho ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (sphere3.place z (A.ε i))
          (s2J jStd z) (s2J jStd z) d k l p * discRep (p1NAtlas A hA) i l η p := by
  have hcen : (BB).center i.castSucc = z := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
  have hsc : (BB).ε i.castSucc = A.ε i := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
  filter_upwards [ae_disc_or_ext] with p hp
  rcases hp.2 with hpD | hpE
  · have hdiff := (p1nckC_hasFDerivAt hA i η fun k =>
      p1nck_differentiableAt_cU hA δ h0 hmono hc hr i k hpD).1
    have key := p1ncq_main_blk η hci hcen hsc p hdiff d k
    simp only [p1ncbC, formDiscRep, discRep, mul_assoc] at key ⊢
    exact key
  · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
    simp [formDiscRep, discRep, h0']

include hδ0 in
/-- **The remainder of the model on the main sphere raises the level**:
`D f_{id}(0)((1 − χ₄) η) − (1 − χ₄) D' η` maps level `m` to level `m + 1`. -/
theorem p1ncq_raise1 :
    P1NCRRaise (p1ncrSub ((p1ncrT1 hA δ h0 hmono hs0).comp (p1ncbRS hA δ h0 hmono hD hs0))
      ((p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0).comp (DU))) := by
  rintro m _ ⟨x', rfl⟩
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD ((EU).toBase m x')
  set x := (EU).toBase m x' with hx
  set η := p1NEta hA δ h0 hmono hD x with hη
  refine p1ncq_fibre_raise m _ (funext fun jk => jk.1.elim0) fun o => ?_
  obtain ⟨i', d, k⟩ := o
  have hT := p1ncq_s2DF_disc (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono
    (p1ncb_cont hc) (v := p1ncbRS hA δ h0 hmono hD hs0 0 x)
    (p1ncbRSB_rep hA hs0 δ h0 hmono hr) i' d k
  have e1 : (p1ncrSub ((p1ncrT1 hA δ h0 hmono hs0).comp (p1ncbRS hA δ h0 hmono hD hs0))
      ((p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0).comp (DU)) 0 x).1 (i', d, k) =
      (s2DF jStd (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0) δ h0 hmono
        (p1ncbRS hA δ h0 hmono hD hs0 0 x)).1.1 (i', d, k) -
      (p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0 0 (DU 0 x)).1 (i', d, k) := by
    rw [p1ncrSub_apply, ScOperator.comp_apply, ScOperator.comp_apply, p1ncq_T1_eq]
    rfl
  rw [e1]
  induction i' using Fin.lastCases with
  | last =>
    refine p1ncq_block_zero (h0 := h0) (hmono := hmono) m _ ?_
    rw [p1ncq_Q1_last, sub_zero]
    filter_upwards [hT, ae_disc_or_ext] with p h1 hp
    rw [h1]
    rcases hp.2 with hpD | hpE
    · rw [p1ncq_T1_far η (c := (BB).center (Fin.last A.nd)) (ε := (BB).ε (Fin.last A.nd))
        p1ncbCen_last p1ncbSc_last hpD]
      simp
    · simp [discCut_eq_zero (not_mem_closedDisc_of_extD hpE)]
  | cast i =>
    rw [p1ncq_Q1_cast]
    have hQ := coeFn_p1ncbMulF δ h0 hmono
      (fun i => contDiff_p1ncbC (A := p1NAtlas A hA) twoSpheres_target p1ncb_one_sub_smooth i)
      (fun i => tsupport_p1ncbC (A := p1NAtlas A hA) _ i) (DU 0 x).1 i d k
    have hV : (H.val ((DU 0 x).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        formDiscRep (p1NAtlas A hA) i d k (p1ncoForm η) :=
      (p1ncoForm_isFormRep N hA δ h0 hmono hc hr).1 i d k
    have hcase : (∃ z, A.center i = Sum.inl z) ∨ ∃ z, A.center i = Sum.inr z := by
      rcases A.center i with z | z
      exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩]
    rcases hcase with ⟨z, hci⟩ | ⟨z, hci⟩
    · have hw : ∀ l, (H.val (x'.1.1 (i, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          discRep (p1NAtlas A hA) i l η := fun l => by
        have e : H.val (x'.1.1 (i, l)) = H.val (x.1.1 (i, l)) := by
          rw [hx, ScBanach.ofSubspace_toBase_coe, val_blocks_toBase]
        rw [e]; exact hr.1 i l
      have hC := p1ncq_coef_main z (A.ε i) d k
      have hP := p1ncq_main_ae hA δ h0 hmono hD hs0 hc hr i hci d k
      have key := p1ncq_sub_lift (h0 := h0) (hmono := hmono) m _ hC.1 hC.2
        (fun l => x'.1.1 (i, l)) _ _ _ _ _ _ _ hT hQ hV hw ?_
      · exact key
      set_option maxRecDepth 8000 in exact hP
    · have hcen : (BB).center i.castSucc = pt 2 := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
      have hsc : (BB).ε i.castSucc = 1 := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
      have hP : ∀ᵐ p ∂cyl, discCut p * crd k (((1 / 2 : ℝ) • p1ncoTwS (p1ncsDiscSec η)
          ((BB).center i.castSucc) (sphere3.discPt ((BB).center i.castSucc)
            ((BB).ε i.castSucc) p)) (EuclideanSpace.single d 1)) = 0 := by
        filter_upwards [ae_disc_or_ext] with p hp
        rcases hp.2 with hpD | hpE
        · rw [p1ncq_T1_far η hcen hsc hpD]; simp
        · simp [discCut_eq_zero (not_mem_closedDisc_of_extD hpE)]
      have hz : ∀ p, p1ncbC (p1NAtlas A hA) (fun y => 1 - p1ncsChi4 y) i p = 0 := fun p => by
        have h1 : p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p) = 1 := by
          rw [hci, discPt_inr_two]; exact p1ncsCut_inr (by norm_num) (by norm_num) _
        change chiP p * (1 - p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p)) = 0
        rw [h1]; ring
      set_option maxRecDepth 8000 in
      exact p1ncq_sub_zero (h0 := h0) (hmono := hmono) m _ _ _ _ _ hT hQ hP hz

end Raise

end GWMemoir
