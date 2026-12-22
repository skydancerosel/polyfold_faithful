import GWMemoir.P1MXa2

/-!
# Prescribing the value of the section at `−e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Lemmas 3.14–3.17
(transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

The solution of the equations of Theorem 2.57 in the neck (`GWMemoir.p1ng1_neck_lift_sol`) is
stated for a Möbius parameter `v(x)` which is a function of the section.  For the transitions with
a corner chart the Möbius parameter also depends on the gluing parameter of the other neck.  We
store it in the value of the section at `−e₂`, a point far from the node, where the section does not
enter the neck part:

* `p1mxBumpFld v`: the smooth field on `S²` with value `v` at `−e₂` and support in `{ht ≤ 0}`;
* **`p1mx_exists_bump`**: a linear sc-operator `L : ℝ² → E_{u₀}` with these sections;
* **`p1mxSet`**: the sc-operator `(w, x) ↦ x + L(w − η_x(−e₂))`; its section has the value `w` at
  `−e₂` (`p1mxPt_ev`) and is `η_x` on `{ht ≥ 0}` (`p1mxPt_main`) and on the ghost sphere
  (`p1mxPt_ghost`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The field -/

/-- `y ↦ Γ_{q → x}(y) v` is smooth on the charts at `q` and `x`. -/
lemma p1mx_tcc_smooth (q x : S2) (v : E2) {y : S2} (hs : y ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hx : y ∈ (extChartAt 𝓘(ℝ, E2) x).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y' => tangentCoordChange 𝓘(ℝ, E2) q x y' v) y := by
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 q, chart_mem_atlas E2 q⟩ ⟨chartAt E2 x, chart_mem_atlas E2 x⟩
  set U := (((chartAt E2 q).extend 𝓘(ℝ, E2)).symm ≫
    (chartAt E2 x).extend 𝓘(ℝ, E2)).source with hU
  have hUo : IsOpen U := by
    have e : U = ((chartAt E2 q).symm.trans (chartAt E2 x)).source := by
      rw [hU]; simp
    rw [e]; exact ((chartAt E2 q).symm.trans (chartAt E2 x)).open_source
  have hyU : extChartAt 𝓘(ℝ, E2) q y ∈ U := by
    refine ⟨?_, ?_⟩
    · change extChartAt 𝓘(ℝ, E2) q y ∈ (extChartAt 𝓘(ℝ, E2) q).target
      exact (extChartAt 𝓘(ℝ, E2) q).map_source hs
    · change (extChartAt 𝓘(ℝ, E2) q).symm (extChartAt 𝓘(ℝ, E2) q y) ∈
        (extChartAt 𝓘(ℝ, E2) x).source
      rw [(extChartAt 𝓘(ℝ, E2) q).left_inv hs]; exact hx
  have hD : ContDiffAt ℝ ∞ (fun w : E2 => fderivWithin ℝ ((chartAt E2 x).extend 𝓘(ℝ, E2) ∘
      ((chartAt E2 q).extend 𝓘(ℝ, E2)).symm) (range 𝓘(ℝ, E2)) w v) (extChartAt 𝓘(ℝ, E2) q y) :=
    ((hF.contDiffAt (hUo.mem_nhds hyU)).clm_apply contDiffAt_const)
  have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) q) y :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  exact hD.comp_contMDiffAt hφ

/-- The cut-off with support in `{ht ≤ 0}` and value `1` at `−e₂`. -/
def p1mxCut (y : S2) : ℝ := 1 - p1nsCut (-1 / 2) 0 y

lemma p1mxCut_zero {y : S2} (hy : 0 ≤ p1nsHt y) : p1mxCut y = 0 := by
  rw [p1mxCut, p1nsCut_eq_one (by norm_num) hy, sub_self]

lemma p1mxCut_neg : p1mxCut (-pt 2) = 1 := by
  rw [p1mxCut, p1nsCut_eq_zero (by norm_num) (by rw [p1nsHt_neg_two]; norm_num), sub_zero]

/-- **The smooth field with value `v` at `−e₂`** and support in `{ht ≤ 0}`. -/
def p1mxBumpFld (v : E2) (y : S2) : E2 :=
  p1mxCut y • tangentCoordChange 𝓘(ℝ, E2) (-pt 2 : S2) y y v

lemma p1mxBumpFld_zero (v : E2) {y : S2} (hy : 0 ≤ p1nsHt y) : p1mxBumpFld v y = 0 := by
  rw [p1mxBumpFld, p1mxCut_zero hy, zero_smul]

lemma p1mxBumpFld_neg (v : E2) : p1mxBumpFld v (-pt 2) = v := by
  rw [p1mxBumpFld, p1mxCut_neg, one_smul, tangentCoordChange_self (mem_extChartAt_source _)]

theorem p1mxBumpFld_sm (v : E2) : P1NCSm (p1mxBumpFld v) := by
  intro x y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hy2 : y = pt 2
  · have ho : IsOpen {y : S2 | 0 < p1nsHt y} :=
      isOpen_lt continuous_const contMDiff_p1nsHt.continuous
    have hy' : 0 < p1nsHt y := by rw [hy2, p1nsHt_pt2]; exact one_pos
    have hev : (fun y' : S2 => tangentCoordChange 𝓘(ℝ, E2) y' x y' (p1mxBumpFld v y'))
        =ᶠ[𝓝 y] fun _ => (0 : E2) := by
      filter_upwards [ho.mem_nhds hy'] with z hz
      rw [p1mxBumpFld_zero v (le_of_lt hz), map_zero]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  · have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (-pt 2 : S2)).source :=
      p1ns_mem_source (by rwa [neg_neg])
    have key : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y' => p1mxCut y' •
        tangentCoordChange 𝓘(ℝ, E2) (-pt 2 : S2) x y' v) y :=
      (contMDiffAt_const.sub (contMDiff_p1nsCut _ _).contMDiffAt).smul (p1mx_tcc_smooth _ x v hs hy)
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).mem_nhds hy,
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (-pt 2 : S2)).mem_nhds hs] with z hz1 hz2
    rw [p1mxBumpFld, map_smul, tangentCoordChange_comp ⟨⟨hz2, mem_extChartAt_source z⟩, hz1⟩]

/-! ## 2. The operator -/

section Op

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The sections of the operator of `p1mx_exists_bump`.** -/
def P1mxBump (L : ScOperator (ScBanach.const E2) EU) : Prop :=
  ∀ v : E2, ηe (L 0 v) (Sum.inl (-pt 2)) = v ∧ (∀ y, ηe (L 0 v) (Sum.inr y) = 0) ∧
    ∀ y, 0 ≤ p1nsHt y → ηe (L 0 v) (Sum.inl y) = 0

/-- **A linear sc-operator `L : ℝ² → E_{u₀}`** whose sections vanish on `{ht ≥ 0}` and on the ghost
sphere and have the value `v` at `−e₂`. -/
theorem p1mx_exists_bump (hδ : ∀ m, δ m < 2 * Real.pi) :
    ∃ L : ScOperator (ScBanach.const E2) EU, P1mxBump hA δ h0 hmono hD L := by
  have hz : ∀ v, p1mxBumpFld v (pt 1) = 0 := fun v => p1mxBumpFld_zero v (by
    rw [← nodeSa_chi_symm_I, p1nsHt_symm, Complex.norm_I]; norm_num)
  have hz2 : ∀ v, p1mxBumpFld v (pt 2) = 0 := fun v => p1mxBumpFld_zero v (by
    rw [p1nsHt_pt2]; exact zero_le_one)
  choose e he hsm using fun k : Fin (Module.finrank ℝ E2) =>
    p1nc_exists_field hA δ h0 hmono hD (hδ 0) (p1mxBumpFld_sm (Module.finBasis ℝ E2 k)) (hz _)
  choose Y hY using fun k => (ScScale.mem_smooth_iff _).1 (hsm k hδ)
  have hlin : ∀ (v : E2) (y : S2), ∑ k, (crd k v) • p1mxBumpFld (Module.finBasis ℝ E2 k) y =
      p1mxBumpFld v y := fun v y => by
    simp only [p1mxBumpFld]
    conv_rhs => rw [← (Module.finBasis ℝ E2).sum_repr v]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_comm]; rfl
  let L : ScOperator (ScBanach.const E2) EU :=
    { lvl := fun m => ∑ k, (LinearMap.toContinuousLinearMap (crd k)).smulRight (Y k m)
      incl_comm := fun m v => by
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
          map_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : (EU).incl m (Y k (m + 1)) = Y k m := (EU).toBase_injective m (by
          rw [← ScScale.toBase_succ]; exact (hY k (m + 1)).trans (hY k m).symm)
        rw [this]; rfl }
  have hL : ∀ v : E2, ηe (L 0 v) = p1ncExt (p1mxBumpFld v) := fun v => by
    have h1 : L 0 v = ∑ k, crd k v • e k := by
      change (∑ k, (LinearMap.toContinuousLinearMap (crd k)).smulRight (Y k 0)) v = _
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg (crd k v • ·) (hY k 0)
    funext y
    have h2 : ηe (L 0 v) y = ∑ k, crd k v • p1ncExt (p1mxBumpFld (Module.finBasis ℝ E2 k)) y := by
      change p1nstEvAt hA δ h0 hmono hD y (L 0 v) = _
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, p1nstEvAt_apply, he]
    rw [h2]
    rcases y with y | y
    · exact hlin v y
    · exact hlin v (pt 2)
  refine ⟨L, fun v => ⟨?_, fun y => ?_, fun y hy => ?_⟩⟩
  · rw [hL]; exact p1mxBumpFld_neg v
  · rw [hL]; exact hz2 v
  · rw [hL]; exact p1mxBumpFld_zero v hy

/-- **The evaluation at `−e₂`** as an sc-operator. -/
def p1mxEv : ScOperator EU (ScBanach.const E2) where
  lvl m := (p1nstEvAt hA δ h0 hmono hD (Sum.inl (-pt 2))).comp ((EU).toBase m)
  incl_comm _ _ := rfl

lemma p1mxEv_apply (x : EU 0) : p1mxEv hA δ h0 hmono hD 0 x = ηe x (Sum.inl (-pt 2)) := rfl

/-- **The sc-operator `(w, x) ↦ x + L(w − η_x(−e₂))`**. -/
def p1mxSet (L : ScOperator (ScBanach.const E2) EU) :
    ScOperator ((ScBanach.const E2).prod EU) EU where
  lvl m := ContinuousLinearMap.snd ℝ E2 ((EU) m) +
    (L m).comp (ContinuousLinearMap.fst ℝ E2 ((EU) m) -
    (p1mxEv hA δ h0 hmono hD m).comp (ContinuousLinearMap.snd ℝ E2 ((EU) m)))
  incl_comm m x := by
    change (EU).incl m (x.2 + L (m + 1) (x.1 - _)) = (EU).incl m x.2 + L m (x.1 - _)
    rw [map_add, L.incl_comm]
    rfl

/-- The point `x + L(w − η_x(−e₂))`. -/
def p1mxPt (L : ScOperator (ScBanach.const E2) EU) (w : E2) (x : EU 0) : EU 0 :=
  x + L 0 (w - ηe x (Sum.inl (-pt 2)))

lemma p1mxSet_apply (L : ScOperator (ScBanach.const E2) EU)
    (q : ((ScBanach.const E2).prod EU) 0) :
    p1mxSet hA δ h0 hmono hD L 0 q = p1mxPt hA δ h0 hmono hD L q.1 q.2 := rfl

variable {hA δ h0 hmono hD}

lemma p1mxPt_val (L : ScOperator (ScBanach.const E2) EU) (w : E2) (x : EU 0) (y : twoSpheres.S) :
    ηe (p1mxPt hA δ h0 hmono hD L w x) y =
      ηe x y + ηe (L 0 (w - ηe x (Sum.inl (-pt 2)))) y :=
  congrFun (p1NEta_add hA δ h0 hmono hD _ _) y

theorem p1mxPt_ev {L : ScOperator (ScBanach.const E2) EU} (hL : P1mxBump hA δ h0 hmono hD L)
    (w : E2) (x : EU 0) : ηe (p1mxPt hA δ h0 hmono hD L w x) (Sum.inl (-pt 2)) = w := by
  exact (p1mxPt_val L w x _).trans (by rw [(hL _).1]; exact add_sub_cancel _ _)

theorem p1mxPt_ghost {L : ScOperator (ScBanach.const E2) EU} (hL : P1mxBump hA δ h0 hmono hD L)
    (w : E2) (x : EU 0) (y : S2) :
    ηe (p1mxPt hA δ h0 hmono hD L w x) (Sum.inr y) = ηe x (Sum.inr y) := by
  exact (p1mxPt_val L w x _).trans (by rw [(hL _).2.1, add_zero])

theorem p1mxPt_main {L : ScOperator (ScBanach.const E2) EU} (hL : P1mxBump hA δ h0 hmono hD L)
    (w : E2) (x : EU 0) {y : S2} (hy : 0 ≤ p1nsHt y) :
    ηe (p1mxPt hA δ h0 hmono hD L w x) (Sum.inl y) = ηe x (Sum.inl y) := by
  exact (p1mxPt_val L w x _).trans (by rw [(hL _).2.2 y hy, add_zero])

end Op

/-! ## 3. The reading at the node is unchanged -/

lemma p1mx_ht_of_phi {y : S2} (hy : y ≠ -pt 2) (h : ‖φp y‖ < 1) : 0 ≤ p1nsHt y := by
  rw [p1ng_norm_phi hy] at h
  rw [← nodeSa_chi_symm_chi hy, p1nsHt_symm]
  have := norm_nonneg (nodeU_chart y)
  exact div_nonneg (by nlinarith) (by positivity)

lemma p1mx_ht_pt {s : ℝ} (hs : 1 ≤ s) (t : ℝ) : 0 ≤ p1nsHt (p1ng1Pt s t) :=
  p1mx_ht_of_phi (p1ng1_pt_ne s t) (by linarith [p1ng1_norm_phi_pt hs t])

lemma p1mx_neck_congr {d : ℝ} {η η' : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}
    (hN : P1NGluNeck 1 d η ζ) (h1 : ∀ y, η' (Sum.inr y) = η (Sum.inr y))
    (h2 : ∀ y, 0 ≤ p1nsHt y → η' (Sum.inl y) = η (Sum.inl y)) : P1NGluNeck 1 d η' ζ :=
  ⟨hN.sob, hN.small, fun y hy hy1 => by rw [hN.main y hy hy1, h2 y (p1mx_ht_of_phi hy hy1)],
    fun y => by rw [hN.ghost, h1]⟩

/-- The glued maps of two sections with the same reading at the node agree on the neck. -/
lemma p1mx_gl_congr {d : ℝ} {η η' : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}
    (hN : P1NGluNeck 1 d η ζ) (hN' : P1NGluNeck 1 d η' ζ) (β : ℝ → ℝ) (a : ℂ) {s : ℝ}
    (hs : 1 ≤ s) (t : ℝ) :
    p1NGl β a (p1NPre p1NLoc η') (p1ng1Pt s t) = p1NGl β a (p1NPre p1NLoc η) (p1ng1Pt s t) := by
  have h1 : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt hs t]
  rw [p1NGl_eq_neck p1NLoc_affine hN' β a (p1ng1_pt_ne s t) h1,
    p1NGl_eq_neck p1NLoc_affine hN β a (p1ng1_pt_ne s t) h1]

end GWMemoir
