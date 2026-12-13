import GWMemoir.NTMainIn
import GWMemoir.VarCoeffCRFredholm

/-!
# The input from a constant sphere component

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Propositions 4.7 (p. 102) and 4.23 (1) (p. 118), at a constant map `u ≡ q : S² → S²` on
`sphere3`, `J = jStd`, for every local addition `L` and every atlas with discs in the charts.
The linearization at the centre is the operator `crSc` of `GWMemoir.LinearModelFredholm`,
`D ξ = ½ (dξ + J(q) dξ j)`; its section space and fibre are `S2Q.qSecSc`, `S2Q.qFibSc` (the same
`sectionSc`, `fibreSc`).

* `ntc_qC`: the reading `c̃ = S2Q.qC u z ξ` of a section along `u ≡ q` is `ξ ∘ ψ_z⁻¹`;
  `ntc_s2J_qU`: `J̃ = J(q)` in `ntTw`;
* **`ntc_form_eq`**: `Ψ_q⁻¹ (½ (d(Ψ_q ξ) + i d(Ψ_q ξ) j)) = ½ (dξ + J(q) dξ j)`, so `crSc`
  represents the form of `GWMemoir.p1ncx_isFormRep_DFv_sub` with `Z = 0`
  (`ntc_isFormRep_crSc`);
* **`ntc_crSc_disc`**: the disc block `(i, d, k)` of `crSc v` is
  `β · e_k*(½ ntTw u ξ zᵢ (zᵢ(p)) e_d)` almost everywhere;
* **`ntc_derivOpAt_reg`**: at every smooth point `η₀` of the ball of radius `qRegRad`,
  `D f_u(η₀) = crSc ∘ C + S` (`ntc_DFv_eq_add'`, `C = GWMemoir.p1ncxMIso` an sc-isomorphism,
  `S = ntcEtaSc` sc⁺), so it is sc-Fredholm of index `2` (`crSc_isScFredholm_uncond`,
  `scIndex_crSc`);
* `ntc_contDiffOn_of_comm`: a map of the plane whose derivative satisfies `L R = ±R L` on an open
  set is smooth there; **`ntc_disc_zero`**, **`ntc_contDiffOn_disc`**: where the disc blocks
  `(i, ·, ·)` of `crSc v` vanish, `ntTw = 0` on `r² < 1/8` and the reading of `ξ` is smooth;
* **`ntMainConst`**: the `NTMainInput` at `u ≡ q` with `ι = 2`, `D = crSc`; `ntMainPt2` at
  `q = e₂`; **`ntMainPt2_nonempty`**: the data exist for every local addition.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Chart identities at a constant map -/

section Chart

variable (q : S2)

lemma ntc_tcc_self (w : E2) : tangentCoordChange 𝓘(ℝ, E2) q q q w = w :=
  tangentCoordChange_self (mem_extChartAt_source q)

/-- **The reading of a section along `u ≡ q`** in the chart at `z` is `ξ ∘ ψ_z⁻¹`. -/
lemma ntc_qC (z : S2) (ξ : Section E2 sphere3) :
    S2Q.qC (fun _ : sphere3.S => q) z ξ = fun x => ξ ((extChartAt 𝓘(ℝ, E2) z).symm x) := by
  funext x
  exact ntc_tcc_self q _

/-- `J̃ = J(q)` along `u ≡ q`. -/
lemma ntc_s2J_qU (z : S2) (x : E2) :
    s2J jStd q (S2Q.qU (E := E2) (fun _ : sphere3.S => q) z x) = jStd.J q := by
  have hq : (extChartAt 𝓘(ℝ, E2) q).symm (extChartAt 𝓘(ℝ, E2) q q) = q :=
    (extChartAt 𝓘(ℝ, E2) q).left_inv (mem_extChartAt_source q)
  refine ContinuousLinearMap.ext fun w => ?_
  change qJMat jStd q ((extChartAt 𝓘(ℝ, E2) q).symm (extChartAt 𝓘(ℝ, E2) q q)) w = _
  rw [hq]
  simp only [qJMat, ContinuousLinearMap.comp_apply, ntc_tcc_self]

/-- **`ntTw` along `u ≡ q`**: `Dc̃ + J(q) ∘ Dc̃ ∘ j̃`. -/
lemma ntc_ntTw (ξ : Section E2 sphere3) (z : S2) (x : E2) :
    ntTw (fun _ : sphere3.S => q) ξ z x =
      fderiv ℝ (S2Q.qC (fun _ : sphere3.S => q) z ξ) x +
        jStd.J q ∘L fderiv ℝ (S2Q.qC (fun _ : sphere3.S => q) z ξ) x ∘L s2J jStd z x := by
  unfold ntTw
  rw [ntc_s2J_qU]

lemma ntc_ntTw_S (ξ : Section E2 sphere3) (z : sphere3.S) (x : E2) :
    ntTw (fun _ : sphere3.S => q) ξ z x =
      fderiv ℝ (S2Q.qC (fun _ : sphere3.S => q) z ξ) x +
        jStd.J q ∘L fderiv ℝ (S2Q.qC (fun _ : sphere3.S => q) z ξ) x ∘L s2J jStd z x :=
  ntc_ntTw q ξ z x

/-- The derivative of a map `S² → F` read in the chart at `z`. -/
lemma ntc_mfderiv_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (z : S2)
    {f : S2 → F} {g : E2 → F} {x : E2} (hg : DifferentiableAt ℝ g x)
    (hE : ∀ᶠ x' in 𝓝 x, f ((extChartAt 𝓘(ℝ, E2) z).symm x') = g x') (w : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) f ((extChartAt 𝓘(ℝ, E2) z).symm x)
      (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) w) = fderiv ℝ g x w := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set y := ψ.symm x
  have hy : y ∈ ψ.source := s2_symm_mem_source z x
  have hψy : ψ y = x := ψ.right_inv (s2_mem_target z x)
  have hct : ContinuousAt ψ y :=
    (continuousOn_extChartAt z).continuousAt ((isOpen_extChartAt_source z).mem_nhds hy)
  have hE' : ∀ᶠ y' in 𝓝 y, f (ψ.symm (ψ y')) = g (ψ y') :=
    hct.tendsto.eventually (p := fun x' => f (ψ.symm x') = g x') (by rw [hψy]; exact hE)
  have hfe : f =ᶠ[𝓝 y] (g ∘ ψ) := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hy, hE'] with y' hy' h
    rw [Function.comp_apply, ← h, ψ.left_inv hy']
  have hc := s2_mdifferentiableAt_chart z y hy
  have hg' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g (ψ y) := by
    rw [hψy]; exact hg.mdifferentiableAt
  rw [hfe.mfderiv_eq, mfderiv_comp y hg' hc, mfderiv_eq_fderiv, s2_mfderiv_chart z y hy, hψy]
  change fderiv ℝ g x (tangentCoordChange 𝓘(ℝ, E2) y z y
    (tangentCoordChange 𝓘(ℝ, E2) z y y w)) = _
  rw [s2_tcc_inv' z y hy]

/-- `j` read in the chart at `z`. -/
lemma ntc_j_tcc (z : S2) (x w : E2) :
    sphere3.j.J ((extChartAt 𝓘(ℝ, E2) z).symm x)
      (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) w) =
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
        ((extChartAt 𝓘(ℝ, E2) z).symm x) (s2J jStd z x w) := by
  have hy := s2_symm_mem_source z x
  change jStd.J _ _ = _
  simp only [s2J, qJMat, ContinuousLinearMap.comp_apply]
  rw [s2_tcc_inv z _ hy]

end Chart

/-! ## 2. The form `Ψ_q⁻¹ (½ (d(Ψ_q ξ) + i d(Ψ_q ξ) j))` -/

section Form

variable (q : S2)

/-- `d(Ψ_q ξ) = Ψ_q ∘ dξ`. -/
lemma ntc_dForm_psi (η : Section E2 sphere3) (y : sphere3.S) :
    dForm (X := sphere3) (fun y => s2Psi q (η y)) y =
      (s2Psi q).comp (dForm (X := sphere3) η y) := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) η y
  · have hΨ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, C2) (s2Psi q) (η y) :=
      (s2Psi q).differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, C2) (s2Psi q ∘ η) y = _
    rw [mfderiv_comp y hΨ hd, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, C2) (fun y => s2Psi q (η y)) y := by
      intro h
      apply hd
      have hI : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, E2) (s2PsiInv q) (s2Psi q (η y)) :=
        (s2PsiInv q).differentiableAt.mdifferentiableAt
      have e : (s2PsiInv q ∘ fun y => s2Psi q (η y)) = η :=
        funext fun y => s2PsiInv_s2Psi q (η y)
      rw [← e]
      exact hI.comp y h
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, C2) _ y = (s2Psi q).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) η y)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
    ext w
    exact (map_zero (s2Psi q)).symm

/-- **`Ψ_q⁻¹ (½ (d(Ψ_q ξ) + i d(Ψ_q ξ) j)) = ½ (dξ + J(q) dξ j)`** (with `Z = 0`). -/
theorem ntc_form_eq (η : Section E2 sphere3) (y : sphere3.S) :
    (s2PsiInv q).comp (s2CRForm 0 (fun y => s2Psi q (η y)) y) =
      projF (jStd.J q) (dForm (X := sphere3) η) y := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2CRForm, projF, twist, zerForm, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    _root_.zero_apply, add_zero, ContinuousLinearMap.comp_apply,
    _root_.add_apply, _root_.smul_apply, ntc_dForm_psi, J0C_apply]
  rw [← s2Psi_j, ← map_add, ← map_smul, s2PsiInv_s2Psi]
  rfl

/-- **The form `½ (dξ + J(q) dξ j)` read in the chart at `z`** is `½ ntTw`, where the reading
of `ξ` is differentiable. -/
lemma ntc_formAt_eq (z : S2) {ξ : Section E2 sphere3} {x : E2}
    (hdiff : DifferentiableAt ℝ (S2Q.qC (fun _ : sphere3.S => q) z ξ) x) :
    formAt (fun _ : sphere3.S => q) z (projF (jStd.J q) (dForm (X := sphere3) ξ))
        ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      (1 / 2 : ℝ) • ntTw (fun _ : sphere3.S => q) ξ z x := by
  have hE : ∀ᶠ x' in 𝓝 x, ξ ((extChartAt 𝓘(ℝ, E2) z).symm x') =
      S2Q.qC (fun _ : sphere3.S => q) z ξ x' :=
    Eventually.of_forall fun x' => (congrFun (ntc_qC q z ξ) x').symm
  have hm := ntc_mfderiv_chart z hdiff hE
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ntc_ntTw]
  set y := (extChartAt 𝓘(ℝ, E2) z).symm x
  change tangentCoordChange 𝓘(ℝ, E2) q q q ((1 / 2 : ℝ) •
      (dForm (X := sphere3) ξ y (tangentCoordChange 𝓘(ℝ, E2) z y y w) +
        jStd.J q (dForm (X := sphere3) ξ y
          (sphere3.j.J y (tangentCoordChange 𝓘(ℝ, E2) z y y w))))) = _
  rw [ntc_tcc_self, ntc_j_tcc]
  erw [hm, hm]
  rfl

end Form

/-! ## 3. `crSc` on representatives and its disc rows -/

section Op

variable (L : LocalAddition E2 S2) (q : S2) {A : SectionAtlas (E := E2) sphere3 (fun _ => q)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`crSc` on representatives**: for `η` continuous represented by `v`, `crSc v` represents
`Ψ_q⁻¹ (½ (d(Ψ_q η) + i d(Ψ_q η) j))`. -/
theorem ntc_isFormRep_crSc {η : Section E2 sphere3} (hc : IsContSection (fun _ => q) η)
    {v : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsFormRep (fun y => (s2PsiInv q).comp (s2CRForm 0 (fun y => s2Psi q (η y)) y))
      (crSc jStd G δ h0 hmono 0 v).1 := by
  rw [crSc_zero, crBase_apply]
  have h := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr (jStd.J q)
  convert h using 1
  funext y
  exact ntc_form_eq q η y

set_option maxRecDepth 10000 in
/-- **The disc rows of `crSc`**: for `ξ` continuous represented by `v`, the block `(i, d, k)` of
`crSc v` is `β · e_k*(½ ntTw u ξ zᵢ (zᵢ(p)) e_d)` almost everywhere. -/
theorem ntc_crSc_disc {ξ : Section E2 sphere3} (hc : IsContSection (fun _ => q) ξ)
    {v : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0} (hr : IsRep ξ v.1)
    (i : Fin A.nd) (d : Fin 2) (k : Fin (finrank ℝ E2)) :
    (H.val ((crSc jStd G δ h0 hmono 0 v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => discCut p * crd k (((1 / 2 : ℝ) •
        ntTw (fun _ => q) ξ (A.center i) (sphere3.place (A.center i) (A.ε i) p))
          (EuclideanSpace.single d 1)) := by
  have h := (isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr (jStd.J q)).1 i d k
  rw [crSc_zero]
  filter_upwards [h, ae_disc_or_ext] with p hp1 hp
  refine hp1.trans ?_
  rcases hp.2 with hpD | hpE
  · set z := A.center i
    set x := sphere3.place z (A.ε i) p
    have hdiff : DifferentiableAt ℝ (S2Q.qC (fun _ : sphere3.S => q) z ξ) x :=
      (S2Q.qC_hasFDerivAt A i ξ (A.ε_pos i).ne' fun l =>
        ((exists_discC1U sphere3_chartsOnto contMDiff_const hA δ h0 hmono hc hr i
          l).some.cU_deriv hpD).1).1
    exact congrArg (fun T : E2 →L[ℝ] E2 => discCut p * crd k (T (EuclideanSpace.single d 1)))
      (ntc_formAt_eq q z hdiff)
  · have h0' := discCut_eq_zero (not_mem_closedDisc_of_extD hpE)
    simp [formDiscRep, h0']

end Op

/-! ## 4. Proposition 4.23 (1) on the regularity ball -/

lemma ntc_isDiscSmooth_zero : IsDiscSmooth (0 : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2) := by
  intro c ε _ e w
  exact contDiff_const

section Fred

variable (L : LocalAddition E2 S2) (q : S2) {A : SectionAtlas (E := E2) sphere3 (fun _ => q)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η₀ : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (S2Q.qC (fun _ : sphere3.S => q) z η₀)
    (S2Q.qUDom (E := E2) (fun _ : sphere3.S => q) z))
  (hs : P1NCXSmall L contMDiff_const hA η₀)

include hη hs in
/-- **`D f_u(η₀) v = D (C v) + S v`** on level `0` along `u ≡ q`, `D = crSc`, for `η₀` smooth
and small, continuous and represented by `x₀`. -/
theorem ntc_DFv_eq_add {x₀ : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0}
    (hb : x₀ ∈ ball 0 (S2Q.qRad contMDiff_const hA jStd L))
    (hc₀ : IsContSection (fun _ => q) η₀) (hr₀ : IsRep η₀ x₀.1)
    (v : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0) :
    (p1ncxDFv jStd L contMDiff_const hA G δ h0 hmono hb v).1 =
      (crSc jStd G δ h0 hmono 0 (p1ncxMIso L contMDiff_const hA δ h0 hmono hη hs 0 v)).1 +
        p1ncxEtaB L contMDiff_const hA G δ h0 hmono ntc_isDiscSmooth_zero hη hs v.1 := by
  obtain ⟨η, hc, hr⟩ := S2Q.q_exists_rep contMDiff_const hA δ h0 hmono v
  have hr' := p1ncx_MIso_isRep L contMDiff_const hA δ h0 hmono hη hs hr
  have h := S2DegLin.isFormRep_unique δ h0 hmono
    (p1ncx_isFormRep_DFv_sub L contMDiff_const hA G δ h0 hmono ntc_isDiscSmooth_zero hη hs hb
      hc₀ hr₀ hc hr)
    (ntc_isFormRep_crSc q hA G δ h0 hmono
      (p1ncx_isCont_Cg L contMDiff_const hA hη hs hc) hr')
  rw [← h, sub_add_cancel]

variable {x₀ : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0}
  (hb : x₀ ∈ ball 0 (S2Q.qRad contMDiff_const hA jStd L))
  (hc₀ : IsContSection (fun _ => q) η₀) (hr₀ : IsRep η₀ x₀.1)

include hb hc₀ hr₀ in
lemma ntc_EtaB_mem (w : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0) :
    p1ncxEtaB L contMDiff_const hA G δ h0 hmono ntc_isDiscSmooth_zero hη hs w.1 ∈
      fibreSpace jStd A δ h0 hmono := by
  have h := ntc_DFv_eq_add L q hA G δ h0 hmono hη hs hb hc₀ hr₀ w
  have e : p1ncxEtaB L contMDiff_const hA G δ h0 hmono ntc_isDiscSmooth_zero hη hs w.1 =
      (p1ncxDFv jStd L contMDiff_const hA G δ h0 hmono hb w).1 -
      (crSc jStd G δ h0 hmono 0 (p1ncxMIso L contMDiff_const hA δ h0 hmono hη hs 0 w)).1 := by
    rw [h]; abel
  rw [e]
  exact sub_mem (p1ncxDFv jStd L contMDiff_const hA G δ h0 hmono hb w).2
    (crSc jStd G δ h0 hmono 0 (p1ncxMIso L contMDiff_const hA δ h0 hmono hη hs 0 w)).2

include hb hc₀ hr₀ in
/-- `S` on level `m`, into level `m + 1` of the fibre. -/
def ntcEtaLvl (m : ℕ) :
    (S2Q.qSecSc contMDiff_const hA δ h0 hmono) m →L[ℝ]
      (S2Q.qFibSc jStd contMDiff_const hA δ h0 hmono) (m + 1) :=
  ((S2DegLin.s2MulL contMDiff_const hA G δ h0 hmono
      (p1ncx_contDiff_EtaCoef L contMDiff_const hA ntc_isDiscSmooth_zero hη hs)
      (p1ncx_tsupport_EtaCoef L contMDiff_const hA) m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) (m + 1))
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (S2DegLin.s2MulL contMDiff_const hA G δ h0 hmono
          (p1ncx_contDiff_EtaCoef L contMDiff_const hA ntc_isDiscSmooth_zero hη hs)
          (p1ncx_tsupport_EtaCoef L contMDiff_const hA) m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [S2DegLin.toBase_s2MulL, ← S2Q.qSec_coe_toBase contMDiff_const hA δ h0 hmono m x]
      exact ntc_EtaB_mem L q hA G δ h0 hmono hη hs hb hc₀ hr₀ _

lemma ntc_toBase_EtaLvl (m : ℕ) (x : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1)
        (ntcEtaLvl L q hA G δ h0 hmono hη hs hb hc₀ hr₀ m x).1 =
      p1ncxEtaB L contMDiff_const hA G δ h0 hmono ntc_isDiscSmooth_zero hη hs
        ((blocks A δ h0 hmono).toBase m x.1) :=
  S2DegLin.toBase_s2MulL contMDiff_const hA G δ h0 hmono _ _ m x.1

/-- **`S` is an sc⁺-operator.** -/
def ntcEtaSc : ScPlus (S2Q.qSecSc contMDiff_const hA δ h0 hmono)
    (S2Q.qFibSc jStd contMDiff_const hA δ h0 hmono) where
  lvl m := ntcEtaLvl L q hA G δ h0 hmono hη hs hb hc₀ hr₀ m
  incl_comm m x := (S2Q.qFibSc jStd contMDiff_const hA δ h0 hmono).toBase_injective (m + 1)
    (Subtype.ext (by
      rw [S2Q.qFib_coe_toBase, S2Q.qFib_coe_toBase]
      change (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
          (ntcEtaLvl L q hA G δ h0 hmono hη hs hb hc₀ hr₀ (m + 1) x).1 =
        (fibreBlocks A δ h0 hmono).toBase (m + 1)
          (ntcEtaLvl L q hA G δ h0 hmono hη hs hb hc₀ hr₀ m
            ((S2Q.qSecSc contMDiff_const hA δ h0 hmono).incl m x)).1
      rw [ntc_toBase_EtaLvl, ntc_toBase_EtaLvl]
      rfl))

/-- **`D f_u(η₀) = D ∘ C + S`** on level `0` along `u ≡ q`. -/
theorem ntc_DFv_eq_add' (v : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0) :
    p1ncxDFv jStd L contMDiff_const hA G δ h0 hmono hb v =
      ((crSc jStd G δ h0 hmono).comp
          (p1ncxMIso L contMDiff_const hA δ h0 hmono hη hs).toScOperator +
        (ntcEtaSc L q hA G δ h0 hmono hη hs hb hc₀ hr₀).toScOperator) 0 v :=
  Subtype.ext (ntc_DFv_eq_add L q hA G δ h0 hmono hη hs hb hc₀ hr₀ v)

end Fred

section Reg

variable (L : LocalAddition E2 S2) (q : S2) {A : SectionAtlas (E := E2) sphere3 (fun _ => q)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Proposition 4.23 (1) on the regularity ball along `u ≡ q`**: at every smooth point of the
ball of radius `qRegRad`, the linearization of `f_u` is sc-Fredholm of index `2`, for every
local addition `L` (`0 < δ₀`).  It is `crSc ∘ C + S` with `C` an sc-isomorphism and `S` sc⁺. -/
theorem ntc_derivOpAt_reg (hδ : 0 < δ 0) {x : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 1}
    (hx : x ∈ (S2Q.qSecSc contMDiff_const hA δ h0 hmono).lvlSet
      (ball 0 (S2Q.qRegRad jStd L contMDiff_const hA)) 1)
    (hsm : x ∈ (S2Q.qSecSc contMDiff_const hA δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (S2Q.isScSmooth_qF_reg jStd L contMDiff_const hA G δ h0 hmono)
        hx hsm) ∧
      scIndex (derivOpAt (S2Q.isScSmooth_qF_reg jStd L contMDiff_const hA G δ h0 hmono)
        hx hsm) = 2 := by
  have hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun _ : sphere3.S => q) := contMDiff_const
  set x₀ := (S2Q.qSecSc contMDiff_const hA δ h0 hmono).toBase 1 x
  have hx₀ : x₀ ∈ ball 0 (S2Q.qRegRad jStd L contMDiff_const hA) := hx
  have hb : x₀ ∈ ball 0 (S2Q.qRad contMDiff_const hA jStd L) :=
    ball_subset_ball (S2Q.qRegRad_le_rad jStd L contMDiff_const hA) hx₀
  have hsm0 : x₀ ∈ (S2Q.qSecSc contMDiff_const hA δ h0 hmono).smooth := hsm
  obtain ⟨ζ, hζ, hrep⟩ := S2DegLin.s2_smooth_rep contMDiff_const hA δ h0 hmono x₀ hsm0
  have hη : ∀ z : S2, ContDiffOn ℝ ∞
      (S2Q.qC (fun _ : sphere3.S => q) z fun y => s2PsiInv q (ζ y))
      (S2Q.qUDom (E := E2) (fun _ : sphere3.S => q) z) := fun z =>
    S2DegLin.contDiffOn_s2C_psi hu hζ z
  have hc₀ := S2DegLin.isContSection_psi hu hζ
  have hv : ‖x₀.1‖ < S2Q.qRegRad jStd L contMDiff_const hA := by
    rw [mem_ball_zero_iff] at hx₀; exact hx₀
  have hs := p1ncx_small_of_regRad L contMDiff_const hA hc₀ hrep hv
  have hx' : x ∈ (S2Q.qSecSc contMDiff_const hA δ h0 hmono).lvlSet univ 1 := mem_univ _
  have e1 := ncLoc_derivOpAt (S2Q.mapsTo_level_qF jStd L contMDiff_const hA G δ h0 hmono)
    (S2Q.contDiff_levelMap_qF jStd L contMDiff_const hA G δ h0 hmono) isOpen_ball
    (S2Q.isScSmooth_qF_reg jStd L contMDiff_const hA G δ h0 hmono)
    (S2Q.isScSmooth_qF jStd L contMDiff_const hA G δ h0 hmono) hx hx' hsm
  have e2 := p1ncx_derivOpAt_qF jStd L contMDiff_const hA G δ h0 hmono hx' hsm hb
  have e : derivOpAt (S2Q.isScSmooth_qF_reg jStd L contMDiff_const hA G δ h0 hmono) hx hsm =
      (crSc jStd G δ h0 hmono).comp
          (p1ncxMIso L contMDiff_const hA δ h0 hmono hη hs).toScOperator +
        (ntcEtaSc L q hA G δ h0 hmono hη hs hb hc₀ hrep).toScOperator := by
    refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
    rw [e1, e2]
    exact ntc_DFv_eq_add' L q hA G δ h0 hmono hη hs hb hc₀ hrep v
  have h1 := crSc_isScFredholm_uncond jStd G δ h0 hmono hδ
  have h2 := scIndex_crSc jStd G δ h0 hmono hδ
  obtain ⟨h3, h4⟩ := isScFredholm_comp_scIso h1 (p1ncxMIso L contMDiff_const hA δ h0 hmono hη hs)
  rw [e]
  refine ⟨proposition_1_1_11_preprint h3 _,
    (proposition_1_1_11_index h3 _).trans (h4.trans ?_)⟩
  rw [h2, finrank_euclideanSpace_fin]
  rfl

end Reg

/-! ## 5. Regularity where the disc rows vanish -/

/-- The reflection `e₀ ↦ e₀`, `e₁ ↦ -e₁` of `ℝ²`. -/
def ntcRefl : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) -
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

lemma ntcRefl_apply (w : E2) :
    ntcRefl w = w 0 • EuclideanSpace.single 0 1 - w 1 • EuclideanSpace.single 1 1 := rfl

lemma ntcRefl_ntcRefl (w : E2) : ntcRefl (ntcRefl w) = w := by
  rw [ntcRefl_apply, ntcRefl_apply]
  ext i; fin_cases i <;> simp

lemma ntcRefl_rot (w : E2) : ntcRefl (s2Rot w) = -s2Rot (ntcRefl w) := by
  rw [ntcRefl_apply, s2Rot_apply, ntcRefl_apply, s2Rot_apply]
  ext i; fin_cases i <;> simp

lemma ntc_rot_rot (w : E2) : s2Rot (s2Rot w) = -w := by
  have h := congrArg (fun T : E2 →L[ℝ] E2 => T w) s2Rot_sq
  simpa using h

/-- **A function of the plane, differentiable on an open set with a derivative `L` such that
`L R = ε R L`, `ε² = 1`, is smooth there** (holomorphic or anti-holomorphic). -/
theorem ntc_contDiffOn_of_comm {c : E2 → E2} {U : Set E2} (hU : IsOpen U) {ε : ℝ}
    (hε : ε ^ 2 = 1) (hd : ∀ x ∈ U, DifferentiableAt ℝ c x)
    (hcomm : ∀ x ∈ U, ∀ w, fderiv ℝ c x (s2Rot w) = ε • s2Rot (fderiv ℝ c x w)) :
    ContDiffOn ℝ ∞ c U := by
  have hε' : (ε - 1) * (ε + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 hε' with h1 | h1
  · have e : ε = 1 := by linarith
    refine p1ncw_contDiffOn_of_comm hU (b := 1) (by norm_num) hd fun x hx => ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, one_smul, hcomm x hx, e]
  · have e : ε = -1 := by linarith
    have hd' : ∀ x ∈ U, HasFDerivAt (fun x => ntcRefl (c x)) (ntcRefl.comp (fderiv ℝ c x)) x :=
      fun x hx => ntcRefl.hasFDerivAt.comp x (hd x hx).hasFDerivAt
    have h' : ContDiffOn ℝ ∞ (fun x => ntcRefl (c x)) U := by
      refine p1ncw_contDiffOn_of_comm hU (b := 1) (by norm_num)
        (fun x hx => (hd' x hx).differentiableAt) fun x hx => ?_
      rw [(hd' x hx).fderiv]
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [ContinuousLinearMap.comp_apply, one_smul, hcomm x hx, e, neg_smul,
        map_neg, ntcRefl_rot, neg_neg]
    have e' : c = fun x => ntcRefl (ntcRefl (c x)) := funext fun x => (ntcRefl_ntcRefl _).symm
    rw [e']
    exact ntcRefl.contDiff.comp_contDiffOn h'

section Disc

variable (q : S2) {A : SectionAtlas (E := E2) sphere3 (fun _ => q)} (hA : DiscsInCharts A)
  (G : GlueData A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The `C¹` representative of a disc block is `C¹` on the open strip. -/
lemma ntc_contDiffAt_g {v : (blocks A δ h0 hmono) 0} {η : Section E2 sphere3} {i : Fin A.nd}
    {k : Fin (finrank ℝ E2)} (D : DiscC1U A δ h0 hmono v η i k) {p : ℝ × ℝ}
    (hp : p ∈ openStrip) : ContDiffAt ℝ 1 D.g p := by
  refine contDiffAt_one_iff.2 ⟨fun x => D.gd 0 x • ContinuousLinearMap.fst ℝ ℝ ℝ +
    D.gd 1 x • ContinuousLinearMap.snd ℝ ℝ ℝ, openStrip, isOpen_openStrip.mem_nhds hp, ?_, D.deriv⟩
  exact (((D.cont_gd 0).smul continuous_const).add
    ((D.cont_gd 1).smul continuous_const)).continuousOn

/-- The disc coordinate `c_{i,k}` is `C¹` on `r² < 1/8`. -/
lemma ntc_contDiffAt_cU {v : (blocks A δ h0 hmono) 0} {η : Section E2 sphere3} {i : Fin A.nd}
    {k : Fin (finrank ℝ E2)} (D : DiscC1U A δ h0 hmono v η i k) {p : ℝ × ℝ}
    (hp : p ∈ discD) : ContDiffAt ℝ 1 (cU A i k η) p := by
  have hev : (fun p => D.g p * (discCut p)⁻¹) =ᶠ[𝓝 p] cU A i k η := by
    filter_upwards [isOpen_discD.mem_nhds hp] with p' hp'
    rw [D.eq (discD_sub hp'), mul_comm, ← mul_assoc, inv_mul_cancel₀ (discCut_pos hp').ne',
      one_mul]
  have hcut : ContDiffAt ℝ 1 discCut p :=
    contDiff_discCut.contDiffAt.of_le (by exact_mod_cast le_top)
  exact ((ntc_contDiffAt_g q D (discD_sub hp)).mul
    (hcut.inv (discCut_pos hp).ne')).congr_of_eventuallyEq hev.symm

variable {ξ : Section E2 sphere3} (hc : IsContSection (fun _ => q) ξ)
  {v : (S2Q.qSecSc contMDiff_const hA δ h0 hmono) 0} (hr : IsRep ξ v.1)

include hA hc hr in
/-- **The reading of `ξ` at the centre of disc `i` is `C¹`** at the points `x` with
`placeInv x` in `r² < 1/8`. -/
lemma ntc_contDiffAt_qC (i : Fin A.nd) {x : E2}
    (hx : placeInv (X := sphere3) (A.center i) (A.ε i) x ∈ discD) :
    ContDiffAt ℝ 1 (S2Q.qC (fun _ : sphere3.S => q) (A.center i) ξ) x := by
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  have D : ∀ k, DiscC1U A δ h0 hmono v.1 ξ i k := fun k =>
    (exists_discC1U sphere3_chartsOnto contMDiff_const hA δ h0 hmono hc hr i k).some
  rw [funext (S2Q.qC_eq_sum A i ξ hε)]
  have hpi : ContDiffAt ℝ 1 (placeInv (X := sphere3) (A.center i) (A.ε i)) x :=
    (contDiff_placeInv (X := sphere3) _ _).contDiffAt.of_le (by exact_mod_cast le_top)
  exact ContDiffAt.sum fun k _ =>
    ((ntc_contDiffAt_cU q (D k) hx).comp x hpi).smul contDiffAt_const

include hA hc hr in
lemma ntc_contDiffAt_qC_place (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ContDiffAt ℝ 1 (S2Q.qC (fun _ : sphere3.S => q) (A.center i) ξ)
      (sphere3.place (A.center i) (A.ε i) p) := by
  refine ntc_contDiffAt_qC q hA hc hr i ?_
  rwa [placeInv_place _ (A.ε_pos i).ne']

include hA hc hr in
lemma ntc_continuousOn_ntTw (i : Fin A.nd) :
    ContinuousOn (fun p => (1 / 2 : ℝ) •
      ntTw (fun _ : sphere3.S => q) ξ (A.center i) (sphere3.place (A.center i) (A.ε i) p))
      discD := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  simp only [ntc_ntTw_S]
  have hpl := (contDiff_place (X := sphere3) (A.center i) (A.ε i)).continuous
  have hL : ContinuousAt (fun p => fderiv ℝ (S2Q.qC (fun _ : sphere3.S => q) (A.center i) ξ)
      (sphere3.place (A.center i) (A.ε i) p)) p :=
    ((ntc_contDiffAt_qC_place q hA hc hr i hp).fderiv_right (m := 0)
      (by simp)).continuousAt.comp hpl.continuousAt
  have hR : ContinuousAt (fun p => s2J jStd (A.center i) (sphere3.place (A.center i) (A.ε i) p))
      p := ((contDiff_s2J jStd _).continuous.comp hpl).continuousAt
  exact (continuousAt_const (y := (1 / 2 : ℝ))).smul
    (hL.add (continuousAt_const.clm_comp (hL.clm_comp hR)))

set_option maxRecDepth 10000 in
include hA hc hr in
/-- **The vanishing of the disc blocks `(i, ·, ·)` of `crSc v`** gives `ntTw = 0` at every point
of `r² < 1/8`. -/
theorem ntc_disc_zero (i : Fin A.nd)
    (hz : ∀ d k, (H.val ((crSc jStd G δ h0 hmono 0 v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0)
    {p : ℝ × ℝ} (hp : p ∈ discD) :
    ntTw (fun _ : sphere3.S => q) ξ (A.center i) (sphere3.place (A.center i) (A.ε i) p) = 0 := by
  have hk : ∀ᵐ x ∂cyl, ∀ (k : Fin (finrank ℝ E2)) (d : Fin 2), x ∈ discD →
      crd k (((1 / 2 : ℝ) • ntTw (fun _ : sphere3.S => q) ξ (A.center i)
        (sphere3.place (A.center i) (A.ε i) x)) (EuclideanSpace.single d 1)) = 0 := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun d => ?_
    filter_upwards [ntc_crSc_disc q hA G δ h0 hmono hc hr i d k, hz d k] with x h1 h2 hx
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (discCut_pos hx).ne'
  have hae : ∀ᵐ x ∂cyl, x ∈ discD → (1 / 2 : ℝ) • ntTw (fun _ : sphere3.S => q) ξ (A.center i)
      (sphere3.place (A.center i) (A.ε i) x) = 0 := by
    filter_upwards [hk] with x hx hxD
    exact p1k_eq_zero_of_crd fun k d => hx k d hxD
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at hae
  have h : (fun p => (1 / 2 : ℝ) • ntTw (fun _ : sphere3.S => q) ξ (A.center i)
      (sphere3.place (A.center i) (A.ε i) p)) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict discD]
      fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' isOpen_discD.measurableSet]
    filter_upwards [hae] with x hx hxD
    exact hx ((discD_sub.trans openStrip_sub) hxD) hxD
  have h' := Measure.eqOn_open_of_ae_eq h isOpen_discD (ntc_continuousOn_ntTw q hA hc hr i)
    continuousOn_const hp
  exact (smul_eq_zero.1 h').resolve_left (by norm_num)

include hA hc hr in
/-- **The reading of `ξ` at the centre of disc `i` is smooth on the image of `r² < 1/8`** when
the disc blocks `(i, ·, ·)` of `crSc v` vanish. -/
theorem ntc_contDiffOn_disc (i : Fin A.nd)
    (hz : ∀ d k, (H.val ((crSc jStd G δ h0 hmono 0 v).1.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0) :
    ContDiffOn ℝ ∞ (S2Q.qC (fun _ : sphere3.S => q) (A.center i) ξ)
      (placeInv (X := sphere3) (A.center i) (A.ε i) ⁻¹' discD) := by
  have hε : A.ε i ≠ 0 := (A.ε_pos i).ne'
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const (A.center i)
  obtain ⟨b', hb', hJ'⟩ := S2DegLin.s2J_rot_const q
  have hJq : jStd.J q = b' • s2Rot := by
    rw [← ntc_s2J_qU q (A.center i) 0, hJ']
  have hx : ∀ x ∈ placeInv (X := sphere3) (A.center i) (A.ε i) ⁻¹' discD,
      sphere3.place (A.center i) (A.ε i) (placeInv (X := sphere3) (A.center i) (A.ε i) x) = x :=
    fun x _ => place_placeInv _ hε x
  refine ntc_contDiffOn_of_comm (ε := b' * b)
    (isOpen_discD.preimage (continuous_placeInv (X := sphere3) _ _))
    (by rw [mul_pow, hb, hb', one_mul]) (fun x hxD => ?_) (fun x hxD w => ?_)
  · exact (ntc_contDiffAt_qC q hA hc hr i hxD).differentiableAt one_ne_zero
  · have h := ntc_disc_zero q hA G hc hr i hz hxD
    rw [hx x hxD, ntc_ntTw_S, hJq, hJ] at h
    have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (s2Rot w)) h
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      _root_.zero_apply, ntc_rot_rot, map_smul, map_neg, smul_neg, smul_smul] at h2
    rw [← sub_eq_add_neg, sub_eq_zero] at h2
    rw [h2, mul_comm]

end Disc

/-! ## 6. The input at a constant map -/

section Const

variable (L : LocalAddition E2 S2) (q : S2) {A : SectionAtlas (E := E2) sphere3 (fun _ => q)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The input at a constant map `u ≡ q`** (for the nodal analysis, `q = e₂` on a ghost
component), for every local addition `L`, every atlas with discs in the charts, glue data and
`0 < δ₀`, with `ι = 2`: `D = crSc`, `D ξ = ½ (dξ + J(q) dξ j)`. -/
def ntMainConst (hδ : 0 < δ 0) : NTMainInput L contMDiff_const hA G δ h0 hmono 2 where
  fred hx hs := ntc_derivOpAt_reg L q hA G δ h0 hmono hδ hx hs
  D := crSc jStd G δ h0 hmono
  disc hc _ hr i d k := ntc_crSc_disc q hA G δ h0 hmono hc hr i d k
  onto := crSc_surjective jStd G δ h0 hmono hδ
  finrank_ker := (kerCrScEquiv jStd G δ h0 hmono).finrank_eq.symm.trans finrank_euclideanSpace_fin
  reg hc _ hr i hz :=
    ⟨ntc_contDiffOn_disc q hA G hc hr i hz, fun _ hp => ntc_disc_zero q hA G hc hr i hz hp⟩

/-- The input at the constant map `u ≡ e₂`. -/
abbrev ntMainPt2 {A : SectionAtlas (E := E2) sphere3 (fun _ => pt 2)} (hA : DiscsInCharts A)
    (G : GlueData A) (hδ : 0 < δ 0) : NTMainInput L contMDiff_const hA G δ h0 hmono 2 :=
  ntMainConst L (pt 2) hA G δ h0 hmono hδ

/-- **The data exist**: for every local addition there are an atlas of `u ≡ e₂` with discs in
the charts and glue data, and the input at `u ≡ e₂` for the weights `δ_m = m + 1`. -/
theorem ntMainPt2_nonempty (L : LocalAddition E2 S2) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (fun _ => pt 2)) (hA : DiscsInCharts A)
      (G : GlueData A), Nonempty (NTMainInput L contMDiff_const hA G (fun n : ℕ => (n : ℝ) + 1)
        (by positivity) (fun a b h => by simpa using h) 2) := by
  obtain ⟨A, hA, -⟩ := exists_atlas_two (u := fun _ : sphere3.S => pt 2)
    (u' := fun _ : sphere3.S => pt 2) continuous_const continuous_const
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, G, ⟨ntMainConst L (pt 2) hA G _ _ _ (by positivity)⟩⟩

end Const

end GWMemoir
