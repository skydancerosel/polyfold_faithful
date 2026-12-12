import GWMemoir.P1NCXBlk

/-!
# The change of frame `C = Γ⁻¹ D ex` for a general local addition of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η` of the ball, for `f_u` (`GWMemoir.S2Q.qF`) with `Q = S²`,
`J = jStd` and an arbitrary local addition `L`, at a smooth centre `u` on `sphere3`.  With

  `C(q) = Γ(ex(u q, η q), u q)⁻¹ ∘ D ex_{u q}(η q)`  (`p1ncxCg`),

an endomorphism of `T_{u q}S²`, the first-order part of `D f_u(η)` is the first-order part of
`D f_u(0)` applied to `C ξ`.  The chart reading of `C` is `C̃ = GWMemoir.S2Q.qCt` at
`(x, c̃ x)` (`p1ncx_CT_eq`).

* `P1NCXSmall`: on `KP` the chart readings lie in `GWMemoir.S2Q.qRegSet` (where
  `‖C̃ − 1‖ < 1/2`) and below `ε₀/2`; **`p1ncx_small_of_regRad`**: sections in the ball of
  radius `qRegRad` are small;
* `p1ncxKM`, `p1ncxKMi`: `Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` and `Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`, inverse
  to each other and smooth for a small `η` with smooth chart readings;
* **`p1ncxMIso`**: `ξ ↦ C ξ` as an sc-isomorphism of `H^{3,δ₀}_c(S², u*TS²)`;
  `p1ncx_MIso_isRep`.

For the radial local addition this is `GWMemoir.S2DegEtaMul`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. The endomorphism `C` and its chart readings -/

section Cg

variable (L : LocalAddition E2 S2) (u : sphere3.S → S2)

/-- **`C(q) = Γ(ex(u q, η q), u q)⁻¹ ∘ D ex_{u q}(η q)`.** -/
def p1ncxCg (η : Section E2 sphere3) (q : S2) : E2 →L[ℝ] E2 :=
  Ring.inverse (L.transport jStd (u q) (η q)) ∘L L.dex (u q) (η q)

/-- `C` read in two charts: `C̃(x, c̃ x)`. -/
def p1ncxCT (z : S2) (η : Section E2 sphere3) (x : E2) : E2 →L[ℝ] E2 :=
  qCt jStd L u z (x, qC u z η x)

variable {u}

/-- **The chart reading of `C`**: `C̃(x) = T_{u q → u z} ∘ C(q) ∘ T_{u z → u q}`,
`q = φ_z⁻¹ x`. -/
theorem p1ncx_CT_eq {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ qUDom (E := E2) u z)
    (hdom : qY (E := E2) u z (x, qC u z η x) ∈ S2Q.qDom L (u z)) :
    p1ncxCT L u z η x = tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        p1ncxCg L u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : u q ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  have hs : (extChartAt 𝓘(ℝ, E2) (u z)).symm (qY (E := E2) u z (x, qC u z η x)).1 = u q :=
    qU_symm hx
  have he : qEx L (u z) (qY (E := E2) u z (x, qC u z η x)) = L.ex ⟨u q, η q⟩ := qEx_qC L η hx
  have hes : L.ex ⟨u q, η q⟩ ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := by
    rw [← he]; exact qDom_ex hdom
  have ht : tangentCoordChange 𝓘(ℝ, E2) (u z) (u q) (u q) (qC u z η x) = η q := qC_tcc η hx
  set UB := qTccUnit (u z) (L.ex ⟨u q, η q⟩) hes
  set UT := qTccUnit (u z) (u q) hq
  have hG : qGam jStd L (u z) (qY (E := E2) u z (x, qC u z η x)) =
      (UB : E2 →L[ℝ] E2) * L.transport jStd (u q) (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [qGam_eq jStd L (u z) hdom, he]
    simp only [hs]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (L.ex ⟨u q, η q⟩) (u z) (L.ex ⟨u q, η q⟩)).comp
      ((L.transport jStd (u q) (η q)).comp (tangentCoordChange 𝓘(ℝ, E2) (u z) (u q) (u q)))
    erw [ht]
    rw [hs]
  have hD : qD2 L (u z) (qY (E := E2) u z (x, qC u z η x)) =
      (UB : E2 →L[ℝ] E2) * L.dex (u q) (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [qD2_eq L (u z) hdom, he]
    simp only [hs]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (L.ex ⟨u q, η q⟩) (u z) (L.ex ⟨u q, η q⟩)).comp
      ((L.dex (u q) (η q)).comp (tangentCoordChange 𝓘(ℝ, E2) (u z) (u q) (u q)))
    erw [ht]
    rw [hs]
  have e : p1ncxCT L u z η x = (UT : E2 →L[ℝ] E2) *
      (Ring.inverse (L.transport jStd (u q) (η q)) * L.dex (u q) (η q)) *
        ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    change Ring.inverse (qGam jStd L (u z) (qY (E := E2) u z (x, qC u z η x))) *
      qD2 L (u z) (qY (E := E2) u z (x, qC u z η x)) = _
    rw [hG, hD, s2_inverse_conj UB (UT⁻¹), inv_inv]
    change (UT : E2 →L[ℝ] E2) * Ring.inverse (L.transport jStd (u q) (η q)) *
      ((UB⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) *
        ((UB : E2 →L[ℝ] E2) * L.dex (u q) (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ))) = _
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [e]
  rfl

/-- The inverse of the chart reading is the chart reading of the inverse. -/
theorem p1ncx_CT_inv_eq {z : S2} (η : Section E2 sphere3) {x : E2}
    (hx : x ∈ qUDom (E := E2) u z) (hdom : qY (E := E2) u z (x, qC u z η x) ∈ S2Q.qDom L (u z)) :
    Ring.inverse (p1ncxCT L u z η x) =
      tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        Ring.inverse (p1ncxCg L u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : u q ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  set UT := qTccUnit (u z) (u q) hq
  have e : p1ncxCT L u z η x = (UT : E2 →L[ℝ] E2) * p1ncxCg L u η q *
      ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [p1ncx_CT_eq L η hx hdom]; rfl
  rw [e, s2_inverse_conj UT (UT⁻¹), inv_inv]
  rfl

end Cg

/-! ## 2. Small sections -/

section Good

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)

/-- **`η` is small on the discs**: on `KP` its chart readings lie in `qRegSet` and below
`ε₀/2`. -/
def P1NCXSmall (η : Section E2 sphere3) : Prop :=
  ∀ i, ∀ p ∈ KP, (sphere3.place (A.center i) (A.ε i) p,
      qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈
        qRegSet jStd L u (A.center i) ∧
    ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qBlkEps jStd L hu hA / 2

/-- **Sections in the ball of radius `qRegRad` are small.** -/
theorem p1ncx_small_of_regRad {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {η : Section E2 sphere3} (hc : IsContSection u η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (hv : ‖v‖ < qRegRad jStd L hu hA) : P1NCXSmall L hu hA η := by
  intro i p hp
  have hK := qSupK_nonneg hu A hA
  have h1 := q_sup_bound hu hA hc hr i hp
  have hv' : ‖v‖ < (qRegEps jStd L hu hA / 2) / (qSupK hu A hA + 1) :=
    hv.trans_le (min_le_right _ _)
  have h2 : qSupK hu A hA * ‖v‖ ≤ qRegEps jStd L hu hA / 2 := by
    have h3 : ‖v‖ * (qSupK hu A hA + 1) < qRegEps jStd L hu hA / 2 := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < qSupK hu A hA + 1)).1 hv'
      linarith
    nlinarith [norm_nonneg v]
  have h4 := h1.trans h2
  have hpos := qRegEps_pos jStd L hu hA
  have hle := qRegEps_le jStd L hu hA
  exact ⟨qRegEps_spec jStd L hu hA i p hp _ (h4.trans (by linarith)), h4.trans (by linarith)⟩

variable {L} in
lemma p1ncx_isUnit_qCt {z : S2} {xc : E2 × E2} (h : xc ∈ qRegSet jStd L u z) :
    IsUnit (qCt jStd L u z xc) := by
  have hn : ‖(1 : E2 →L[ℝ] E2) - qCt jStd L u z xc‖ < 1 := by
    rw [norm_sub_rev]
    exact (qRegSet_norm h).trans (by norm_num)
  have e : qCt jStd L u z xc = 1 - ((1 : E2 →L[ℝ] E2) - qCt jStd L u z xc) := by abel
  rw [e]
  exact (Units.oneSub _ hn).isUnit

end Good

/-! ## 3. The fields on `ℂ²` -/

section Fields

variable (L : LocalAddition E2 S2) (u : sphere3.S → S2)

/-- `Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def p1ncxKM (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L p1ncxCg L u η y ∘L s2PsiInv (u y) + P2 (u y)

/-- `Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def p1ncxKMi (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L Ring.inverse (p1ncxCg L u η y) ∘L s2PsiInv (u y) + P2 (u y)

variable {L u} {η : Section E2 sphere3}

lemma p1ncx_PsiInv_KM (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (p1ncxKM L u η y (s2Psi (u y) v)) = p1ncxCg L u η y v := by
  simp only [p1ncxKM, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

lemma p1ncx_PsiInv_KMi (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (p1ncxKMi L u η y (s2Psi (u y) v)) = Ring.inverse (p1ncxCg L u η y) v := by
  simp only [p1ncxKMi, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

end Fields

/-! ## 4. Smoothness of the fields -/

section Smooth

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z η) (qUDom (E := E2) u z))

include hu hη in
lemma p1ncx_contDiffAt_CT (z : S2) {x₀ : E2} (h : (x₀, qC u z η x₀) ∈ qGoodU jStd L u z) :
    ContDiffAt ℝ ∞ (p1ncxCT L u z η) x₀ := by
  have hn := (isOpen_qUDom hu.continuous z).mem_nhds (qGoodU_fst h)
  have hg : ContDiffAt ℝ ∞ (fun x : E2 => ((x, qC u z η x) : E2 × E2)) x₀ :=
    contDiffAt_id.prodMk ((hη z).contDiffAt hn)
  exact ((contDiffOn_qCt hu).contDiffAt ((isOpen_qGoodU hu).mem_nhds h)).comp
    (g := qCt jStd L u z) x₀ hg

include hu hη in
lemma p1ncx_eventually_good (z : S2) {x₀ : E2} (h : (x₀, qC u z η x₀) ∈ qGoodU jStd L u z) :
    ∀ᶠ x in 𝓝 x₀, (x, qC u z η x) ∈ qGoodU jStd L u z := by
  have hn := (isOpen_qUDom hu.continuous z).mem_nhds (qGoodU_fst h)
  exact (continuousAt_id.prodMk ((hη z).continuousOn.continuousAt hn)).preimage_mem_nhds
    ((isOpen_qGoodU hu).mem_nhds h)

lemma p1ncx_KM_chart (z : S2) {x : E2} (h : (x, qC u z η x) ∈ qGoodU jStd L u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      p1ncxCg L u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      S2DegLin.s2PsiU u z x ∘L p1ncxCT L u z η x ∘L s2PsiInvC (u z) (S2DegLin.s2U u z x) := by
  have hx := qGoodU_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [p1ncx_CT_eq L η hx (qGood_sub jStd L (u z) (qGoodU_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [S2DegLin.s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq,
    S2DegLin.s2U_symm hx, s2_tcc_inv (u z) _ hq]

lemma p1ncx_KMi_chart (z : S2) {x : E2} (h : (x, qC u z η x) ∈ qGoodU jStd L u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (p1ncxCg L u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      S2DegLin.s2PsiU u z x ∘L Ring.inverse (p1ncxCT L u z η x) ∘L
        s2PsiInvC (u z) (S2DegLin.s2U u z x) := by
  have hx := qGoodU_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [p1ncx_CT_inv_eq L η hx (qGood_sub jStd L (u z) (qGoodU_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [S2DegLin.s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq,
    S2DegLin.s2U_symm hx, s2_tcc_inv (u z) _ hq]

variable (hs : P1NCXSmall L hu hA η)

include hη hs in
/-- **`Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem p1ncx_isSmoothMat_KM : IsSmoothMat (p1ncxKM L u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := S2DegLin.s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := qRegSet_good (hs i p hp).1
  have hn := (isOpen_qUDom hu.continuous z).mem_nhds (qGoodU_fst hg)
  have hc : ContDiffAt ℝ ∞ (fun x => S2DegLin.s2PsiU u z x ∘L p1ncxCT L u z η x ∘L
      s2PsiInvC (u z) (S2DegLin.s2U u z x)) x₀ :=
    ((S2DegLin.contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp
      ((p1ncx_contDiffAt_CT L hu hη z hg).clm_comp
        ((S2DegLin.contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      p1ncxCg L u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [p1ncx_eventually_good L hu hη z hg] with x hx
    exact p1ncx_KM_chart L z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L p1ncxCg L u η y ∘L s2PsiInv (u y)) z h1
  exact h2.add (S2DegLin.isSmoothMat_P2u hu _)

include hs in
lemma p1ncx_isUnit_CT {i : Fin A.nd} {p : ℝ × ℝ} (hp : p ∈ KP) :
    IsUnit (p1ncxCT L u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) :=
  p1ncx_isUnit_qCt (hs i p hp).1

include hη hs in
/-- **`Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem p1ncx_isSmoothMat_KMi : IsSmoothMat (p1ncxKMi L u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := S2DegLin.s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := qRegSet_good (hs i p hp).1
  have hn := (isOpen_qUDom hu.continuous z).mem_nhds (qGoodU_fst hg)
  obtain ⟨w, hw⟩ := p1ncx_isUnit_CT L hu hA hs (i := i) hp
  have hinv : ContDiffAt ℝ ∞ (fun x => Ring.inverse (p1ncxCT L u z η x)) x₀ := by
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (p1ncxCT L u z η x₀) := by
      rw [← hw]; exact contDiffAt_ringInverse ℝ (n := ∞) w
    exact h2.comp (f := p1ncxCT L u z η) x₀ (p1ncx_contDiffAt_CT L hu hη z hg)
  have hc : ContDiffAt ℝ ∞ (fun x => S2DegLin.s2PsiU u z x ∘L Ring.inverse (p1ncxCT L u z η x) ∘L
      s2PsiInvC (u z) (S2DegLin.s2U u z x)) x₀ :=
    ((S2DegLin.contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp
      (hinv.clm_comp ((S2DegLin.contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (p1ncxCg L u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [p1ncx_eventually_good L hu hη z hg] with x hx
    exact p1ncx_KMi_chart L z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L Ring.inverse (p1ncxCg L u η y) ∘L s2PsiInv (u y)) z h1
  exact h2.add (S2DegLin.isSmoothMat_P2u hu _)

include hs in
/-- **`C(y)` is invertible at every point.** -/
theorem p1ncx_isUnit_Cg (y : sphere3.S) : IsUnit (p1ncxCg L u η y) := by
  obtain ⟨i, p, hp, rfl⟩ := S2DegLin.s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := qRegSet_good (hs i p hp).1
  have hx := qGoodU_fst hg
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x₀
  have hq : u q ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  set UT := qTccUnit (u z) (u q) hq
  have e : p1ncxCg L u η q = ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) *
      ((UT : E2 →L[ℝ] E2) * p1ncxCg L u η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ))) * UT := by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have e2 : (UT : E2 →L[ℝ] E2) * p1ncxCg L u η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) =
      p1ncxCT L u z η x₀ := by
    rw [p1ncx_CT_eq L η hx (qGood_sub jStd L (u z) (qGoodU_Y hg))]
    have h1 : (UT : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) (u q) (u z) (u q) := rfl
    have h2 : ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
        tangentCoordChange 𝓘(ℝ, E2) (u z) (u q) (u q) := rfl
    rw [h1, h2, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [e2] at e
  have h4 : IsUnit (p1ncxCT L u z η x₀) := p1ncx_isUnit_CT L hu hA hs hp
  have h3 : IsUnit (((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) * p1ncxCT L u z η x₀ *
      (UT : E2 →L[ℝ] E2)) := ((UT⁻¹).isUnit.mul h4).mul UT.isUnit
  rw [← e] at h3
  exact h3

include hs in
lemma p1ncx_KMi_KM (y : sphere3.S) :
    (p1ncxKMi L u η y).comp (p1ncxKM L u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => p1ncxCg L u η y)
    (B' := fun _ => Ring.inverse (p1ncxCg L u η y)) (u y)
    (Ring.inverse_mul_cancel _ (p1ncx_isUnit_Cg L hu hA hs y))

include hs in
lemma p1ncx_KM_KMi (y : sphere3.S) :
    (p1ncxKM L u η y).comp (p1ncxKMi L u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => Ring.inverse (p1ncxCg L u η y))
    (B' := fun _ => p1ncxCg L u η y) (u y)
    (Ring.mul_inverse_cancel _ (p1ncx_isUnit_Cg L hu hA hs y))

end Smooth

/-! ## 5. The sc-isomorphism `ξ ↦ C ξ` -/

section Iso

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (qC u z η) (qUDom (E := E2) u z))
  (hs : P1NCXSmall L hu hA η)

/-- `ξ ↦ C ξ` on level `0` and its inverse, as sc-operators. -/
abbrev p1ncxMOp : ScOperator (qSecSc hu hA δ h0 hmono) (qSecSc hu hA δ h0 hmono) :=
  S2DegLin.s2MOp hu hA δ h0 hmono (p1ncx_isSmoothMat_KM L hu hA hη hs)
    (p1ncx_isSmoothMat_KMi L hu hA hη hs) (p1ncx_KMi_KM L hu hA hs) (p1ncx_KM_KMi L hu hA hs)

abbrev p1ncxMOpI : ScOperator (qSecSc hu hA δ h0 hmono) (qSecSc hu hA δ h0 hmono) :=
  S2DegLin.s2MOp hu hA δ h0 hmono (p1ncx_isSmoothMat_KMi L hu hA hη hs)
    (p1ncx_isSmoothMat_KM L hu hA hη hs) (p1ncx_KM_KMi L hu hA hs) (p1ncx_KMi_KM L hu hA hs)

include hs in
lemma p1ncx_MOp_inv (x : (qSecSc hu hA δ h0 hmono) 0) :
    p1ncxMOpI L hu hA δ h0 hmono hη hs 0 (p1ncxMOp L hu hA δ h0 hmono hη hs 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := q_exists_rep hu hA δ h0 hmono x
  have h1 := S2DegLin.s2MOp_isRep hu hA δ h0 hmono (p1ncx_isSmoothMat_KMi L hu hA hη hs)
    (p1ncx_isSmoothMat_KM L hu hA hη hs) (p1ncx_KM_KMi L hu hA hs) (p1ncx_KMi_KM L hu hA hs)
    (S2DegLin.s2MOp_isRep hu hA δ h0 hmono (p1ncx_isSmoothMat_KM L hu hA hη hs)
      (p1ncx_isSmoothMat_KMi L hu hA hη hs) (p1ncx_KMi_KM L hu hA hs) (p1ncx_KM_KMi L hu hA hs)
      hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (p1ncxKMi L u η y (s2Psi (u y)
      (s2PsiInv (u y) (p1ncxKM L u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [p1ncx_PsiInv_KM, p1ncx_PsiInv_KMi, s2_inv_apply (p1ncx_isUnit_Cg L hu hA hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

include hs in
lemma p1ncx_MOp_inv' (x : (qSecSc hu hA δ h0 hmono) 0) :
    p1ncxMOp L hu hA δ h0 hmono hη hs 0 (p1ncxMOpI L hu hA δ h0 hmono hη hs 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := q_exists_rep hu hA δ h0 hmono x
  have h1 := S2DegLin.s2MOp_isRep hu hA δ h0 hmono (p1ncx_isSmoothMat_KM L hu hA hη hs)
    (p1ncx_isSmoothMat_KMi L hu hA hη hs) (p1ncx_KMi_KM L hu hA hs) (p1ncx_KM_KMi L hu hA hs)
    (S2DegLin.s2MOp_isRep hu hA δ h0 hmono (p1ncx_isSmoothMat_KMi L hu hA hη hs)
      (p1ncx_isSmoothMat_KM L hu hA hη hs) (p1ncx_KM_KMi L hu hA hs) (p1ncx_KMi_KM L hu hA hs)
      hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (p1ncxKM L u η y (s2Psi (u y)
      (s2PsiInv (u y) (p1ncxKMi L u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [p1ncx_PsiInv_KMi, p1ncx_PsiInv_KM, s2_apply_inv (p1ncx_isUnit_Cg L hu hA hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

/-- **`ξ ↦ C ξ` is an sc-isomorphism of the section space at `u`.** -/
def p1ncxMIso : ScIso (qSecSc hu hA δ h0 hmono) (qSecSc hu hA δ h0 hmono) :=
  s2EtaIsoOf (p1ncxMOp L hu hA δ h0 hmono hη hs) (p1ncxMOpI L hu hA δ h0 hmono hη hs)
    (p1ncx_MOp_inv L hu hA δ h0 hmono hη hs) (p1ncx_MOp_inv' L hu hA δ h0 hmono hη hs)

/-- **`p1ncxMIso` maps the representatives of `ξ` to those of `C ξ`.** -/
theorem p1ncx_MIso_isRep {ξ : Section E2 sphere3} {v : (qSecSc hu hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) :
    IsRep (fun y => p1ncxCg L u η y (ξ y)) (p1ncxMIso L hu hA δ h0 hmono hη hs 0 v).1 := by
  have h1 := S2DegLin.s2MOp_isRep hu hA δ h0 hmono (p1ncx_isSmoothMat_KM L hu hA hη hs)
    (p1ncx_isSmoothMat_KMi L hu hA hη hs) (p1ncx_KMi_KM L hu hA hs) (p1ncx_KM_KMi L hu hA hs) hr
  have e : (fun y : sphere3.S => s2PsiInv (u y) (p1ncxKM L u η y (s2Psi (u y) (ξ y)))) =
      fun y => p1ncxCg L u η y (ξ y) := funext fun y => p1ncx_PsiInv_KM y (ξ y)
  rw [e] at h1
  exact h1

end Iso

end GWMemoir
