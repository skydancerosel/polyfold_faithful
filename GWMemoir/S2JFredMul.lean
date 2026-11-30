import GWMemoir.S2JFredTh

/-!
# The change of frame `B = Θ C` at a small smooth section, for a general `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, at a smooth centre `u` on `sphere3`, `Q = S²` with a
smooth almost complex structure `J` for which `Θ = ½ (1 − j J)` is invertible.  With
`C(q) = Γ_J(ex(u q, η₀ q), u q)⁻¹ D ex_{u q}(η₀ q)` (`GWMemoir.S2DegLin.s2Cg`) and

  `B(q) = Θ(u q) C(q)`  (`s2Bg`),

`ξ ↦ B ξ` is an sc-isomorphism of `H^{3,δ₀}_c(S², u*TS²)` (`s2MIsoB`), built as
`Ψ_u⁻¹ M_K Ψ_u` with `K = Ψ_u B Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`, as in `GWMemoir.S2DegLin.s2MIso`.

* `s2Bg`, `s2BT`, **`s2BT_eq`**, `s2BT_inv_eq`, `s2_contDiffAt_BT`, `isUnit_s2BT`,
  `isUnit_s2CgJ`, `isUnit_s2Bg`;
* `s2KMB`, `s2KMBi`, **`isSmoothMat_s2KMB`**, `isSmoothMat_s2KMBi`;
* **`s2MIsoB`**, `s2MIsoB_isRep`, `s2_isCont_Bg`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-! ## 1. The field `B` and its chart readings -/

section Bg

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)

/-- **`B(q) = Θ(u q) C(q)`.** -/
def s2Bg (η : Section E2 sphere3) (q : S2) : E2 →L[ℝ] E2 := s2Th J (u q) ∘L s2Cg J u η q

/-- `B` read in two charts: `Θ̃(U x) C̃(x)`. -/
def s2BT (z : S2) (η : Section E2 sphere3) (x : E2) : E2 →L[ℝ] E2 :=
  s2ThT J (u z) (s2U u z x) ∘L s2CT J u z η x

variable {J u}

/-- **The chart reading of `B`**: `B̃(x) = T_{u q → u z} ∘ B(q) ∘ T_{u z → u q}`. -/
theorem s2BT_eq {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z)
    (hdom : s2Y u z (x, s2C u z η x) ∈ s2Dom (u z)) :
    s2BT J u z η x = tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  have e : s2U u z x = extChartAt 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := rfl
  rw [s2BT, s2CT_eq J η hx hdom, e, s2ThT_eq J hq]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2Bg, ContinuousLinearMap.comp_apply, s2_tcc_inv (u z) _ hq]

/-- `Ring.inverse` commutes with conjugation by a unit. -/
lemma s2_inverse_conj (U : (E2 →L[ℝ] E2)ˣ) {B : E2 →L[ℝ] E2} (hB : IsUnit B) :
    Ring.inverse ((U : E2 →L[ℝ] E2) * B * ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2)) =
      (U : E2 →L[ℝ] E2) * Ring.inverse B * ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) := by
  obtain ⟨b, rfl⟩ := hB
  rw [show (U : E2 →L[ℝ] E2) * (b : E2 →L[ℝ] E2) * ((U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
      ((U * b * U⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) by simp only [Units.val_mul],
    Ring.inverse_unit, Ring.inverse_unit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]

/-- The inverse of the chart reading of `B` is the chart reading of `B⁻¹`. -/
theorem s2BT_inv_eq {z : S2} (η : Section E2 sphere3) {x : E2} (hx : x ∈ s2UDom u z)
    (hdom : s2Y u z (x, s2C u z η x) ∈ s2Dom (u z))
    (hB : IsUnit (s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x))) :
    Ring.inverse (s2BT J u z η x) =
      tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z)
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        Ring.inverse (s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x))
        (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := by
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  set UT := s2TccUnit (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) hq
  have h1 : (UT : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2)
      (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u z) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := rfl
  have h2 : ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) (u z)
      (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) := rfl
  rw [s2BT_eq η hx hdom, ← h1, ← h2]
  exact s2_inverse_conj UT hB

end Bg

/-! ## 2. Smoothness and invertibility -/

section Smooth

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z)) (hΘ : S2ThUnit J)

include hu hη in
lemma s2_contDiffAt_BT (z : S2) {x₀ : E2} (h : (x₀, s2C u z η x₀) ∈ s2Good J u z) :
    ContDiffAt ℝ ∞ (s2BT J u z η) x₀ := by
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst h)
  have hU : ContDiffAt ℝ ∞ (s2U u z) x₀ := (contDiffOn_s2U hu z).contDiffAt hn
  exact ((contDiff_s2ThT J (u z)).contDiffAt.comp x₀ hU).clm_comp
    (s2_contDiffAt_CT hu hη J z h)

include hΘ in
lemma isUnit_s2BT {z : S2} {x : E2} (h : (x, s2C u z η x) ∈ s2Good2 J u z) :
    IsUnit (s2BT J u z η x) :=
  (isUnit_s2ThT_U u hΘ (s2Good_fst (s2Good2_sub h))).mul (isUnit_s2CT J h)

variable (hs : S2EtaSmall J hu hA η)

include hs in
/-- **`C(y)` is invertible at every point**, for `J`. -/
theorem isUnit_s2CgJ (y : sphere3.S) : IsUnit (s2Cg J u η y) := by
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg2 := (hs i p hp).1
  have hg := s2Good2_sub hg2
  have hx := s2Good_fst hg
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x₀
  have hq : u q ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  set UT := s2TccUnit (u z) (u q) hq
  have e : s2Cg J u η q = ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) *
      ((UT : E2 →L[ℝ] E2) * s2Cg J u η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ))) * UT := by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have e2 : (UT : E2 →L[ℝ] E2) * s2Cg J u η q * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) =
      s2CT J u z η x₀ := by
    rw [s2CT_eq J η hx (s2Good_sub J (u z) (s2Good_Y hg))]
    have h1 : (UT : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) (u q) (u z) (u q) := rfl
    have h2 : ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
        tangentCoordChange 𝓘(ℝ, E2) (u z) (u q) (u q) := rfl
    rw [h1, h2, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [e2] at e
  change IsUnit (s2Cg J u η q)
  rw [e]
  exact ((UT⁻¹).isUnit.mul (isUnit_s2CT J hg2)).mul UT.isUnit

include hs hΘ in
/-- **`B(y)` is invertible at every point.** -/
theorem isUnit_s2Bg (y : sphere3.S) : IsUnit (s2Bg J u η y) :=
  (hΘ (u y)).mul (isUnit_s2CgJ hu hA hs y)

end Smooth

/-! ## 3. The fields on `ℂ²` -/

section Fields

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)

/-- `Ψ_u B Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def s2KMB (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L s2Bg J u η y ∘L s2PsiInv (u y) + P2 (u y)

/-- `Ψ_u B⁻¹ Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def s2KMBi (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L Ring.inverse (s2Bg J u η y) ∘L s2PsiInv (u y) + P2 (u y)

variable {J u} {η : Section E2 sphere3}

lemma s2PsiInv_s2KMB (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (s2KMB J u η y (s2Psi (u y) v)) = s2Bg J u η y v := by
  simp only [s2KMB, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

lemma s2PsiInv_s2KMBi (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (s2KMBi J u η y (s2Psi (u y) v)) = Ring.inverse (s2Bg J u η y) v := by
  simp only [s2KMBi, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

end Fields

section SmoothK

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z)) (hΘ : S2ThUnit J)
  (hs : S2EtaSmall J hu hA η)

lemma s2KMB_chart (z : S2) {x : E2} (h : (x, s2C u z η x) ∈ s2Good J u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      s2PsiU u z x ∘L s2BT J u z η x ∘L s2PsiInvC (u z) (s2U u z x) := by
  have hx := s2Good_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2BT_eq η hx (s2Good_sub J (u z) (s2Good_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2U_symm hx,
    s2_tcc_inv (u z) _ hq]

include hs hΘ in
lemma s2KMBi_chart (z : S2) {x : E2} (h : (x, s2C u z η x) ∈ s2Good J u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      s2PsiU u z x ∘L Ring.inverse (s2BT J u z η x) ∘L s2PsiInvC (u z) (s2U u z x) := by
  have hx := s2Good_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2BT_inv_eq η hx (s2Good_sub J (u z) (s2Good_Y h)) (isUnit_s2Bg hu hA hΘ hs _)]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2U_symm hx,
    s2_tcc_inv (u z) _ hq]

include hη hs in
/-- **`Ψ_u B Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem isSmoothMat_s2KMB : IsSmoothMat (s2KMB J u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := s2Good2_sub (hs i p hp).1
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst hg)
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiU u z x ∘L s2BT J u z η x ∘L
      s2PsiInvC (u z) (s2U u z x)) x₀ :=
    ((contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp ((s2_contDiffAt_BT hu hη z hg).clm_comp
      ((contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_good hu hη J z hg] with x hx
    exact s2KMB_chart z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L s2Bg J u η y ∘L s2PsiInv (u y)) z h1
  exact h2.add (isSmoothMat_P2u hu _)

include hη hs hΘ in
/-- **`Ψ_u B⁻¹ Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem isSmoothMat_s2KMBi : IsSmoothMat (s2KMBi J u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg2 := (hs i p hp).1
  have hg := s2Good2_sub hg2
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst hg)
  obtain ⟨w, hw⟩ := isUnit_s2BT hΘ hg2
  have hinv : ContDiffAt ℝ ∞ (fun x => Ring.inverse (s2BT J u z η x)) x₀ := by
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2BT J u z η x₀) := by
      rw [← hw]; exact contDiffAt_ringInverse ℝ (n := ∞) w
    exact h2.comp (f := s2BT J u z η) x₀ (s2_contDiffAt_BT hu hη z hg)
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiU u z x ∘L Ring.inverse (s2BT J u z η x) ∘L
      s2PsiInvC (u z) (s2U u z x)) x₀ :=
    ((contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp
      (hinv.clm_comp ((contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (s2Bg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_good hu hη J z hg] with x hx
    exact s2KMBi_chart hu hA hΘ hs z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L Ring.inverse (s2Bg J u η y) ∘L s2PsiInv (u y)) z h1
  exact h2.add (isSmoothMat_P2u hu _)

include hs hΘ in
lemma s2KMBi_s2KMB (y : sphere3.S) :
    (s2KMBi J u η y).comp (s2KMB J u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => s2Bg J u η y)
    (B' := fun _ => Ring.inverse (s2Bg J u η y)) (u y)
    (Ring.inverse_mul_cancel _ (isUnit_s2Bg hu hA hΘ hs y))

include hs hΘ in
lemma s2KMB_s2KMBi (y : sphere3.S) :
    (s2KMB J u η y).comp (s2KMBi J u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => Ring.inverse (s2Bg J u η y))
    (B' := fun _ => s2Bg J u η y) (u y)
    (Ring.mul_inverse_cancel _ (isUnit_s2Bg hu hA hΘ hs y))

end SmoothK

/-! ## 4. The sc-isomorphism `ξ ↦ B ξ` -/

section Iso

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z)) (hΘ : S2ThUnit J)
  (hs : S2EtaSmall J hu hA η)

include hs in
lemma s2MOpB_inv (x : (s2SecSc hu hA δ h0 hmono) 0) :
    s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMBi hu hA hη hΘ hs) (isSmoothMat_s2KMB hu hA hη hs)
        (s2KMB_s2KMBi hu hA hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs) 0
      (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMB hu hA hη hs)
        (isSmoothMat_s2KMBi hu hA hη hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs)
        (s2KMB_s2KMBi hu hA hΘ hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMBi hu hA hη hΘ hs)
    (isSmoothMat_s2KMB hu hA hη hs) (s2KMB_s2KMBi hu hA hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs)
    (s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMB hu hA hη hs)
      (isSmoothMat_s2KMBi hu hA hη hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs)
      (s2KMB_s2KMBi hu hA hΘ hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMBi J u η y (s2Psi (u y)
      (s2PsiInv (u y) (s2KMB J u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KMB, s2PsiInv_s2KMBi, s2_inv_apply (isUnit_s2Bg hu hA hΘ hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

include hs in
lemma s2MOpB_inv' (x : (s2SecSc hu hA δ h0 hmono) 0) :
    s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMB hu hA hη hs) (isSmoothMat_s2KMBi hu hA hη hΘ hs)
        (s2KMBi_s2KMB hu hA hΘ hs) (s2KMB_s2KMBi hu hA hΘ hs) 0
      (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMBi hu hA hη hΘ hs)
        (isSmoothMat_s2KMB hu hA hη hs) (s2KMB_s2KMBi hu hA hΘ hs)
        (s2KMBi_s2KMB hu hA hΘ hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMB hu hA hη hs)
    (isSmoothMat_s2KMBi hu hA hη hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs) (s2KMB_s2KMBi hu hA hΘ hs)
    (s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMBi hu hA hη hΘ hs)
      (isSmoothMat_s2KMB hu hA hη hs) (s2KMB_s2KMBi hu hA hΘ hs)
      (s2KMBi_s2KMB hu hA hΘ hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMB J u η y (s2Psi (u y)
      (s2PsiInv (u y) (s2KMBi J u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KMBi, s2PsiInv_s2KMB, s2_apply_inv (isUnit_s2Bg hu hA hΘ hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

/-- **`ξ ↦ B ξ` is an sc-isomorphism of the section space at `u`.** -/
def s2MIsoB : ScIso (s2SecSc hu hA δ h0 hmono) (s2SecSc hu hA δ h0 hmono) :=
  s2EtaIsoOf (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMB hu hA hη hs)
      (isSmoothMat_s2KMBi hu hA hη hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs)
      (s2KMB_s2KMBi hu hA hΘ hs))
    (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMBi hu hA hη hΘ hs)
      (isSmoothMat_s2KMB hu hA hη hs) (s2KMB_s2KMBi hu hA hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs))
    (s2MOpB_inv hu hA δ h0 hmono hη hΘ hs) (s2MOpB_inv' hu hA δ h0 hmono hη hΘ hs)

/-- **`s2MIsoB` maps the representatives of `ξ` to those of `B ξ`.** -/
theorem s2MIsoB_isRep {ξ : Section E2 sphere3} {v : (s2SecSc hu hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) :
    IsRep (fun y => s2Bg J u η y (ξ y)) (s2MIsoB hu hA δ h0 hmono hη hΘ hs 0 v).1 := by
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMB hu hA hη hs)
    (isSmoothMat_s2KMBi hu hA hη hΘ hs) (s2KMBi_s2KMB hu hA hΘ hs) (s2KMB_s2KMBi hu hA hΘ hs) hr
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMB J u η y (s2Psi (u y) (ξ y)))) =
      fun y => s2Bg J u η y (ξ y) := funext fun y => s2PsiInv_s2KMB y (ξ y)
  rw [e] at h1
  exact h1

include hu hη hs in
/-- `B η` is continuous for `η` continuous. -/
lemma s2_isCont_Bg {ξ : Section E2 sphere3} (hc : IsContSection u ξ) :
    IsContSection u fun y => s2Bg J u η y (ξ y) := by
  have h1 : Continuous fun y : sphere3.S => s2Psi (u y) (ξ y) :=
    continuous_of_isContSection (X := sphere3) (fun _ => rfl) (S2Deg.isCont_T hu hc)
  have h2 : Continuous fun y : sphere3.S => s2KMB J u η y (s2Psi (u y) (ξ y)) :=
    (isSmoothMat_s2KMB hu hA hη hs).continuous.clm_apply h1
  have h3 := S2Deg.isCont_S hu (ncJ_isContSection h2)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMB J u η y (s2Psi (u y) (ξ y)))) =
      fun y => s2Bg J u η y (ξ y) := funext fun y => s2PsiInv_s2KMB y (ξ y)
  rwa [e] at h3

end Iso

end S2J

end S2DegLin

end GWMemoir
