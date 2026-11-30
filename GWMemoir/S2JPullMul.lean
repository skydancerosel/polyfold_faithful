import GWMemoir.S2JPullTh
import GWMemoir.S2JFredMul

/-!
# The change of frame `C = Γ_J⁻¹ D ex` at a small smooth section, for a general `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at a smooth point `η₀` of the ball, at a smooth centre `u` on `sphere3`, `Q = S²` with a
smooth almost complex structure `J`.  With
`C(q) = Γ_J(ex(u q, η₀ q), u q)⁻¹ D ex_{u q}(η₀ q)` (`GWMemoir.S2DegLin.s2Cg`), `ξ ↦ C ξ` is an
sc-isomorphism of `H^{3,δ₀}_c(S², u*TS²)` (`s2MIsoC`), built as `Ψ_u⁻¹ M_K Ψ_u` with
`K = Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`, as `GWMemoir.S2DegLin.s2MIso` is for `j`.

* `s2KMC`, `s2KMCi`, **`isSmoothMat_s2KMC`**, `isSmoothMat_s2KMCi`;
* **`s2MIsoC`**, `s2MIsoC_isRep`, `s2_isCont_CgJ`.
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

/-! ## 3. The fields on `ℂ²` -/

section Fields

variable (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2)

/-- `Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def s2KMC (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L s2Cg J u η y ∘L s2PsiInv (u y) + P2 (u y)

/-- `Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` on `ℂ²`. -/
def s2KMCi (η : Section E2 sphere3) (y : sphere3.S) : C2 →L[ℝ] C2 :=
  s2Psi (u y) ∘L Ring.inverse (s2Cg J u η y) ∘L s2PsiInv (u y) + P2 (u y)

variable {J u} {η : Section E2 sphere3}

lemma s2PsiInv_s2KMC (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (s2KMC J u η y (s2Psi (u y) v)) = s2Cg J u η y v := by
  simp only [s2KMC, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

lemma s2PsiInv_s2KMCi (y : sphere3.S) (v : E2) :
    s2PsiInv (u y) (s2KMCi J u η y (s2Psi (u y) v)) = Ring.inverse (s2Cg J u η y) v := by
  simp only [s2KMCi, _root_.add_apply, ContinuousLinearMap.comp_apply, s2PsiInv_s2Psi,
    P2_s2Psi, add_zero]

end Fields

section SmoothK

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z))
  (hs : S2EtaSmall J hu hA η)

lemma s2KMC_chart (z : S2) {x : E2} (h : (x, s2C u z η x) ∈ s2Good J u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2Cg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      s2PsiU u z x ∘L s2CT J u z η x ∘L s2PsiInvC (u z) (s2U u z x) := by
  have hx := s2Good_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2CT_eq J η hx (s2Good_sub J (u z) (s2Good_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2U_symm hx,
    s2_tcc_inv (u z) _ hq]

include hs in
lemma s2KMCi_chart (z : S2) {x : E2} (h : (x, s2C u z η x) ∈ s2Good J u z) :
    s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (s2Cg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      s2PsiU u z x ∘L Ring.inverse (s2CT J u z η x) ∘L s2PsiInvC (u z) (s2U u z x) := by
  have hx := s2Good_fst h
  have hq : u ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hx
  rw [s2CT_inv_eq J η hx (s2Good_sub J (u z) (s2Good_Y h))]
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [s2PsiU, s2PsiC, s2PsiInvC, ContinuousLinearMap.comp_apply, s2ci_eq, s2U_symm hx,
    s2_tcc_inv (u z) _ hq]

include hη hs in
/-- **`Ψ_u C Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem isSmoothMat_s2KMC : IsSmoothMat (s2KMC J u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg := s2Good2_sub (hs i p hp).1
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst hg)
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiU u z x ∘L s2CT J u z η x ∘L
      s2PsiInvC (u z) (s2U u z x)) x₀ :=
    ((contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp ((s2_contDiffAt_CT hu hη J z hg).clm_comp
      ((contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      s2Cg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_good hu hη J z hg] with x hx
    exact s2KMC_chart z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L s2Cg J u η y ∘L s2PsiInv (u y)) z h1
  exact h2.add (isSmoothMat_P2u hu _)

include hη hs in
/-- **`Ψ_u C⁻¹ Ψ_u⁻¹ + P₂ ∘ u` is smooth.** -/
theorem isSmoothMat_s2KMCi : IsSmoothMat (s2KMCi J u η) := by
  intro y
  obtain ⟨i, p, hp, rfl⟩ := s2_cover_chart (A := A) y
  set z : S2 := A.center i
  set x₀ := sphere3.place (A.center i) (A.ε i) p
  have hg2 := (hs i p hp).1
  have hg := s2Good2_sub hg2
  have hn := (isOpen_s2UDom hu.continuous z).mem_nhds (s2Good_fst hg)
  obtain ⟨w, hw⟩ := isUnit_s2CT J hg2
  have hinv : ContDiffAt ℝ ∞ (fun x => Ring.inverse (s2CT J u z η x)) x₀ := by
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2CT J u z η x₀) := by
      rw [← hw]; exact contDiffAt_ringInverse ℝ (n := ∞) w
    exact h2.comp (f := s2CT J u z η) x₀ (s2_contDiffAt_CT hu hη J z hg)
  have hc : ContDiffAt ℝ ∞ (fun x => s2PsiU u z x ∘L Ring.inverse (s2CT J u z η x) ∘L
      s2PsiInvC (u z) (s2U u z x)) x₀ :=
    ((contDiffOn_s2PsiU hu z).contDiffAt hn).clm_comp
      (hinv.clm_comp ((contDiffOn_s2PsiInvU hu z).contDiffAt hn))
  have h1 : ContDiffAt ℝ ∞ (fun x => s2Psi (u ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
      Ring.inverse (s2Cg J u η ((extChartAt 𝓘(ℝ, E2) z).symm x)) ∘L
        s2PsiInv (u ((extChartAt 𝓘(ℝ, E2) z).symm x))) x₀ := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [s2_eventually_good hu hη J z hg] with x hx
    exact s2KMCi_chart hu hA hs z hx
  have h2 := s2_contMDiffAt_of_chart
    (f := fun y => s2Psi (u y) ∘L Ring.inverse (s2Cg J u η y) ∘L s2PsiInv (u y)) z h1
  exact h2.add (isSmoothMat_P2u hu _)

include hs in
lemma s2KMCi_s2KMC (y : sphere3.S) :
    (s2KMCi J u η y).comp (s2KMC J u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => s2Cg J u η y)
    (B' := fun _ => Ring.inverse (s2Cg J u η y)) (u y)
    (Ring.inverse_mul_cancel _ (isUnit_s2CgJ hu hA hs y))

include hs in
lemma s2KMC_s2KMCi (y : sphere3.S) :
    (s2KMC J u η y).comp (s2KMCi J u η y) = ContinuousLinearMap.id ℝ C2 :=
  s2_KM_mul (B := fun _ => Ring.inverse (s2Cg J u η y))
    (B' := fun _ => s2Cg J u η y) (u y)
    (Ring.mul_inverse_cancel _ (isUnit_s2CgJ hu hA hs y))

end SmoothK

/-! ## 4. The sc-isomorphism `ξ ↦ C ξ` -/

section Iso

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {η : Section E2 sphere3}
  (hη : ∀ z : S2, ContDiffOn ℝ ∞ (s2C u z η) (s2UDom u z))
  (hs : S2EtaSmall J hu hA η)

include hs in
lemma s2MOpC_inv (x : (s2SecSc hu hA δ h0 hmono) 0) :
    s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMCi hu hA hη hs) (isSmoothMat_s2KMC hu hA hη hs)
        (s2KMC_s2KMCi hu hA hs) (s2KMCi_s2KMC hu hA hs) 0
      (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMC hu hA hη hs)
        (isSmoothMat_s2KMCi hu hA hη hs) (s2KMCi_s2KMC hu hA hs)
        (s2KMC_s2KMCi hu hA hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMCi hu hA hη hs)
    (isSmoothMat_s2KMC hu hA hη hs) (s2KMC_s2KMCi hu hA hs) (s2KMCi_s2KMC hu hA hs)
    (s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMC hu hA hη hs)
      (isSmoothMat_s2KMCi hu hA hη hs) (s2KMCi_s2KMC hu hA hs)
      (s2KMC_s2KMCi hu hA hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMCi J u η y (s2Psi (u y)
      (s2PsiInv (u y) (s2KMC J u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KMC, s2PsiInv_s2KMCi, s2_inv_apply (isUnit_s2CgJ hu hA hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

include hs in
lemma s2MOpC_inv' (x : (s2SecSc hu hA δ h0 hmono) 0) :
    s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMC hu hA hη hs) (isSmoothMat_s2KMCi hu hA hη hs)
        (s2KMCi_s2KMC hu hA hs) (s2KMC_s2KMCi hu hA hs) 0
      (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMCi hu hA hη hs)
        (isSmoothMat_s2KMC hu hA hη hs) (s2KMC_s2KMCi hu hA hs)
        (s2KMCi_s2KMC hu hA hs) 0 x) = x := by
  obtain ⟨ξ, -, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMC hu hA hη hs)
    (isSmoothMat_s2KMCi hu hA hη hs) (s2KMCi_s2KMC hu hA hs) (s2KMC_s2KMCi hu hA hs)
    (s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMCi hu hA hη hs)
      (isSmoothMat_s2KMC hu hA hη hs) (s2KMC_s2KMCi hu hA hs)
      (s2KMCi_s2KMC hu hA hs) hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMC J u η y (s2Psi (u y)
      (s2PsiInv (u y) (s2KMCi J u η y (s2Psi (u y) (ξ y))))))) = ξ := funext fun y => by
    rw [s2PsiInv_s2KMCi, s2PsiInv_s2KMC, s2_apply_inv (isUnit_s2CgJ hu hA hs y)]
  rw [e] at h1
  exact Subtype.ext (isRep_unique rfl h1 hr)

/-- **`ξ ↦ C ξ` is an sc-isomorphism of the section space at `u`.** -/
def s2MIsoC : ScIso (s2SecSc hu hA δ h0 hmono) (s2SecSc hu hA δ h0 hmono) :=
  s2EtaIsoOf (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMC hu hA hη hs)
      (isSmoothMat_s2KMCi hu hA hη hs) (s2KMCi_s2KMC hu hA hs)
      (s2KMC_s2KMCi hu hA hs))
    (s2MOp hu hA δ h0 hmono (isSmoothMat_s2KMCi hu hA hη hs)
      (isSmoothMat_s2KMC hu hA hη hs) (s2KMC_s2KMCi hu hA hs) (s2KMCi_s2KMC hu hA hs))
    (s2MOpC_inv hu hA δ h0 hmono hη hs) (s2MOpC_inv' hu hA δ h0 hmono hη hs)

/-- **`s2MIsoC` maps the representatives of `ξ` to those of `B ξ`.** -/
theorem s2MIsoC_isRep {ξ : Section E2 sphere3} {v : (s2SecSc hu hA δ h0 hmono) 0}
    (hr : IsRep ξ v.1) :
    IsRep (fun y => s2Cg J u η y (ξ y)) (s2MIsoC hu hA δ h0 hmono hη hs 0 v).1 := by
  have h1 := s2MOp_isRep hu hA δ h0 hmono (isSmoothMat_s2KMC hu hA hη hs)
    (isSmoothMat_s2KMCi hu hA hη hs) (s2KMCi_s2KMC hu hA hs) (s2KMC_s2KMCi hu hA hs) hr
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMC J u η y (s2Psi (u y) (ξ y)))) =
      fun y => s2Cg J u η y (ξ y) := funext fun y => s2PsiInv_s2KMC y (ξ y)
  rw [e] at h1
  exact h1

include hu hη hs in
/-- `C η` is continuous for `η` continuous. -/
lemma s2_isCont_CgJ {ξ : Section E2 sphere3} (hc : IsContSection u ξ) :
    IsContSection u fun y => s2Cg J u η y (ξ y) := by
  have h1 : Continuous fun y : sphere3.S => s2Psi (u y) (ξ y) :=
    continuous_of_isContSection (X := sphere3) (fun _ => rfl) (S2Deg.isCont_T hu hc)
  have h2 : Continuous fun y : sphere3.S => s2KMC J u η y (s2Psi (u y) (ξ y)) :=
    (isSmoothMat_s2KMC hu hA hη hs).continuous.clm_apply h1
  have h3 := S2Deg.isCont_S hu (ncJ_isContSection h2)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2KMC J u η y (s2Psi (u y) (ξ y)))) =
      fun y => s2Cg J u η y (ξ y) := funext fun y => s2PsiInv_s2KMC y (ξ y)
  rwa [e] at h3

end Iso

end S2J

end S2DegLin

end GWMemoir
