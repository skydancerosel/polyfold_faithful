import GWMemoir.P1CSmInv13

/-!
# The inverse of the corner chart map into the smooth chart: the value of the ambient map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Lemma 3.17 (pp. 56, 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1`.

**`p1cfi_pt`**: at a chart point `x = (w, ξ)` with parameters `α(x) = (a₁, a₂)`, under the margin
`1 + ⟪c(y), T'(y)⟫ ≥ 2m`, `ρ = 1` and the two marked point conditions, with `T'` the target map
`M_κ⁻¹ M_{p(w)} ex_id(ξ) Θ_C(a₁, a₂)⁻¹` (`p1cvTg`), the vector `v(x)` of `GWMemoir.P1CSmInv13`

* is `Tr₁ v₁ + Tr₂ v₂` with `v₁` in the splicing core of the first neck over `a₁` and `v₂` in that
  of the second neck over `a₂` (so `π_{(a₁, a₂)} v(x) = v(x)`, `p1ci_proj`);
* has `η_{v(x)} = p1ciSec a₁ a₂ T'` (`p1ci_eta_eq`), whose glued map of type `11` is `T' ∘ S_{a₁}`
  (`p1ci_gl`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Pt

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3)
  {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1cvLamU p₀)
  {m : ℝ} (hm : 0 < m)
  (U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ₁ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA1 C) C.δ C.h0 C.hmono))
  (Γ₂ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA2 C) C.δ C.h0 C.hmono))
  (Sw : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1nsCst E2 As) δs h0s hmonos))

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "gF" => p1cvCoef τ c p₀ As hρ hρs hm (p1cvFv τ c p₀) fun _ => p1cvFv_smooth
set_option quotPrecheck false in
local notation "gZ" => p1cvCoef τ c p₀ As hρ hρs hm (p1cvZv τ c p₀) fun _ => p1cvZv_smooth
set_option quotPrecheck false in
local notation "gW" => p1cvCoef τ c p₀ As hρ hρs hm (p1cvWv τ c p₀) fun _ => p1cvWv_smooth

/-- The hypotheses on the family `U` (the conclusion of `p1csi_exists_xiFam`). -/
def P1cfiXiRep (Bu : Set (ℂ × ℂ)) : Prop :=
  ∀ q ∈ Bu, ∀ (ξ : Section E2 sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ v →
    IsRep (A := p1nsCst E3 As) (p1cvV τ q.1 q.2 ξ) (U q 0 v)

/-- The hypotheses on the family `S(a)` (the conclusion of `p1cs_exists_sFam`). -/
def P1cfiSRep (BS : Set ℂ) : Prop :=
  ∀ a ∈ BS, ∀ (η : S2 → E2) (v : (blocks (p1nsCst E2 As) δs h0s hmonos) 0),
    IsRep (A := p1nsCst E2 As) η v →
      IsRep (A := p1nsCst E2 As) (fun y => η (p1tsS a y)) (Sw a 0 v)

/-- **The vector `v(x)` at a chart point satisfying the hypotheses of the inverse**: it is
`Tr₁ v₁ + Tr₂ v₂` with `v₁`, `v₂` in the splicing cores over `a₁`, `a₂`, its section is
`p1ciSec a₁ a₂ T'` and its glued map of type `11` is `T' ∘ S_{a₁}`. -/
theorem p1cfi_pt {B₁ B₂ BS : Set ℂ} {Bu : Set (ℂ × ℂ)}
    (hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁)
    (hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂) (hSr : P1cfiSRep δs h0s hmonos Sw BS)
    (hUr : P1cfiXiRep δs h0s hmonos τ U Bu)
    {α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0} {x : EX 0} {a₁ a₂ : ℂ} (hq : α x = (a₁, a₂))
    (haΛ : (a₁, a₂) ∈ p1cvΛ) (ha₁B : a₁ ∈ B₁) (ha₂B : a₂ ∈ B₂) (haS : a₁ ∈ BS)
    (haU : (a₁, a₂) ∈ Bu) (hρ1 : ρ ((a₁, a₂), x.1) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((p1cvTg τ c p₀ a₁ a₂ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y : S2) : E3))
    (hT0 : p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1csThi τ a₁ a₂ (pt 0))) = p1Mob c (pt 0))
    (hT1 : p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1csThi τ a₁ a₂ (pt 1))) = p1Mob c (pt 1)) :
    ∃ (v₁ : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0) (v₂ : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0),
      (p1cfiV C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α x).1 =
          p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂ ∧
        SaK (p1csA1 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₁ v₁ ∧
        SaK (p1csA2 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₂ v₂ ∧
        ntocEta C (p1cfiV C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α x) =
          p1ciSec a₁ a₂ (p1cvTg τ c p₀ a₁ a₂ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)) ∧
        ∀ y, p1cgGl11 (ntExp ntCentre3 p1NLoc
            (ntocEta C (p1cfiV C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α x)))
            stdCutoff a₁ a₂ y =
          p1cvTg τ c p₀ a₁ a₂ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) (p1tsS a₁ y) := by
  set w := x.1
  set ξ := p1H0Sec hAs δs h0s hmonos x.2.1 with hξ_def
  set T := p1cvTg τ c p₀ a₁ a₂ w ξ with hT_def
  set X := p1tfiXm hAs δs h0s hmonos U α x with hX_def
  have ha₁Λ : a₁ ∈ t4kΛ := haΛ.1
  have ha₂Λ : a₂ ∈ t4kΛ := haΛ.2
  obtain ⟨hξc, hξr⟩ := p1H0Sec_spec hAs δs h0s hmonos x.2.1
  have hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w) := by
    change p1tsEnc (α x, x.1) = _
    rw [hq]
  have hX1 : IsRep (A := p1nsCst E3 As) (p1cvV τ a₁ a₂ ξ) X.2.1 := by
    have h := hUr (a₁, a₂) haU ξ _ hξr
    change IsRep (A := p1nsCst E3 As) _ (U (α x) 0 x.2.1.1)
    rwa [hq]
  have hT : Continuous T :=
    continuous_p1cvTg τ c p₀ a₁ a₂ w ξ (p1nfi_continuous_exx hAs δs h0s hmonos _)
  have himg : ∀ y, T y ∈ p1NLocImg y := fun y h => by
    have := hmar y
    change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0 at h
    rw [hT_def] at h
    linarith
  -- the far field
  have hvF : IsRep (A := As) (p1neFarT T) (p1nsSB GB δs h0s hmonos gF 0 X) :=
    p1cv_far_isRep τ c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar
  have hFc : IsContSection (X := sphere3) ncMU (p1neFarT T) := fun y₀ =>
    p1ne_contAt_far hT.continuousAt (himg y₀)
  have hmemF : p1nsSB GB δs h0s hmonos gF 0 X ∈ sectionSpace As δs h0s hmonos :=
    p1nfi_mem_secSpaceT As hFc hvF
  have hFx : (p1nsF hAs GB δs h0s hmonos gF X).1 = p1nsSB GB δs h0s hmonos gF 0 X :=
    p1nsF_coe_of_mem hAs GB δs h0s hmonos gF hmemF
  have hT0' : T (pt 0) = pt 0 := p1cvTg_pt τ c p₀ a₁ a₂ w ξ 0 hT0
  have hT1' : T (pt 1) = pt 1 := p1cvTg_pt τ c p₀ a₁ a₂ w ξ 1 hT1
  have hsec : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) = p1neFarT T :=
    p1H0Sec_eq hAs δs h0s hmonos hFc (by rw [hFx]; exact hvF)
  have hF0 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 0) = 0 := by
    rw [hsec, p1neFarT, hT0', p1NLocInv_self, smul_zero]
  have hF1 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 1) = 0 := by
    rw [hsec, p1neFarT, hT1', p1NLocInv_self, smul_zero]
  -- the first neck
  have hZr : IsRep (A := p1nsCst E2 As) (p1neZtT a₁ T) (p1nsSB GB δs h0s hmonos gZ 0 X) :=
    p1cv_neck_isRep τ c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar
  have hZc : Continuous (p1neZtT a₁ T) := continuous_p1neZtT ha₁Λ.1 hT himg
  have hN1 := hΓ₁ a₁ ha₁B _ _ hZr hZc
  have hN : P1neNeck (p1csA1_isStdNeck C) C.δ C.h0 C.hmono a₁ T
      (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) :=
    p1neNeck_of_fam _ _ _ _ hN1
  -- the second neck
  have hWr : IsRep (A := p1nsCst E2 As) (p1cvWT a₁ T) (p1nsSB GB δs h0s hmonos gW 0 X) :=
    p1cv_w_isRep τ c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar
  have hWS : IsRep (A := p1nsCst E2 As) (p1ciZ2f a₁ T)
      (Sw a₁ 0 (p1nsSB GB δs h0s hmonos gW 0 X)) := hSr a₁ haS _ _ hWr
  have hZ2c : Continuous (p1ciZ2f a₁ T) :=
    (continuous_p1cvWT a₁ hT himg).comp (p1tsS a₁).continuous
  obtain ⟨hr2, hK2, hc2, hm2, hg2⟩ := hΓ₂ a₂ ha₂B _ _ hWS hZ2c
  -- the two vectors
  set v₁ := p1neVec (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
    (p1nsSB GB δs h0s hmonos gF 0 X) (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) with hv₁
  set v₂ := Γ₂ a₂ 0 (Sw a₁ 0 (p1nsSB GB δs h0s hmonos gW 0 X)) with hv₂
  have hr1 : IsRep (A := p1ciA1 C) (p1neSec T (p1ciZ1 a₁ T)) v₁ :=
    p1ne_vec_isRep (p1ciA1_s0 h1) hvF hN
  have hK1 : SaK (p1csA1 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₁ v₁ := by
    refine p1nse_saK_congr (v := Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) ?_ hN.core
    have e := p1nseFar_snd (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
      (p1nsSB GB δs h0s hmonos gF 0 X)
    change (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).2 =
      (p1nseFar (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos 0
        (p1nsSB GB δs h0s hmonos gF 0 X)).2 + (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).2
    rw [e, zero_add]
  have hcoe : (p1cfiV C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α x).1 =
      p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂ := by
    have e1 : (p1ciNk1 C As Γ₁ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 =
        p1ciTr1 C 0 (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) := by
      rw [hq]; exact p1ciNk1_coe C hσ As hΓ₁ ha₁B hZc hZr
    have e2 : (p1ciNk2 C As Γ₂ (α x).2 0
        (Sw (α x).1 0 (p1nsSB GB δs h0s hmonos gW 0 X))).1 = p1ciTr2 C 0 v₂ := by
      rw [hq]; exact p1ciNk2_coe C hσ As hΓ₂ ha₂B hZ2c hWS
    change (p1ciFar C hσ h1 hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos gF X)).1 +
      (p1ciNk1 C As Γ₁ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 +
      (p1ciNk2 C As Γ₂ (α x).2 0 (Sw (α x).1 0 (p1nsSB GB δs h0s hmonos gW 0 X))).1 = _
    rw [p1ciFar_coe C hσ h1 hAs δs h0s hmonos hF0 hF1, hFx, e1, e2, hv₁, p1neVec, map_add]
    rfl
  have hg1 : nodeSec_G stdCutoff a₁ (p1ciZ1 a₁ T) = p1neZtT a₁ T := hN.glue
  have hcs := isContSection_p1ciSec (a₂ := a₂) hT himg hN.cont hc2
  have heta : ntocEta C (p1cfiV C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α x) =
      p1ciSec a₁ a₂ T := by
    refine p1ci_eta_eq hcs ?_
    rw [hcoe]
    exact p1ciSec_isRep hr1 hr2
  refine ⟨v₁, v₂, hcoe, hK1, hK2, heta, fun y => ?_⟩
  rw [heta]
  exact p1ci_gl ha₁Λ ha₂Λ himg hg1 hg2 y

end Pt

end GWMemoir
