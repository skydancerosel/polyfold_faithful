import GWMemoir.P1NSmInv23

/-!
# The inverse chart map `Ψ_sm → N_s`: the ambient map at a chart point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

At a chart point `x = (w, ξ)` with gluing parameter `a = α(x)` in the parameter sets of the two
families, `ρ(a, w) = 1`, the margin `2m ≤ 1 + ⟨c(y), T'(y)⟩` and the marked point condition
`M_{p(w)} ex_id(ξ)(y*(a)) = M_c(e₁)`, the vector `v(x)` of `p1nfiV` is the vector `p1neVec` of
`GWMemoir.P1NSmInv18` for the target map `T = T'_x` (**`p1nfi_pt`**): the far part represents
the far field of `T`, the neck part satisfies `P1neNeck`, and `v(x) = p1neEu hD hv`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Pt

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  (s : Fin 3) (c p₀ : p1Conf3)
  {ρ : ℂ × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1neLamU p₀)
  {m : ℝ} (hm : 0 < m)
  (U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono))

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "gF" => p1neCoef s c p₀ As hρ hρs hm (p1neFv s c p₀) fun _ => p1neFv_smooth
set_option quotPrecheck false in
local notation "gZ" => p1neCoef s c p₀ As hρ hρs hm (p1neZv s c p₀) fun _ => p1neZv_smooth

/-- The hypotheses on the family `U` (the conclusion of `p1nse_exists_xiFam`). -/
def P1nfiXiRep (Bu : Set ℂ) : Prop :=
  ∀ a ∈ Bu, ∀ (ξ : Section E2 sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ v →
    IsRep (A := p1nsCst E3 As) (fun y => incD (p1nseThi s a y) (ξ (p1nseThi s a y))) (U a 0 v)

/-- `ex_id(ξ_x)` is continuous. -/
lemma p1nfi_continuous_exx (x : (s2SecSc hAs δs h0s hmonos) 0) :
    Continuous (p1SmEx (p1H0Sec hAs δs h0s hmonos x)) :=
  (p1nfi_continuous_ex hAs δs h0s hmonos).comp (continuous_const.prodMk continuous_id)

/-- **The vector `v(x)` at a chart point satisfying the hypotheses of the inverse.** -/
theorem p1nfi_pt {B Bu : Set ℂ} (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ)
    (hUr : P1nfiXiRep δs h0s hmonos s U Bu) (hBΛ : ∀ a ∈ B, a ∈ t4kΛ)
    {α : EX 0 → (ScBanach.const ℂ) 0} {x : EX 0} (haB : α x ∈ B) (haU : α x ∈ Bu)
    (hρ1 : ρ (α x, x.1) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ p1nfiMg hAs δs h0s hmonos s c p₀ α x y)
    (hT1 : p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1) (p1nsiYs s (α x))) =
      p1Mob c (pt 1)) :
    ∃ hv : p1neVec hA δ h0 hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1nfiXm hAs δs h0s hmonos U α x))
        (Γ (α x) 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1nfiXm hAs δs h0s hmonos U α x))) ∈
        p1NEu hA δ h0 hmono,
      p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x = p1neEu hD hv ∧
      P1neNeck hA δ h0 hmono (α x)
        (p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1))
        (Γ (α x) 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1nfiXm hAs δs h0s hmonos U α x))) ∧
      IsRep (A := As) (p1neFarT (p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)))
        (p1nsSB GB δs h0s hmonos gF 0 (p1nfiXm hAs δs h0s hmonos U α x)) ∧
      Continuous (p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)) ∧
      (∀ y, p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y ∈ p1NLocImg y) := by
  set a := α x with ha_def
  set w := x.1
  set ξ := p1H0Sec hAs δs h0s hmonos x.2.1 with hξ_def
  set T := p1neTg s c p₀ a w ξ with hT_def
  set X := p1nfiXm hAs δs h0s hmonos U α x with hX_def
  have haΛ : a ∈ t4kΛ := hBΛ a haB
  obtain ⟨hξc, hξr⟩ := p1H0Sec_spec hAs δs h0s hmonos x.2.1
  have hXl : (X.1 : Fin 8 → ℝ) = p1neEnc (a, w) := rfl
  have hX1 : IsRep (A := p1nsCst E3 As) (p1neV s a ξ) X.2.1 := hUr a haU ξ _ hξr
  have hmar' : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1neTg s c p₀ a w ξ y : S2) : E3) :=
    hmar
  have hT : Continuous T :=
    continuous_p1neTg s c p₀ a w ξ (p1nfi_continuous_exx hAs δs h0s hmonos _)
  have himg : ∀ y, T y ∈ p1NLocImg y := fun y h => by
    have := hmar' y
    change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0 at h
    rw [hT_def] at h
    linarith
  -- the far field
  have hvF : IsRep (A := As) (p1neFarT T) (p1nsSB GB δs h0s hmonos gF 0 X) :=
    p1ne_far_isRep s c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hFc : IsContSection (X := sphere3) ncMU (p1neFarT T) := fun y₀ =>
    p1ne_contAt_far hT.continuousAt (himg y₀)
  have hmemF : p1nsSB GB δs h0s hmonos gF 0 X ∈ sectionSpace As δs h0s hmonos :=
    p1nfi_mem_secSpaceT As hFc hvF
  have hFx : (p1nsF hAs GB δs h0s hmonos gF X).1 = p1nsSB GB δs h0s hmonos gF 0 X :=
    p1nsF_coe_of_mem hAs GB δs h0s hmonos gF hmemF
  have hT1' : T (pt 1) = pt 1 := p1neTg_pt1 s c p₀ a w ξ haΛ hT1
  have hsec : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) = p1neFarT T :=
    p1H0Sec_eq hAs δs h0s hmonos hFc (by rw [hFx]; exact hvF)
  have hF1 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 1) = 0 := by
    rw [hsec, p1neFarT, hT1', p1NLocInv_self, smul_zero]
  -- the neck field
  have hZr : IsRep (A := p1nsCst E2 As) (p1neZtT a T) (p1nsSB GB δs h0s hmonos gZ 0 X) :=
    p1ne_neck_isRep s c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hZc : Continuous (p1neZtT a T) := continuous_p1neZtT haΛ.1 hT himg
  have hN : P1neNeck hA δ h0 hmono a T (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) :=
    p1neNeck_of_fam hA δ h0 hmono (hΓ a haB _ _ hZr hZc)
  have hv := p1ne_mem_Eu h1 hT himg hT1' hvF hN
  refine ⟨hv, Subtype.ext ?_, hN, hvF, hT, himg⟩
  change (p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0
      (p1nsF hAs GB δs h0s hmonos gF X)).1 +
    (p1nfiNk hA δ h0 hmono hD As Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 = _
  rw [p1nfiFar_coe hA δ h0 hmono hD hAs δs h0s hmonos h1 hF1, hFx,
    p1nfiNk_coe hA δ h0 hmono hD As hΓ haB hZc hZr]
  rfl

end Pt

end GWMemoir
