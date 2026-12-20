import GWMemoir.P1GlGl31

/-!
# The one-node chart into the model at a smooth centre: the margin and the vector at a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl31`.

* `p1g32Mg`: the margin `1 + ⟪c(y), T'_v(y)⟫` of the target map
  `T'_v = M_c⁻¹ ex(u ∘ Θ_{α(v)}⁻¹, ξ_v ∘ Θ_{α(v)}⁻¹)` (`p1g28Tg`);
  **`p1g32_continuousAt_mg`**: jointly continuous in `(v, y)` where `α` is continuous with values
  in `{0 < |a| < 1/2}`; **`p1g32_margin`**: at least `2m` near `v₀` if positive at `v₀`;
* **`p1g32_pt`**: at a point `v` with `ρ(α(v), 0) = 1`, the margin `≥ 2m` and
  `ex(u(y*), ξ_v(y*)) = M_c(e₁)` at `y* = y*(α(v))`, the vector `v(v)` of `GWMemoir.P1GlGl31` is
  the point of `E_{u₀}` built from the far and the neck fields of `T'_v`, whose glued map is
  `T'_v` (as `p1nfi_pt` at the identity centre).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (hDu : DiscsInChartsAt uC As) (s : Fin 3) (c : p1Conf3)

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W

/-- **The margin** `1 + ⟪c(y), T'_v(y)⟫` at the point `v`, gluing parameter `α(v)`. -/
def p1g32Mg (α : EW 0 → ℂ) (v : EW 0) (y : S2) : ℝ :=
  1 + inner ℝ (p1lCen (y : E3))
    ((p1g28Tg s c uC (α v) (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v) y : S2) : E3)

/-- **The margin is jointly continuous at `v₀`** for `α` continuous at `v₀` with values in `Λ`
near `v₀`. -/
theorem p1g32_continuousAt_mg {α : EW 0 → ℂ} {v₀ : EW 0} (hα : ContinuousAt α v₀)
    (hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ t4kΛ) (y₀ : S2) :
    ContinuousAt (fun p : EW 0 × S2 => p1g32Mg δs h0s hmonos hu hDu s c α p.1 p.2) (v₀, y₀) := by
  have hΛ : α v₀ ∈ t4kΛ := hαΛ.self_of_nhds
  have hpr : ContinuousAt (fun p : EW 0 × S2 => ((α p.1, p.2) : ℂ × S2)) (v₀, y₀) :=
    (hα.comp continuousAt_fst).prodMk continuousAt_snd
  have hth : ContinuousAt (fun p : EW 0 × S2 => p1nseThif s (α p.1, p.2)) (v₀, y₀) :=
    ContinuousAt.comp (g := p1nseThif s) (x := (v₀, y₀))
      (contMDiffAt_p1nseThif s hΛ y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : EW 0 × S2 => p1nseThi s (α p.1) p.2) (v₀, y₀) := by
    refine hth.congr ?_
    filter_upwards [(continuousAt_fst (p := (v₀, y₀))).eventually hαΛ] with p hp
    exact (p1nseThi_eq_f s hp p.2).symm
  have hex : ContinuousAt (fun p : EW 0 × S2 =>
      (ncM_localAddition.ex ⟨uC (p1nseThi s (α p.1) p.2),
        p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1 (p1nseThi s (α p.1) p.2)⟩ : S2))
      (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀))
      (g := fun q : EW 0 × S2 => (ncM_localAddition.ex
        ⟨uC q.2, p1g20Sec (p1g14C hu As hDu δs h0s hmonos) q.1 q.2⟩ : S2))
      (f := fun p : EW 0 × S2 => (p.1, p1nseThi s (α p.1) p.2))
      (p1g30_continuous_ex₂ (C := p1g14C hu As hDu δs h0s hmonos)).continuousAt
      (continuousAt_fst.prodMk hth')
  have hT : ContinuousAt (fun p : EW 0 × S2 =>
      p1g28Tg s c uC (α p.1) (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1) p.2) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hex
  have hcen : ContinuousAt (fun p : EW 0 × S2 => p1lCen ((p.2 : S2) : E3)) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := p1lCen)
      (f := fun p : EW 0 × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : EW 0 × S2 => ((p1g28Tg s c uC (α p.1)
      (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1) p.2 : S2) : E3)) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1g32Mg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `v₀`**, uniformly in `y`, if it is positive at `v₀`. -/
theorem p1g32_margin {α : EW 0 → ℂ} {v₀ : EW 0} (hα : ContinuousAt α v₀)
    (hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ t4kΛ)
    (hpos : ∀ y, 0 < p1g32Mg δs h0s hmonos hu hDu s c α v₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∃ N : Set (EW 0), IsOpen N ∧ v₀ ∈ N ∧
      ∀ v ∈ N, ∀ y, 2 * m ≤ p1g32Mg δs h0s hmonos hu hDu s c α v y := by
  have hc0 : Continuous fun y => p1g32Mg δs h0s hmonos hu hDu s c α v₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1g32_continuousAt_mg δs h0s hmonos hu hDu s c hα hαΛ y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1g32Mg δs h0s hmonos hu hDu s c α v₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1g32Mg δs h0s hmonos hu hDu s c α v y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1g32_continuousAt_mg δs h0s hmonos hu hDu s c hα hαΛ y
    refine h.eventually (lt_mem_nhds ?_)
    have := hy₁ (mem_univ y)
    change m₀ ≤ _ at this
    linarith
  obtain ⟨N, hNs, hNo, hv₀N⟩ := mem_nhds_iff.1 hev
  refine ⟨m₀ / 4, by positivity, N, hNo, hv₀N, fun v hv y => ?_⟩
  have := hNs hv y (mem_univ y)
  linarith

end Margin

section Pt

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (s : Fin 3) (c : p1Conf3)
  {ρ : ℂ × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g28LamU)
  {m : ℝ} (hm : 0 < m)
  (U : ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono))

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W
set_option quotPrecheck false in
local notation "gF" => p1g28Coef s c hu As hρ hρs hm (p1g28Fv s c uC) fun _ => p1g28Fv_smooth hu
set_option quotPrecheck false in
local notation "gZ" => p1g28Coef s c hu As hρ hρs hm (p1g28Zv s c uC) fun _ => p1g28Zv_smooth hu

/-- The hypotheses on the family `U` (the conclusion of `p1g29_exists_xiFam`). -/
def P1g32XiRep (Bu : Set ℂ) : Prop :=
  ∀ a ∈ Bu, ∀ (ξ : Section E2 sphere3) (v : (blocks (reAtlasD uC As hDu) δs h0s hmonos) 0),
    IsRep (A := reAtlasD uC As hDu) ξ v → IsRep (A := p1nsCst E3 As) (p1g28V s uC a ξ) (U a 0 v)

include hu in
/-- **The target map is continuous.** -/
lemma p1g32_continuous_Tg {a : ℂ} {ξ : Section E2 sphere3}
    (hc : IsContSection (X := sphere3) uC ξ) : Continuous (p1g28Tg s c uC a ξ) :=
  (contMDiff_p1MobInv_left c).continuous.comp
    ((p1g10_continuous_ex hu.continuous hc).comp (p1nseThi s a).continuous)

/-- **The vector `v(v)` at a point satisfying the hypotheses of the inverse.** -/
theorem p1g32_pt {B Bu : Set ℂ} (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ)
    (hUr : P1g32XiRep δs h0s hmonos hDu s U Bu) (hBΛ : ∀ a ∈ B, a ∈ t4kΛ)
    {α : EW 0 → (ScBanach.const ℂ) 0} {v : EW 0} (haB : α v ∈ B) (haU : α v ∈ Bu)
    (hρ1 : ρ (α v, 0) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ p1g32Mg δs h0s hmonos hu hDu s c α v y)
    (hT1 : ncM_localAddition.ex ⟨uC (p1nsiYs s (α v)),
      p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v (p1nsiYs s (α v))⟩ = p1Mob c (pt 1)) :
    ∃ hv : p1neVec hA δ h0 hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1g31Xm δs h0s hmonos hu hDu U α v))
        (Γ (α v) 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U α v))) ∈
        p1NEu hA δ h0 hmono,
      p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v = p1neEu hD hv ∧
      P1neNeck hA δ h0 hmono (α v)
        (p1g28Tg s c uC (α v) (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v))
        (Γ (α v) 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U α v))) ∧
      IsRep (A := As)
        (p1neFarT (p1g28Tg s c uC (α v) (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v)))
        (p1nsSB GB δs h0s hmonos gF 0 (p1g31Xm δs h0s hmonos hu hDu U α v)) ∧
      Continuous (p1g28Tg s c uC (α v) (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v)) ∧
      (∀ y, p1g28Tg s c uC (α v) (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v) y ∈
        p1NLocImg y) := by
  set a := α v with ha_def
  set ξ := p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v with hξ_def
  set T := p1g28Tg s c uC a ξ with hT_def
  set X := p1g31Xm δs h0s hmonos hu hDu U α v with hX_def
  have haΛ : a ∈ t4kΛ := hBΛ a haB
  obtain ⟨hξc, hξr⟩ := p1g20Sec_spec (p1g14C hu As hDu δs h0s hmonos) v
  have hXl : (X.1 : Fin 8 → ℝ) = p1neEnc (a, 0) := rfl
  have hX1 : IsRep (A := p1nsCst E3 As) (p1g28V s uC a ξ) X.2.1 := hUr a haU ξ _ hξr
  have hmar' : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g28Tg s c uC a ξ y : S2) : E3) :=
    hmar
  have hT : Continuous T := p1g32_continuous_Tg hu s c hξc
  have himg : ∀ y, T y ∈ p1NLocImg y := fun y h => by
    have := hmar' y
    change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0 at h
    rw [hT_def] at h
    linarith
  -- the far field
  have hvF : IsRep (A := As) (p1neFarT T) (p1nsSB GB δs h0s hmonos gF 0 X) :=
    p1g28_far_isRep s c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hFc : IsContSection (X := sphere3) ncMU (p1neFarT T) := fun y₀ =>
    p1ne_contAt_far hT.continuousAt (himg y₀)
  have hmemF : p1nsSB GB δs h0s hmonos gF 0 X ∈ sectionSpace As δs h0s hmonos :=
    p1nfi_mem_secSpaceT As hFc hvF
  have hFx : (p1nsF hAs GB δs h0s hmonos gF X).1 = p1nsSB GB δs h0s hmonos gF 0 X :=
    p1nsF_coe_of_mem hAs GB δs h0s hmonos gF hmemF
  have hT1' : T (pt 1) = pt 1 := by
    rw [hT_def]
    conv_lhs => rw [← p1nsTh_Ys s haΛ]
    rw [p1g28Tg_Th, hT1, p1MobInv_p1Mob]
  have hsec : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) = p1neFarT T :=
    p1H0Sec_eq hAs δs h0s hmonos hFc (by rw [hFx]; exact hvF)
  have hF1 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 1) = 0 := by
    rw [hsec, p1neFarT, hT1', p1NLocInv_self, smul_zero]
  -- the neck field
  have hZr : IsRep (A := p1nsCst E2 As) (p1neZtT a T) (p1nsSB GB δs h0s hmonos gZ 0 X) :=
    p1g28_neck_isRep s c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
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
