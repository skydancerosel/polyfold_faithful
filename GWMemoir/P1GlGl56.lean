import GWMemoir.P1GlGl55

/-!
# The corner charts at glued points into a model at a smooth centre: the ambient map, the
margin and the vector at a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 5.7 (pp. 164–169), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1GlGl55`.

At a smooth centre `u` with the atlas `As` read at `u` (`p1g14C`), a point `v` of the model and
parameters `α(v) = (a₁, a₂)` (as `GWMemoir.P1GlGl43` for `D₁₂₃` and `GWMemoir.P1CSmInv13`,
`GWMemoir.P1CSmInv14` for the identity centre):

* the input `X(v) = (enc(α(v), 0), U(α(v)) v, 0, 0)` (`p1g43Xm`); the vector
  `v(v) = Far(F(X)) + Nk₁(a₁) SB_Z(X) + Nk₂(a₂) S(a₁) SB_W(X)` of `E_c` (`p1g56V`) and the ambient
  map `v ↦ ((a₁, a₂), v(v))` (`p1g56Fm`); **`isScSmooth_p1g56Fm`**;
* the margin `p1g56Mg` of the target map `T'_v = p1g55Tg`; **`p1g56_margin`**: at least `2m`
  near `v₀` if positive at `v₀`;
* **`p1g56_pt`**: under the margin, `ρ = 1` and `ex(u(Θ_C⁻¹ eⱼ), ξ_v(Θ_C⁻¹ eⱼ)) = M_c(eⱼ)`,
  `j = 0, 1`, the vector `v(v)` is `Tr₁ v₁ + Tr₂ v₂` with `v₁`, `v₂` in the splicing cores over
  `a₁`, `a₂`, and its glued map of type `11` is `T'_v ∘ S_{a₁}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The ambient map -/

section Amb

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (gF gZ gW : P1nsCoef As 10)
  (U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ₁ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA1 C) C.δ C.h0 C.hmono))
  (Γ₂ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA2 C) C.δ C.h0 C.hmono))
  (Sw : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1nsCst E2 As) δs h0s hmonos))

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W
set_option quotPrecheck false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The vector `v(v)` of `E_c`.** -/
def p1g56V (α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0) (v : EW 0) : (ntEuSc C) 0 :=
  p1ciFar C hσ h1 hAs δs h0s hmonos 0
      (p1nsF hAs GB δs h0s hmonos gF (p1g43Xm δs h0s hmonos hu hDu U α v)) +
    p1ciNk1 C As Γ₁ (α v).1 0
      (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v)) +
    p1ciNk2 C As Γ₂ (α v).2 0
      (Sw (α v).1 0 (p1nsSB GB δs h0s hmonos gW 0 (p1g43Xm δs h0s hmonos hu hDu U α v)))

/-- **The ambient map** `v ↦ ((a₁, a₂), v(v))`, `α(v) = (a₁, a₂)`. -/
def p1g56Fm (α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0) (v : EW 0) : DC 0 :=
  (α v, p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α v)

variable {B₁ B₂ BS : Set ℂ} {Bu : Set (ℂ × ℂ)}

include hσ in
/-- **The ambient map is sc-smooth** on an open set on which `α` is sc-smooth with values in the
parameter sets of the four families. -/
theorem isScSmooth_p1g56Fm {α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0} {O : Set (EW 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hB₁ : IsOpen B₁) (hαB₁ : MapsTo (fun x => (α x).1) O B₁)
    (hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁)
    (hΓ₁f : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA1 C) C.δ C.h0 C.hmono) B₁ Γ₁)
    (hB₂ : IsOpen B₂) (hαB₂ : MapsTo (fun x => (α x).2) O B₂)
    (hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂)
    (hΓ₂f : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1ciA2 C) C.δ C.h0 C.hmono) B₂ Γ₂)
    (hBS : IsOpen BS) (hαBS : MapsTo (fun x => (α x).1) O BS)
    (hSw : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1nsCst E2 As) δs h0s hmonos) BS Sw) :
    IsScSmooth (E := EW) (F := DC) O
      (p1g56Fm C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α) := by
  have hOd : IsScDomain EW O := p1nfi_isScDomain hO
  have hX := isScSmooth_p1g43Xm δs h0s hmonos hu hDu U hO hα hBu hαBu hU
  have hUniv : IsScDomain (p1nsX 10 As δs h0s hmonos) univ := isScDomain_univ _
  have hFar : IsScSmooth (E := EW) (F := ntEuSc C) O fun x =>
      p1ciFar C hσ h1 hAs δs h0s hmonos 0
        (p1nsF hAs GB δs h0s hmonos gF (p1g43Xm δs h0s hmonos hu hDu U α x)) := by
    have h2 := IsScSmooth.comp hOd hUniv (p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ)
      hX (mapsTo_univ _ _)
    exact IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1ciFar C hσ h1 hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)) h2
      (mapsTo_univ _ _)
  have hSBZ : IsScSmooth (E := EW) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) hX
      (mapsTo_univ _ _)
  have hSBW : IsScSmooth (E := EW) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gW 0 (p1g43Xm δs h0s hmonos hu hDu U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gW isOpen_univ) hX
      (mapsTo_univ _ _)
  have hα1 : IsScSmooth (E := EW) (F := ScBanach.const ℂ) O fun x => (α x).1 :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.fst ℝ ℂ ℂ)).isScSmooth (isScDomain_univ _)) hα
      (mapsTo_univ _ _)
  have hNk1f : IsScSmooth (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B₁)
      (famMap (p1ciNk1 C As Γ₁)) := fun n =>
    (isScFam_p1ciNk1 C hσ As hB₁ hΓ₁ hΓ₁f n).isSck hB₁
  have hNk1 := IsScSmooth.comp hOd (isScDomain_famDom hB₁) hNk1f (hα1.scPair hOd hSBZ)
    (fun x hx => hαB₁ hx)
  set N2 : ℂ × ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C) :=
    fun q => (p1ciNk2 C As Γ₂ q.2).comp (Sw q.1) with hN2
  have hN2f : ∀ n, IsScFam n (ℂ × ℂ) (blocks (p1nsCst E2 As) δs h0s hmonos) (ntEuSc C)
      (BS ×ˢ B₂) N2 := fun n =>
    IsScFam.comp (hBS.prod hB₂)
      ((isScFam_p1ciNk2 C hσ As hB₂ hΓ₂ hΓ₂f n).comp_clm (ContinuousLinearMap.snd ℝ ℂ ℂ)
        fun _ hq => hq.2)
      ((hSw n).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ) fun _ hq => hq.1)
  have hNk2f : IsScSmooth (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) (BS ×ˢ B₂))
      (famMap N2) := fun n => (hN2f n).isSck (hBS.prod hB₂)
  have hNk2 := IsScSmooth.comp hOd (isScDomain_famDom (hBS.prod hB₂)) hNk2f (hα.scPair hOd hSBW)
    (fun x hx => ⟨hαBS hx, hαB₂ hx⟩)
  have hNk2' : IsScSmooth (E := EW) (F := ntEuSc C) O fun x =>
      p1ciNk2 C As Γ₂ (α x).2 0
        (Sw (α x).1 0 (p1nsSB GB δs h0s hmonos gW 0 (p1g43Xm δs h0s hmonos hu hDu U α x))) :=
    hNk2.congr hOd fun x _ => rfl
  exact hα.scPair hOd ((hFar.add hOd hNk1).add hOd hNk2')

end Amb

/-! ## 2. The margin -/

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (hDu : DiscsInChartsAt uC As) (τ : Equiv.Perm (Fin 3)) (c : p1Conf3)

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W

/-- **The margin** `1 + ⟪c(y), T'_v(y)⟫` at the point `v`, parameters `α(v)`. -/
def p1g56Mg (α : EW 0 → ℂ × ℂ) (v : EW 0) (y : S2) : ℝ :=
  1 + inner ℝ (p1lCen (y : E3))
    ((p1g55Tg τ c uC (α v).1 (α v).2 (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v) y : S2) : E3)

/-- **The margin is jointly continuous at `v₀`** for `α` continuous at `v₀` with values in
`t4kΛ²` near `v₀`. -/
theorem p1g56_continuousAt_mg {α : EW 0 → ℂ × ℂ} {v₀ : EW 0} (hα : ContinuousAt α v₀)
    (hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1cvΛ) (y₀ : S2) :
    ContinuousAt (fun p : EW 0 × S2 => p1g56Mg δs h0s hmonos hu hDu τ c α p.1 p.2) (v₀, y₀) := by
  have hΛ : α v₀ ∈ p1cvΛ := hαΛ.self_of_nhds
  have hpr : ContinuousAt (fun p : EW 0 × S2 => (((α p.1).1, (α p.1).2, p.2) : ℂ × ℂ × S2))
      (v₀, y₀) :=
    ((continuous_fst.continuousAt.comp (hα.comp continuousAt_fst))).prodMk
      ((continuous_snd.continuousAt.comp (hα.comp continuousAt_fst)).prodMk continuousAt_snd)
  have hth : ContinuousAt (fun p : EW 0 × S2 => p1csThif τ ((α p.1).1, (α p.1).2, p.2))
      (v₀, y₀) :=
    ContinuousAt.comp (g := p1csThif τ) (x := (v₀, y₀))
      (contMDiffAt_p1csThif τ hΛ.1 hΛ.2 y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : EW 0 × S2 => p1csThi τ (α p.1).1 (α p.1).2 p.2) (v₀, y₀) := by
    refine hth.congr ?_
    filter_upwards [(continuousAt_fst (p := (v₀, y₀))).eventually hαΛ] with p hp
    exact (p1csThi_eq_f τ hp.1 _ p.2).symm
  have hex : ContinuousAt (fun p : EW 0 × S2 =>
      (ncM_localAddition.ex ⟨uC (p1csThi τ (α p.1).1 (α p.1).2 p.2),
        p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1 (p1csThi τ (α p.1).1 (α p.1).2 p.2)⟩ : S2))
      (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀))
      (g := fun q : EW 0 × S2 => (ncM_localAddition.ex
        ⟨uC q.2, p1g20Sec (p1g14C hu As hDu δs h0s hmonos) q.1 q.2⟩ : S2))
      (f := fun p : EW 0 × S2 => (p.1, p1csThi τ (α p.1).1 (α p.1).2 p.2))
      (p1g30_continuous_ex₂ (C := p1g14C hu As hDu δs h0s hmonos)).continuousAt
      (continuousAt_fst.prodMk hth')
  have hT : ContinuousAt (fun p : EW 0 × S2 =>
      p1g55Tg τ c uC (α p.1).1 (α p.1).2 (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1) p.2)
      (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hex
  have hcen : ContinuousAt (fun p : EW 0 × S2 => p1lCen ((p.2 : S2) : E3)) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := p1lCen)
      (f := fun p : EW 0 × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : EW 0 × S2 => ((p1g55Tg τ c uC (α p.1).1 (α p.1).2
      (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1) p.2 : S2) : E3)) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1g56Mg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `v₀`**, uniformly in `y`, if it is positive at `v₀`. -/
theorem p1g56_margin {α : EW 0 → ℂ × ℂ} {v₀ : EW 0} (hα : ContinuousAt α v₀)
    (hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1cvΛ)
    (hpos : ∀ y, 0 < p1g56Mg δs h0s hmonos hu hDu τ c α v₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∃ N : Set (EW 0), IsOpen N ∧ v₀ ∈ N ∧
      ∀ v ∈ N, ∀ y, 2 * m ≤ p1g56Mg δs h0s hmonos hu hDu τ c α v y := by
  have hc0 : Continuous fun y => p1g56Mg δs h0s hmonos hu hDu τ c α v₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1g56_continuousAt_mg δs h0s hmonos hu hDu τ c hα hαΛ y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1g56Mg δs h0s hmonos hu hDu τ c α v₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1g56Mg δs h0s hmonos hu hDu τ c α v y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1g56_continuousAt_mg δs h0s hmonos hu hDu τ c hα hαΛ y
    refine h.eventually (lt_mem_nhds ?_)
    have := hy₁ (mem_univ y)
    change m₀ ≤ _ at this
    linarith
  obtain ⟨N, hNs, hNo, hv₀N⟩ := mem_nhds_iff.1 hev
  refine ⟨m₀ / 4, by positivity, N, hNo, hv₀N, fun v hv y => ?_⟩
  have := hNs hv y (mem_univ y)
  linarith

end Margin

/-! ## 3. The vector at a point -/

section Pt

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (τ : Equiv.Perm (Fin 3)) (c : p1Conf3)
  {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g55LamU)
  {m : ℝ} (hm : 0 < m)
  (U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ₁ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA1 C) C.δ C.h0 C.hmono))
  (Γ₂ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1ciA2 C) C.δ C.h0 C.hmono))
  (Sw : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1nsCst E2 As) δs h0s hmonos))

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W
set_option quotPrecheck false in
local notation "gF" => p1g55Coef τ c hu As hρ hρs hm (p1g55Fv τ c uC) fun _ => p1g55Fv_smooth hu
set_option quotPrecheck false in
local notation "gZ" => p1g55Coef τ c hu As hρ hρs hm (p1g55Zv τ c uC) fun _ => p1g55Zv_smooth hu
set_option quotPrecheck false in
local notation "gW" => p1g55Coef τ c hu As hρ hρs hm (p1g55Wv τ c uC) fun _ => p1g55Wv_smooth hu

/-- The hypotheses on the family `U` (the conclusion of `p1g55_exists_xiFam`). -/
def P1g56XiRep (Bu : Set (ℂ × ℂ)) : Prop :=
  ∀ w ∈ Bu, ∀ (ξ : Section E2 sphere3) (v : (blocks (reAtlasD uC As hDu) δs h0s hmonos) 0),
    IsRep (A := reAtlasD uC As hDu) ξ v →
      IsRep (A := p1nsCst E3 As) (p1g55V τ uC w.1 w.2 ξ) (U w 0 v)

include hu in
/-- **The target map is continuous.** -/
lemma p1g56_continuous_Tg {a₁ a₂ : ℂ} {ξ : Section E2 sphere3}
    (hc : IsContSection (X := sphere3) uC ξ) : Continuous (p1g55Tg τ c uC a₁ a₂ ξ) :=
  (contMDiff_p1MobInv_left c).continuous.comp
    ((p1g10_continuous_ex hu.continuous hc).comp (continuous_p1csThi τ a₁ a₂))

/-- `T'(eⱼ) = eⱼ` if `ex(u(Θ_C⁻¹ eⱼ), ξ(Θ_C⁻¹ eⱼ)) = M_c(eⱼ)`. -/
lemma p1g56Tg_pt {a₁ a₂ : ℂ} {ξ : Section E2 sphere3} (j : Fin 3)
    (h : ncM_localAddition.ex ⟨uC (p1csThi τ a₁ a₂ (pt j)), ξ (p1csThi τ a₁ a₂ (pt j))⟩ =
      p1Mob c (pt j)) :
    p1g55Tg τ c uC a₁ a₂ ξ (pt j) = pt j := by
  rw [p1g55Tg, h, p1MobInv_p1Mob]

/-- **The vector `v(v)` at a point satisfying the hypotheses of the inverse**: it is
`Tr₁ v₁ + Tr₂ v₂` with `v₁`, `v₂` in the splicing cores over `a₁`, `a₂`, its section is
`p1ciSec a₁ a₂ T'` and its glued map of type `11` is `T' ∘ S_{a₁}`. -/
theorem p1g56_pt {B₁ B₂ BS : Set ℂ} {Bu : Set (ℂ × ℂ)}
    (hΓ₁ : P1nfiNeckRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono As B₁ Γ₁)
    (hΓ₂ : P1ciNeckRep2 C As B₂ Γ₂) (hSr : P1cfiSRep δs h0s hmonos Sw BS)
    (hUr : P1g56XiRep δs h0s hmonos hDu τ U Bu)
    {α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0} {v : EW 0} {a₁ a₂ : ℂ} (hq : α v = (a₁, a₂))
    (haΛ : (a₁, a₂) ∈ p1cvΛ) (ha₁B : a₁ ∈ B₁) (ha₂B : a₂ ∈ B₂) (haS : a₁ ∈ BS)
    (haU : (a₁, a₂) ∈ Bu) (hρ1 : ρ ((a₁, a₂), 0) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ p1g56Mg δs h0s hmonos hu hDu τ c α v y)
    (hT0 : ncM_localAddition.ex ⟨uC (p1csThi τ a₁ a₂ (pt 0)),
      p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v (p1csThi τ a₁ a₂ (pt 0))⟩ = p1Mob c (pt 0))
    (hT1 : ncM_localAddition.ex ⟨uC (p1csThi τ a₁ a₂ (pt 1)),
      p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v (p1csThi τ a₁ a₂ (pt 1))⟩ = p1Mob c (pt 1)) :
    ∃ (v₁ : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0) (v₂ : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0),
      (p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α v).1 =
          p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂ ∧
        SaK (p1csA1 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₁ v₁ ∧
        SaK (p1csA2 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₂ v₂ ∧
        ∀ y, p1cgGl11 (ntExp ntCentre3 p1NLoc
            (ntocEta C (p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α v)))
            stdCutoff a₁ a₂ y =
          p1g55Tg τ c uC a₁ a₂ (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v)
            (p1tsS a₁ y) := by
  set ξ := p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v with hξ_def
  set T := p1g55Tg τ c uC a₁ a₂ ξ with hT_def
  set X := p1g43Xm δs h0s hmonos hu hDu U α v with hX_def
  have ha₁Λ : a₁ ∈ t4kΛ := haΛ.1
  have ha₂Λ : a₂ ∈ t4kΛ := haΛ.2
  obtain ⟨hξc, hξr⟩ := p1g20Sec_spec (p1g14C hu As hDu δs h0s hmonos) v
  have hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), 0) := by
    change p1tsEnc (α v, 0) = _
    rw [hq]
  have hX1 : IsRep (A := p1nsCst E3 As) (p1g55V τ uC a₁ a₂ ξ) X.2.1 := by
    have h := hUr (a₁, a₂) haU ξ _ hξr
    change IsRep (A := p1nsCst E3 As) _ (U (α v) 0 v.1)
    rwa [hq]
  have hmar' : ∀ y : S2,
      2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g55Tg τ c uC a₁ a₂ ξ y : S2) : E3) := by
    intro y
    have := hmar y
    unfold p1g56Mg at this
    rwa [hq] at this
  have hT : Continuous T := p1g56_continuous_Tg hu τ c hξc
  have himg : ∀ y, T y ∈ p1NLocImg y := fun y h => by
    have := hmar' y
    change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0 at h
    rw [hT_def] at h
    linarith
  -- the far field
  have hvF : IsRep (A := As) (p1neFarT T) (p1nsSB GB δs h0s hmonos gF 0 X) :=
    p1g55_far_isRep τ c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hFc : IsContSection (X := sphere3) ncMU (p1neFarT T) := fun y₀ =>
    p1ne_contAt_far hT.continuousAt (himg y₀)
  have hmemF : p1nsSB GB δs h0s hmonos gF 0 X ∈ sectionSpace As δs h0s hmonos :=
    p1nfi_mem_secSpaceT As hFc hvF
  have hFx : (p1nsF hAs GB δs h0s hmonos gF X).1 = p1nsSB GB δs h0s hmonos gF 0 X :=
    p1nsF_coe_of_mem hAs GB δs h0s hmonos gF hmemF
  have hT0' : T (pt 0) = pt 0 := p1g56Tg_pt τ c 0 hT0
  have hT1' : T (pt 1) = pt 1 := p1g56Tg_pt τ c 1 hT1
  have hsec : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) = p1neFarT T :=
    p1H0Sec_eq hAs δs h0s hmonos hFc (by rw [hFx]; exact hvF)
  have hF0 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 0) = 0 := by
    rw [hsec, p1neFarT, hT0', p1NLocInv_self, smul_zero]
  have hF1 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 1) = 0 := by
    rw [hsec, p1neFarT, hT1', p1NLocInv_self, smul_zero]
  -- the first neck
  have hZr : IsRep (A := p1nsCst E2 As) (p1neZtT a₁ T) (p1nsSB GB δs h0s hmonos gZ 0 X) :=
    p1g55_neck_isRep τ c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hZc : Continuous (p1neZtT a₁ T) := continuous_p1neZtT ha₁Λ.1 hT himg
  have hN1 := hΓ₁ a₁ ha₁B _ _ hZr hZc
  have hN : P1neNeck (p1csA1_isStdNeck C) C.δ C.h0 C.hmono a₁ T
      (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) :=
    p1neNeck_of_fam _ _ _ _ hN1
  -- the second neck
  have hWr : IsRep (A := p1nsCst E2 As) (p1cvWT a₁ T) (p1nsSB GB δs h0s hmonos gW 0 X) :=
    p1g55_w_isRep τ c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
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
  have hcoe : (p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α v).1 =
      p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂ := by
    have e1 : (p1ciNk1 C As Γ₁ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 =
        p1ciTr1 C 0 (Γ₁ a₁ 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) := by
      rw [hq]; exact p1ciNk1_coe C hσ As hΓ₁ ha₁B hZc hZr
    have e2 : (p1ciNk2 C As Γ₂ (α v).2 0
        (Sw (α v).1 0 (p1nsSB GB δs h0s hmonos gW 0 X))).1 = p1ciTr2 C 0 v₂ := by
      rw [hq]; exact p1ciNk2_coe C hσ As hΓ₂ ha₂B hZ2c hWS
    change (p1ciFar C hσ h1 hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos gF X)).1 +
      (p1ciNk1 C As Γ₁ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 +
      (p1ciNk2 C As Γ₂ (α v).2 0 (Sw (α v).1 0 (p1nsSB GB δs h0s hmonos gW 0 X))).1 = _
    rw [p1ciFar_coe C hσ h1 hAs δs h0s hmonos hF0 hF1, hFx, e1, e2, hv₁, p1neVec, map_add]
    rfl
  have hg1 : nodeSec_G stdCutoff a₁ (p1ciZ1 a₁ T) = p1neZtT a₁ T := hN.glue
  have hcs := isContSection_p1ciSec (a₂ := a₂) hT himg hN.cont hc2
  have heta : ntocEta C (p1g56V C hσ h1 hAs δs h0s hmonos GB hu hDu gF gZ gW U Γ₁ Γ₂ Sw α v) =
      p1ciSec a₁ a₂ T := by
    refine p1ci_eta_eq hcs ?_
    rw [hcoe]
    exact p1ciSec_isRep hr1 hr2
  refine ⟨v₁, v₂, hcoe, hK1, hK2, fun y => ?_⟩
  rw [heta]
  exact p1ci_gl ha₁Λ ha₂Λ himg hg1 hg2 y

end Pt

end GWMemoir
