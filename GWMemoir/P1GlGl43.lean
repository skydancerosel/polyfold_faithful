import GWMemoir.P1GlGl42

/-!
# The chart of `D₁₂₃` into the model at a smooth centre: the ambient map and the margin

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 5.7 (pp. 164–169), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1GlGl42`.

At a smooth centre `u` with the atlas `As` read at `u` (`p1g14C`), a point `v` of the model and
parameters `α(v) = (a, κ)` (as in `GWMemoir.P1GlGl31`, `GWMemoir.P1GlGl32` for the one-node
charts and `GWMemoir.P1TSmInv9` for the identity centre):

* the input `X(v) = (enc(α(v), 0), U(α(v)) v, 0, 0)` (`p1g43Xm`), `U` the family of
  `p1g42_exists_xiFam`; the vector `v(v) = Far(F(X(v))) + Γ̃(a) SB(X(v))` of `E_c` (`p1g43V`)
  with the operators `p1tvFar`, `p1tvNk`; the ambient map `v ↦ ((κ - κ₀, a), v(v))`
  (`p1g43Fm`); **`isScSmooth_p1g43Fm`**;
* the margin `p1g43Mg` of the target map `T'_v = p1g42Tg`; **`p1g43_margin`**: at least `2m`
  near `v₀` if positive at `v₀`;
* **`p1g43_pt`**: under the margin, `ρ = 1` and `ex(u(Θ_T⁻¹ eⱼ), ξ_v(Θ_T⁻¹ eⱼ)) = M_c(eⱼ)`,
  `j = 0, 1`, the vector `v(v)` is the point `p1neVec` built from the far and neck fields of
  `T'_v`.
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

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (gF gZ : P1nsCoef As 10)
  (U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono))
  (κ₀ : ℂ)

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The input of the section builders** at the point `v` of the model. -/
def p1g43Xm (α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0) (v : EW 0) :
    (p1nsX 10 As δs h0s hmonos) 0 :=
  (p1tsEnc (α v, 0), U (α v) 0 v.1, 0, 0)

/-- **The vector `v(v)` of `E_c`.** -/
def p1g43V (α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0) (v : EW 0) : (ntEuSc C) 0 :=
  p1tvFar C hEc h1 hAs δs h0s hmonos 0
      (p1nsF hAs GB δs h0s hmonos gF (p1g43Xm δs h0s hmonos hu hDu U α v)) +
    p1tvNk C As Γ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))

/-- **The ambient map** `v ↦ ((κ - κ₀, a), v(v))`, `α(v) = (a, κ)`. -/
def p1g43Fm (α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0) (v : EW 0) : ET 0 :=
  (p1tfiPar κ₀ (α v), p1g43V C hEc h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v)

variable {B : Set ℂ} {Bu : Set (ℂ × ℂ)}

/-- **The input is sc-smooth.** -/
theorem isScSmooth_p1g43Xm {α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0} {O : Set (EW 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U) :
    IsScSmooth (E := EW) (F := p1nsX 10 As δs h0s hmonos) O
      (p1g43Xm δs h0s hmonos hu hDu U α) := by
  have hOd : IsScDomain EW O := p1nfi_isScDomain hO
  have he : IsScSmooth (E := EW) (F := ScBanach.const (Fin 10 → ℝ)) O
      (ScOperator.ofConst (p1tsEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (ℂ × ℂ) (E2 × E2 × E2))) 0 ∘ α) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst _).isScSmooth (isScDomain_univ _)) hα (mapsTo_univ _ _)
  have hNx : IsScSmooth (E := EW) (F := blocks (reAtlasD uC As hDu) δs h0s hmonos) O
      (p1g31In (p1g14C hu As hDu δs h0s hmonos) 0) :=
    ScOperator.isScSmooth _ hOd
  have hUf : IsScSmooth (famDom (blocks (reAtlasD uC As hDu) δs h0s hmonos) Bu) (famMap U) :=
    fun n => (hU n).isSck hBu
  have hUx := IsScSmooth.comp hOd (isScDomain_famDom hBu) hUf (hα.scPair hOd hNx)
    (fun x hx => hαBu hx)
  have hz : IsScSmooth (E := EW) (F := blocks (p1nsCst E3 As) δs h0s hmonos) O fun _ => 0 :=
    isScSmooth_const_of_mem_smooth hOd (zero_mem _)
  have hall := he.scPair hOd (hUx.scPair hOd (hz.scPair hOd hz))
  refine hall.congr hOd fun x _ => ?_
  rfl

include hEc in
/-- **The ambient map is sc-smooth** on an open set on which `α` is sc-smooth with values in the
parameter sets of the two families. -/
theorem isScSmooth_p1g43Fm {α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0} {O : Set (EW 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hB : IsOpen B) (hαB : MapsTo (fun x => (α x).1) O B)
    (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono) B Γ) :
    IsScSmooth (E := EW) (F := ET) O
      (p1g43Fm C hEc h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ κ₀ α) := by
  have hOd : IsScDomain EW O := p1nfi_isScDomain hO
  have hX := isScSmooth_p1g43Xm δs h0s hmonos hu hDu U hO hα hBu hαBu hU
  have hUniv : IsScDomain (p1nsX 10 As δs h0s hmonos) univ := isScDomain_univ _
  have hFar : IsScSmooth (E := EW) (F := ntEuSc C) O fun x =>
      p1tvFar C hEc h1 hAs δs h0s hmonos 0
        (p1nsF hAs GB δs h0s hmonos gF (p1g43Xm δs h0s hmonos hu hDu U α x)) := by
    have h2 := IsScSmooth.comp hOd hUniv (p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ)
      hX (mapsTo_univ _ _)
    exact IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1tvFar C hEc h1 hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)) h2
      (mapsTo_univ _ _)
  have hSB : IsScSmooth (E := EW) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) hX
      (mapsTo_univ _ _)
  have hα1 : IsScSmooth (E := EW) (F := ScBanach.const ℂ) O fun x => (α x).1 :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.fst ℝ ℂ ℂ)).isScSmooth (isScDomain_univ _)) hα
      (mapsTo_univ _ _)
  have hNkf : IsScSmooth (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B)
      (famMap (p1tvNk C As Γ)) := fun n =>
    (isScFam_p1tvNk C hEc As hB hΓ hΓf n).isSck hB
  have hNk := IsScSmooth.comp hOd (isScDomain_famDom hB) hNkf (hα1.scPair hOd hSB)
    (fun x hx => hαB hx)
  have hPar : IsScSmooth (E := ScBanach.const (ℂ × ℂ))
      (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) univ (p1tfiPar κ₀) := by
    refine isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _) ?_
    refine ContDiff.contDiffOn ?_
    exact (contDiff_snd.sub contDiff_const).prodMk (contDiff_pi.2 fun _ => contDiff_fst)
  have hPα : IsScSmooth (E := EW) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) O
      (p1tfiPar κ₀ ∘ α) :=
    IsScSmooth.comp hOd (isScDomain_univ _) hPar hα (mapsTo_univ _ _)
  exact hPα.scPair hOd (hFar.add hOd hNk)

end Amb

/-! ## 2. The margin -/

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (hDu : DiscsInChartsAt uC As) (l : ℂ) (c : p1Conf3)

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W

/-- **The margin** `1 + ⟪c(y), T'_v(y)⟫` at the point `v`, parameters `α(v)`. -/
def p1g43Mg (α : EW 0 → ℂ × ℂ) (v : EW 0) (y : S2) : ℝ :=
  1 + inner ℝ (p1lCen (y : E3))
    ((p1g42Tg l c uC (α v).1 (α v).2 (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v) y : S2) : E3)

/-- **The margin is jointly continuous at `v₀`** for `α` continuous at `v₀` with values in
`p1tvΛ λ` near `v₀`. -/
theorem p1g43_continuousAt_mg {α : EW 0 → ℂ × ℂ} {v₀ : EW 0} (hα : ContinuousAt α v₀)
    (hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1tvΛ l) (y₀ : S2) :
    ContinuousAt (fun p : EW 0 × S2 => p1g43Mg δs h0s hmonos hu hDu l c α p.1 p.2) (v₀, y₀) := by
  have hΛ : α v₀ ∈ p1tvΛ l := hαΛ.self_of_nhds
  have hpr : ContinuousAt (fun p : EW 0 × S2 => (((α p.1).1, (α p.1).2, p.2) : ℂ × ℂ × S2))
      (v₀, y₀) :=
    ((continuous_fst.continuousAt.comp (hα.comp continuousAt_fst))).prodMk
      ((continuous_snd.continuousAt.comp (hα.comp continuousAt_fst)).prodMk continuousAt_snd)
  have hth : ContinuousAt (fun p : EW 0 × S2 => p1tsThif l ((α p.1).1, (α p.1).2, p.2))
      (v₀, y₀) :=
    ContinuousAt.comp (g := p1tsThif l) (x := (v₀, y₀))
      (contMDiffAt_p1tsThif l hΛ.1 hΛ.2 y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : EW 0 × S2 => p1tsThi l (α p.1).1 (α p.1).2 p.2) (v₀, y₀) := by
    refine hth.congr ?_
    filter_upwards [(continuousAt_fst (p := (v₀, y₀))).eventually hαΛ] with p hp
    exact (p1tsThi_eq_f l hp.1 _ p.2).symm
  have hex : ContinuousAt (fun p : EW 0 × S2 =>
      (ncM_localAddition.ex ⟨uC (p1tsThi l (α p.1).1 (α p.1).2 p.2),
        p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1 (p1tsThi l (α p.1).1 (α p.1).2 p.2)⟩ : S2))
      (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀))
      (g := fun q : EW 0 × S2 => (ncM_localAddition.ex
        ⟨uC q.2, p1g20Sec (p1g14C hu As hDu δs h0s hmonos) q.1 q.2⟩ : S2))
      (f := fun p : EW 0 × S2 => (p.1, p1tsThi l (α p.1).1 (α p.1).2 p.2))
      (p1g30_continuous_ex₂ (C := p1g14C hu As hDu δs h0s hmonos)).continuousAt
      (continuousAt_fst.prodMk hth')
  have hT : ContinuousAt (fun p : EW 0 × S2 =>
      p1g42Tg l c uC (α p.1).1 (α p.1).2 (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1) p.2)
      (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hex
  have hcen : ContinuousAt (fun p : EW 0 × S2 => p1lCen ((p.2 : S2) : E3)) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := p1lCen)
      (f := fun p : EW 0 × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : EW 0 × S2 => ((p1g42Tg l c uC (α p.1).1 (α p.1).2
      (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) p.1) p.2 : S2) : E3)) (v₀, y₀) :=
    ContinuousAt.comp (x := (v₀, y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1g43Mg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `v₀`**, uniformly in `y`, if it is positive at `v₀`. -/
theorem p1g43_margin {α : EW 0 → ℂ × ℂ} {v₀ : EW 0} (hα : ContinuousAt α v₀)
    (hαΛ : ∀ᶠ v in 𝓝 v₀, α v ∈ p1tvΛ l)
    (hpos : ∀ y, 0 < p1g43Mg δs h0s hmonos hu hDu l c α v₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∃ N : Set (EW 0), IsOpen N ∧ v₀ ∈ N ∧
      ∀ v ∈ N, ∀ y, 2 * m ≤ p1g43Mg δs h0s hmonos hu hDu l c α v y := by
  have hc0 : Continuous fun y => p1g43Mg δs h0s hmonos hu hDu l c α v₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1g43_continuousAt_mg δs h0s hmonos hu hDu l c hα hαΛ y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1g43Mg δs h0s hmonos hu hDu l c α v₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1g43Mg δs h0s hmonos hu hDu l c α v y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1g43_continuousAt_mg δs h0s hmonos hu hDu l c hα hαΛ y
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

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (l : ℂ) (c : p1Conf3)
  {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g42LamU l)
  {m : ℝ} (hm : 0 < m)
  (U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono))

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W
set_option quotPrecheck false in
local notation "gF" => p1g42Coef l c hu As hρ hρs hm (p1g42Fv l c uC) fun _ => p1g42Fv_smooth hu
set_option quotPrecheck false in
local notation "gZ" => p1g42Coef l c hu As hρ hρs hm (p1g42Zv l c uC) fun _ => p1g42Zv_smooth hu

/-- The hypotheses on the family `U` (the conclusion of `p1g42_exists_xiFam`). -/
def P1g43XiRep (Bu : Set (ℂ × ℂ)) : Prop :=
  ∀ w ∈ Bu, ∀ (ξ : Section E2 sphere3) (v : (blocks (reAtlasD uC As hDu) δs h0s hmonos) 0),
    IsRep (A := reAtlasD uC As hDu) ξ v →
      IsRep (A := p1nsCst E3 As) (p1g42V l uC w.1 w.2 ξ) (U w 0 v)

include hu in
/-- **The target map is continuous.** -/
lemma p1g43_continuous_Tg {a κ : ℂ} {ξ : Section E2 sphere3}
    (hc : IsContSection (X := sphere3) uC ξ) : Continuous (p1g42Tg l c uC a κ ξ) :=
  (contMDiff_p1MobInv_left c).continuous.comp
    ((p1g10_continuous_ex hu.continuous hc).comp (continuous_p1tsThi l a κ))

/-- `T'(eⱼ) = eⱼ` if `ex(u(Θ_T⁻¹ eⱼ), ξ(Θ_T⁻¹ eⱼ)) = M_c(eⱼ)`. -/
lemma p1g43Tg_pt {a κ : ℂ} {ξ : Section E2 sphere3} (j : Fin 3)
    (h : ncM_localAddition.ex ⟨uC (p1tsThi l a κ (pt j)), ξ (p1tsThi l a κ (pt j))⟩ =
      p1Mob c (pt j)) :
    p1g42Tg l c uC a κ ξ (pt j) = pt j := by
  rw [p1g42Tg, h, p1MobInv_p1Mob]

/-- **The vector `v(v)` at a point satisfying the hypotheses of the inverse.** -/
theorem p1g43_pt {B : Set ℂ} {Bu : Set (ℂ × ℂ)}
    (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ)
    (hUr : P1g43XiRep δs h0s hmonos hDu l U Bu)
    {α : EW 0 → (ScBanach.const (ℂ × ℂ)) 0} {v : EW 0} {a κ : ℂ} (hq : α v = (a, κ))
    (haΛ : (a, κ) ∈ p1tvΛ l) (haB : a ∈ B) (haU : (a, κ) ∈ Bu) (hρ1 : ρ ((a, κ), 0) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ p1g43Mg δs h0s hmonos hu hDu l c α v y)
    (hT0 : ncM_localAddition.ex ⟨uC (p1tsThi l a κ (pt 0)),
      p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v (p1tsThi l a κ (pt 0))⟩ = p1Mob c (pt 0))
    (hT1 : ncM_localAddition.ex ⟨uC (p1tsThi l a κ (pt 1)),
      p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v (p1tsThi l a κ (pt 1))⟩ = p1Mob c (pt 1)) :
    ∃ hv : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v))
        (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∈
        p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono,
      (p1g43V C hEc h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v).1 =
        p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
          (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v))
          (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∧
      P1neNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono a
        (p1g42Tg l c uC a κ (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v))
        (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1g43Xm δs h0s hmonos hu hDu U α v))) ∧
      IsRep (A := As)
        (p1neFarT (p1g42Tg l c uC a κ (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v)))
        (p1nsSB GB δs h0s hmonos gF 0 (p1g43Xm δs h0s hmonos hu hDu U α v)) ∧
      Continuous (p1g42Tg l c uC a κ (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v)) ∧
      (∀ y, p1g42Tg l c uC a κ (p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v) y ∈
        p1NLocImg y) := by
  set ξ := p1g20Sec (p1g14C hu As hDu δs h0s hmonos) v with hξ_def
  set T := p1g42Tg l c uC a κ ξ with hT_def
  set X := p1g43Xm δs h0s hmonos hu hDu U α v with hX_def
  have haΛ' : a ∈ t4kΛ := haΛ.1
  obtain ⟨hξc, hξr⟩ := p1g20Sec_spec (p1g14C hu As hDu δs h0s hmonos) v
  have hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a, κ), 0) := by
    change p1tsEnc (α v, 0) = _
    rw [hq]
  have hX1 : IsRep (A := p1nsCst E3 As) (p1g42V l uC a κ ξ) X.2.1 := by
    have h := hUr (a, κ) haU ξ _ hξr
    change IsRep (A := p1nsCst E3 As) _ (U (α v) 0 v.1)
    rwa [hq]
  have hmar' : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g42Tg l c uC a κ ξ y : S2) : E3) := by
    intro y
    have := hmar y
    unfold p1g43Mg at this
    rwa [hq] at this
  have hT : Continuous T := p1g43_continuous_Tg hu l c hξc
  have himg : ∀ y, T y ∈ p1NLocImg y := fun y h => by
    have := hmar' y
    change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0 at h
    rw [hT_def] at h
    linarith
  -- the far field
  have hvF : IsRep (A := As) (p1neFarT T) (p1nsSB GB δs h0s hmonos gF 0 X) :=
    p1g42_far_isRep l c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hFc : IsContSection (X := sphere3) ncMU (p1neFarT T) := fun y₀ =>
    p1ne_contAt_far hT.continuousAt (himg y₀)
  have hmemF : p1nsSB GB δs h0s hmonos gF 0 X ∈ sectionSpace As δs h0s hmonos :=
    p1nfi_mem_secSpaceT As hFc hvF
  have hFx : (p1nsF hAs GB δs h0s hmonos gF X).1 = p1nsSB GB δs h0s hmonos gF 0 X :=
    p1nsF_coe_of_mem hAs GB δs h0s hmonos gF hmemF
  have hT0' : T (pt 0) = pt 0 := p1g43Tg_pt l c 0 hT0
  have hT1' : T (pt 1) = pt 1 := p1g43Tg_pt l c 1 hT1
  have hsec : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) = p1neFarT T :=
    p1H0Sec_eq hAs δs h0s hmonos hFc (by rw [hFx]; exact hvF)
  have hF0 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 0) = 0 := by
    rw [hsec, p1neFarT, hT0', p1NLocInv_self, smul_zero]
  have hF1 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 1) = 0 := by
    rw [hsec, p1neFarT, hT1', p1NLocInv_self, smul_zero]
  -- the neck field
  have hZr : IsRep (A := p1nsCst E2 As) (p1neZtT a T) (p1nsSB GB δs h0s hmonos gZ 0 X) :=
    p1g42_neck_isRep l c hu GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hZc : Continuous (p1neZtT a T) := continuous_p1neZtT haΛ'.1 hT himg
  have hN : P1neNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono a T
      (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) :=
    p1neNeck_of_fam _ _ _ _ (hΓ a haB _ _ hZr hZc)
  have hv := p1ne_mem_Eu h1 hT himg hT1' hvF hN
  refine ⟨hv, ?_, hN, hvF, hT, himg⟩
  change (p1tvFar C hEc h1 hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos gF X)).1 +
    (p1tvNk C As Γ (α v).1 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 = _
  rw [p1tvFar_coe C hEc h1 hAs δs h0s hmonos hF0 hF1, hFx, hq,
    p1tvNk_coe C hEc As hΓ haB hZc hZr]
  rfl

end Pt

end GWMemoir
