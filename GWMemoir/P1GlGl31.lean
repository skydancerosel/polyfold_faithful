import GWMemoir.P1GlGl30

/-!
# The one-node chart into the model at a smooth centre: the ambient map of the inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 5.7 (pp. 164–169), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1GlGl30`.

At a smooth centre `u` with the atlas `As` read at `u` (`p1g14C`), a point `v` of the model and
a gluing parameter `α(v)`: the input of the composition operators is
`X(v) = (enc(α(v), 0), U(α(v)) v, 0, 0)` (`p1g31Xm`), with `U` the family of
`p1g29_exists_xiFam`; the vector of `E_{u₀}` is the far part of the first output plus the neck
family applied to the second (`p1g31V`), as in `GWMemoir.P1NSmInv23` (the case `u = id`).

* **`isScSmooth_p1g31Xm`**, **`isScSmooth_p1g31Fm`**: on an open set on which `α` is sc-smooth
  with values in the parameter sets of the two families, the input and the ambient map
  `v ↦ (α(v), v(v))` are sc-smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The inclusion of the sections of a centre into its blocks**, as an sc-operator. -/
def p1g31In (C : P1ggCentre) : ScOperator C.W (blocks C.A C.δ C.h0 C.hmono) where
  lvl m := p1g20In C m
  incl_comm _ _ := rfl

section Amb

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (hDu : DiscsInChartsAt uC As)
  (gF gZ : P1nsCoef As 8)
  (U : ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
    (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono))

set_option quotPrecheck false in
local notation "EW" => (p1g14C hu As hDu δs h0s hmonos).W
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)

/-- **The input of the section builders** at the point `v` of the model. -/
def p1g31Xm (α : EW 0 → (ScBanach.const ℂ) 0) (v : EW 0) : (p1nsX 8 As δs h0s hmonos) 0 :=
  (p1neEnc (α v, 0), U (α v) 0 v.1, 0, 0)

/-- **The vector `v(v)` of `E_{u₀}`.** -/
def p1g31V (α : EW 0 → (ScBanach.const ℂ) 0) (v : EW 0) : (p1NEuSc hA δ h0 hmono hD) 0 :=
  p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0
      (p1nsF hAs GB δs h0s hmonos gF (p1g31Xm δs h0s hmonos hu hDu U α v)) +
    p1nfiNk hA δ h0 hmono hD As Γ (α v) 0
      (p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U α v))

/-- **The ambient map** `v ↦ (α(v), v(v))`. -/
def p1g31Fm (α : EW 0 → (ScBanach.const ℂ) 0) (v : EW 0) : EN 0 :=
  (α v, p1g31V hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α v)

variable {B Bu : Set ℂ}

/-- **The input is sc-smooth.** -/
theorem isScSmooth_p1g31Xm {α : EW 0 → (ScBanach.const ℂ) 0} {O : Set (EW 0)} (hO : IsOpen O)
    (hα : IsScSmooth (F := ScBanach.const ℂ) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n ℂ (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U) :
    IsScSmooth (E := EW) (F := p1nsX 8 As δs h0s hmonos) O
      (p1g31Xm δs h0s hmonos hu hDu U α) := by
  have hOd : IsScDomain EW O := p1nfi_isScDomain hO
  have he : IsScSmooth (E := EW) (F := ScBanach.const (Fin 8 → ℝ)) O
      (ScOperator.ofConst (p1neEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ ℂ (E2 × E2 × E2))) 0 ∘ α) :=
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

/-- **The ambient map is sc-smooth** on an open set on which `α` is sc-smooth with values in the
parameter sets of the two families. -/
theorem isScSmooth_p1g31Fm {α : EW 0 → (ScBanach.const ℂ) 0} {O : Set (EW 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const ℂ) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n ℂ (blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hB : IsOpen B) (hαB : MapsTo α O B) (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas A hA) δ h0 hmono) B Γ) :
    IsScSmooth (E := EW) (F := EN) O
      (p1g31Fm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB hu hDu gF gZ U Γ α) := by
  have hOd : IsScDomain EW O := p1nfi_isScDomain hO
  have hX := isScSmooth_p1g31Xm δs h0s hmonos hu hDu U hO hα hBu hαBu hU
  have hUniv : IsScDomain (p1nsX 8 As δs h0s hmonos) univ := isScDomain_univ _
  have hFar : IsScSmooth (E := EW) (F := p1NEuSc hA δ h0 hmono hD) O fun x =>
      p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0
        (p1nsF hAs GB δs h0s hmonos gF (p1g31Xm δs h0s hmonos hu hDu U α x)) := by
    have h2 := IsScSmooth.comp hOd hUniv (p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ)
      hX (mapsTo_univ _ _)
    exact IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1).isScSmooth (isScDomain_univ _)) h2
      (mapsTo_univ _ _)
  have hSB : IsScSmooth (E := EW) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1g31Xm δs h0s hmonos hu hDu U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) hX
      (mapsTo_univ _ _)
  have hNkf : IsScSmooth (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B)
      (famMap (p1nfiNk hA δ h0 hmono hD As Γ)) := fun n =>
    (isScFam_p1nfiNk hA δ h0 hmono hD As hB hΓ hΓf n).isSck hB
  have hNk := IsScSmooth.comp hOd (isScDomain_famDom hB) hNkf (hα.scPair hOd hSB)
    (fun x hx => hαB hx)
  exact hα.scPair hOd (hFar.add hOd hNk)

end Amb

end GWMemoir
