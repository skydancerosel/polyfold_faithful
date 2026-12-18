import GWMemoir.P1NSmInv22

/-!
# The inverse chart map `Ψ_sm → N_s`: the ambient map and its sc-smoothness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

At a chart point `x = (w, ξ)` of `(ℝ²)³ ⊕ H₀` with gluing parameter `α(x)`:

* the input `X(x) = (enc(α(x), w), U(α(x)) ξ, 0, 0)` of the section builders of
  `GWMemoir.P1NSmTo5` (`p1nfiXm`), `U` the family of `p1nse_exists_xiFam`;
* the vector `v(x) = Far(F(X(x))) + Γ̃(α(x)) SB(X(x))` of `E_{u₀}` (`p1nfiV`), with the operators
  `p1nfiFar`, `p1nfiNk` of `GWMemoir.P1NSmInv19`;
* **`isScSmooth_p1nfiFm`**: `x ↦ (α(x), v(x))` is sc-smooth on an open set `O` on which `α` is
  sc-smooth with values in the parameter sets of the two families.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Amb

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  (gF gZ : P1nsCoef As 8)
  (U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono))

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)

/-- **The input of the section builders** at the chart point `x`. -/
def p1nfiXm (α : EX 0 → (ScBanach.const ℂ) 0) (x : EX 0) : (p1nsX 8 As δs h0s hmonos) 0 :=
  (p1neEnc (α x, x.1), U (α x) 0 x.2.1.1, 0, 0)

/-- **The vector `v(x)` of `E_{u₀}`.** -/
def p1nfiV (α : EX 0 → (ScBanach.const ℂ) 0) (x : EX 0) : (p1NEuSc hA δ h0 hmono hD) 0 :=
  p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0
      (p1nsF hAs GB δs h0s hmonos gF (p1nfiXm hAs δs h0s hmonos U α x)) +
    p1nfiNk hA δ h0 hmono hD As Γ (α x) 0
      (p1nsSB GB δs h0s hmonos gZ 0 (p1nfiXm hAs δs h0s hmonos U α x))

/-- **The ambient map** `x ↦ (α(x), v(x))`. -/
def p1nfiFm (α : EX 0 → (ScBanach.const ℂ) 0) (x : EX 0) : EN 0 :=
  (α x, p1nfiV hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α x)

lemma p1nfi_isScDomain {E : ScBanach} {O : Set (E 0)} (hO : IsOpen O) : IsScDomain E O := by
  have := (isScDomain_univ E).inter_isOpen hO
  rwa [univ_inter] at this

/-- The encoding `enc(a, w) = enc(a, 0) + enc(0, w)`. -/
lemma p1nfi_enc_eq (a : ℂ) (w : E2 × E2 × E2) :
    p1neEnc (a, w) = p1neEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ ℂ (E2 × E2 × E2)) a +
      p1neEnc.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ (E2 × E2 × E2)) w := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

variable {B Bu : Set ℂ}

/-- **The input is sc-smooth.** -/
theorem isScSmooth_p1nfiXm {α : EX 0 → (ScBanach.const ℂ) 0} {O : Set (EX 0)} (hO : IsOpen O)
    (hα : IsScSmooth (F := ScBanach.const ℂ) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U) :
    IsScSmooth (E := EX) (F := p1nsX 8 As δs h0s hmonos) O
      (p1nfiXm hAs δs h0s hmonos U α) := by
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  -- the encoding
  have he1 : IsScSmooth (E := EX) (F := ScBanach.const (Fin 8 → ℝ)) O
      (ScOperator.ofConst (p1neEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ ℂ (E2 × E2 × E2))) 0 ∘ α) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst _).isScSmooth (isScDomain_univ _)) hα (mapsTo_univ _ _)
  have he2 : IsScSmooth (E := EX) (F := ScBanach.const (Fin 8 → ℝ)) O
      (((ScOperator.ofConst (p1neEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℂ (E2 × E2 × E2)))).comp
          (ScBanach.prodFstOp _ _)) 0) :=
    ScOperator.isScSmooth _ hOd
  have he := he1.add hOd he2
  -- the section `U(α x) ξ`
  have hNx : IsScSmooth (E := EX) (F := blocks As δs h0s hmonos) O
      (((ScBanach.IsScSubspace.inclOp (ncM_sectionsDense δs h0s hmonos As hAs)).comp
        ((ScBanach.IsScSubspace.inclOp (p1h0_isScSubspace hAs δs h0s hmonos)).comp
          (ScBanach.prodSndOp _ _))) 0) :=
    ScOperator.isScSmooth _ hOd
  have hUf : IsScSmooth (famDom (blocks As δs h0s hmonos) Bu) (famMap U) := fun n =>
    (hU n).isSck hBu
  have hUx := IsScSmooth.comp hOd (isScDomain_famDom hBu) hUf (hα.scPair hOd hNx)
    (fun x hx => hαBu hx)
  have hz : IsScSmooth (E := EX) (F := blocks (p1nsCst E3 As) δs h0s hmonos) O fun _ => 0 :=
    isScSmooth_const_of_mem_smooth hOd (zero_mem _)
  have hall := he.scPair hOd (hUx.scPair hOd (hz.scPair hOd hz))
  refine hall.congr hOd fun x _ => ?_
  change (_, _, _, _) = (p1neEnc (α x, x.1), U (α x) 0 x.2.1.1, 0, 0)
  rw [p1nfi_enc_eq]
  rfl

/-- **The ambient map is sc-smooth** on an open set on which `α` is sc-smooth with values in the
parameter sets of the two families. -/
theorem isScSmooth_p1nfiFm {α : EX 0 → (ScBanach.const ℂ) 0} {O : Set (EX 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const ℂ) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hB : IsOpen B) (hαB : MapsTo α O B) (hΓ : P1nfiNeckRep hA δ h0 hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas A hA) δ h0 hmono) B Γ) :
    IsScSmooth (E := EX) (F := EN) O
      (p1nfiFm hA δ h0 hmono hD h1 hAs δs h0s hmonos GB gF gZ U Γ α) := by
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hX := isScSmooth_p1nfiXm hAs δs h0s hmonos U hO hα hBu hαBu hU
  have hUniv : IsScDomain (p1nsX 8 As δs h0s hmonos) univ := isScDomain_univ _
  have hFar : IsScSmooth (E := EX) (F := p1NEuSc hA δ h0 hmono hD) O fun x =>
      p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1 0
        (p1nsF hAs GB δs h0s hmonos gF (p1nfiXm hAs δs h0s hmonos U α x)) := by
    have h2 := IsScSmooth.comp hOd hUniv (p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ)
      hX (mapsTo_univ _ _)
    exact IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1nfiFar hA δ h0 hmono hD hAs δs h0s hmonos h1).isScSmooth (isScDomain_univ _)) h2
      (mapsTo_univ _ _)
  have hSB : IsScSmooth (E := EX) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1nfiXm hAs δs h0s hmonos U α x) :=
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
