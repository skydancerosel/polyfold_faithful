import GWMemoir.P1CSmInv12
import GWMemoir.P1TSmInv10

/-!
# The inverse of the corner chart map into the smooth chart: the ambient map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

At a chart point `x = (w, ξ)` of `(ℝ²)³ ⊕ H₀` with parameters `α(x) = (a₁, a₂)`:

* the input `X(x) = (enc(α(x), w), U(α(x)) ξ, 0, 0)` of the section builders (`p1tfiXm`), `U` the
  family of `p1csi_exists_xiFam`;
* the vector `v(x) = Far(F(X)) + Nk₁(a₁) SB_Z(X) + Nk₂(a₂) S(a₁) SB_W(X)` of `E_c` (`p1cfiV`), with
  the operators `p1ciFar`, `p1ciNk1`, `p1ciNk2` of `GWMemoir.P1CSmInv9` and the family
  `S(a) : η ↦ η ∘ S_a` (**`p1cs_exists_sFam`**), which moves the field of the second neck from
  the variable `y' = S_{a₁} y` to `y`;
* the ambient map `x ↦ ((a₁, a₂), v(x))` into `(ℂ × ℂ) ⊕ E_c` (`p1cfiFm`), sc-smooth where `α` is
  (**`isScSmooth_p1cfiFm`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The family `η ↦ η ∘ S_a` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The family `η ↦ η ∘ S_a`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1cs_exists_sFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1tsS a y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1tsSf) (N := fun a => p1tsS a) (fun _ hκ y => contMDiffAt_p1tsSf hκ y)
    (fun _ hκ y => p1tsS_eq_f hκ y) As δs h0s hmonos ha₀

end Fam

/-! ## 2. The ambient map -/

section Amb

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  (gF gZ gW : P1nsCoef As 10)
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
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The vector `v(x)` of `E_c`.** -/
def p1cfiV (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0) (x : EX 0) : (ntEuSc C) 0 :=
  p1ciFar C hσ h1 hAs δs h0s hmonos 0
      (p1nsF hAs GB δs h0s hmonos gF (p1tfiXm hAs δs h0s hmonos U α x)) +
    p1ciNk1 C As Γ₁ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x)) +
    p1ciNk2 C As Γ₂ (α x).2 0
      (Sw (α x).1 0 (p1nsSB GB δs h0s hmonos gW 0 (p1tfiXm hAs δs h0s hmonos U α x)))

/-- **The ambient map** `x ↦ ((a₁, a₂), v(x))`, `α(x) = (a₁, a₂)`. -/
def p1cfiFm (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0) (x : EX 0) : DC 0 :=
  (α x, p1cfiV C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α x)

variable {B₁ B₂ BS : Set ℂ} {Bu : Set (ℂ × ℂ)}

include hσ in
/-- **The ambient map is sc-smooth** on an open set on which `α` is sc-smooth with values in the
parameter sets of the four families. -/
theorem isScSmooth_p1cfiFm {α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0} {O : Set (EX 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos)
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
    IsScSmooth (E := EX) (F := DC) O
      (p1cfiFm C hσ h1 hAs δs h0s hmonos GB gF gZ gW U Γ₁ Γ₂ Sw α) := by
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hX := isScSmooth_p1tfiXm hAs δs h0s hmonos U hO hα hBu hαBu hU
  have hUniv : IsScDomain (p1nsX 10 As δs h0s hmonos) univ := isScDomain_univ _
  have hFar : IsScSmooth (E := EX) (F := ntEuSc C) O fun x =>
      p1ciFar C hσ h1 hAs δs h0s hmonos 0
        (p1nsF hAs GB δs h0s hmonos gF (p1tfiXm hAs δs h0s hmonos U α x)) := by
    have h2 := IsScSmooth.comp hOd hUniv (p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ)
      hX (mapsTo_univ _ _)
    exact IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1ciFar C hσ h1 hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)) h2
      (mapsTo_univ _ _)
  have hSBZ : IsScSmooth (E := EX) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) hX
      (mapsTo_univ _ _)
  have hSBW : IsScSmooth (E := EX) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gW 0 (p1tfiXm hAs δs h0s hmonos U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gW isOpen_univ) hX
      (mapsTo_univ _ _)
  have hα1 : IsScSmooth (E := EX) (F := ScBanach.const ℂ) O fun x => (α x).1 :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.fst ℝ ℂ ℂ)).isScSmooth (isScDomain_univ _)) hα
      (mapsTo_univ _ _)
  have hNk1f : IsScSmooth (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B₁)
      (famMap (p1ciNk1 C As Γ₁)) := fun n =>
    (isScFam_p1ciNk1 C hσ As hB₁ hΓ₁ hΓ₁f n).isSck hB₁
  have hNk1 := IsScSmooth.comp hOd (isScDomain_famDom hB₁) hNk1f (hα1.scPair hOd hSBZ)
    (fun x hx => hαB₁ hx)
  -- the second neck, through `S(a₁)`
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
  have hNk2' : IsScSmooth (E := EX) (F := ntEuSc C) O fun x =>
      p1ciNk2 C As Γ₂ (α x).2 0
        (Sw (α x).1 0 (p1nsSB GB δs h0s hmonos gW 0 (p1tfiXm hAs δs h0s hmonos U α x))) :=
    hNk2.congr hOd fun x _ => rfl
  exact hα.scPair hOd ((hFar.add hOd hNk1).add hOd hNk2')

end Amb

end GWMemoir
