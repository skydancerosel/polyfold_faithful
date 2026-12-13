import GWMemoir.NTReg
import GWMemoir.NTPartEx
import GWMemoir.NTMainIn2

/-!
# The reduction of the regularity of `D'` on a tree chart: inputs and witnesses

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for the operator `D' = ntD C` along the centre `c` of a nodal chart on a tree of
spheres (`GWMemoir.NTReg`).

The structure `NTMainInput` does not record that its operator `D` is regularizing; for the two
inputs used on trees it is: `D = D f_id(0)` at `u = id` (`GWMemoir.p1D_isScFredholm`) and
`D = crSc` at a constant map (`GWMemoir.crSc_isScFredholm_uncond`).

## Main results

* `nt_reg_input_id`, `nt_reg_input_const`: inputs with a regularizing operator at a component
  where `u = id`, resp. `u ≡ q`;
* `nt_reg_inputs`: such an input on every component of a centre whose main components carry the
  identity, in particular `NTCentre.std`;
* `NTRegReduction C hcap L`: component operators coming from inputs, regularizing, for which
  `D'` is regularizing if and only if the local statements hold, and is regularizing when the
  remainders raise the level; **`nt_regReduction`**;
* **`nt_regReduction_sphTree2`**, **`nt_regReduction_chain3`**: witnesses on `sphTree2` and on the
  chain of three spheres at the centres `ntCentre2`, `ntCentre3` (`NTCentre.std`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Inputs with a regularizing operator -/

section Input

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0)

include hδ in
/-- **An input with a regularizing operator where `u = id`** (`ntMainId`, `ι = 6`). -/
theorem nt_reg_input_id (h : u = ncMU) :
    ∃ I : NTMainInput L hu hA G δ h0 hmono 6, I.D.IsRegularizing := by
  subst h
  exact ⟨ntMainId L hA G δ h0 hmono hδ, (p1D_isScFredholm hA G δ h0 hmono hδ).1.isRegularizing⟩

include hδ in
/-- **An input with a regularizing operator where `u ≡ q`** (`ntMainConst`, `ι = 2`). -/
theorem nt_reg_input_const (q : S2) (h : u = fun _ => q) :
    ∃ I : NTMainInput L hu hA G δ h0 hmono 2, I.D.IsRegularizing := by
  subst h
  exact ⟨ntMainConst L q hA G δ h0 hmono hδ,
    (crSc_isScFredholm_uncond jStd G δ h0 hmono hδ).isRegularizing⟩

end Input

/-! ## 2. Inputs on every component and the reduction -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)
  (L : LocalAddition E2 S2)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono

/-- **An input with a regularizing operator on every component**, when the main components
carry the identity. -/
theorem nt_reg_inputs (hmain : ∀ v ∈ c.main, c.u v = ncMU) (v : Fin (T.k + 1)) :
    ∃ (ι : ℕ) (G : GlueData (CA v))
      (I : NTMainInput L (c.contMDiff_u v) (HD v) G C.δ C.h0 C.hmono ι), I.D.IsRegularizing := by
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto (CA v) rfl
  by_cases hv : v ∈ c.main
  · obtain ⟨I, hI⟩ := nt_reg_input_id L (c.contMDiff_u v) (HD v) G C.δ C.h0 C.hmono C.hδ0
      (hmain v hv)
    exact ⟨6, G, I, hI⟩
  · obtain ⟨I, hI⟩ := nt_reg_input_const L (c.contMDiff_u v) (HD v) G C.δ C.h0 C.hmono C.hδ0
      (pt 2) (c.u_ghost hv)
    exact ⟨2, G, I, hI⟩

/-- **The reduction for the chart data `C`**: operators `D₁ᵥ` on the components which are the
operators of inputs `NTMainInput` and regularizing, such that `D'` is regularizing if and only
if the local statements hold for all components and nodes, and `D'` is regularizing when the
remainders `D₁ᵥ R₁ᵥ − Q₁ᵥ D'` and `D R₂ⱼ − Q₂ⱼ D'` raise the level. -/
def NTRegReduction : Prop :=
  ∃ D₁ : ∀ v, ScOperator (SB v) (FS v),
    (∀ v, ∃ (ι : ℕ) (G : GlueData (CA v))
      (I : NTMainInput L (c.contMDiff_u v) (HD v) G C.δ C.h0 C.hmono ι), I.D = D₁ v) ∧
    (∀ v, (D₁ v).IsRegularizing) ∧
    (((∀ v, NTRegLoc₁ C hcap D₁ v) ∧ ∀ j, NTRegLoc₂ C j) ↔ (ntD C).IsRegularizing) ∧
    ((∀ v, NTRegRaise₁ C hcap D₁ v) → (∀ j, NTRegRaise₂ C j) → (ntD C).IsRegularizing)

/-- **The reduction holds** when the main components carry the identity. -/
theorem nt_regReduction (hmain : ∀ v ∈ c.main, c.u v = ncMU) : NTRegReduction C hcap L := by
  choose ι G I hI using nt_reg_inputs C hcap L hmain
  exact ⟨fun v => (I v).D, fun v => ⟨ι v, G v, I v, rfl⟩, hI,
    nt_isRegularizing_iff_loc C hcap _ hI, nt_isRegularizing_of_raise C hcap _ hI⟩

end Tree

/-! ## 3. Witnesses -/

/-- The main components of `NTCentre.std` carry the identity. -/
theorem nt_std_main_id {m : ℕ} {T : SphTree m} {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} :
    ∀ v ∈ (NTCentre.std T main h).main, (NTCentre.std T main h).u v = ncMU :=
  fun _ hv => NTCentre.std_u_main hv

/-- **Witness on `sphTree2`** at the centre `ntCentre2` (`= p1NFold`). -/
theorem nt_regReduction_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      NTRegReduction C ntNodeDiscs_centre2 C.L := by
  obtain ⟨C, hN, hL, -⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hN, hL, nt_regReduction C ntNodeDiscs_centre2 C.L nt_std_main_id⟩

/-- **Witness on the chain of three spheres** at the centre `ntCentre3`. -/
theorem nt_regReduction_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧
      NTRegReduction C ntNodeDiscs_centre3 C.L := by
  obtain ⟨C, hN, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hN, hL, nt_regReduction C ntNodeDiscs_centre3 C.L nt_std_main_id⟩

end GWMemoir
