import GWMemoir.NonconstFullCond

/-!
# Witnesses for the section at a nonconstant complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23,
4.25, in the instance of `GWMemoir.NonconstSection` (`sphere3`, `Q = ℝ⁴`, `J = jR4`, `u ≡ 0`).

* `ncFull_ptL`, `ncFull_toBase_ptL`, **`ncFull_smoothLvl_ptL`**: the blocks of a smooth section lie
  on every level of `H^{3,δ₀}_c(S², u*TQ)`; they give smooth points over `v_η`.
* **`ncFull_witness`**: for an atlas and gluing data (which exist) and the weights
  `δ_n = n + 1`: `f` is sc-smooth, Proposition 4.25 holds, `J(w(y))` is not constant along
  `w = g e₂`, `DF_0(v_w) = D₃f(w)`, and there is a smooth point `x ∈ E₁` over `v_w`, at which the
  linearization `derivOpAt` is `D₃f(w)`, sc-Fredholm of index `4` and regularizing.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Lift

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

/-- The blocks of a smooth section on level `M` of `H^{3,δ₀}_c(S², u*TQ)`. -/
def ncFull_ptL (M : ℕ) : (secSc A δ h0 hmono) M :=
  ⟨smoothBlocksL A δ h0 hmono M hη, by
    rw [ScBanach.mem_levelSub]
    exact mem_of_eq_of_mem (toBase_smoothBlocksL A δ h0 hmono M hη)
      (smoothBlocks_mem A δ h0 hmono hη)⟩

lemma ncFull_toBase_ptL (M : ℕ) :
    (secSc A δ h0 hmono).toBase M (ncFull_ptL δ h0 hmono hη M) = ncFull_pt δ h0 hmono hη :=
  Subtype.ext ((secSc_coe_toBase A δ h0 hmono M _).trans (toBase_smoothBlocksL A δ h0 hmono M hη))

/-- **The blocks of a smooth section are a smooth point** of every level. -/
lemma ncFull_smoothLvl_ptL (M : ℕ) :
    ncFull_ptL δ h0 hmono hη M ∈ (secSc A δ h0 hmono).smoothLvl M :=
  (secSc A δ h0 hmono).mem_smoothLvl_iff.2 fun j =>
    ⟨ncFull_ptL δ h0 hmono hη j, by rw [ncFull_toBase_ptL, ncFull_toBase_ptL]⟩

end Lift

/-- The weights `δ_n = n + 1`. -/
def ncFull_δ (n : ℕ) : ℝ := (n : ℝ) + 1

lemma ncFull_δ_pos : 0 < ncFull_δ 0 := by norm_num [ncFull_δ]

lemma ncFull_δ_nonneg : 0 ≤ ncFull_δ 0 := ncFull_δ_pos.le

lemma ncFull_δ_mono : StrictMono ncFull_δ := fun a b h => by
  simpa [ncFull_δ] using h

/-- **Witness**: the data exist, and for them `f` is sc-smooth, Proposition 4.25 holds in memoir
form, `J(w(y))` is not constant along `w = g e₂`, `DF_0(v_w) = D₃f(w)`, and there is a smooth
point `x ∈ E₁` over `v_w` at which the linearization of `f` is `D₃f(w)`, sc-Fredholm of index
`4` and regularizing. -/
theorem ncFull_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      IsScSmooth univ (ncBlock_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) ∧
      Prop_4_25 univ (ncBlock_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) ⊥ ⊤ ∧
      (∃ y₁ y₂ : sphere3.S, ncJv ncW y₁ ≠ ncJv ncW y₂) ∧
      ncBlock_DLn G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono 0
          (ncFull_pt ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW) =
        ncD3 G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW 0 ∧
      ∃ (x : (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 1)
        (hx : x ∈ (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet univ 1)
        (hs : x ∈ (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).smoothLvl 1),
        (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).toBase 1 x =
          ncFull_pt ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW ∧
        derivOpAt (ncFull_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) hx hs =
          ncD3 G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW ∧
        IsScFredholm (derivOpAt (ncFull_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
          hx hs) ∧
        scIndex (derivOpAt (ncFull_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
          hx hs) = 4 ∧
        (derivOpAt (ncFull_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
          hx hs).IsRegularizing := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  obtain ⟨y₁, y₂, hy⟩ := vcJ_nonconst
  have hx : ncFull_ptL (A := A) ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW 1 ∈
      (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet univ 1 := mem_univ _
  have hs := ncFull_smoothLvl_ptL (A := A) ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW 1
  have he := ncFull_toBase_ptL (A := A) ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW 1
  have hF := ncFull_derivOpAt_isScFredholm G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncW
    ncFull_δ_pos hx hs he
  exact ⟨A, G, ncFull_isScSmooth G _ _ _, memoir_proposition_4_25_nonconst G _ _ _,
    ⟨y₁, y₂, by rwa [ncJv_ncW, ncJv_ncW]⟩, ncFull_DLn_eq G _ _ _ contMDiff_ncW,
    _, hx, hs, he, ncFull_derivOpAt_smooth G _ _ _ contMDiff_ncW hx hs he, hF.1, hF.2.1,
    hF.2.2.2⟩

end GWMemoir
