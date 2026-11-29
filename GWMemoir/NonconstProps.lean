import GWMemoir.NonconstSection

/-!
# The linearizations of the section at a nonconstant complex structure are sc-Fredholm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1) (p. 118)
and (4.29) (p. 124), with Theorem 4.6 (p. 101) for the index, in the instance of
`GWMemoir.NonconstSection`: `sphere3`, `Q = ℝ⁴` with the non-integrable `J = jR4`, the centre
`u ≡ 0`, `ex = +`, `Γ` the complex transport, and the section `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)`.

## What is formalized

For every smooth `η` (`ContMDiff`):

* `ncD3 η`: the sc-operator `H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}` of `GWMemoir.VarCoeffCRFredholm`
  with the coefficients of the linearization: `C = Γ(η, 0)⁻¹`, `J(y) = J(η(y))`, `A = Z_η`.
* `isFormRep_ncD3`: on smooth sections `ξ` it represents `D₃f(η)ξ`, which is the derivative
  `d/ds f(η + sξ)|_{s=0}` (`hasDerivAt_ncF`).
* **`ncD3_isScFredholm`**: `D₃f(η)` is sc-Fredholm of index `4 = dim E`, every level map is
  Fredholm of index `4`, and it is regularizing (`0 < δ₀`).  The index does not depend on `η`
  (`scIndex_ncD3_eq`), as Proposition 4.23 (1) states, and is `2n + 2c₁(A) = 4` of Theorem 4.6
  (`A = 0`, no marked points beyond the three of the stabilization).
* `ncLin_zero`: at the centre the linearization is `∂̄_{J(0)}` with constant coefficients.
* **`memoir_proposition_4_23_1_nonconst`** collects these.
* `memoir_proposition_4_7_nonconst_lin`, `_4_23_nonconst_lin`, `_4_25_nonconst_lin`,
  `_4_8_nonconst_lin`: Propositions 4.7, 4.23, 4.25 and 4.8 (memoir form, `GWMemoir.FilledSection`)
  for the local model `ξ ↦ D₃f(η)ξ` at every smooth `η`.
* `nonconst_witness`: the data exist, and along `w = g e₂` (`g(y) = y₀`) the complex structure
  `J(w(y))` is not constant.

## Not formalized

Propositions 4.7, 4.23, 4.25 and 4.8 for the nonlinear `f` itself need `f` as a map between the
levels `H^{3+m,δ_m} → H^{2+m,δ_m}` of the section and fibre spaces, which are closures of block
representatives.  Two lemmas are missing:

* **a block representative of `f`**: a map `F : (secSc) 0 → (fibSc) 0` with
  `IsFormRep (ncF η) (F v)` whenever `IsRep η v`, mapping level `m` to level `m`; it requires
  reconstructing `η` on the support of the fibre cut-off of each disc chart from the blocks (as
  the chart changes do for `linOp`), and products `H^{3+m}·H^{2+m} ⊂ H^{2+m}` (`mulL`, available);
* **differentiability of composition**: for `G : ℝ → ℝ` smooth with `G 0 = 0` and `k ≥ 3`,
  `u ↦ G ∘ u` is `C¹` (indeed `C^∞`) on `H^{k,δ}` with derivative `h ↦ (G' ∘ u) h`; the Sobolev
  algebra files give continuity and the Lipschitz bound only (`compH`, `lipschitz_compH`).  Here
  `G(t) = (1 + t²/4)⁻¹ - 1` enters through `Γ(η, 0)⁻¹`.

With them, Proposition 1.2.4 of the book gives sc-smoothness, and the chain of
`GWMemoir.LinearModel` gives the propositions for `f`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section Props

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

/-- **The linearization `D₃f(η)` as an sc-operator** `H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}`:
`ξ ↦ C ∂̄_{J(η)} ξ + Z_η ξ`, `C = Γ(η, 0)⁻¹`. -/
def ncD3 : ScOperator (secSc A δ h0 hmono) (fibSc jR4 A δ h0 hmono) :=
  dbarCR jR4 G δ h0 hmono (isSmoothMat_ncC hη) (isSmoothMat_ncC' hη) (ncC'_ncC (η := η))
    (ncC_ncC' (η := η)) (isDiscSmooth_ncZ hη) (isAntiZ_ncZ hη)

/-- **`D₃f(η)` represents the derivative of `f` at `η`** along smooth directions. -/
theorem isFormRep_ncD3 {ξ : Section Euc4 sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) :
    IsFormRep (ncLin η ξ) (ncD3 G δ h0 hmono hη 0
      ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩).1 :=
  isFormRep_varCR_dbar jR4 G δ h0 hmono (isSmoothMat_ncC hη) (isSmoothMat_ncC' hη)
    (ncC'_ncC (η := η)) (ncC_ncC' (η := η)) (isDiscSmooth_ncZ hη) (isAntiZ_ncZ hη) ncC_conj hξ

lemma finrank_euc4 : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin

/-- **`D₃f(η)` is sc-Fredholm of index `4 = dim E`** (Memoir Proposition 4.23 (1), p. 118, with
the index of Theorem 4.6, p. 101), every level map `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of
index `4`, and `D₃f(η)` is regularizing. -/
theorem ncD3_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (ncD3 G δ h0 hmono hη) ∧ scIndex (ncD3 G δ h0 hmono hη) = 4 ∧
      (∀ m, (ncD3 G δ h0 hmono hη m).IsFredholm ∧
        fredholmIndex (ncD3 G δ h0 hmono hη m) = 4) ∧
      (ncD3 G δ h0 hmono hη).IsRegularizing := by
  obtain ⟨h1, h2, h3, h4⟩ := dbarCR_isScFredholm jR4 G δ h0 hmono (isSmoothMat_ncC hη)
    (isSmoothMat_ncC' hη) (ncC'_ncC (η := η)) (ncC_ncC' (η := η)) (isDiscSmooth_ncZ hη)
    (isAntiZ_ncZ hη) hδ
  rw [finrank_euc4] at h2 h3
  exact ⟨h1, by exact_mod_cast h2, fun m => ⟨(h3 m).1, by exact_mod_cast (h3 m).2⟩, h4⟩

/-- **The index is the same at all smooth points** (Memoir Proposition 4.23 (1)). -/
theorem scIndex_ncD3_eq (hδ : 0 < δ 0) {η' : Section Euc4 sphere3}
    (hη' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η') :
    scIndex (ncD3 G δ h0 hmono hη) = scIndex (ncD3 G δ h0 hmono hη') := by
  rw [(ncD3_isScFredholm G δ h0 hmono hη hδ).2.1, (ncD3_isScFredholm G δ h0 hmono hη' hδ).2.1]

/-- **Memoir Proposition 4.23 (1), p. 118, and (4.29), p. 124, in the instance**: at every smooth
`η`, the derivative of `f` along every smooth `ξ` is `D₃f(η)ξ` pointwise, `D₃f(η)` represents it
on the section space, and `D₃f(η)` is sc-Fredholm of index `4`, independent of `η`. -/
theorem memoir_proposition_4_23_1_nonconst (hδ : 0 < δ 0) :
    (∀ (ξ : Section Euc4 sphere3) (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ),
      (∀ y, HasDerivAt (fun s : ℝ => ncF (η + s • ξ) y) (ncLin η ξ y) 0) ∧
      IsFormRep (ncLin η ξ) (ncD3 G δ h0 hmono hη 0
        ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩).1) ∧
    IsScFredholm (ncD3 G δ h0 hmono hη) ∧ scIndex (ncD3 G δ h0 hmono hη) = 4 :=
  ⟨fun _ hξ => ⟨hasDerivAt_ncF hη hξ, isFormRep_ncD3 G δ h0 hmono hη hξ⟩,
    (ncD3_isScFredholm G δ h0 hmono hη hδ).1, (ncD3_isScFredholm G δ h0 hmono hη hδ).2.1⟩

/-! ### Propositions 4.7, 4.23, 4.25, 4.8 for the linearized local model -/

/-- Memoir Proposition 4.7 for the local model `ξ ↦ D₃f(η)ξ`. -/
theorem memoir_proposition_4_7_nonconst_lin (hδ : 0 < δ 0) :
    Prop_4_7 univ (ncD3 G δ h0 hmono hη 0) :=
  prop_4_7_scOperator _ isOpen_univ (ncD3_isScFredholm G δ h0 hmono hη hδ).2.2.2

/-- Memoir Proposition 4.23 for the local model `ξ ↦ D₃f(η)ξ` (`A = 0`, `H` the section space). -/
theorem memoir_proposition_4_23_nonconst_lin (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncD3 G δ h0 hmono hη 0) ⊥ ⊤
      ((ncD3 G δ h0 hmono hη).isScSmooth (relOpen_of_isOpen isOpen_univ).isScDomain) :=
  prop_4_23_scOperator _ isOpen_univ (ncD3_isScFredholm G δ h0 hmono hη hδ).1

/-- Memoir Proposition 4.25 for the local model `ξ ↦ D₃f(η)ξ`. -/
theorem memoir_proposition_4_25_nonconst_lin : Prop_4_25 univ (ncD3 G δ h0 hmono hη 0) ⊥ ⊤ :=
  prop_4_25_scOperator _ isOpen_univ ⊥ ⊤

/-- Memoir Proposition 4.8 for the local model `ξ ↦ D₃f(η)ξ`, from Propositions 4.7, 4.23 and
4.25 (`memoir_proposition_4_8_of_4_23`). -/
theorem memoir_proposition_4_8_nonconst_lin (hδ : 0 < δ 0) :
    Prop_4_8 univ (ncD3 G δ h0 hmono hη 0) :=
  prop_4_8_scOperator _ isOpen_univ (mem_univ _) (ncD3_isScFredholm G δ h0 hmono hη hδ).1

end Props

/-! ## At the centre -/

/-- **At the centre `η = 0` the linearization has constant coefficients**: `C = 1`, `Z = 0`, and
`D₃f(0)ξ = ∂̄_{J(0)} ξ`. -/
theorem ncLin_zero (ξ : Section Euc4 sphere3) :
    ncLin 0 ξ = dbarVar (fun _ => jR4.J 0) ξ := by
  have hd : ∀ y, dForm (X := sphere3) (0 : Section Euc4 sphere3) y = 0 :=
    fun y => dForm_const' 0 y
  have hz : ∀ y, ncZ 0 y = 0 := fun y => by
    have hdb : sphere3.dbar jR4 (0 : Section Euc4 sphere3) y = 0 := by
      simp [NodalSurface.dbar, tu_eq_dForm, hd]
    simp [ncZ, hdb, hd]
  have hc : ∀ y, ncC (0 : Section Euc4 sphere3) y = ContinuousLinearMap.id ℝ Euc4 := fun y => by
    have := ncGinv_ncGam 0
    rw [show ncGam 0 = ContinuousLinearMap.id ℝ Euc4 by simp [ncGam],
      ContinuousLinearMap.comp_id] at this
    simpa [ncC] using this
  funext y
  simp only [ncLin, hz, hc, zero_apply, add_zero,
    ContinuousLinearMap.id_comp]
  rfl

/-! ## Witness -/

/-- The map `w = g e₂ : S² → ℝ⁴`, `g(y) = y₀`. -/
def ncW (y : sphere3.S) : Euc4 := vcG y • EuclideanSpace.single 2 1

theorem contMDiff_ncW : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ncW :=
  contMDiff_vcG.smul contMDiff_const

theorem ncJv_ncW (y : sphere3.S) : ncJv ncW y = vcJ y := by
  rw [vcJ_eq]; simp [ncJv, ncW, jR4_J_apply]

/-- **The data exist, with a variable complex structure along the point**: an atlas and gluing
data for `sphere3` at `u ≡ 0` in `ℝ⁴`, the weights `δ_n = n + 1`, and the smooth `w = g e₂`, along
which `J(w(y))` is not constant; `D₃f(w)` is sc-Fredholm of index `4`. -/
theorem nonconst_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      (∃ y₁ y₂ : sphere3.S, ncJv ncW y₁ ≠ ncJv ncW y₂) ∧
      IsScFredholm (ncD3 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) contMDiff_ncW) ∧
      scIndex (ncD3 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) contMDiff_ncW) = 4 := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hF := ncD3_isScFredholm G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
    (fun a b h => by simpa using h) contMDiff_ncW (by norm_num)
  obtain ⟨y₁, y₂, hy⟩ := vcJ_nonconst
  exact ⟨A, G, ⟨y₁, y₂, by rwa [ncJv_ncW, ncJv_ncW]⟩, hF.1, hF.2.1⟩

end GWMemoir
