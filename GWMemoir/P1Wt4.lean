import GWMemoir.P1Wt3

/-!
# Families of charts for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.7 (p. 5),
Definitions 3.9, 3.11 and Theorem 3.13 (p. 70), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For a sequence of weights `δ` with `hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 π`:

* `p1wtCT`, `p1wtCN`, `p1wtCC`: the three tree charts with the weights `δ` (`p1wtCT_δ` etc.);
* `P1wtFit δ hδ ρ F`: the family `F : P1FinFam` is built on these charts and its sizes lie below `ρ`
  (`GWMemoir.P1faFit` for the weights `nodeWeights`); its weights are `δ` (`P1wtFit.δ`,
  `P1wtFit.d`);
* **`p1wt_exists_fit`**: for all sizes `ρ` there is such a family;
* `P1wtSmall δ hδ P`: the property `P` holds on all families that fit some sizes; closed under
  conjunction (`P1wtSmall.and`), and met on some family (`P1wtSmall.exists_fit`).
-/

set_option maxSynthPendingDepth 3

open Metric

noncomputable section

namespace GWMemoir

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-! ## 1. The tree charts -/

/-- **The chart at `D₁₂₃`** with the weights `δ`. -/
def p1wtCT : NTChart sphTree2 ntCentre2 := (p1wtT.p1nb_D123 δ hδ).choose

/-- **The tree chart of the ghost-bubble charts** with the weights `δ`. -/
def p1wtCN : NTChart sphTree2 ntCentre2 := (p1wtT.p1gb10_chart δ hδ).choose

/-- **The chain chart of the corner charts** with the weights `δ`. -/
def p1wtCC : NTChart chain3 ntCentre3 := (p1wtT.p1corner_exists_chart δ hδ).choose

theorem p1wtCT_δ : (p1wtCT δ hδ).δ = δ := (p1wtT.p1nb_D123 δ hδ).choose_spec.2.2.2.2.1

theorem p1wtCN_δ : (p1wtCN δ hδ).δ = δ := (p1wtT.p1gb10_chart δ hδ).choose_spec.2.2.2.2.1

theorem p1wtCC_δ : (p1wtCC δ hδ).δ = δ :=
  (p1wtT.p1corner_exists_chart δ hδ).choose_spec.choose_spec.choose_spec.2.2.1

/-! ## 2. Families that fit given sizes -/

/-- **The family `F` has the weights `δ` and fits the sizes `ρ`**: it is built on the tree charts
`p1wtCT`, `p1wtCC`, `p1wtCN`, its corner charts reach the pairs of values near the diagonal, and its
sizes lie below `ρ` at the centres. -/
structure P1wtFit (ρ : P1faSize) (F : P1FinFam) : Prop where
  CT : F.D.CT = p1wtCT δ hδ
  CC₀ : F.D.CC₀ = p1wtCC δ hδ
  CN : F.NF.C = p1wtCN δ hδ
  near : P1IjNear F.D
  rN : ∀ s j, F.D.rN s j ≤ ρ.N s (F.D.cN s j)
  rT : ∀ j, F.D.rT j ≤ ρ.T (F.D.κT j) (F.D.cT j)
  rC : ∀ s j, F.D.rC s j ≤ ρ.C s (F.D.κC s j)
  κT : ∀ j, F.D.κT j ≠ 0 ∧ F.D.κT j ≠ 1
  lT : ∀ j, F.D.lT j = p1inuKLam (F.D.κT j)
  ΛT : ∀ j, F.D.ΛT j ⊆ ball (F.D.κT j) (ρ.reg (F.D.κT j))
  eps : ∀ s j, 4 * F.D.εN ≤ ρ.d (F.D.κC s j)

/-- **A property of families with the weights `δ` is small** if it holds on all families that fit
some sizes `ρ`. -/
def P1wtSmall (P : P1FinFam → Prop) : Prop := ∃ ρ : P1faSize, ∀ F, P1wtFit δ hδ ρ F → P F

variable {δ hδ}

/-- **The weights of a family that fits.** -/
theorem P1wtFit.δ_eq {ρ : P1faSize} {F : P1FinFam} (h : P1wtFit δ hδ ρ F) : F.D.CT.δ = δ := by
  rw [h.CT, p1wtCT_δ]

theorem P1wtFit.CN_δ {ρ : P1faSize} {F : P1FinFam} (h : P1wtFit δ hδ ρ F) : F.NF.C.δ = δ := by
  rw [h.CN, p1wtCN_δ]

theorem P1wtFit.CC_δ {ρ : P1faSize} {F : P1FinFam} (h : P1wtFit δ hδ ρ F) : F.D.CC₀.δ = δ := by
  rw [h.CC₀, p1wtCC_δ]

/-- The weight `δ₀` of the stable maps of the family. -/
theorem P1wtFit.d_eq {ρ : P1faSize} {F : P1FinFam} (h : P1wtFit δ hδ ρ F) : F.D.d = δ 0 := by
  change F.D.CT.δ 0 = δ 0
  rw [h.δ_eq]

variable (δ hδ)

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1fa_exists_fit GWMemoir.P1faSmall.mono GWMemoir.P1faSmall.and
  GWMemoir.P1faSmall.exists_fit GWMemoir.p1fa_small_near GWMemoir.p1fa_small_rad

/-- **For all sizes `ρ` there is a family with the weights `δ` that fits `ρ`.** -/
theorem p1wt_exists_fit (ρ : P1faSize) : ∃ F : P1FinFam, P1wtFit δ hδ ρ F :=
  p1wtT.p1fa_exists_fit δ hδ ρ

variable {δ hδ}

theorem P1wtSmall.mono {P Q : P1FinFam → Prop} (h : P1wtSmall δ hδ P) (H : ∀ F, P F → Q F) :
    P1wtSmall δ hδ Q := p1wtT.P1faSmall.mono δ hδ h H

/-- **Small properties are closed under conjunction.** -/
theorem P1wtSmall.and {P Q : P1FinFam → Prop} (h : P1wtSmall δ hδ P) (h' : P1wtSmall δ hδ Q) :
    P1wtSmall δ hδ fun F => P F ∧ Q F := p1wtT.P1faSmall.and δ hδ h h'

/-- **A small property is met on some family**, below any given sizes. -/
theorem P1wtSmall.exists_fit {P : P1FinFam → Prop} (h : P1wtSmall δ hδ P) (ρ : P1faSize) :
    ∃ F : P1FinFam, P1wtFit δ hδ ρ F ∧ P F := p1wtT.P1faSmall.exists_fit δ hδ h ρ

end GWMemoir
