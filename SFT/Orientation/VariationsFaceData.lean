import SFT.Orientation.VariationsFaceDir

/-!
# The data of the comparison near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Three of the hypotheses of `CentreSetup.NearFaceCon.isFloorGluing` are conditions on choices. Here are choices which satisfy them, for every chart.

* **`ChartData.exists_dividedVar`**: variations of the domain of `X'` which are divided to the two parts of the building and have the classes in `H¹` of the variations of `X'`.
* `Orientation.endConFree`, `Orientation.sortedCut`, **`Orientation.incl_sortedCut`**: the constraints at all points of the glued surface with the constants at the free ends beside the variations.
* **`Orientation.lev_floorGlueFam`**: the level of the glued elements at the anchor of the lowest floor is the shift `t₁` of the lowest floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Divided variations of the domain -/

/-- **Divided variations with the same classes in `H¹`** exist for the two parts of every building. -/
theorem ChartData.exists_dividedVar (X : ChartData δ) : ∃ 𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar, 𝒲.IsDivided X.floorPart ∧
    ∀ v, General.H1.mk X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} (𝒲.A v) = General.H1.mk X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} (X.𝓕.domainVar.A v) :=
  X.𝓕.domainVar.exists_divided X.floorPart

/-! ## 2. The constraints with the sorted constants -/

namespace Orientation

section Sorted

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P P' : Type} [Fintype P] [Fintype P'] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)]
  (𝒦 : PointCon 𝓁 ι P N) (𝒦' : FreeCon W ι P' N') (p : W.Γ → Prop) [DecidablePred p] {V X₂ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- The constraints at all points in the sorted variables. -/
def endConFree : ((V × ({x // ¬p x} → ℝ × ℝ)) × (((sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × ({x // p x} → ℝ × ℝ))) →L[ℝ] ((∀ p, N' p) × (∀ p, N p)) := conFree (V' := V) 𝒜 h D₀ hℓ m 𝒦 𝒦' ∘L ((endSort 𝒜 h hℓ m p V).symm : _ →L[ℝ] _)

theorem endConFree_sort (w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) : endConFree 𝒜 h D₀ hℓ m 𝒦 𝒦' p (endSort 𝒜 h hℓ m p V w) = conFree (V' := V) 𝒜 h D₀ hℓ m 𝒦 𝒦' w := comp_symm_apply_self _ _ w

/-- **The same kernel of the constraints in the sorted variables.** -/
def sortedCut (c' : ConstraintCut (conFree (V' := V) 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) : ConstraintCut (endConFree (V := V) 𝒜 h D₀ hℓ m 𝒦 𝒦' p) X₂ := c'.regroup (endSort 𝒜 h hℓ m p V) (endConFree_sort 𝒜 h D₀ hℓ m 𝒦 𝒦' p)

theorem incl_sortedCut (c' : ConstraintCut (conFree (V' := V) 𝒜 h D₀ hℓ m 𝒦 𝒦') X₂) (x : X₂) : (sortedCut 𝒜 h D₀ hℓ m 𝒦 𝒦' p c').incl x = endSort 𝒜 h hℓ m p V (c'.incl x) := rfl

end Sorted

/-! ## 3. The level of the glued elements -/

section Level

variable {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ Y₂ Y₁ L₂ L₁ EE P G₀ F L : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {Dg : FredholmOp X₁ F} {d : ShiftSplit Dg ℝ L} {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {A : EE ≃L[ℝ] (P × G₀)} {aL : P ≃L[ℝ] L} {v : X₁}

/-- **The level of the glued element** is the shift `t₁` of the lowest floor, for a level `Λ` which is `0` on the slice and `1` on the shift. -/
theorem lev_floorGlueFam (Λ : X₁ →L[ℝ] ℝ) (h0 : ∀ y, Λ (d.incl y) = 0) (h1 : Λ (d.shift 1) = 1) {κ : ℝ} (hv : v = κ • d.incl (aL (A (s.symm (1, 0))).1)) (x : Y₂ × Y₁) : Λ (floorGlueFam s₂ s₁ d s A aL v x) = (s₁.toE x.2).1 := by
  rw [floorGlueFam_eq hv x, map_add, map_smul, h0, h1, zero_add, smul_eq_mul, mul_one]

end Level

end Orientation

end SFT
