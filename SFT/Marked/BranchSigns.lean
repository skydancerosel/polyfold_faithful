import SFT.Marked.BranchTransport
import SFT.Lift.SignCount

/-!
# The product relation of the branches for other orientations and other linear maps

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§6.5, 9.3 and 12.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 15.4.

At a smooth point there are two orientations of the linearizations. `IsBranchProduct` says that the weighted oriented branches at `x` are the products of those at `x₀` and `x₁`, through linear maps `τ₀`, `τ₁`, with a sign `s`.

* `IsOppositeAt.frameSign_eq`: a frame has opposite signs for opposite orientations;
* **`IsBranchProduct.exists_sign`**: the relation holds for all orientations at `x₀`, `x₁`, with the sign `s` or `-s`;
* `IsBranchProduct.congr`: the relation depends on `τ₀`, `τ₁` only through their values on the tangent spaces of the boundaries of the branches at `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold Polyfold.MPolyfold
open scoped NNRat

noncomputable section

universe u

/-! ## 1. Opposite orientations -/

namespace SFT

section Opposite

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- **A frame has opposite signs for opposite orientations.** -/
theorem _root_.Polyfold.MPolyfold.IsOppositeAt.frameSign_eq {x : P.Level 1} {g g' : P.OrTangent} (h : IsOppositeAt (P.levelVal 1 x) g g') {K : Submodule ℝ (P.tangentFiber x)} (hK : g.carrier = Subtype.val '' (K : Set (P.tangentFiber x))) {m : ℕ} (hm : m = g.dim) {a : Fin m → K} (ha : LinearIndependent ℝ a) :
    frameSign g' (fun i => (a i).1.1) = -frameSign g fun i => (a i).1.1 := by
  classical
  obtain ⟨n, L, φ, hφ, N, ω, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  obtain rfl : m = n := hm
  have hL' : L = Subtype.val '' (K : Set (P.tangentFiber x)) := hK
  have hv : ∀ i, (a i).1.1 ∈ L := fun i => hL' ▸ ⟨_, (a i).2, rfl⟩
  let v : Fin m → N := fun i => ⟨chartVec hφ (a i).1.1, by
    have h1 : chartVec hφ (a i).1.1 ∈ (N : Set (φ.model.E 0)) := hN ▸ ⟨_, hv i, rfl⟩
    exact h1⟩
  have hli : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp N.subtype ?_
    have h2 : LinearIndependent ℝ fun i => fiberCoord hφ hy (a i).1 :=
      (ha.map' K.subtype K.ker_subtype).map' (fiberCoord hφ hy) (LinearMap.ker_eq_bot.2 fun α β h => (tangentFiberLinearEquiv hφ hy).injective (Subtype.ext h))
    exact h2
  let b : Basis (Fin m) ℝ N := basisOfLinearIndependentOfCardEqFinrank' v hli (by rw [Fintype.card_fin, hrank])
  have hb : ∀ i, (b i : φ.model.E 0) = chartVec hφ (a i).1.1 := fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  have h3 := mem_chartFrames_neg_iff hφ ω hv b hb
  rw [frameSign_mk, frameSign_mk]
  by_cases h4 : (fun i => (a i).1.1) ∈ chartFrames hφ L N ω
  · rw [if_pos h4, if_neg fun h => h3.1 h h4]
  · rw [if_neg h4, if_pos (h3.2 h4), neg_neg]

theorem _root_.Polyfold.MPolyfold.IsOppositeAt.dim_carrier {y : X} {g g' : P.OrTangent} (h : IsOppositeAt y g g') : g'.dim = g.dim ∧ g'.carrier = g.carrier := by
  obtain ⟨n, L, φ, hφ, N, ω, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

variable {x x₀ x₁ : P.Level 1} {τ₀ τ₀' : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₀} {τ₁ τ₁' : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₁} {E : Submodule ℝ (P.tangentFiber x)} {E₀ : Submodule ℝ (P.tangentFiber x₀)} {E₁ : Submodule ℝ (P.tangentFiber x₁)}
  {g g₀ g₁ g₀' g₁' : P.OrTangent} {s : ℚ}

theorem _root_.Polyfold.MPolyfold.IsOrientedProduct.opposite₀ (h : IsOrientedProduct τ₀ τ₁ E E₀ E₁ g g₀ g₁ s) (h0 : IsOppositeAt (P.levelVal 1 x₀) g₀ g₀') : IsOrientedProduct τ₀ τ₁ E E₀ E₁ g g₀' g₁ (-s) where
  carrier := h.carrier
  carrier₀ := h0.dim_carrier.2.trans h.carrier₀
  carrier₁ := h.carrier₁
  dim₀ := h0.dim_carrier.1.trans h.dim₀
  dim₁ := h.dim₁
  dim := by rw [h0.dim_carrier.1]; exact h.dim
  sign a₀ a₁ l₀ l₁ e₀ e₁ v w hv hw := by
    have e₀' := e₀.trans h0.dim_carrier.1
    rw [h.sign a₀ a₁ l₀ l₁ e₀' e₁ v w hv hw, h0.frameSign_eq h.carrier₀ e₀' l₀]
    ring

theorem _root_.Polyfold.MPolyfold.IsOrientedProduct.opposite₁ (h : IsOrientedProduct τ₀ τ₁ E E₀ E₁ g g₀ g₁ s) (h0 : IsOppositeAt (P.levelVal 1 x₁) g₁ g₁') : IsOrientedProduct τ₀ τ₁ E E₀ E₁ g g₀ g₁' (-s) where
  carrier := h.carrier
  carrier₀ := h.carrier₀
  carrier₁ := h0.dim_carrier.2.trans h.carrier₁
  dim₀ := h.dim₀
  dim₁ := h0.dim_carrier.1.trans h.dim₁
  dim := by rw [h0.dim_carrier.1]; exact h.dim
  sign a₀ a₁ l₀ l₁ e₀ e₁ v w hv hw := by
    have e₁' := e₁.trans h0.dim_carrier.1
    rw [h.sign a₀ a₁ l₀ l₁ e₀ e₁' v w hv hw, h0.frameSign_eq h.carrier₁ e₁' l₁]
    ring

/-- The relation depends on `τ₀`, `τ₁` only through their values on `E`. -/
theorem _root_.Polyfold.MPolyfold.IsOrientedProduct.congr (h : IsOrientedProduct τ₀ τ₁ E E₀ E₁ g g₀ g₁ s) (h₀ : ∀ α ∈ E, τ₀' α = τ₀ α) (h₁ : ∀ α ∈ E, τ₁' α = τ₁ α) : IsOrientedProduct τ₀' τ₁' E E₀ E₁ g g₀ g₁ s where
  carrier := h.carrier
  carrier₀ := h.carrier₀
  carrier₁ := h.carrier₁
  dim₀ := h.dim₀
  dim₁ := h.dim₁
  dim := h.dim
  sign a₀ a₁ l₀ l₁ e₀ e₁ v w hv hw :=
    h.sign a₀ a₁ l₀ l₁ e₀ e₁ v w (fun i => ⟨(h₀ _ (v i).2).symm.trans (hv i).1, (h₁ _ (v i).2).symm.trans (hv i).2⟩) fun i => ⟨(h₀ _ (w i).2).symm.trans (hw i).1, (h₁ _ (w i).2).symm.trans (hw i).2⟩

end Opposite

/-! ## 2. The branches -/

open Polyfold.SBLocalization Linearization15 StrongBundle EpGroupoid

section Branches

variable {A : SEP.{u}} {f : A.Obj → A.W} {hf : A.B.IsScFredholmSection f} {Λ : A.W → ℚ≥0} {x x₀ x₁ : A.X.PObj.Level 1} {τ₀ τ₀' : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₀} {τ₁ τ₁' : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₁}
  {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hx₀ : A.X.PObj.levelVal 1 x₀ ∈ A.X.PObj.smoothSet} {hx₁ : A.X.PObj.levelVal 1 x₁ ∈ A.X.PObj.smoothSet}
  {o : Orx f hf (A.X.PObj.levelVal 1 x) hx} {o₀ : Orx f hf (A.X.PObj.levelVal 1 x₀) hx₀} {o₁ : Orx f hf (A.X.PObj.levelVal 1 x₁) hx₁} {s : ℚ}

/-- The oriented kernels which occur in a product are not empty. -/
theorem linOr_ne_junk {K : Submodule ℝ (A.X.PObj.tangentFiber x)} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (h : (linOr hf hx o L).carrier = Subtype.val '' (K : Set (A.X.PObj.tangentFiber x))) : linOr hf hx o L ≠ ⟨0, ∅, ∅⟩ := fun e => by
  rw [e] at h
  exact (h.symm.subset ⟨0, K.zero_mem, rfl⟩ : _ ∈ (∅ : Set _))

theorem IsBranchProduct.opposite₀ (h : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁ s) {o₀' : Orx f hf (A.X.PObj.levelVal 1 x₀) hx₀} (hne : o₀' ≠ o₀) : IsBranchProduct hf Λ τ₀ τ₁ o o₀' o₁ (-s) := by
  obtain ⟨κ, h1, h2⟩ := h
  exact ⟨κ, fun L hL => ⟨(h1 L hL).1, (h1 L hL).2.1, (h1 L hL).2.2.opposite₀ ((linOr_opposite hf hx₀ hne _).resolve_right fun e => linOr_ne_junk (h1 L hL).2.2.carrier₀ e.1)⟩, h2⟩

theorem IsBranchProduct.opposite₁ (h : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁ s) {o₁' : Orx f hf (A.X.PObj.levelVal 1 x₁) hx₁} (hne : o₁' ≠ o₁) : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁' (-s) := by
  obtain ⟨κ, h1, h2⟩ := h
  exact ⟨κ, fun L hL => ⟨(h1 L hL).1, (h1 L hL).2.1, (h1 L hL).2.2.opposite₁ ((linOr_opposite hf hx₁ hne _).resolve_right fun e => linOr_ne_junk (h1 L hL).2.2.carrier₁ e.1)⟩, h2⟩

/-- **For all orientations at `x₀`, `x₁` the relation holds with the sign `s` or `-s`.** -/
theorem IsBranchProduct.exists_sign (h : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁ s) (o₀' : Orx f hf (A.X.PObj.levelVal 1 x₀) hx₀) (o₁' : Orx f hf (A.X.PObj.levelVal 1 x₁) hx₁) : ∃ s', (s' = s ∨ s' = -s) ∧ IsBranchProduct hf Λ τ₀ τ₁ o o₀' o₁' s' := by
  by_cases h0 : o₀' = o₀ <;> by_cases h1 : o₁' = o₁
  · subst h0 h1; exact ⟨s, Or.inl rfl, h⟩
  · subst h0; exact ⟨-s, Or.inr rfl, h.opposite₁ h1⟩
  · subst h1; exact ⟨-s, Or.inr rfl, h.opposite₀ h0⟩
  · exact ⟨s, Or.inl rfl, neg_neg s ▸ (h.opposite₀ h0).opposite₁ h1⟩

/-- **The relation depends on `τ₀`, `τ₁` only through their values on the tangent spaces `ker L ∩ T^R_xX`** of the boundaries of the branches. -/
theorem IsBranchProduct.congr (h : IsBranchProduct hf Λ τ₀ τ₁ o o₀ o₁ s) (h₀ : ∀ L ∈ (linearization f Λ x).support, ∀ α ∈ LinearMap.ker L ⊓ A.X.PObj.redFiber x, τ₀' α = τ₀ α) (h₁ : ∀ L ∈ (linearization f Λ x).support, ∀ α ∈ LinearMap.ker L ⊓ A.X.PObj.redFiber x, τ₁' α = τ₁ α) :
    IsBranchProduct hf Λ τ₀' τ₁' o o₀ o₁ s := by
  obtain ⟨κ, h1, h2⟩ := h
  exact ⟨κ, fun L hL => ⟨(h1 L hL).1, fun α hα => by rw [h₀ L hL α hα, h₁ L hL α hα]; exact (h1 L hL).2.1 α hα, (h1 L hL).2.2.congr (h₀ L hL) (h₁ L hL)⟩, h2⟩

end Branches

end SFT
