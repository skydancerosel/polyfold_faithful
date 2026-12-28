import SFT.Marked.OrientedProduct

/-!
# The weighted oriented branches at a face as products

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 15.1.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.4.

Let `T(f, Λ)(x) = ∑ σ_L · L` be the linearization of a perturbed section at a point `x` of a face, and let `τ₀ : T_xX → T_{x₀}X`, `τ₁ : T_xX → T_{x₁}X` be linear maps, such as the derivatives of the two cut maps.

* **`IsBranchProduct`**: the branches `L` at `x` have parts `κ(L) = (K₀, K₁)` among the branches at `x₀` and `x₁`. The maps `(τ₀, τ₁)` carry `ker L ∩ T^R_xX` to `ker K₀ × ker K₁`; the boundary orientation of the first is `s` times the product orientation of the second; and the sum of the weights of the `L` with the parts `(K₀, K₁)` is the product of the weights of `K₀` and `K₁`;
* `faceSign_eq_one_or`: the sign of a joined building is `± 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology NNRat
open Set Function Filter Module Polyfold Polyfold.MPolyfold

noncomputable section

universe u

namespace SFT

open SFT.Orientation Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle Polyfold.EpGroupoid Building

section Branches

variable {A : SEP.{u}} {f : A.Obj → A.W}

open Classical in
/-- **The weighted oriented branches at `x` are the products of those at `x₀` and `x₁`**, through the linear maps `τ₀`, `τ₁` and with the sign `s`. The function `κ` gives the two parts of a branch. -/
def IsBranchProduct (hf : A.B.IsScFredholmSection f) (Λ : A.W → ℚ≥0) {x x₀ x₁ : A.X.PObj.Level 1} (τ₀ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₀) (τ₁ : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber x₁)
    {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hx₀ : A.X.PObj.levelVal 1 x₀ ∈ A.X.PObj.smoothSet} {hx₁ : A.X.PObj.levelVal 1 x₁ ∈ A.X.PObj.smoothSet}
    (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (o₀ : Orx f hf (A.X.PObj.levelVal 1 x₀) hx₀) (o₁ : Orx f hf (A.X.PObj.levelVal 1 x₁) hx₁) (s : ℚ) : Prop :=
  ∃ κ : (A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) → (A.X.PObj.tangentFiber x₀ →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x₀}) × (A.X.PObj.tangentFiber x₁ →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x₁}),
    (∀ L ∈ (linearization f Λ x).support, ((κ L).1 ∈ (linearization f Λ x₀).support ∧ (κ L).2 ∈ (linearization f Λ x₁).support) ∧
      (∀ α ∈ LinearMap.ker L ⊓ A.X.PObj.redFiber x, τ₀ α ∈ LinearMap.ker (κ L).1 ∧ τ₁ α ∈ LinearMap.ker (κ L).2) ∧
        IsOrientedProduct τ₀ τ₁ (LinearMap.ker L ⊓ A.X.PObj.redFiber x) (LinearMap.ker (κ L).1) (LinearMap.ker (κ L).2) (A.X.PObj.boundaryOp (linOr hf hx o L)) (linOr hf hx₀ o₀ (κ L).1) (linOr hf hx₁ o₁ (κ L).2) s) ∧
      ∀ K₀ ∈ (linearization f Λ x₀).support, ∀ K₁ ∈ (linearization f Λ x₁).support,
        (∑ L ∈ (linearization f Λ x).support, if κ L = (K₀, K₁) then linearization f Λ x L else 0) = linearization f Λ x₀ K₀ * linearization f Λ x₁ K₁

end Branches

section Sign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The sign of a joined building is `± 1`.** -/
theorem faceSign_eq_one_or {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (par : orbits H → ZMod 2) : faceSign M d d' par = 1 ∨ faceSign M d d' par = -1 := by
  unfold Building.faceSign Weyl.koszul
  exact neg_one_pow_eq_or ℚ _

/-- The sign `(-1)^a · faceSign` is `± 1`. -/
theorem neg_one_pow_mul_faceSign_eq_one_or {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (par : orbits H → ZMod 2) (a : ℕ) : (-1) ^ a * faceSign M d d' par = 1 ∨ (-1) ^ a * faceSign M d d' par = -1 := by
  rcases neg_one_pow_eq_or ℚ a with h | h <;> rcases faceSign_eq_one_or M d d' par with h' | h' <;> rw [h, h'] <;> norm_num

end Sign

end SFT
