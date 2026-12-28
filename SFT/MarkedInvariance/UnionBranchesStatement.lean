import SFT.MarkedInvariance.UnionCutsNear
import SFT.MarkedInvariance.UnionCoords
import SFT.Marked.JoinFormula

/-!
# The weighted oriented branches at a union: the statement

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 17 and 18.3.

* `IsUnionBranches`: the weighted oriented branches at `x` are the fibre products of those at `x₀ = x₁ ⊔ c` and `x₁ = x₂ ⊔ c` over the branch at `x₂ = c`, through linear maps `τ₀`, `τ₁`, `τ₂` and with a sign `s`.
* `unionSign`: `(-1)^{|N₂||P₁|}`, for the lists of the orbits at the ends.
* `HasUnionBranches`: near an object over a solution with one floor this holds at all solutions `y`, through the derivatives of the cut maps, always with the same sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

section General

variable {A : SEP.{u}} {f : A.Obj → A.W}

open Classical in
/-- **The weighted oriented branches at `x` are the fibre products of those at `x₀` and `x₁` over `x₂`**, through the linear maps `τ_b` and with the sign `s`; `κ` gives the three parts of a branch. The frame of a kernel at `x` consists of vectors `a`, of vectors `b` which are `0` at `x₀` and `x₂`, and of vectors `c` which are `0` at `x₁` and `x₂`. -/
def IsUnionBranches (hf : A.B.IsScFredholmSection f) (Λ : A.W → ℚ≥0) {x : A.X.PObj.Level 1} {xb : Fin 3 → A.X.PObj.Level 1} (τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)) {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet}
    (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (ob : ∀ b, Orx f hf (A.X.PObj.levelVal 1 (xb b)) (hxb b)) (s : ℚ) : Prop :=
  (∀ α, τ 0 α = 0 → τ 1 α = 0 → α = 0) ∧
  ∃ κ : (A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) → ∀ b, (A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}),
    (∀ L ∈ (linearization f Λ x).support, (∀ b, κ L b ∈ (linearization f Λ (xb b)).support) ∧ (∀ α, L α = 0 → ∀ b, κ L b (τ b α) = 0) ∧
      ∀ {m q p : ℕ} (a : Fin m → A.X.PObj.tangentFiber x) (b : Fin q → A.X.PObj.tangentFiber x) (c : Fin p → A.X.PObj.tangentFiber x), (∀ i, L (a i) = 0) → (∀ i, L (b i) = 0) → (∀ i, L (c i) = 0) →
        (∀ i, τ 0 (b i) = 0 ∧ τ 2 (b i) = 0) → (∀ i, τ 1 (c i) = 0 ∧ τ 2 (c i) = 0) →
        LinearIndependent ℝ (Fin.append (fun i => τ 0 (a i)) fun i => τ 0 (c i)) → LinearIndependent ℝ (Fin.append (fun i => τ 1 (a i)) fun i => τ 1 (b i)) → LinearIndependent ℝ (fun i => τ 2 (a i)) →
        m + q + p = finrank ℝ (LinearMap.ker L) → m + p = finrank ℝ (LinearMap.ker (κ L 0)) → m + q = finrank ℝ (LinearMap.ker (κ L 1)) → m = finrank ℝ (LinearMap.ker (κ L 2)) →
        frameSign (linOr hf hx o L) (fun i => (Fin.append (Fin.append a b) c i).1) = s * frameSign (linOr hf (hxb 0) (ob 0) (κ L 0)) (fun i => (Fin.append (fun i => τ 0 (a i)) (fun i => τ 0 (c i)) i).1) *
          frameSign (linOr hf (hxb 1) (ob 1) (κ L 1)) (fun i => (Fin.append (fun i => τ 1 (a i)) (fun i => τ 1 (b i)) i).1) * frameSign (linOr hf (hxb 2) (ob 2) (κ L 2)) fun i => (τ 2 (a i)).1) ∧
    ∀ K : ∀ b, (A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}), (∀ b, K b ∈ (linearization f Λ (xb b)).support) → (∑ L ∈ (linearization f Λ x).support, if κ L = K then linearization f Λ x L else 0) = ∏ b, linearization f Λ (xb b) (K b)

end General

/-- The sign `(-1)^{|N₂||P₁|}` for lists of orbits. -/
def unionSign (par : orbits H → ZMod 2) (N₂ P₁ : List (OrbitsStar H)) : ℚ := Weyl.χ ((N₂.map (opar par)).sum * (P₁.map (opar par)).sum)

variable (𝒰 Λ) in
/-- **The weighted oriented branches at all solutions `y` near `x`**, through the derivatives of the cut maps. The lists `N₁`, `P₁` and `N₂`, `P₂` are the orbits at the ends of the two parts; `o` belongs to `N₂ N₁`, `P₂ P₁`, and `o_b` to the lists of the part `b`. -/
def HasUnionBranches (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) : Prop :=
  ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (W₁ W₂ : Set α.dom.S) (hW : α.IsSplit h W₁ W₂), IsSolutionFor 𝒰 Λ α → ∀ (x : R.S.A.X.PObj.Level 1), R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → ∀ (C : UnionCuts R hW x)
    (N₁ P₁ N₂ P₂ : List (OrbitsStar H)), (Building.part hW.left).cls.1.2.2.1 = N₁ → (Building.part hW.left).cls.1.2.2.2 = P₁ → (Building.part hW.right).cls.1.2.2.1 = N₂ → (Building.part hW.right).cls.1.2.2.2 = P₂ →
    ∀ (V : Set R.S.A.Obj) (Vb : Fin 3 → Set R.S.A.Obj), IsOpen V → R.S.A.X.PObj.levelVal 1 x ∈ V → (∀ b, R.S.A.X.PObj.levelVal 1 (C.F.xb b) ∈ Vb b) →
    ∀ (o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy) (ob : ∀ (_ : Fin 3) y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy),
      IsListOrientation R hn hR 𝔉 V (N₂ ++ N₁) (P₂ ++ P₁) o → IsListOrientation R hn hR 𝔉 (Vb 0) N₁ P₁ (ob 0) → IsListOrientation R hn hR 𝔉 (Vb 1) N₂ P₂ (ob 1) → IsListOrientation R hn hR 𝔉 (Vb 2) [] [] (ob 2) →
      (∀ b, IsOrientationOver (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) (Vb b) (ob b)) →
      ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → (∀ b, IsOneSol R 𝒰 Λ (C.cut b a)) ∧ ∀ (y : R.S.A.X.PObj.Level 1) (yb : Fin 3 → R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hy : R.S.A.X.PObj.levelVal 1 y ∈ C.O)
        (hk : ∀ b, C.cut b (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 (yb b)) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (yb b) ∈ R.S.A.X.PObj.smoothSet),
        IsUnionBranches (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (fun b => C.D b hy (hk b)) (o _ hs) (fun b => ob b _ (hsb b)) (unionSign 𝔉.orbPar N₂ P₁)

end SFT
