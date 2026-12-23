import GWMemoir.NTGlueSmKEst

/-!
# The operator `D` at a node pair when it is not onto

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8, 4.23,
4.25 and 5.5, at a constant map from a nodal surface `Xs` of any genus, on the data
`P : NTSmNode J A δ h0 hmono` at a node pair.  In genus `0` the operator `D` is onto
(`NTSmGlobal`).  In general it has a cokernel, and `NTSmGlobal` is replaced by:

* **`G1xGlobal J δ h0 hmono P V`**: a finite-dimensional space `V` of smooth forms `W v`, which
  vanish in the two necks of the node pair for `s ≥ 2` (`s` the coordinate of the gluing, the
  block coordinate being `s + s₀`), such that `(x, v) ↦ D x + W v` is onto on every
  level and its kernel is the constants, with `v = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

/-- **The inputs on `D` of the whole surface, with a cokernel**: forms `W v`, `v ∈ V`, on every
level, which vanish in the necks `P.jx`, `P.jy` for `s ≥ 2`, such that `(x, v) ↦ D x + W v` is onto on every
level, and `D x + W v = 0` only for `v = 0` and `x` constant. -/
structure G1xGlobal (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] where
  /-- the forms which span a complement of the range of `D` -/
  W : ∀ n, V →ₗ[ℝ] fibreSc J A δ h0 hmono P.hdF n
  W_incl : ∀ n v, (fibreSc J A δ h0 hmono P.hdF).incl n (W (n + 1) v) = W n v
  W_neck_x : ∀ v k, ∀ᵐ p ∂cyl, A.s0 P.jx + 2 ≤ p.1 →
    (H.val ((W 0 v).1.2 (P.jx, k)) : ℝ × ℝ → ℝ) p = 0
  W_neck_y : ∀ v k, ∀ᵐ p ∂cyl, A.s0 P.jy + 2 ≤ p.1 →
    (H.val ((W 0 v).1.2 (P.jy, k)) : ℝ × ℝ → ℝ) p = 0
  onto : ∀ n (y : fibreSc J A δ h0 hmono P.hdF n),
    ∃ x v, ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF n x + W n v = y
  ker : ∀ x v, ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 x + W 0 v = 0 →
    v = 0 ∧ ∃ e : E, x = ntCstSc δ h0 hmono P.hdS e

end GWMemoir
