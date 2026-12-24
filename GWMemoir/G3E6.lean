import GWMemoir.G3A4
import GWMemoir.G3G1
import GWMemoir.G3D7

/-!
# The value `-(1/24) ∫ α` in genus `1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, for the space
`Z` of the null-homotopic stable maps of genus `1` with one marked point into `E/Λ`, `dim E = 2`,
with a constant compatible complex structure `J₀`, and the section `∂̄_{J₀}` with its natural
orientation.

* `g3eInput`: the branches `t β b`, `b = g3Br`, are transversal and the frame `(b₀, J₀ b₀)` of the
  sheet of the constant maps on `T_{τs}` has the signed weight `-(2/24)`.
* **`g3g_main`**: the integral of `ev^*α` over every admissible perturbation of `∂̄_{J₀}` with the
  natural orientation is `-(1/24) ∫_{E/Λ} α`, and such perturbations exist.
* **`g3g_main_std`**: for `ℝ²/ℤ²`, `J₀(x, y) = (-y, x)` and `dx ∧ dy` it is `-1/24`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Main

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ) [Fact L.Cocompact]
  {b₀ : OrthonormalBasis (Fin 2) ℝ E} (hb : b₀ 1 = J₀ (b₀ 0))

include hb in
/-- **The branches `t β b` have the properties of `G3eInput`** for all scalar data `N`, `e₀ ≠ 0` and
an orthonormal basis `(b₀, J₀ b₀)`. -/
theorem g3eInput (N : G3Num) {e₀ : E} (he : e₀ ≠ 0) :
    G3eInput L hsq hskew hδ0 hδ X N e₀ k' δ' b₀ := by
  have hE : finrank ℝ E = 2 := by rw [finrank_eq_card_basis b₀.toBasis, Fintype.card_fin]
  exact G3eInput.of_weight L hsq hskew hδ0 hδ X N he k' δ' hE
    ⟨0, fun hβ ht T hT => g3Br_frWt L hsq hskew hδ0 hδ X N k' δ' he hE ht.ne' hβ
      (g3dCx_g2fOr L hsq hskew hδ0 hδ X k' δ') hT b₀ hb 0⟩

include hb in
/-- **Memoir Theorem 1.12 with the value of the integral** in genus `1`, class `0`, one marked
point, target `E/Λ`, `dim E = 2`: for every pair `(n, U)` which controls compactness there are
admissible perturbations of `∂̄_{J₀}` which inherit its natural orientation, and for each of them
and every smooth `2`-form `α` on `E/Λ`, `∫ ev^*α = ∮ ev^*α = -(1/24) ∫_{E/Λ} α`, where `E/Λ` has the
orientation of `(b₀, J₀ b₀)`.  Such pairs exist (`G2gAux.exists_control_zero`), and such bases
(`g3e_exists_basis`). -/
theorem g3g_main (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) :
    G3gValue L hsq hskew hδ0 hδ X k' δ' α hα (-(1 / 24) * g1wTInt L b₀ α) := by
  obtain ⟨N, -⟩ := g3Num_exists (1 / 8) (by norm_num) (by norm_num)
  have hE : finrank ℝ E = 2 := by rw [finrank_eq_card_basis b₀.toBasis, Fintype.card_fin]
  have he : b₀ 0 ≠ 0 := b₀.toBasis.ne_zero 0 ∘ fun h => by rw [b₀.coe_toBasis]; exact h
  exact g3gValue_of L hsq hskew hδ0 hδ X N he k' δ' hE
    (g3eInput L hsq hskew hδ0 hδ X k' δ' hb N he) hα rfl

end Main

/-- **The value `-1/24`** for `ℝ²/ℤ²`, `J₀(x, y) = (-y, x)` and `α = dx ∧ dy`, `∫ dx ∧ dy = 1`: the
auxiliary data exist, and for all of them and every pair which controls compactness there are
admissible perturbations of `∂̄_{J₀}` with the natural orientation, and the integral of
`ev^*(dx ∧ dy)` over each of them is `-1/24`. -/
theorem g3g_main_std :
    Nonempty (G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) ∧
      ∀ (X : G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) (k' : ℕ) (δ' : ℝ),
        G3gValue (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.2
          X k' δ' g1wDxDy contMDiffForm_g1wDxDy (-(1 / 24)) := by
  refine ⟨g2gAux_nonempty _ _ _, fun X k' δ' => ?_⟩
  obtain ⟨N, -⟩ := g3Num_exists (1 / 8) (by norm_num) (by norm_num)
  have he : g1wStdON 0 ≠ 0 := g1wStdON.toBasis.ne_zero 0 ∘ fun h => by
    rw [g1wStdON.coe_toBasis]; exact h
  exact g3g_value_std X N he k' δ' (g3eInput (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1)
    nodeWeights_spec.1 nodeWeights_spec.2.2 X k' δ' g3g_stdJ.symm N he)

end GWMemoir
