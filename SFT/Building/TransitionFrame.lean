import SFT.Building.HeightNecks
import SFT.Building.PunctureTransition

/-!
# The transition between two charts: the new map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10.

Let `φ_p : S_{ã(p)} → S'_{ã'(p)}` be the isomorphisms of `MovedPoints`, `w_p` the glued map of the first family, and `lev_j(p)` the shifts of the floors of the second building. The map `ũ'(p)` of the
second model is, away from the necks which are glued, `y ↦ (-lev_j(p)) ∗ w_p(φ_p⁻¹(y))` on the floor `j`.

* `MovedPoints.oldVal`: `w_p(φ_p⁻¹(y))`; **`MovedPoints.newVal`**: `(-lev_j(p)) ∗ w_p(φ_p⁻¹(y))`, `y` on the floor `j`, with values in the ambient space of the first embedding.
* `oldVal_eq`: the value at a representative of `φ_p⁻¹(y)`; **`newVal_eq`**: on the floors `i`, `j` it is `(-σ_{ij}(p)) ∗ ũ`, `ũ` the value of the first model before the shift by `s_i`.
* **`Heights.newVal_shift`**: `s'_j(p) ∗ newVal` is `(-d) ∗ w_p(φ_p⁻¹(y))` with one number `d` for all floors which are glued to each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) (lam' : Fin (B'.top + 1) → ℝ)

/-- **`w_p(φ_p⁻¹(y))`**, for `y` on the piece `e(c)` of the second building. -/
def oldVal (p : (𝓕.PSp N hB) 0) (c : I) (y : (Y' (D.e c)).S) : Tgt N :=
  𝓕.gval L β p c ((D.g c).inv (D.tau K' (p, M.x p) c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) y))

/-- **The new map** `(-lev_j(p)) ∗ w_p(φ_p⁻¹(y))`, `j` the floor of `y`. -/
def newVal (p : (𝓕.PSp N hB) 0) (c : I) (y : (Y' (D.e c)).S) : Tgt N := tShift (-M.lev lam' p (flo hB' ⟨D.e c, y⟩)) (M.oldVal p c y)

/-- The value at a representative `x` of `φ_p⁻¹(y)`. -/
theorem oldVal_eq (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) {c : I} {y : (Y' (D.e c)).S} {x : (Y c).S} (hx : x ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c))
    (h : (D.g c).inv (D.tau K' (p, M.x p) c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) y) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) x) :
    M.oldVal p c y = repVal 𝓕.𝔅 L β p.1 ⟨c, x⟩ :=
  (congrArg (𝓕.gval L β p c) h).trans (gval_proj hβ (M.glue p hp) (M.param p hp) hx)

/-- If `w_p(φ_p⁻¹(y)) = s_i(p) ∗ u`, then the new map is `(-σ_{ij}(p)) ∗ u`. -/
theorem newVal_eq {p : (𝓕.PSp N hB) 0} {c : I} {y : (Y' (D.e c)).S} {i : Fin (B.top + 1)} {u : Tgt N} (h : M.oldVal p c y = tShift (gluedShift p.1.1 i) u) :
    M.newVal lam' p c y = tShift (-M.sh lam' p i (flo hB' ⟨D.e c, y⟩)) u := by
  rw [newVal, h]
  refine Prod.ext ?_ rfl
  simp only [tShift, sh]; ring

variable {M lam'} in
/-- **The new map with the shifts `s'_j` is `(-d) ∗ w_p ∘ φ_p⁻¹`**, `d` the shift at the lowest floor glued to `j`. -/
theorem Heights.newVal_shift (T : M.Heights lam') {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W) (hr : ∀ l, 0 ≤ p.1.1 l) (c : I) (y : (Y' (D.e c)).S) :
    tShift (gluedShift (M.newR lam' p) (flo hB' ⟨D.e c, y⟩)) (M.newVal lam' p c y) =
      tShift (-M.lev lam' p (floorBottom (M.newR lam' p) (flo hB' ⟨D.e c, y⟩))) (M.oldVal p c y) := by
  have h := gluedShift_of_levels (f := M.lev lam' p) (fun l h => T.expProfile_newR hp hr h) (flo hB' ⟨D.e c, y⟩)
  refine Prod.ext ?_ rfl
  simp only [newVal, tShift]; rw [h]; ring

end MovedPoints

end BuildingFamily

end SFT
