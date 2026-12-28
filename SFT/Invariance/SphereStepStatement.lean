import SFT.Invariance.BlockInvariants
import SFT.Invariance.SphereSolutions

/-!
# The data of a class after the replacement of the marked sphere: the statement

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18.

Let `Λ₀` be a functor over an open set `V₀` of buildings with a marked sphere, and `d` a family of discs at the free punctures. For `q ∈ Q` let `r_q` be the replacement of the map on the marked sphere by the constant map with the value `q`. Here the functor `Λ₀ ∘ r_q` and the discs `d ∘ r_q` are considered.

* `discVia`: the discs `d ∘ r_q`.
* **`ViaSphereStep`**: the statement that `Λ₀ ∘ r_q` and `d ∘ r_q` give data for the class `b` with all conditions of the recursion, which do not depend on the map on the marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

open Classical in
/-- **The discs `d ∘ r_q`**: at a building with a marked sphere the discs of the building whose marked sphere is constant with the value `q`. -/
def discVia (q : Q) (d : DiscFam δ) : DiscFam δ := fun α => if h : α.IsMarked then d (α.setSphere h q) else d α

theorem discVia_apply (q : Q) (d : DiscFam δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) : discVia q d α = d (α.setSphere h q) := dif_pos h

/-- The last value counts. -/
theorem discVia_setSphere (q q' : Q) (d : DiscFam δ) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) : discVia q d (α.setSphere h q') = discVia q d α := by
  rw [discVia_apply q d h]
  refine (discVia_apply q d (h.setSphere q')).trans ?_
  have key : ∀ {β : Building H 3 (δ.δ 0).δ} (e : α.setSphere h q = β) (h1 : β.dom = α.dom), HEq (d β) (d (α.setSphere h q)) := fun e _ => by rw [e]
  exact eq_of_heq (key (setSphere_setSphere h (h.setSphere q')).symm rfl)

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The data for `Λ₀ ∘ r_q`**, a statement. Let `Λ₀` be a multisection over the open set `V₀` of buildings of the class `b` with a marked sphere, whose vectors vanish on the marked sphere; let its solutions form a compact set, and let those with several floors be the products of solutions; let `Λ₀` have the collar formula and `d` be coherent at the products of solutions, and let `d` be a field of discs near the solutions. If `Λ₀ ∘ r_q` is in general position, then there are data for the class `b` with this functor and with the discs `d ∘ r_q`, which do not depend on the map on the marked sphere. -/
def ViaSphereStep (R : CRRep δ) (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : Prop :=
  letI := markedDataKeys δ
  ∀ (q : Q) (V₀ : Set (BldSpace δ)) (Λ₀ : FormSpace δ → ℚ≥0) (V : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsOpen V₀ → (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ V₀ → Position.Mem .block b α) →
    (sphereClass R).IsOver (R.over V₀) (pullΛ R Λ₀) → IsCompact (ClassData.sols ⟨V₀, V₀, Λ₀, d⟩) →
    (∀ α : Building H 3 (δ.δ 0).δ, 1 ≤ α.data.top → ∀ s : ℝ, (buildingClass δ α, s) ∈ ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) →
    (∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → Position.Mem .block b α → buildingClass δ α ∈ V₀) →
    (∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H) → IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ₀ ∧ IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p d) →
    IsDiscField V d → (∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' ClassData.sols ⟨V₀, V₀, Λ₀, d⟩ → α ∈ V) →
    (∀ x, R.g x ∈ viaU q V₀ → floors δ (R.g x) = 0 → 0 < pullΛ R (viaSphere q Λ₀) (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (viaSphere q Λ₀)) x) →
    ∃ D : ClassData δ, StepData R stdRho 𝒟 ((.block, b) : Position × BClass H) D ∧ D.Up = viaU q V₀ ∧ D.Λ = viaSphere q Λ₀ ∧ D.d = discVia q d ∧ D.sols = ClassData.sols ⟨D.Up, D.Up, D.Λ, D.d⟩ ∧
      D.SphereFree ∧ D.HasSphereFreeDiscs ∧ (sphereClass R).IsOver (R.over D.Up) (pullΛ R D.Λ)

end SFT
