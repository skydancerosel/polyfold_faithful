import SFT.Perturbation.DecompositionRatio
import SFT.Perturbation.InductionCollar

/-!
# Decompositions which depend continuously on the point of the chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

* `SurfCont`: a family of maps `T_q` into the surfaces of the members `x(q)` of a chart `X` is continuous at `(q₀, y)`: if `T_{q₀}(y) = [s]`, `s` neither a puncture nor nodal, then `T_q(y') = [s']` with `s'` near `s`, for `(q, y')` near `(q₀, y)`.
* **`NearDecompositionCont`**, a statement: the decompositions near `p` of `NearDecompositionId`, at a fixed depth `L`, can be chosen such that the gluing maps `Θ` depend continuously on the point `x` of the chart, on the discs at the free punctures which are not paired. The set of the paired punctures does not depend on `x`. It is not proved here.

*Why it is needed.* Let `y_c` be the pieces of a building near `q`, and `q` near `p`. The constants `κ` between the coordinates of the outer decomposition of `α` into the `y_c` and those of the inner decompositions of the `y_c` have to be bounded for `α → q`. If a free end of a piece of `p` runs through a trivial cylinder of `p`, then `κ` is of the size `1/|a|`,
where `a` is the gluing parameter of this interface at `q`. So the bound depends on `q`, but the tests and the depth `L` are chosen before `q`. The depth `L` cannot be chosen after `q`, since the necks of `q` are finite: `q` has a decomposition at the depth `L` only for `L` bounded in terms of `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Perturbation SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **Continuity of maps into the members of a chart**: the family `T_q : Z → Ψ(x(q))`, at the point `(q₀, y)`, for the parameters `q` with `x(q) ∈ O`. Nothing is asked if `T_{q₀}(y)` is a puncture or a nodal point. -/
def Perturbation.SurfCont (X : ChartData δ) {P : Type} [TopologicalSpace P] (x : P → X.Sp 0) {Z : Type} [TopologicalSpace Z] (T : ∀ q : P, Z → (surf X (x q)).S) (q₀ : P) (y : Z) : Prop :=
  ∀ s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (x q₀).1), s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts → T q₀ y = X.pr (x q₀) s → ∀ W ∈ 𝓝 s, ∀ᶠ w : P × Z in 𝓝 (q₀, y), x w.1 ∈ X.O → ∃ s' ∈ W, T w.1 w.2 = X.pr (x w.1) s'

/-- The family of the identities: `T_x(y) = [y]`. -/
theorem Perturbation.surfCont_pr (X : ChartData δ) {x₀ : X.Sp 0} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar x₀.1)) : SurfCont X id (fun x => X.pr x) x₀ y := fun s hs _ h W hW => by
  have h1 : y = s := MultiDisks.eq_of_proj_eq _ hy hs h
  filter_upwards [(continuous_snd.tendsto (x₀, y)).eventually (h1 ▸ hW : W ∈ 𝓝 y)] with w hw _ using ⟨w.2, hw, rfl⟩

section Collar

variable [CompactSpace Q] (ρ : EndStraightening H) (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ)

/-- **Decompositions near `p`, near the identity, which depend continuously on the point of the chart**, a statement. The choices are those of `NearDecompositionId`. For given `L` there are a set `𝒜` of free punctures of the pieces and maps `T_x`, such that for `x` near the centre there is a decomposition as in `NearDecompositionId`,
whose paired punctures are those of `𝒜`, with `Θ = T_x` on the discs `|h_z| < 1` at the other free punctures `z`; and for `x₀` near the centre `T` is continuous at `(x₀, y)`, `y` in such a disc, `y ≠ z`. The neighbourhoods of the centre may depend on `L`. -/
def NearDecompositionCont : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∃ (𝒜 : Set (Σ b, (NodedSurface.sigma (Xb b).Y).S)) (T : ∀ (x : X.Sp 0) (b), (NodedSurface.sigma (Xb b).Y).S → (surf X x).S),
        (∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
          ∃ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
            ∃ D : Decomposition ρ L db β α, D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧
              ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), ((⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) z)⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.A ↔ (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∈ 𝒜) ∧
                ((⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∉ 𝒜 → ∀ y ∈ ((Xb b).𝓕.𝔅.free z hz).source, ‖(Xb b).𝓕.𝔅.free z hz y‖ < 1 → Ψ₀.φ.φ (D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (q b) y)⟩) = T x b y)) ∧
        ∀ᶠ x₀ in 𝓝 X.center, x₀ ∈ X.O → ∀ b z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), (⟨b, z⟩ : Σ b, (NodedSurface.sigma (Xb b).Y).S) ∉ 𝒜 →
          ∀ y ∈ ((Xb b).𝓕.𝔅.free z hz).source, ‖(Xb b).𝓕.𝔅.free z hz y‖ < 1 → y ≠ z → SurfCont X id (fun x => T x b) x₀ y

variable {ρ p db}

/-- The continuous decompositions are decompositions near the identity. -/
theorem NearDecompositionCont.toId (h : NearDecompositionCont ρ p db) : NearDecompositionId ρ p db fun _ => True := by
  intro X Xb Φ Φb hX hXb
  filter_upwards [h X Xb Φ Φb hX hXb] with σ h1 U hU 𝒩
  filter_upwards [h1 U hU 𝒩] with L ⟨𝒜, T, h2, _⟩
  filter_upwards [h2] with x h3 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, h4, D, h5, h6, -⟩ := h3 hx
  exact ⟨α, Ψ₀, q, hq, β, Ψ, h4, D, h5, h6, trivial⟩

end Collar

end SFT
