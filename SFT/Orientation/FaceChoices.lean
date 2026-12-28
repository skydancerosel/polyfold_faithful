import SFT.Orientation.NeckChartStack
import SFT.Orientation.FaceCommonTransport
import SFT.Orientation.CentreFloorIso

/-!
# Two choices near a face: long necks, and no end at an interface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The comparison of a glued building with the building with two floors (`CentreSetup.face_gluing_conditions`) has two hypotheses which are no properties of the germ of variations. They are given by choices.

* **`GluedMaps.eventually_long`**: `|r₀| + 2 ≤ R` for all pairs. The number `r₀` belongs to the stabilization of the centre, so it is chosen before the glued building; the inequality holds for all small gluing parameters. It is a condition `∀ᶠ k in comap w (𝓝 0), R k`, as in the hypothesis `hR` of `ChartTriv.exists_commonPoint_transport`, so it can be added to the conditions on the point near the face.
* **`BuildingData.free_of_top_eq_zero`**: a building with one floor has no end at an interface: every end is a free end, positive or negative. This is so for the building `y` near a face, for each number of breaking orbits, zero included, and with trivial cylinders on the floors: only the number of floors of `y` is used. So the predicate `p` ("the end is at an interface") is false at all ends of `y`, and `p := fun _ => False` may be used.
* **`exists_equiv_noEnd`**, **`noEnd_of_equiv`**: the isomorphism `𝔞' v = (𝔞 v, 0)` onto the sections with constants at the ends with `p` exists for this `p`, and it exists for no other `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Long necks -/

/-- **The necks are longer than any given number**, for all small gluing parameters and for all pairs. The number of the pairs may be zero. -/
theorem Orientation.GluedMaps.eventually_long {X : ChartData δ} {M : ℕ} {e : Fin M ≃ Pr X.B} {κ : Type} {𝒢 : GluedMaps (agrees_cen X) κ} {w : κ → GlPar X} (hw : ∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t)) (r₀ : ℝ) :
    ∀ᶠ t in comap w (𝓝 0), ∀ i, |r₀| + 2 ≤ 𝒢.R e t i :=
  eventually_all.2 fun i => (GluedMaps.tendsto_R hw i).eventually_ge_atTop _

/-! ## 2. The ends of a building with one floor -/

/-- **A building with one floor has no end at an interface.** -/
theorem BuildingData.free_of_top_eq_zero {X : ChartData δ} (hT : X.B.top = 0) (y : (endSystem δ X.hB).Γ) : y.1 ∈ X.B.neg ∪ X.B.pos := by
  have h0 : ∀ z z', ¬ X.B.IsIface z z' := fun z z' h => by
    have h1 := h.2
    have h2 := X.hB.floor_le z'
    omega
  rcases y.2 with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
  · exact Or.inr h
  · exact (h0 _ _ h).elim
  · exact Or.inl h
  · exact (h0 _ _ h).elim

/-- **The isomorphism `𝔞' v = (𝔞 v, 0)`** if no end has `p`, as for `p := fun _ => False`: there are no constants to add. -/
theorem Orientation.exists_equiv_noEnd {Γ A B : Type*} [Fintype Γ] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {p : Γ → Prop} [DecidablePred p] (hp : ∀ x, ¬p x) (𝔞 : A ≃L[ℝ] B) :
    ∃ 𝔞' : A ≃L[ℝ] B × ({x // p x} → ℝ × ℝ), ∀ v, 𝔞' v = (𝔞 v, 0) := by
  have : IsEmpty {x // p x} := ⟨fun x => hp x.1 x.2⟩
  exact ⟨𝔞.trans (inlEquiv B ({x // p x} → ℝ × ℝ)), fun _ => rfl⟩

/-- Conversely, if `v ↦ (𝔞 v, 0)` is an isomorphism, then no end has `p`. -/
theorem Orientation.noEnd_of_equiv {Γ A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {p : Γ → Prop} {𝔞 : A → B} {𝔞' : A ≃L[ℝ] B × ({x // p x} → ℝ × ℝ)} (h : ∀ v, 𝔞' v = (𝔞 v, 0)) (x : Γ) : ¬p x := fun hx => by
  have h1 := h (𝔞'.symm (0, fun _ => (1, 0)))
  rw [𝔞'.apply_symm_apply] at h1
  exact one_ne_zero (congrArg Prod.fst (congrFun (congrArg Prod.snd h1) ⟨x, hx⟩))

end SFT
