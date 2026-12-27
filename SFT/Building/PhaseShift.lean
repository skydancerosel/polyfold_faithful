/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.AngleChange

/-!
# Phases at the free punctures which differ by integers

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1, 8 and Section 17.

* `shiftPhase κ`: the integers `κ_z` are added to the phases at the free punctures `z`.
* `mapOf_shiftZ`, **`glueTuple_shiftG`**: the map and the glued building do not change.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}

/-- The integers `κ_z` are added to the phases at the free punctures. -/
def shiftPhase (κ : FreePunct B → ℤ) (m : NPar B) : NPar B := (m.1, fun z => ((m.2 z).1, (m.2 z).2 + κ z))

theorem stdMap_shiftPhase (𝔅 : BuildingDisks B) (L : BaseLoops B N) (κ : FreePunct B → ℤ) (m : NPar B) (y : (NodedSurface.sigma Y).S) : stdMap 𝔅 L (shiftPhase κ m) y = stdMap 𝔅 L m y := by
  refine finsum_congr fun a => ?_
  rcases a with z | z | z
  · rfl
  · rfl
  · have key : ∀ t : ℝ, ((t + ((m.2 z).2 + κ z) : ℝ) : S¹) = ((t + (m.2 z).2 : ℝ) : S¹) := fun t => circle_eq_iff.2 ⟨κ z, by ring⟩
    simp only [endPart, endTerm, shiftPhase, PEnd.cst, PEnd.phase, key]

variable (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The same for the parameters of the maps. -/
def shiftZ (κ : FreePunct B → ℤ) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  haveI := hB.fintypeFree
  ZSp.mk (shiftPhase κ (ZSp.par v)) (ZSp.rest v)

theorem mapOf_shiftZ (𝔅 : BuildingDisks B) (L : BaseLoops B N) (κ : FreePunct B → ℤ) (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : mapOf δ 𝔅 L hB (shiftZ hB κ v) y = mapOf δ 𝔅 L hB v y := by
  let _ := hB.fintypeFree
  rw [mapOf_eq, mapOf_eq, shiftZ, ZSp.par_mk, ZSp.rest_mk, stdMap_shiftPhase]

theorem angleOf_shiftZ (𝔅 : BuildingDisks B) (κ : FreePunct B → ℤ) (v : (ZSp δ hB N) 0) (z z' : (NodedSurface.sigma Y).S) : angleOf δ 𝔅 hB (shiftZ hB κ v) z z' = angleOf δ 𝔅 hB v z z' := rfl

theorem continuous_shiftZ (κ : FreePunct B → ℤ) : Continuous (shiftZ (N := N) hB κ) := by
  let _ := hB.fintypeFree
  have h1 : Continuous fun v : (ZSp δ hB N) 0 => ZSp.par v := continuous_fst
  have h2 : Continuous fun v : (ZSp δ hB N) 0 => ZSp.rest v := continuous_snd
  exact Continuous.prodMk (Continuous.prodMk (continuous_fst.comp h1) (continuous_pi fun z => ((continuous_apply z).comp (continuous_snd.comp h1)).fst.prodMk (((continuous_apply z).comp (continuous_snd.comp h1)).snd.add continuous_const))) h2

/-- The same for the parameters `(r, a, ũ)`. -/
def shiftG (κ : FreePunct B → ℤ) (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := (x.1, x.2.1, shiftZ hB κ x.2.2)

theorem gluePar_shiftG (κ : FreePunct B → ℤ) (x : (GSp δ hB N) 0) : gluePar (shiftG hB κ x) = gluePar x := by
  rw [gluePar_eq_parOf, gluePar_eq_parOf]
  refine congrArg parOf (funext fun p => ?_)
  unfold glPar
  rfl

theorem shiftedMap_shiftG (𝔅 : BuildingDisks B) (L : BaseLoops B N) (κ : FreePunct B → ℤ) (x : (GSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : shiftedMap 𝔅 L (shiftG hB κ x) y = shiftedMap 𝔅 L x y := by
  by_cases hy : y ∈ B.punct
  · rw [shiftedMap_punct hB 𝔅 L _ hy, shiftedMap_punct hB 𝔅 L _ hy]
    exact congrArg₂ (· + ·) rfl (stdMap_shiftPhase 𝔅 L κ (shiftPar hB (gluedShift x.1) (ZSp.par x.2.2)) y)
  · rw [shiftedMap_apply 𝔅 L _ hy, shiftedMap_apply 𝔅 L _ hy]
    exact congrArg (tShift _) (mapOf_shiftZ hB 𝔅 L κ x.2.2 y)

/-- **The glued building does not change.** -/
theorem glueTuple_shiftG (𝔅 : BuildingDisks B) (L : BaseLoops B N) (κ : FreePunct B → ℤ) (β : ℝ → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) :
    glueTuple hB 𝔅 L β hk (shiftG hB κ x) = glueTuple hB 𝔅 L β hk x :=
  (glueTuple_eq_glueWith hB 𝔅 L β hk _).trans ((congrArg₂ (glueWith β 𝔅.𝒟 hk (withAngles δ B 𝔅 hB x.2.2) L.emb x.1) (gluePar_shiftG hB κ x) (funext fun y => shiftedMap_shiftG hB 𝔅 L κ x y)).trans (glueTuple_eq_glueWith hB 𝔅 L β hk x).symm)

end SFT
