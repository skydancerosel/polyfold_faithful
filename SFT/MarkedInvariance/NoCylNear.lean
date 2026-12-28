import SFT.Invariance.AreaTriv
import SFT.Orientation.KeptPoints

/-!
# Trivial cylinders near a building without interfaces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2 and 11.1.

* **`ChartTriv.eventually_not_isTrivialCyl`**: if the building over `x` has one floor and no component which is a trivial cylinder, then the same holds for the buildings over all objects near `x`; nodes may be opened.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **Near an object whose building has one floor and no trivial cylinders the buildings have no trivial cylinders.** -/
theorem ChartTriv.eventually_not_isTrivialCyl {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (h0 : (T.bld x).data.top = 0) (h : ∀ z, ¬ (T.bld x).data.IsTrivialCyl z) : ∀ᶠ y in 𝓝 x, ∀ z, ¬ (T.bld y).data.IsTrivialCyl z := by
  obtain ⟨T₀, hc, -, V, hV, hVo, hxV, hA⟩ := exists_triv_sameAreas R x
  have key : ∀ (p : T₀.i.X.Sp 0) (hp : p ∈ T₀.i.X.O), p = T₀.i.X.center → Nonempty (Building.Iso (SFT.bld T₀.i.X.hB) (T₀.i.X.glued p hp)) := by
    rintro p hp rfl
    exact ⟨T₀.i.X.exists_isoCenter.choose⟩
  obtain ⟨f⟩ := key _ (T₀.pt x).2 hc
  obtain ⟨g⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans (buildingClass_bld T T.mem).symm)
  have f' := f.trans g
  have h1 : T₀.i.X.B.top = 0 := f'.top.symm.trans h0
  have h2 : ∀ z, ¬ T₀.i.X.B.IsTrivialCyl z := fun z hz => h _ ((Building.isTrivialCyl_iso f' z).2 hz)
  filter_upwards [hVo.mem_nhds hxV, T.iso.base.isOpen_source.mem_nhds T.mem] with y hy hy' z hz
  obtain ⟨k⟩ := buildingClass_eq.1 ((buildingClass_bld T hy').trans (buildingClass_bld T₀ (hV hy)).symm)
  exact not_isTrivialCyl_glued (T₀.pt y).2 (fun y hy => absurd hy (h2 y)) (fun m => absurd m.2 (by omega)) (hA y hy) _ ((Building.isTrivialCyl_iso k z).2 hz)

end SFT
