import SFT.Invariance.FloorGluing
import SFT.Invariance.BlockJoin

/-!
# A joined building is holomorphic on its trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 14.1.

* **`join_cylHolomorphic`**: if the floors `v`, `u` have no trivial cylinders, `join v u M` is holomorphic on its trivial cylinders: they are the added ones. There is no condition on `M`.
* **`IsFloorGerm.cylHolomorphic`**: so is the building over `x`, for a germ of variations whose parts are the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- **`join v u M` is holomorphic on its trivial cylinders**, if `v` and `u` have none. -/
theorem join_cylHolomorphic {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) :
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).CylHolomorphic := (stdCyl_join hv hu nv nu M).cylHolomorphic

/-- **The building over `x` is holomorphic on its trivial cylinders**, for a germ whose parts are the floors of a joined building. -/
theorem IsFloorGerm.cylHolomorphic {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
    {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {bv bu : 𝒥} (h : IsFloorGerm hv hu M T Tb 𝔤 bv bu) : (T.bld (R.S.A.X.PObj.levelVal 1 x)).CylHolomorphic :=
  let ⟨f⟩ := h.iso
  (join_cylHolomorphic hv hu M h.nv h.nu).iso f

end SFT
