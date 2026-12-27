import SFT.Invariance.FloorGerm
import SFT.Invariance.FloorGluing

/-!
# The parts of a germ are the floors

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §13.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14.

* `restrictsToFloor_of_restrictsTo`: the restriction to a part of the partition into floors is the restriction to this floor;
* `HasFloors`: along the whole domain of a germ the part `b` is the floor `fl b`, and the values on the cylinders of forms which vanish there are `0`;
* **`HasFloors.isFloorGerm`**: then the germ satisfies `IsFloorGerm`.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ}

/-- The restriction to the part `c` of the partition into floors is the restriction to the floor `s` of `c`. -/
theorem restrictsToFloor_of_restrictsTo {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {y y' : R.S.A.Obj} {s : ℕ} {Rel : R.S.A.W → R.S.A.W → Prop} :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∀ c : (T.bld y).floorPieces, pieceFloor c = s → RestrictsTo T T' y y' c Rel → RestrictsToFloor T T' y y' s Rel := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro c hc hr
  have h1 : Fin.val (n := (T.bld y).data.top + 1) c = s := (floor_base_floor c).symm.trans hc
  have hs : s ≤ (T.bld y).data.top := h1 ▸ Nat.lt_succ_iff.1 (Fin.is_lt (n := (T.bld y).data.top + 1) c)
  have key : ∀ (W : Set (T.bld y).dom.S) (l : ℕ) (hp : (T.bld y).data.IsPart W l l), W = (T.bld y).floorPart s → l = s →
      (∃ f : ((T.bld y).restrict le_rfl (δ.δ 0).pos hp).Iso (T'.bld y'), ∀ w : R.S.A.P ⁻¹' {y}, ∃ w' : R.S.A.P ⁻¹' {y'}, Rel w w' ∧ T'.form y' w' = f.act 0 (partForm hp (T.form y w))) → RestrictsToFloor T T' y y' s Rel := by
    rintro W l hp rfl rfl h
    exact ⟨hs, h⟩
  exact key _ _ (isPart_pieceSet c) (congrArg (T.bld y).floorPart h1) hc hr

/-- **Along the whole domain of the germ the part `b` is the floor `fl b`** of the varied building, with the restriction of the forms, and the maps `n_y` are `0` on the forms which vanish on the trivial cylinders. -/
structure HasFloors {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm R.S.A x xb G) (fl : 𝒥 → ℕ) : Prop where
  floor : ∀ u ∈ 𝔤.U, ∀ b, RestrictsToFloor T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (fl b) fun a a' => ((𝔤.cb b) a').2 = 𝔤.n b u (𝔤.c a).2
  value : ∀ u ∈ 𝔤.U, ∀ a : R.S.A.P ⁻¹' {𝔤.pt u}, VanishesOnCyl (Forms.up _ (T.form _ a)) → ∀ y, 𝔤.nY y u (𝔤.c a.1).2 = 0

namespace HasFloors

variable {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {fl : 𝒥 → ℕ} (hf : HasFloors T Tb 𝔤 fl)
  {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) {bv bu : 𝒥}
include hf

/-- **A germ with the floors as parts satisfies `IsFloorGerm`.** -/
theorem isFloorGerm (fv : fl bv = 0) (fu : fl bu = 1) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (all : ∀ b, b = bu ∨ b = bv)
    (iso : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))) (isov : Nonempty (Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv))))) (isou : Nonempty (Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu))))) :
    IsFloorGerm hv hu M T Tb 𝔤 bv bu where
  nv := nv
  nu := nu
  ne h := by rw [h, fv] at fu; exact zero_ne_one fu
  all := all
  iso := iso
  isov := isov
  isou := isou
  low := eventually_of_mem (𝔤.isOpen.mem_nhds 𝔤.zero_mem) fun w hw => by have h := hf.floor w hw bv; rwa [fv] at h
  upp := eventually_of_mem (𝔤.isOpen.mem_nhds 𝔤.zero_mem) fun w hw => by have h := hf.floor w hw bu; rwa [fu] at h
  value := eventually_of_mem (𝔤.isOpen.mem_nhds 𝔤.zero_mem) hf.value

end HasFloors

end SFT
