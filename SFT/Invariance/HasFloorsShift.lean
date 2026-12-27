import SFT.Invariance.FloorGermShift
import SFT.Invariance.GermShift

/-!
# The floors as parts, seen from a nearby point

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §13.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14.

* `RestrictsToFloor.move`: the restriction to a floor does not depend on the object which carries the trivialization;
* **`HasFloors.shift`**: if the parts of a germ are the floors along its whole domain, the same holds for the germ seen from the point `g(u₀)`.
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

/-- `RestrictsToFloor` in terms of the two buildings and the two maps to the forms. -/
def FloorRel {y y' : R.S.A.Obj} (β β' : Building H 3 (δ.δ 0).δ) (φ : R.S.A.P ⁻¹' {y} → β.mu δ 0) (φ' : R.S.A.P ⁻¹' {y'} → β'.mu δ 0) (s : ℕ) (Rel : R.S.A.W → R.S.A.W → Prop) : Prop :=
  ∃ (hs : s ≤ β.data.top) (f : (β.floorBlock hs).Iso β'), ∀ w : R.S.A.P ⁻¹' {y}, ∃ w' : R.S.A.P ⁻¹' {y'}, Rel w w' ∧ φ' w' = f.act 0 (partForm (β.isPart_floorPart hs) (φ w))

theorem restrictsToFloor_iff {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {y y' : R.S.A.Obj} {s : ℕ} {Rel : R.S.A.W → R.S.A.W → Prop} : RestrictsToFloor T T' y y' s Rel ↔ FloorRel (T.bld y) (T'.bld y') (T.form y) (T'.form y') s Rel := Iff.rfl

theorem form_move {x : R.S.A.Obj} (T : ChartTriv R x) {z : R.S.A.Obj} (hz : z ∈ T.V) (y : R.S.A.Obj) : (T.move hz).form y = T.form y := by
  dsimp only [ChartTriv.form, ChartTriv.move]

/-- The form of a vector vanishes on the trivial cylinders. -/
def CylZero (β : Building H 3 (δ.δ 0).δ) (w : β.mu δ 0) : Prop := VanishesOnCyl (Forms.up _ w)

theorem cylZero_move {x : R.S.A.Obj} (T : ChartTriv R x) {z : R.S.A.Obj} (hz : z ∈ T.V) {y : R.S.A.Obj} (a : R.S.A.P ⁻¹' {y}) (h : CylZero ((T.move hz).bld y) ((T.move hz).form y a)) : CylZero (T.bld y) (T.form y a) := by
  have h1 : CylZero (T.bld y) ((T.move hz).form y a) := h
  rwa [form_move T hz y] at h1

/-- The relation does not depend on the object which carries the trivialization. -/
theorem RestrictsToFloor.move {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {y y' : R.S.A.Obj} {s : ℕ} {Rel : R.S.A.W → R.S.A.W → Prop} (h : RestrictsToFloor T T' y y' s Rel) {z z' : R.S.A.Obj} (hz : z ∈ T.V) (hz' : z' ∈ T'.V) :
    RestrictsToFloor (T.move hz) (T'.move hz') y y' s Rel := by
  have h1 : FloorRel (T.bld y) (T'.bld y') (T.form y) (T'.form y') s Rel := restrictsToFloor_iff.1 h
  rw [← form_move T hz y, ← form_move T' hz' y'] at h1
  exact restrictsToFloor_iff.2 h1

namespace HasFloors

variable {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {fl : 𝒥 → ℕ}

/-- The property passes to the germ seen from the point `g(u₀)`. -/
theorem shift (hf : HasFloors T Tb 𝔤 fl) {u₀ : 𝔤.V 0} (h0 : u₀ ∈ 𝔤.U) (hs : u₀ ∈ 𝔤.V.smooth) {x' : R.S.A.X.PObj.Level 1} {xb' : 𝒥 → R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = 𝔤.pt u₀) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = 𝔤.ptb b u₀) (hr)
    (hV : R.S.A.X.PObj.levelVal 1 x' ∈ T.V) (hVb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ (Tb b).V) : HasFloors (T.move hV) (fun b => (Tb b).move (hVb b)) (𝔤.shift h0 hs hx hxb hr) fl := by
  constructor
  · intro w hw b
    have h1 := (hf.floor (HAdd.hAdd (α := 𝔤.V 0) (β := 𝔤.V 0) u₀ w) hw b).move hV (hVb b)
    exact h1
  · intro w hw a ha
    have h2 := cylZero_move T hV (y := 𝔤.pt (HAdd.hAdd (α := 𝔤.V 0) (β := 𝔤.V 0) u₀ w)) a ha
    exact hf.value (HAdd.hAdd (α := 𝔤.V 0) (β := 𝔤.V 0) u₀ w) hw a h2

end HasFloors

end SFT
