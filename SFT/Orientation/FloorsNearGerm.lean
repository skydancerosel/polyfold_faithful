import SFT.Orientation.FloorsNearFace
import SFT.Orientation.GermFloors

/-!
# The operator at the centre of a floor germ is the sum of its two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`ChartData.near_floorS` for the data `GermChart`, `GermFace`, `GermFloors` of a floor germ. The proofs are ours.

* **`GermFloors.near_parts`**: the linearization `L` at the centre is, up to a compact operator, the direct sum of `0` on the gluing parameter and of the operators of the two parts.
* **`GermFloors.near_floors`**: the same for all operators of the two floors with the same values, for example those of the splittings in the variables with common constants at the interface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}
  {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)]

set_option maxHeartbeats 1600000

/-- **The linearization at the centre of a floor germ is the sum of the two parts**, up to a compact operator, with `0` on the gluing parameter. -/
theorem GermFloors.near_parts : Orientation.Near (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) (twoFloorsF 𝔣.𝒜 𝔠.map) 𝔣.L
    (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp (partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).op (partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).op)) :=
  near_floorS_parts (X := T.i.X) 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq 𝔩.compact 𝔠.level 𝔣.filled 𝔣.Fch 𝔣.sub 𝔣.L_eq

/-- **The sum of the two floors in other variables.** `T₂`, `T₁` are operators with the values of the operators of the two parts, for example those of the splittings of the floors with common constants at the interface. -/
theorem GermFloors.near_floors {T₂ : FredholmOp (PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true)) (PartForm 𝔣.𝒜 𝔠.map true)} {T₁ : FredholmOp (PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false)) (PartForm 𝔣.𝒜 𝔠.map false)}
    (h₂ : ∀ y, T₂.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).op.1 y)) (h₁ : ∀ y, T₁.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).op.1 y)) :
    Orientation.Near (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) (twoFloorsF 𝔣.𝒜 𝔠.map) 𝔣.L (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp T₂ T₁)) :=
  Orientation.near_twoOps 𝔩.near_parts h₂ h₁

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["near_parts", "near_floors"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
