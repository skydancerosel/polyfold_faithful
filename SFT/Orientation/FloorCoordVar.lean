import SFT.Orientation.GermFloors
import SFT.Orientation.VariationsSplit

/-!
# The data of the two floors with the variations of the chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1, Definition 2.6.

* **`BuildingFamily.isDivided_domainVar`**: if the deformations are chosen component by component (`IsSplit`), then the variations of the family are divided by every partition of the surface.
* **`GermFace.exists_germFloors_domainVar`**: the data `GermFloors` exist with `𝒲` equal to the variations of the chart, not only with the same classes in `H¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

section Family

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F₀ : Set (NodedSurface.sigma Y).S}

/-- **The variations of a family with divided deformations are divided by every partition.** -/
theorem BuildingFamily.isDivided_domainVar (𝓕 : BuildingFamily B P F₀) (h : ∀ c, IsSplit (𝓕.S.G c).𝔡) {W : EndSystem (NodedSurface.sigma Y)} {K : Type} [Fintype K] (𝒰 : W.Partition K) : 𝓕.domainVar.IsDivided 𝒰 := fun v i => by
  obtain ⟨w, h1, h2⟩ := 𝓕.splitsOff_domainVar h (IsClopen.compl ⟨𝒰.closed i, (𝒰.U i).isOpen⟩) v
  exact ⟨w, (𝓕.domainVar.mem_partV 𝒰).2 fun x hx => h1 x hx, fun x hx => h2 x fun hx' => hx' hx⟩

end Family

open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

set_option maxHeartbeats 1600000 in
/-- **The data of the two floors exist with the variations of the chart itself.** With this choice the variation of an element of a floor is the one of the direction to which it belongs, not only up to a vector field. -/
theorem GermFace.exists_germFloors_domainVar {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (𝔣 : GermFace 𝔠 hx hF) : ∃ 𝔩 : GermFloors 𝔣, 𝔩.𝒲 = T.i.X.𝓕.domainVar := by
  have := 𝔠.noNode
  obtain ⟨D₀, hD, X₀, i1, i2, i3, ⟨c₀⟩⟩ := T.i.X.exists_centreCut (𝒜 := 𝔣.𝒜) 𝔠.map
  let 𝒲 := T.i.X.𝓕.domainVar
  have hs : 𝒲.IsDivided T.i.X.floorPart := T.i.X.𝓕.isDivided_domainVar 𝔠.split T.i.X.floorPart
  have hpt : ∀ i, Nonempty (T.i.X.floorPart.surf i).S := T.i.X.nonempty_floorPart (by have := 𝔠.top; omega)
  obtain ⟨N, n1, n2, n3, n4⟩ := 𝔣.C.exists_unip_floors 𝔠.level 𝔠.ends hD
  have hb : ∀ i, ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y), Nonempty (ConstraintCut (partConV 𝔣.𝒜 𝔠.map D₀ 𝒲 i) Y) := fun i => by
    have htr := (T.i.X.pointCon 𝔣.𝒜).isTransversal_restr 𝔣.𝒜 𝔠.map T.i.X.floorPart T.i.X.mem_floorPart (T.i.X.pointCon_isTransversal 𝔣.𝒜 𝔠.map) i
    obtain ⟨c', -⟩ := ConstraintCut.exists_ofKer ((T.i.X.partCon 𝔣.𝒜 i).conV_surjective (V := 𝒲.partV T.i.X.floorPart i) 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i) (T.i.X.floorPart.choice D₀ i) (le_refl 2) 0 htr)
    exact ⟨_, _, _, inferInstance, ⟨c'⟩⟩
  choose Y j1 j2 j3 b using hb
  exact ⟨{ D₀ := D₀, vanish := hD, 𝒲 := 𝒲, div := hs, cls := fun _ => rfl, pt := fun i => (hpt i).some, X₀ := X₀, c₀ := c₀, Y := Y, b := fun i => (b i).some, N := N, sq := n1, compact := n2, par := n3, tot := n4 }, rfl⟩

end SFT
