import SFT.Orientation.GermOwnInputs
import SFT.Orientation.GermPieces
import SFT.Orientation.GermDataInputs

/-!
# The inputs at the own germ of a joined building from two statements

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `HasNecks`: the sign of the necks at the points near a joined building.
* `HasOwnCoords`: the coordinates of the two floors are coordinates of the block data of the own germ.
* **`HasOwnInputs.of_necks_coords`**: these two statements give `HasOwnInputs`, and so, with `HasOwnInputs.isGluedFloors`, the sign rule at a face for floors without nodes.

The two statements are hypotheses here. No condition on solutions occurs in them.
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

open SFT.Fredholm (Ambient SumV sumCS)
open SmallDiskStructure BuildingFamily
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

set_option maxHeartbeats 6400000

/-- **What remains on the necks**: for every setup at a joined building and all data over it, the sign of the necks at the points near the building. -/
def HasNecks : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}, v.IsSmoothFloor → u.IsSmoothFloor → (∀ z, ¬ v.data.IsTrivialCyl z) → (∀ z, ¬ u.data.IsTrivialCyl z) → ∀ {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}, Fits M d d' →
    ∀ {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (𝔰 : GermSetup x 𝔉 hv hu M d d')
    [DecidableEq (Pr 𝔰.F.T.i.X.B)] {𝔣 : GermFace 𝔰.𝔠 hys hF} {𝔫 : GermNeck 𝔰.𝔠 𝔣.𝒜} (𝔪 : GermFamily 𝔫) (𝔇 : GermData 𝔫), 𝔇.HasNeckSigns hX hft hsec 𝔪

/-- **What remains on the coordinates**: for every setup at a joined building and all data over it, and for all operators which are related along the own germ, the coordinates of the two floors are coordinates of its block data. -/
def HasOwnCoords : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}, v.IsSmoothFloor → u.IsSmoothFloor → (∀ z, ¬ v.data.IsTrivialCyl z) → (∀ z, ¬ u.data.IsTrivialCyl z) → ∀ {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}, Fits M d d' →
    ∀ {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (𝔰 : GermSetup x 𝔉 hv hu M d d')
    (𝔭 : GermPieces 𝔰) {𝔣 : GermFace 𝔰.𝔠 hys hF} {𝔫 : GermNeck 𝔰.𝔠 𝔣.𝒜} (𝔇 : GermData 𝔫) [∀ i j, Fintype ((𝔰.F.T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((𝔰.F.T.i.X.partLev i).cylPart.surf true).S]
    (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet) (honto : (𝔰.own hd hF.2.isScSmooth.1).Onto) (S : ↥((𝔰.own hd hF.2.isScSmooth.1).point hys).T →L[ℝ] ↥((𝔰.own hd hF.2.isScSmooth.1).point hys).K), S ∈ ((𝔰.own hd hF.2.isScSmooth.1).point hys).linSet R.F → ∀ (Sb : ∀ b, ↥((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).T →L[ℝ] ↥((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).K), (∀ b, Sb b ∈ ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).linSet R.F) →
      ((𝔰.own hd hF.2.isScSmooth.1).blockData hys hyb honto (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys) (𝔰.out_spec hd hF.2.isScSmooth.1 hys).1 (𝔰.own_dgb_eq_zero hd hF.2.isScSmooth.1 hys hyb)).Related S (ContinuousLinearMap.piMap Sb) → 𝔇.𝔨.HasCoords 𝔰.F.Tb hyb 𝔭.fv 𝔭.fu 𝔭.Su 𝔭.Sv 𝔭.cu 𝔭.cv ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb) ((𝔰.own hd hF.2.isScSmooth.1).blockData hys hyb honto (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys) (𝔰.out_spec hd hF.2.isScSmooth.1 hys).1 (𝔰.own_dgb_eq_zero hd hF.2.isScSmooth.1 hys hyb)) S

variable {hd hX hF hft hsec hn hb}

set_option maxHeartbeats 6400000 in
/-- **The inputs at the own germ** from the sign of the necks and the coordinates. -/
theorem HasOwnInputs.of_necks_coords (h6 : HasNecks (𝔉 := 𝔉) (bp := bp) hX hF hft hsec) (h8 : HasOwnCoords (𝔉 := 𝔉) (bp := bp) hd hF) : HasOwnInputs hd hX hF hft hsec hn hb := by
  intro v u hv hu cv cu M d d' hfit nv nu x hys 𝔰 G₀ e₁ hG₀ he₁ _ hyb fv fu iv iu honto S hS Sb hSb hrel
  refine Nonempty.elim (𝔰.nonempty_germPieces cv cu nv nu hd hX hF hft hsec hn hb) fun 𝔭 => ?_
  have hc : G₀ = 𝔭.c₀ := Building.Iso.ext (NodedSurface.Iso.ext fun y => (hG₀ y).trans (𝔭.c₀_pr y).symm)
  subst hc
  obtain rfl : fv = 𝔭.fv := iv.unique_germ (𝔭.isFloorIso_low hd hF.2.isScSmooth.1)
  obtain rfl : fu = 𝔭.fu := iu.unique_germ (𝔭.isFloorIso_upp hd hF.2.isScSmooth.1)
  refine Exists.elim (𝔰.exists_germData hn hd hF hys) fun 𝔣 Z => Exists.elim Z fun 𝔫 Z => Nonempty.elim Z.1 fun 𝔪 => Nonempty.elim Z.2 fun 𝔇 => ?_
  classical
  let _ (i j : Bool) : Fintype ((𝔰.F.T.i.X.partLev i).cylPart.sys j).Γ := Fintype.ofInjective _ (Partition.IsSplit.pt_injective (𝒰 := (𝔰.F.T.i.X.partLev i).cylPart) j)
  have (i : Bool) : Nonempty ((𝔰.F.T.i.X.partLev i).cylPart.surf true).S := 𝔰.𝔠.nonempty_curves nv nu i
  have hs : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ floorSet R := fun b => (𝔰.all b).elim (fun h => h ▸ 𝔭.mem_upp) fun h => h ▸ 𝔭.mem_low
  have g6 := h6 cv cu nv nu hfit hys 𝔰 𝔪 𝔇
  have g8 := h8 cv cu nv nu hfit hys 𝔰 𝔭 𝔇 hyb honto S hS Sb hSb hrel
  kernel_app (𝔇.blockInputs (hd := hd) (hn := hn) (hb := hb) 𝔪 g6 nv nu he₁ hs 𝔭.deco_upp 𝔭.deco_low 𝔭.isCentreIso_upp 𝔭.isCentreIso_low hS hSb g8)

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasNecks", "HasOwnCoords", "of_necks_coords"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
