import SFT.Orientation.BreakInputsFloors
import SFT.Orientation.GermPoint
import SFT.Orientation.GermConsts
import SFT.Orientation.GermBlockInputs

import SFT.Orientation.GermConstsInputs
import SFT.Orientation.GermPath
import SFT.Orientation.GermCoord
import SFT.Orientation.GermCurveFactor

/-!
# The coordinates of the block data at a joined building: the statement

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`GermConsts.HasCoords` says that the coordinates of the two floors are coordinates of given block data at the joined building, for all splittings of the operators of the floors which read the values along the curves of the floors.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}


variable {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}

set_option maxHeartbeats 12800000 in
/-- **The coordinates of the block data at the face.** Let `𝔅` be block data in the chart points `p` at `x` and `p_b` at `x_b`, and let `S` be an operator at `x`. For all splittings of the operators of the floors into the operator over the curves and the one over the trivial cylinders which read the values along the curves, the coordinates of the two floors are coordinates of `𝔅`. -/
def GermConsts.HasCoords (𝔨 : GermConsts 𝔩 𝔫 hl hl') [∀ i j, Fintype ((T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((T.i.X.partLev i).cylPart.surf true).S] {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → a.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) {bv bu : 𝒥} (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb b) ∈ a.S.A.X.PObj.smoothSet)
    (fv : Building.Iso v ((Tb bv).bld (a.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (a.S.A.X.PObj.levelVal 1 (xb bu)))) (Su : CentreSetup a 𝔉 bp (hyb bu)) (Sv : CentreSetup a 𝔉 bp (hyb bv))
    (Iu : Building.Iso (bld Su.T.i.X.hB) ((Tb bu).bld (a.S.A.X.PObj.levelVal 1 (xb bu)))) (Iv : Building.Iso (bld Sv.T.i.X.hB) ((Tb bv).bld (a.S.A.X.PObj.levelVal 1 (xb bv))))
    (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) (pb : ∀ b, ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (xb b))) {VV ZZ : Type} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV] [AddCommGroup ZZ] [Module ℝ ZZ] [TopologicalSpace ZZ] [T1Space ZZ]
    (𝔅 : BlockData VV ↥p.T ↥p.K (∀ b, ↥(pb b).T) (∀ b, ↥(pb b).K) ZZ) (S : ↥p.T →L[ℝ] ↥p.K) : Prop :=
  -- the curves of the floors
  ∀ (εu : ((T.i.X.partLev true).cylPart.surf true).Iso Su.T.i.X.Srf) (hcu : CompatOn εu ((T.i.X.partLev true).cylPart.sys true) (endSystem δ Su.T.i.X.hB)) (ru : ℝ)
      (hau : ∀ z ∉ ((T.i.X.partLev true).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) = Su.T.i.X.B.a (εu.φ z) + (fun _ => ru) z)
      (huu : ∀ z ∉ ((T.i.X.partLev true).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) = Su.T.i.X.B.u (εu.φ z))
      (εv : ((T.i.X.partLev false).cylPart.surf true).Iso Sv.T.i.X.Srf) (hcv : CompatOn εv ((T.i.X.partLev false).cylPart.sys true) (endSystem δ Sv.T.i.X.hB)) (rv : ℝ)
      (hav : ∀ z ∉ ((T.i.X.partLev false).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.a (εv.φ z) + (fun _ => rv) z)
      (huv : ∀ z ∉ ((T.i.X.partLev false).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) = Sv.T.i.X.B.u (εv.φ z)),
    (∀ y z, εu.φ z = (fu.trans Iu.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinUpp hv hu M y) = T.i.X.floorPart.val true ((T.i.X.partLev true).cylPart.val true z)) → (∀ y z, εv.φ z = (fv.trans Iv.symm).φ.φ y → 𝔠.Φ.φ.φ (Building.joinLow hv hu M y) = T.i.X.floorPart.val false ((T.i.X.partLev false).cylPart.val true z)) →
  -- the splittings
  ∀ {C D C' D' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']
      (Cu : FredholmOp C D) (Cv : FredholmOp C' D') (Au : PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true) ≃L[ℝ] (↥(pb bu).T × C)) (Gu : PartForm 𝔣.𝒜 𝔠.map true ≃L[ℝ] (↥(pb bu).K × D)) (Av : PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false) ≃L[ℝ] (↥(pb bv).T × C')) (Gv : PartForm 𝔣.𝒜 𝔠.map false ≃L[ℝ] (↥(pb bv).K × D')),
      (∀ x, Su.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ true (partVar 𝔩.pt 𝔩.div true) (pts_part T.i.X.floorPart pts_subset_markedB true) (𝔩.b true) hcu hau huu (pb bu) x (Au x).1) → (∀ g, Su.FloorReadK 𝔣.𝒜 𝔠.map true εu (pb bu) g (Gu g).1) → (∀ x, (Gu ((𝔨.s true).op.1 x)).2 = Cu.1 (Au x).2) →
      (∀ x, Sv.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ false (partVar 𝔩.pt 𝔩.div false) (pts_part T.i.X.floorPart pts_subset_markedB false) (𝔩.b false) hcv hav huv (pb bv) x (Av x).1) → (∀ g, Sv.FloorReadK 𝔣.𝒜 𝔠.map false εv (pb bv) g (Gv g).1) → (∀ x, (Gv ((𝔨.s false).op.1 x)).2 = Cv.1 (Av x).2) →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ BlockData.IsFloorCoord (X := fun b => ↥(pb b).T) (W := fun b => ↥(pb b).K) (C := C × C') (D := D × D') 𝔅 bu bv (Orientation.faceE ((𝔣.tE p).trans (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq)) Au Av)
        (Orientation.faceF ((𝔣.tF p).trans (twoFloorsF 𝔣.𝒜 𝔠.map)) Gu Gv) S (Orientation.prodOp Cu Cv).1 ρ₀

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasCoords"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
