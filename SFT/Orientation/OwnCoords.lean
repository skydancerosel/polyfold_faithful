import SFT.Orientation.OwnStatements
import SFT.Orientation.FloorCoordSign
import SFT.Orientation.FloorCoordParts
import SFT.Orientation.FloorCoordFrame
import SFT.Orientation.FloorCoordOwn
import SFT.Orientation.KernelTerm

/-!
# The coordinates of the two floors for the own germ of a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* `GermSetup.own_fst`: the variations of the own germ do not change the parameter of the gluing. `GermSetup.own_exists_pos`: there is a vector on which the outward form and the parameter of the gluing are positive.
* `HasOwnParts`: the part of a variation over a floor is related to the coordinate of the variation on this floor.
* **`HasOwnCoords.of_parts`**: `HasOwnParts` gives `HasOwnCoords`. The forms on the floors, the operators of the floors and the parameter of the gluing are treated here without a further hypothesis.

`HasOwnParts` is a hypothesis here; it is proved in `SFT/Orientation/OwnParts.lean` (`hasOwnParts`). No condition on solutions occurs in it.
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
  {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}

/-! ## 1. The parameter of the gluing along the own germ -/

section Own

variable {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {𝔰 : GermSetup x 𝔉 hv hu M d d'}
  {𝔣 : GermFace 𝔰.𝔠 hys hF} (𝔩 : GermFloors 𝔣) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet)

set_option maxHeartbeats 3200000 in
include hyb in
/-- **The variations of the own germ do not change the parameter of the gluing.** -/
theorem GermSetup.own_fst (w : (𝔰.own hd hF.2.isScSmooth.1).V 0) : (𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).1 = 0 := by
  have l : Fin 𝔰.F.T.i.X.B.top := ⟨0, by have := 𝔰.𝔠.top; omega⟩
  have h1 := FaceSetup.own_par 𝔰.G 𝔰.Λ (hys := hys) (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) 𝔰.u₀_eq hyb (𝔰.F.germ 𝔰.G 𝔰.Λ).memb w l
  have h2 := 𝔩.r_eq ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w) l
  exact neg_eq_zero.1 (h2.symm.trans h1)

set_option maxHeartbeats 3200000 in
include hyb in
/-- There is a vector on which the form `-r` of the charts and the first coordinate of the splitting into the floors are positive. -/
theorem GermSetup.own_exists_pos : ∃ t₀ : ↥((𝔰.own hd hF.2.isScSmooth.1).point hys).T, 0 < 𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys t₀ ∧ 0 < (𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) t₀)).1 :=
by
  have h1 := 𝔰.out_spec hd hF.2.isScSmooth.1 hys
  have h0 := 𝔰.own_fst (hd := hd) 𝔩 hyb
  have K := 𝔩.exists_pos_vector 𝔰.F (𝔤 := (𝔰.own hd hF.2.isScSmooth.1).toVarGerm)
  kernel_app (@K) h0 (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys) h1.1 h1.2

end Own

/-! ## 2. The parts of the variations -/

set_option maxHeartbeats 12800000 in
/-- **What remains on the parts**: for every setup at a joined building and all data over it, and for every isomorphism `ε` of the curves of a floor with the surface of the piece which lies over the embedding of the piece, the part `Dg_b(0)w` of a variation is related to the coordinate of `Dg(0)w` on this floor. It is known that `Dg_b(0)w` is related to some element of the floor. The first statement is for the upper floor, the second for the lower floor. -/
def HasOwnParts (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (𝔰 : GermSetup x 𝔉 hv hu M d d')
    (𝔭 : GermPieces 𝔰) {𝔣 : GermFace 𝔰.𝔠 hys hF} {𝔫 : GermNeck 𝔰.𝔠 𝔣.𝒜} (𝔇 : GermData 𝔫) [∀ i j, Fintype ((𝔰.F.T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((𝔰.F.T.i.X.partLev i).cylPart.surf true).S] (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet),
    (∀ (εu : ((𝔰.F.T.i.X.partLev true).cylPart.surf true).Iso 𝔭.Su.T.i.X.Srf) (hcu : CompatOn εu ((𝔰.F.T.i.X.partLev true).cylPart.sys true) (endSystem δ 𝔭.Su.T.i.X.hB)) (ru : ℝ)
      (hau : ∀ z ∉ ((𝔰.F.T.i.X.partLev true).cylPart.sys true).pts, 𝔰.F.T.i.X.B.a (𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) = 𝔭.Su.T.i.X.B.a (εu.φ z) + (fun _ => ru) z)
      (huu : ∀ z ∉ ((𝔰.F.T.i.X.partLev true).cylPart.sys true).pts, 𝔰.F.T.i.X.B.u (𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) = 𝔭.Su.T.i.X.B.u (εu.φ z))
      (_ : ∀ z, 𝔰.F.𝔓.e 𝔰.bu (εu.φ z) = 𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) (w : (𝔰.own hd hF.2.isScSmooth.1).V 0), (∃ y, 𝔇.𝔩.ReadT true 𝔭.Su hcu hau huu ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bu) y ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bu w)) →
      𝔇.𝔩.ReadT true 𝔭.Su hcu hau huu ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bu) (𝔇.𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).2.1 ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bu w)) ∧
    (∀ (εv : ((𝔰.F.T.i.X.partLev false).cylPart.surf true).Iso 𝔭.Sv.T.i.X.Srf) (hcv : CompatOn εv ((𝔰.F.T.i.X.partLev false).cylPart.sys true) (endSystem δ 𝔭.Sv.T.i.X.hB)) (rv : ℝ)
      (hav : ∀ z ∉ ((𝔰.F.T.i.X.partLev false).cylPart.sys true).pts, 𝔰.F.T.i.X.B.a (𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) = 𝔭.Sv.T.i.X.B.a (εv.φ z) + (fun _ => rv) z)
      (huv : ∀ z ∉ ((𝔰.F.T.i.X.partLev false).cylPart.sys true).pts, 𝔰.F.T.i.X.B.u (𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) = 𝔭.Sv.T.i.X.B.u (εv.φ z))
      (_ : ∀ z, 𝔰.F.𝔓.e 𝔰.bv (εv.φ z) = 𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) (w : (𝔰.own hd hF.2.isScSmooth.1).V 0), (∃ y, 𝔇.𝔩.ReadT false 𝔭.Sv hcv hav huv ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bv) y ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bv w)) →
      𝔇.𝔩.ReadT false 𝔭.Sv hcv hav huv ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bv) (𝔇.𝔩.sE (𝔣.tE ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).dg hys w))).2.2 ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bv w))

/-! ## 3. The coordinates of the floors -/

variable {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

set_option maxHeartbeats 12800000 in
/-- **The coordinates of the two floors are coordinates of the block data of the own germ**, if the parts of the variations are related to their coordinates on the floors. -/
theorem HasOwnCoords.of_parts (hp : HasOwnParts (𝔉 := 𝔉) (bp := bp) hd hF) : HasOwnCoords (𝔉 := 𝔉) (bp := bp) hd hF := by
  unfold HasOwnCoords
  intro v u hv hu cv cu nv nu M d d' hfit x hys 𝔰 𝔭 𝔣 𝔫 𝔇 _ _ hyb honto S hS Sb hSb hrel
  have P1 := (hp hys 𝔰 𝔭 𝔇 hyb).1
  have P2 := (hp hys 𝔰 𝔭 𝔇 hyb).2
  have h0 := 𝔰.own_fst (hd := hd) 𝔇.𝔩 hyb
  have h1 := 𝔰.own_exists_pos (hd := hd) 𝔇.𝔩 hyb
  have := paracompactSpace_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_pullback R.S.A.B
  have hop := 𝔰.F.own_op (hF := hF) 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) 𝔰.u₀_eq 𝔣 𝔇.𝔩 𝔇.dom 𝔰.cylHol 𝔰.cylInj 𝔰.vanish hd (admitsBumpFunctions_rep R) hyb hrel
  refine 𝔇.𝔨.hasCoords 𝔰.F.Tb hyb 𝔭.fv 𝔭.fu 𝔭.Su 𝔭.Sv 𝔭.cu 𝔭.cv ((𝔰.own hd hF.2.isScSmooth.1).point hys) ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb) ((𝔰.own hd hF.2.isScSmooth.1).blockData hys hyb honto (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys) (𝔰.out_spec hd hF.2.isScSmooth.1 hys).1 (𝔰.own_dgb_eq_zero hd hF.2.isScSmooth.1 hys hyb)) S nv nu h0 h1 ?_ ?_ ?_ ?_ ?_
  · intro εu hcu ru hau huu ou xu w
    have he := 𝔭.e_upp εu ou
    kernel_app P1 εu hcu ru hau huu he w (xu ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bu w))
  · intro εv hcv rv hav huv ov xv w
    have he := 𝔭.e_low εv ov
    kernel_app P2 εv hcv rv hav huv he w (xv ((𝔰.own hd hF.2.isScSmooth.1).dgb hyb 𝔰.bv w))
  · intro εu ou hcu f
    exact 𝔭.floorReadK_upp 𝔣 hyb hd hF.2.isScSmooth.1 hcu (𝔭.e_upp εu ou) f
  · intro εv ov hcv f
    exact 𝔭.floorReadK_low 𝔣 hyb hd hF.2.isScSmooth.1 hcv (𝔭.e_low εv ov) f
  · kernel_app hop

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["own_fst", "own_exists_pos", "HasOwnParts", "of_parts"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
