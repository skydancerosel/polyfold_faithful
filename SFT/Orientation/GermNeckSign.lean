import SFT.Orientation.BreakInputsFloors
import SFT.Orientation.GermPoint
import SFT.Orientation.GermConsts
import SFT.Orientation.GermBlockInputs

import SFT.Orientation.GermConstsInputs
import SFT.Orientation.GermPath
import SFT.Orientation.GermCoord

/-!
# The sign of the necks at one point near a joined building: the statement

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`GermPoint.NeckSign` is the statement on the necks which `GermPoint.blockInputs_consts` uses, for the operators and splittings of `GermConsts`, and with a property `Pm` of the exponent of the sign.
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


variable {𝔣 : GermFace 𝔠 hx hF} [DecidableEq (Pr T.i.X.B)] {hX : a.S.A.X.PObj.IsTame} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good 𝔣.L}
  {κ : Type} {w : κ → GlPar T.i.X} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2} {N : Set a.S.A.Obj}
  [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}]

set_option maxHeartbeats 3200000 in
/-- **The sign of the necks at one point near the building.** -/
def GermPoint.NeckSign {k : κ} (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 w 𝒢 yv N k) (𝔩 : GermFloors 𝔣) {𝔫 : GermNeck 𝔠 𝔣.𝒜} {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i} (𝔨 : GermConsts 𝔩 𝔫 hl hl') (Pm : ℕ → Prop) : Prop :=
  ∀ (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)), 𝔭.IsNeckPath hA P →
      ∀ (hW : (endSystem δ 𝔭.S.T.i.X.hB).pts ⊆ 𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) {k₁ : ℕ} (𝒱 : DomainVar 𝔭.S.T.i.X.Srf.j (𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (EuclideanSpace ℝ (Fin k₁)))
        {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c : ConstraintCut ((𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).conV 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin k₁))) X₁)
        (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt (𝔭.γ (pt1 𝔭.t))).1) 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0) (𝔭.S.glFree 𝔭.C T.i.X.cylF T.i.X.cylF_subset)) X₂),
        ∃ m, Pm m ∧ 𝔭.S.NeckInput (C := 𝔭.C) (hc := 𝔭.cyl) (j := 0) (hW := hW) (p := fun _ => False) 𝒱 c c' (CentreSetup.faceTan 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.hyN 𝔭.fd 𝔭.fd_p) (𝔨.s true) (𝔨.s false) (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) (twoFloorsF 𝔣.𝒜 𝔠.map)
          (β := (ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.fibre.trans ((ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.codEq 𝔭.fd 𝔭.fd_q)) P 𝔭.fd.isIso_isoOp (cstsOr 𝔫.loops_eq 𝔫.zero_notMem) (FloorConsts.partOr 𝔨 true) (FloorConsts.partOr 𝔨 false) m

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["NeckSign"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
