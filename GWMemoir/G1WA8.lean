import GWMemoir.G1WA7
import Polyfold.Examples.OrbifoldSquareInfSection

/-!
# `P(4,6)` with a parameter M-polyfold: the polyfold, the bundle and the Fredholm section

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 16.1.3,
16.3.1, 16.3.4, 16.3.9, 16.6.1, 16.6.3.

`M` is a second countable M-polyfold; `IsLocallyRn PM n` for the statements on the Fredholm
section and the boundary; compact for the statements on compactness.

## What is formalized (namespace `GWMemoir`)

* `isLRLocal_g1wAM`, `g1wStructure PM`, `g1wBundle PM`: the strong polyfold bundle structure and
  the strong polyfold bundle `|G1wTot × M| → |G1wObj × M|`.
* `g1wBundle_boundary_eq_empty`: the base has no boundary.
* `g1wRep hM`, `g1wFredholmSection hM`: the sc-Fredholm section `|(p, m)| ↦ |((p, (0, w)), m)|`.
* `g1wNorm PM`, `isAuxNorm_g1wNorm`, `normOf_g1wNorm`, `controlsCompactness_g1wNorm`,
  `hasCompactSolutionSet_g1wFredholmSection`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

noncomputable section

namespace GWMemoir

open Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
  Polyfold.StrongPolyfoldBundleStructure Polyfold.SBLocalization

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] (PM : MPolyfold M) {n : ℕ}

instance instParacompactPullbackM :
    ParacompactSpace (pullbackSpace (g1wAM PM).P (g1wAM PM).X.src) :=
  (g1wAM PM).B.paracompactSpace_pullback (g1wAM PM).X.PMor _

/-- The bundle has the local regularity property (Propositions 7.4.22 and 8.4.3). -/
theorem isLRLocal_g1wAM : (g1wAM PM).E.IsLRLocal :=
  EpStrongBundle.proposition_8_4_3_isLRLocal (g1wAM PM).E isEffective_g1wXM
    ((g1wXM PM).proposition_7_4_22_of_isZhou isZhou_g1wXM)

/-- **The strong polyfold bundle structure** over the ep-groupoid `g1wXM PM`
(Definition 16.3.1). -/
def g1wStructure : StrongPolyfoldBundleStructure (g1wAM PM).E.projFunctor.orbitMap where
  A := g1wAM PM
  isZhou := isZhou_g1wXM
  paracompact := hasParacompactOrbitSpace_g1wXM
  isLRLocal := isLRLocal_g1wAM PM
  Γ := Homeomorph.refl _
  γ := Homeomorph.refl _
  comm := rfl

/-- **The strong polyfold bundle** `|G1wTot × M| → |G1wObj × M|` (Definition 16.3.4). -/
def g1wBundle : StrongPolyfoldBundle (g1wAM PM).E.projFunctor.orbitMap := ⟦g1wStructure PM⟧

variable {PM}

/-- **The base has no boundary.** -/
theorem g1wBundle_boundary_eq_empty (hM : IsLocallyRn PM n) :
    (g1wBundle PM).polyfold.boundary = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨x, rfl⟩ := (g1wStructure PM).surjective_γπ z
  have hx := (mem_boundary_iff_obj (c := g1wBundle PM) rfl x).1 hz
  have h : (0 : ℕ) < (g1wXM PM).PObj.degIndex x := hx
  rw [degIndex_g1wXM hM x] at h
  exact lt_irrefl _ h

/-- `|f|` is well defined on the orbit space. -/
theorem π_g1wFM_eq (hM : IsLocallyRn PM n) {x y : (g1wAM PM).Obj}
    (h : (g1wAM PM).X.π x = (g1wAM PM).X.π y) :
    (g1wAM PM).E.toEpGroupoid.π (g1wFM PM x) = (g1wAM PM).E.toEpGroupoid.π (g1wFM PM y) := by
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  have hf := (isScFredholmSectionFunctor_g1wFM hM).1.2 φ
  refine (GroupoidStr.π_eq_π_iff _).2 ⟨⟨(φ, g1wFM PM ((g1wAM PM).X.src φ)), rfl⟩, ?_, ?_⟩
  · change g1wFM PM ((g1wAM PM).X.src φ) = g1wFM PM x
    rw [hs]
  · change (g1wAM PM).E.μ ⟨(φ, g1wFM PM ((g1wAM PM).X.src φ)), rfl⟩ = g1wFM PM y
    rw [← ht]
    exact hf.symm

/-- **The representative `(g1wStructure, f)`** of the section `|(p, m)| ↦ |((p, (0, w)), m)|`
(Definition 16.3.18). -/
def g1wRep (hM : IsLocallyRn PM n) : SectionRep (g1wBundle PM) where
  S := g1wStructure PM
  hS := rfl
  F := g1wFM PM
  hF := (isScFredholmSectionFunctor_g1wFM hM).1
  f := Quotient.lift (fun x : (g1wAM PM).Obj => (g1wAM PM).E.toEpGroupoid.π (g1wFM PM x))
    fun _ _ h => π_g1wFM_eq hM (Quotient.sound h)
  continuous_f := Continuous.quotient_lift ((g1wAM PM).E.toEpGroupoid.continuous_π.comp
    (continuousOn_univ.1 (isScFredholmSectionFunctor_g1wFM hM).1.1.2.continuousOn)) _
  isSection z := Quotient.inductionOn z fun _ => rfl
  comm _ := rfl

/-- **The sc-Fredholm section `|(p, m)| ↦ |((p, (0, w)), m)|`** of `g1wBundle PM`
(Definition 16.6.1). -/
def g1wFredholmSection (hM : IsLocallyRn PM n) : FredholmSection (g1wBundle PM) :=
  ⟨⟦g1wRep hM⟧, g1wRep hM, rfl, isScFredholmSectionFunctor_g1wFM hM⟩

variable (PM) in
/-- **The auxiliary norm of the strong polyfold bundle** (Definition 16.3.9), `ρ |v|`. -/
def g1wNorm : (g1wAM PM).E.toEpGroupoid.OrbitSpace → ℝ := (g1wStructure PM).descend (g1wNM PM)

theorem isAuxNorm_g1wNorm : (g1wBundle PM).IsAuxNorm (g1wNorm PM) :=
  isAuxNorm_descend rfl isAuxNorm_g1wNM

theorem normOf_g1wNorm : (g1wStructure PM).normOf (g1wNorm PM) = g1wNM PM :=
  (g1wStructure PM).normOf_descend (isAuxNorm_g1wNM (PM := PM)).isOneInvariant

/-- **The norm and the whole base control the compactness of the section** (Definition 16.6.3),
for compact `M`. -/
theorem controlsCompactness_g1wNorm [CompactSpace M] (hM : IsLocallyRn PM n) :
    (g1wFredholmSection hM).1.ControlsCompactness (g1wNorm PM)
      (univ : Set (g1wAM PM).X.OrbitSpace) := by
  refine ((g1wRep hM).controlsCompactness_iff isAuxNorm_g1wNorm isOpen_univ).2 ?_
  rw [preimage_univ]
  change ControlsCompactness (g1wAM PM) (g1wFM PM) ((g1wStructure PM).normOf (g1wNorm PM)) univ
  rw [normOf_g1wNorm]
  exact controlsCompactness_g1wFM

/-- **The solution set is compact**, for compact `M`. -/
theorem hasCompactSolutionSet_g1wFredholmSection [CompactSpace M] (hM : IsLocallyRn PM n) :
    (g1wFredholmSection hM).1.HasCompactSolutionSet :=
  (g1wRep hM).hasCompactSolutionSet_iff.2 isCompact_solutionSet_g1wFM

end GWMemoir
