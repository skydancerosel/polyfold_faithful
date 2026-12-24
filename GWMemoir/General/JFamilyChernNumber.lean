import GWMemoir.General.ChernClass
import GWMemoir.General.JFamilyCayley
import GWMemoir.General.FilledIndexCentre

/-!
# The first Chern class does not depend on the compatible almost complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 and Theorem 1.12: the index
`2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` is formed with `c₁(TQ, J)`, and `J` is any almost complex structure compatible with `ω`.

An isomorphism of the complex vector bundles `(TQ, J')` and `(TQ, J)` carries a presentation of `(TQ, J)` as a summand of a trivial
bundle to one of `(TQ, J')` with the same projection, hence with the same Chern form.

## Main results

* `TangentPresentation.pullback`: the presentation of `(TQ, J')`;
* **`chernClass_eq_of_complexIso`**, **`chernClass_eq_of_isCompatible`**: the equality of the Chern classes;
* **`isExpectedIndex_iff_of_isCompatible`**: the index formula is the same for all compatible `J`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- A smooth field of endomorphisms in tangent coordinates. -/
lemma IsSmoothEndo.contMDiffAt_tcc {T : Q → E →L[ℝ] E} (hT : IsSmoothEndo T) (x₀ : Q) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp ((T x).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x))) x₀ := by
  refine (hT x₀).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
  rw [extChartAt_source] at hx
  exact (inTangentCoordinates_eq id id T hx hx).symm

variable {J J' : AlmostComplexStructure E Q} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {I : W →L[ℝ] W}

/-- **The presentation of `(TQ, J')`** from one of `(TQ, J)` and an isomorphism `(TQ, J') → (TQ, J)`. -/
def TangentPresentation.pullback (p : TangentPresentation W I J) (B : ComplexIso J' J) : TangentPresentation W I J' where
  sq := p.sq
  A x := (p.A x).comp (B.map x)
  B x := (B.inv x).comp (p.B x)
  B_A x := by
    ext v
    change B.inv x (p.B x (p.A x (B.map x v))) = v
    rw [p.B_A_apply, B.inv_map]
  A_J x := by
    ext v
    change p.A x (B.map x (J'.J x v)) = I (p.A x (B.map x v))
    rw [B.comm, p.A_J_apply]
  B_I x := by
    ext w
    change B.inv x (p.B x (I w)) = J'.J x (B.inv x (p.B x w))
    have h := B.comm x (B.inv x (p.B x w))
    rw [B.map_inv] at h
    rw [p.B_I_apply, ← h, B.inv_map]
  smooth_A x₀ := by
    refine ((p.smooth_A x₀).clm_comp (B.smooth_map.contMDiffAt_tcc x₀)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    have h := tcc_comp (E := E) (mem_extChartAt_source x) hx (mem_extChartAt_source x)
    rw [tcc_self (mem_extChartAt_source x)] at h
    ext v
    exact (congrArg (p.A x) (congrArg (fun T : E →L[ℝ] E => T (B.map x (tangentCoordChange 𝓘(ℝ, E) x₀ x x v))) h)).symm
  smooth_B x₀ := by
    refine ((B.smooth_inv.contMDiffAt_tcc x₀).clm_comp (p.smooth_B x₀)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    have h := tcc_comp (E := E) (mem_extChartAt_source x) hx (mem_extChartAt_source x)
    rw [tcc_self (mem_extChartAt_source x)] at h
    ext w
    exact (congrArg (fun z => tangentCoordChange 𝓘(ℝ, E) x x₀ x (B.inv x z))
      (congrArg (fun T : E →L[ℝ] E => T (p.B x w)) h)).symm

lemma TangentPresentation.chernForm_pullback (p : TangentPresentation W I J) (B : ComplexIso J' J) :
    (p.pullback B).chernForm = p.chernForm := by
  refine Subtype.ext (congrArg (chernField I E) (funext fun x => ContinuousLinearMap.ext fun w => ?_))
  exact congrArg (p.A x) (B.map_inv x (p.B x w))

variable [CompactSpace Q] [T2Space Q]

/-- **Isomorphic complex structures of `TQ` have the same first Chern class.** -/
theorem chernClass_eq_of_complexIso (B : ComplexIso J' J) : chernClass J' = chernClass J := by
  obtain ⟨ι, _, ⟨p⟩⟩ := exists_tangentPresentation J
  rw [← chernClass_eq J p, ← chernClass_eq J' (p.pullback B), p.chernForm_pullback]

variable {om : SymplecticForm E Q}

/-- **The first Chern class is the same for all compatible almost complex structures.** -/
theorem chernClass_eq_of_isCompatible (h : IsCompatible om J) (h' : IsCompatible om J') : chernClass J' = chernClass J := by
  obtain ⟨P, rfl, rfl⟩ := exists_cayleyPath h h'
  exact chernClass_eq_of_complexIso (P.iso 1 0)

/-- **The index `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m` is the same for all compatible almost complex structures.** -/
theorem isExpectedIndex_iff_of_isCompatible (h : IsCompatible om J) (h' : IsCompatible om J') (m : ℕ) (g : ℤ)
    (c : Module.Dual ℝ (DeRhamH2 E Q)) (d : ℤ) : IsExpectedIndex m J' g c d ↔ IsExpectedIndex m J g c d := by
  unfold IsExpectedIndex chernNumber
  rw [chernClass_eq_of_isCompatible h h']

end GWMemoir.General
