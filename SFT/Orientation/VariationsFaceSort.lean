import SFT.Orientation.DeltaOrientation
import SFT.Orientation.VariationsFaceTheta
import SFT.Orientation.FreeConstants
import SFT.Orientation.BreakConstraints

/-!
# The orientation of the glued surface with all constraints, in the order of the variables for the gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be a building with one floor near a building with two floors. The operator at `y` is described with the constraint points of the chart `X'` at the building with two floors. The points on the trivial cylinders are not needed at `y`.

* **`CentreSetup.exists_glueTheta_sort`**: the map `Θ` which gives up these points takes the orientation of the operator with all points, with the variables in the order (variations, constants at the free ends), (sections, constants at the interface), to the orientation without them. No sign appears.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
  {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V)
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) (hW' : (endSystem δ S.T.i.X.hB).pts ⊆ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z})
  (c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂)
  (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p]

/-- **The orientation at `y` from the glued surface with all constraints.** The map `Θ` of `NearFaceCon.exists_glueTheta` takes the orientation of the operator with all constraint points of `X'`, with the constants at the ends with `¬ p` next to the variations, to the orientation `floorOr` for the constraints which are kept. -/
theorem CentreSetup.exists_glueTheta_sort (h : S.NearFaceCon C hc j) :
    ∃ (Kc : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)) (Θ : X₂ ≃L[ℝ] X₁)
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) ((cutSort S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) p c').op (endVar S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p C.glVar hW') (floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p)) (c.op (varCol S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 hW) (floorMapOp S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0))),
      (∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1)) ∧
      (∀ (ju : Fin (X'.B.top + 1)) x, (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (Θ x)).2 = (S.glLevels C hc ju).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c'.incl x).2) ∧
      (∀ v (Y : S.T.i.X.Srf.S → E2), SmoothVectorField Y → (∀ x ∈ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt, Y x = 0) → IsDbar S.T.i.X.Srf.j Y (C.glVar.A v - 𝒱.A (DomainVar.proj 𝒱 C.glVar v)).val →
        ∀ p, (S.glFree C X'.cylF X'.cylF_subset).con S.𝒜 S.h S.D₀ (le_refl 2) 0 (Kc v) p = (S.glFree C X'.cylF X'.cylF_subset).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u p ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C X'.cylF X'.cylF_subset).pt p) (Y ((S.glFree C X'.cylF X'.cylF_subset).pt p)))) ∧
      Orientation.glue hΘ (Orientation.constrOr (cutSort S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) p c') (endVar S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p C.glVar hW') (Orientation.sumK (vcx C.glVar.rot_rot) (vcx (partRot_sq S.𝒪.hasOrbitEnds S.D₀ fun x => ¬p x)))
        (Orientation.sumK ((S.glFree C X'.cylF X'.cylF_subset).conOr h.transFree) ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conOr h.trans)) (Orientation.extOr (isExt_floorExt S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 p) (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all) (vcx (partRot_sq S.𝒪.hasOrbitEnds S.D₀ p)))) = (floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW h.trans c (floorConstOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all))) := by
  refine (h.exists_glueTheta 𝒱 S.D₀ hW hW' c c').imp fun Kc H => H.imp fun Θ H => ?_
  obtain ⟨hΘ, b1, -, b3, b4, b5⟩ := H
  obtain ⟨hΘ', e⟩ := exists_glue_sort S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 C.glVar (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset) p hW' h.trans h.transFree c' (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all) hΘ
  exact ⟨hΘ', b1, b3, b4, e.trans (b5 _)⟩

end All

end SFT
