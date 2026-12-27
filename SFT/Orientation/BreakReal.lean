import SFT.Orientation.BreakPoints
import SFT.Orientation.BreakCorr

/-!
# The orientation at a point near a building with two floors, with the variables of the true derivative

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The variables of a vector in the chart centred at `y` and the variables of the true derivative differ by a unipotent isomorphism `P = 1 + N`, which acts trivially on the orientations (`CentreSetup.exists_isCorr`).

* **`CentreSetup.exists_glue_real_corr`**: `CentreSetup.exists_glue_real` with the factor `P`: for any choice of the points at `y` the maps `Θ ∘ P ∘ a` and `g` take the reading of the orientation at `y` to the orientation of the operator of the floor, with one real number as level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)

variable {𝓁 : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl : 𝓁.fl = S.T.i.X.floorLev.fl) (hcyl : 𝓁.cyl = S.T.i.X.floorLev.cyl)
  {Z : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j Z V)
  {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N} {D₁ : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u} {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (hW : (endSystem δ S.T.i.X.hB).pts ⊆ Z) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (c : ConstraintCut (𝒦.conV S.𝒜 S.h D₁ (le_refl 2) 0 V) X₂)
  {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  {p : ChartPoint a.S.A.B y} {α : ↥p.T ≃L[ℝ] X₁} {β : ↥p.K ≃L[ℝ] Y₁} {R : FredholmOp X₁ Y₁}

include hfl hcyl in
/-- **The orientation at `y` in any reading `R`, for any choice of the points at `y`, with the variables of the true derivative.** `Pu` is the unipotent isomorphism of `CentreSetup.exists_isCorr`. The maps `Θ ∘ Pu ∘ a` and `g` take the reading of the orientation of `DET (∂̄_J̃, y)` to `levelOr d (+ ∂_a) o`, where `o` is the orientation of the operator of the floor with the shift, for the new points. No sign appears. -/
theorem exists_glue_real_corr (hZ : Z = S.T.i.X.B.special ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (hol : holFields S.T.i.X.Srf.j Z = ⊥)
    {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p hF.2 α β R)
    {Pu : CutKer S.c ≃L[ℝ] CutKer S.c} (hPu : Orientation.Near Pu (ContinuousLinearEquiv.refl ℝ _) S.flOp S.flOp) (h1 : ∀ r, glue hPu r = r) :
    ∃ (Θ : CutKer S.c ≃L[ℝ] LinearMap.ker (cutLevel c (𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2)) : X₂ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ))
      (n : Orientation.Near (((S.brkA α).trans Pu).trans Θ) (S.brkG β) R ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).reindex (oneFloorE S.T.i.X.B.top)).op),
      (∀ x, IsRelated S.𝒜 S.h S.D₀ D₁ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x))
        (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x))) 1) ∧
      glue n (hR.ofOrx hy hsec (S.or ha hF hsec)) = levelOr ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).reindex (oneFloorE S.T.i.X.B.top)) lineK
        (floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW ht c (floorConstOr S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all))) := by
  refine (S.exists_glue_points hfl hcyl 𝒱 hW ht c hZ hP hol).elim fun Θ h => h.elim fun hΘ h => ⟨Θ, ?_⟩
  refine (S.exists_glue_corr (ha := ha) (hF := hF) hsec hR hPu h1).elim fun n₀ h₀ => ?_
  exact (exists_glue_reindex (oneFloorE S.T.i.X.B.top) n₀ hΘ (conjOr_oneFloorE S.T.i.X.B.top) h₀ h.2).elim fun n hn => ⟨n, h.1, hn⟩

end CentreSetup

end SFT
