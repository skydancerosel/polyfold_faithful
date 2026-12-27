import SFT.Invariance.BlockOrientations
import SFT.Hamiltonian.FaceGluing
import SFT.Lift.SignedBoundary

/-!
# The laws of the signs at the curves

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 15 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Theorems 9.5.1 and 15.4.1.

The signs `signOf o` of the operators at the rigid curves and at the boundary points of the solution spaces of dimension one, for orientations `o` with the laws `IsLawful`.

* **`ConsistentPerturbation.curveBranchSigns`**: these signs have the laws `BranchSigns`;
* `ConsistentPerturbation.isBoundarySumZero_signOf`: for `o = limDeco` the sum over the boundary points in a class is zero;
* **`ConsistentPerturbation.exists_orientationSigns`**: the signs of `limDeco` as `OrientationSigns`, from the gluing of the floors `IsGluedOrientation`.

The properties `CentreContinuous` and `IsGluedOrientation` of the orientations are hypotheses here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hft : R.S.A.B.IsScFredholmSectionTame R.F) {hsec : R.S.A.B.HasScPlusSectionsThrough}

/-- **The signs at the curves have the laws `BranchSigns`**, for orientations with the laws `IsLawful`. -/
def curveBranchSigns {o : DecoOrientation hF bp} (ho : IsLawful hsec par o) : BranchSigns R Λ par bp (fun α => IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α) :=
  ho.branchSigns (fun h1 f => h1.imp (fun h => h.iso f) fun h => h.iso f) (fun hT => smooth_of_solution h hR hF (isSolutionFor_of hT) (class_bld _)) (signOf o) (fun hT _ _ hL => signOf_unit h hR hft hsec o hT hL)
    (fun _ φ h1 h2 hys hys' _ _ e L _ => by
      unfold signOf
      rw [dif_pos hys, dif_pos hys', ← e]
      exact congrArg₂ (· + ·) (isoSign_conjOp hF hsec φ _ h1.symm h2.symm hys hys' _ L) (outSign_conjOp hF hsec φ _ h1.symm h2.symm hys hys' _ L))
    (fun _ hys _ _ hne L _ => by
      unfold signOf
      rw [dif_pos hys, dif_pos hys, isoSign_of_ne hF.2 hys hne L, outSign_of_ne hF.2 hys hne L, neg_add])
    (fun hys _ _ e _ => by
      unfold signOf
      rw [dif_pos hys, dif_pos hys, e])

variable {hft} (hn : 2 ≤ n) {hb : 𝔉.IsBased bp} (hC : CentreContinuous hR hX hF hft hsec hn hb)

include h hC in
/-- **The sum over the boundary points of a class is zero** for the signs of `limDeco`. -/
theorem isBoundarySumZero_signOf : IsBoundarySumZero 𝒰 Λ 𝔉.orbPar (signOf (limDeco hR hX hF hft hsec hn hb)) := by
  refine isBoundarySumZero_of_orientations h hR hF hft hsec _ fun a ha _ LN LP => ?_
  have hcls : ∀ {x₀ x : R.S.A.Obj} (T : ChartTriv R x₀), x ∈ T.V → x ∈ indexClassPart R 𝒰 a 1 → (T.bld x).inv = a.inv := fun {x₀ x} T hx hxV => by
    have h1 := hxV.1.2
    rw [← buildingClass_bld T hx] at h1
    rw [← mem_classSet_iff.1 h1, Building.inv_cls]
  obtain ⟨o, h1, h2⟩ := exists_isOrientationOver_lists (hX := hX) (hF := hF) (hft := hft) hC ha.2.1.1 ha.2.2.1 ha.2.1.2 ha.2.2.2 (h.isOpen_indexClassPart (a := a) 1) (isSaturated_indexClassPart hF _) hcls LN LP
  refine ⟨o, h1, fun x T d hys hT hcl hLN hLP L hL => ?_⟩
  have hxV : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a 1 := by
    refine (mem_indexClassPart_iff hft hys).2 ⟨hcl ▸ mem_classPart_of_solution hT.1.1 (class_bld T), ?_⟩
    have h3 := h.isIndexAt_of_hasInd hR hF hT.1.1 hT.1.2.1 (class_bld T)
    norm_num at h3
    exact h3
  have h4 : limDeco hR hX hF hft hsec hn hb x T d hys = o _ hys := h2 T T.mem hxV hys d.num ⟨hLN, hLP⟩
  rw [(signOf_face h hR hft hsec _ (d := d) hT hys hL).1, h4]

include h hC in
/-- **The orientations of the solutions**: if the orientations `limDeco` are related by the gluing of the floors, their signs are `OrientationSigns`. -/
theorem exists_orientationSigns (hadd : IndexAdditive R) (hg : IsGluedOrientation 𝒰 Λ 𝔉.orbPar hR (limDeco hR hX hF hft hsec hn hb)) : ∃ S : OrientationSigns R 𝒰 Λ 𝔉.orbPar bp, S.sgn = signOf (limDeco hR hX hF hft hsec hn hb) :=
  let B := h.curveBranchSigns hR hft (isLawful_limDeco hC)
  ⟨⟨B.sgn, B.unit, B.natural, B.renumber, B.rotate, isProductSign_of_gluing h hR hft hsec hadd _ hg, h.isBoundarySumZero_signOf hR hn hC⟩, rfl⟩

end ConsistentPerturbation

end SFT
