import SFT.Hamiltonian.FaceBlockOrientation
import SFT.Orientation.FaceReference

/-!
# The product formula for the orientations from the gluing of two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on polyfolds and symplectic field theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2 and 9.3.8.

* `IsGluedOrientation o`: at a building joined from two rigid curves, the orientations `o` at the building and at the two curves are related by gluing maps with the relations `IsFaceGluing`, in coordinates at the face, for one reference operator, and the sign is the one of the order of the ends.
* **`isProductOrientation_of_gluing`**: then `IsProductOrientation o`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

variable (𝒰 Λ par) in
/-- **The orientations at a joined building are related by the gluing of the floors.** The data are those of `IsProductOrientation`. In coordinates `𝔉` at the face there are operators `T₀ ∈ Lin(∂̄_J̃, x)`, `T₀_b ∈ Lin(∂̄_J̃, x_b)` such that their orientations and the operator `L_C` over the cylinders satisfy `IsFaceGluing` with a sign `(-1)^j`, and `(-1)^{j + 1}` is the sign of the order of the ends. No branch of the perturbation occurs in this statement. -/
def IsGluedOrientation (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (o : DecoOrientation hF bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), IsRigid R 𝒰 Λ v → IsRigid R 𝒰 Λ u → M.dom.Nonempty → Fits M d d' →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι), IsFaceGerm T xb Tb 𝔤 → ∀ 𝔓 : PieceVariations T xb Tb 𝒜 𝔤, Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))) →
        ∃ (bv bu : 𝒥) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet),
              ∃ (honto : (𝔓.toPartGerm hR hF.1.1.1).Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T)
                (𝔉 : FaceBlock ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0) h) (hc : ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).constVec = ⊥)
                (T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) (Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F)
                (j m : ℕ),
                (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ (-1 : ℚ) ^ m = faceSign M d d' par ∧ Even (j + (1 + m)) ∧
                  Orientation.IsFaceGluing (Tc := 𝔉.opC hc) (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (readOr hF.2 hys (o x T e hys) hT₀) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hTb₀ bu)) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hTb₀ bv)) j

/-- The gluing gives the formula at the reference operator. -/
theorem isReferenceOrientation_of_gluing (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (o : DecoOrientation hF bp) (ho : IsGluedOrientation 𝒰 Λ par hR o) : IsReferenceOrientation 𝒰 Λ par hR o := by
  intro v u hv hu M d d' rv ru hM hfit ι _ _ Φ 𝒜 x T 𝒥 _ xb Tb 𝔤 hface 𝔓 hw
  refine (ho hv hu M d d' rv ru hM hfit 𝒜 T xb Tb 𝔤 hface 𝔓 hw).imp fun bv r => r.imp fun bu r => r.imp fun fv r => r.imp fun fu r => r.imp fun e r => r.imp fun hne r => r.imp fun hall r => ⟨r.1, r.2.1, fun hys hyb => ?_⟩
  refine (r.2.2 hys hyb).imp fun honto r => r.imp fun ρ r => r.imp fun hρ r => r.imp fun h0 r => r.imp fun h r => r.imp fun 𝔉 r => r.imp fun hc r => r.imp fun T₀ r => r.imp fun hT₀ r => r.imp fun Tb₀ r => r.imp fun hTb₀ r => ?_
  refine Exists.elim r fun j r => Exists.elim r fun m r => ?_
  refine Exists.elim (r.2.2.2.glue_eq (𝔉.isIso_opC hc) 0) fun nr hnr => ?_
  exact Exists.intro (𝔉.opC hc) (Exists.intro (Orientation.Cpt.refl _) (Exists.intro (Orientation.unitOr (𝔉.isIso_opC hc)) (Exists.intro 0 (Exists.intro nr (Exists.intro m ⟨r.1, Orientation.tr_self _ _, r.2.1, hnr.trans (Orientation.sgn_congr r.2.2.1 _)⟩)))))

/-- **The product formula for the orientations** follows from the gluing of the floors. -/
theorem isProductOrientation_of_gluing (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hadd : IndexAdditive R) (o : DecoOrientation hF bp)
    (ho : IsGluedOrientation 𝒰 Λ par hR o) : IsProductOrientation 𝒰 Λ par o := isProductOrientation_of_reference h hR hft hadd o (isReferenceOrientation_of_gluing hR o ho)

/-- **The product formula for the signs** follows from the gluing of the floors. -/
theorem isProductSign_of_gluing (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hadd : IndexAdditive R) (o : DecoOrientation hF bp)
    (ho : IsGluedOrientation 𝒰 Λ par hR o) : IsProductSign 𝒰 Λ par (signOf o) := isProductSign_signOf h hR hft hsec hadd o (isProductOrientation_of_gluing h hR hft hadd o ho)

end SFT
