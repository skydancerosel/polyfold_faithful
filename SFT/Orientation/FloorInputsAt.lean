import SFT.Orientation.FloorInputs
import SFT.Orientation.JoinDeco

/-!
# The inputs of the sign rule at smooth objects

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`HasFloorInputs` asks for the isomorphisms `f_v`, `f_u` of the floors and for the decoration of the joined building before anything is said about the smoothness of the objects. The orientations are defined at smooth objects only.

* `HasFloorInputsAt`: the same statement, where the objects are smooth and the choices may depend on this.
* **`HasFloorInputsAt.hasFloorInputs`**: it implies `HasFloorInputs`. If an object is not smooth, any isomorphisms and the decoration of `exists_isJoinDeco` may be used.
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

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}




/-- **The inputs of the sign rule at smooth objects**: `HasFloorInputs`, where the isomorphisms of the floors and the decoration may depend on the smoothness of the objects. -/
def HasFloorInputsAt (par : orbits H → ZMod 2) (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0), Cls v → Cls u → ∀ (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), Fits M d d' →
    ∀ {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) {bv bu : 𝒥}, IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu →
        ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet),
          ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T), FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h → (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥ →
              (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) →
              ∀ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F), (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) →
                BlockInputs (XX := fun b => ↥(𝔤.pointb hyb b).T) (WW := fun b => ↥(𝔤.pointb hyb b).K) (𝔤.blockData hys hyb honto ρ hρ h0) bu bv (ptOpr hF.2 (𝔤.point hys) hS) (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv)) (readOr hF.2 hys (o x T e hys) hS) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) (faceSign M d d' par)

/-- **The isomorphisms and the decoration may be chosen after the smoothness of the objects.** If one of the objects is not smooth, any isomorphisms and any decoration of the joined building will do, and there is nothing to show. -/
theorem HasFloorInputsAt.hasFloorInputs {par : orbits H → ZMod 2} {Cls : Building H 3 (δ.δ 0).δ → Prop} {o : DecoOrientation hF bp} (h : HasFloorInputsAt par Cls o) : HasFloorInputs par Cls o := by
  intro v u hv hu cv cu M d d' hd x T 𝒥 _ xb Tb Y G 𝔤 bv bu hg
  by_cases hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet ∧ ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet
  · refine (h hv hu cv cu M d d' hd T Tb 𝔤 hg hs.1 hs.2).imp fun fv H => H.imp fun fu H => H.imp fun e H => ⟨H.1, H.2.1, fun _ _ => ?_⟩
    have K := H.2.2
    exact K
  · refine Exists.elim (exists_isJoinDeco hg.iso.some hd) fun e he => ⟨hg.isov.some, hg.isou.some, e, he.map_orbit_N, he.map_orbit_P, fun hys hyb => ?_⟩
    exact (hs ⟨hys, hyb⟩).elim

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasFloorInputsAt", "hasFloorInputs"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
