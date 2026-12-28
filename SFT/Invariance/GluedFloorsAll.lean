import SFT.Invariance.FaceAllFloors
import SFT.Invariance.FaceStartExists
import SFT.Invariance.FloorGermPath
import SFT.Invariance.FaceSetupExists
import SFT.Invariance.FacePathTransport
import SFT.Orientation.PointOrientation

/-!
# The relation of two floors for floors with nodes

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* **`isGluedFloors_of_smooth`**: for lawful and parallel orientations the relation `IsGluedFloors` for floors without nodes implies the relation for all floors.
* **`isGluedFloors_limDeco_of_smooth`**: the same for the orientations `limDeco`, which are lawful and parallel.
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

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
  (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)

section General

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × R.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj R.S.A.P (Prod.snd : (Fin n → ℝ) × R.S.A.Obj → R.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × R.S.A.Obj) → (Fin n → ℝ) × R.S.A.Obj))]
  (hbump : R.S.A.X.PObj.AdmitsBumpFunctions)

include ha in
/-- **From floors without nodes to all floors.** If the orientations `o` obey the laws of `IsLawful` and are parallel along paths in the charts, the relation of two floors holds for all buildings with one floor as soon as it holds for those without nodes. -/
theorem isGluedFloors_of_smooth {o : DecoOrientation hF bp} (ho : IsLawful hsec par o) (hpar : IsParallel hX hbump hft hsec o) (hsm : IsGluedFloors par Building.IsSmoothFloor o) : IsGluedFloors par (fun _ => True) o := by
  intro v u hv hu _ _ M d d' hd x T 𝒦 _ xb Tb Y G₁ 𝔤 bv bu hg
  by_cases hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet
  · let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    refine (exists_faceSetup_join ha hft.toIsScFredholmSection.isScSmooth.1 hv hu hg.nv hg.nu M hs T hg.iso).elim fun 𝒥 h => h.elim fun _ h => h.elim fun F h => h.elim fun U h => h.elim fun G h => h.elim fun γ h => h.elim fun N h => h.elim fun Λ h => h.elim fun bv' h => h.elim fun bu' h => ?_
    obtain ⟨hP, hΛ, hV, hC, h1, iv, iu, hne, hall, f⟩ := h
    exact FaceSetup.exists_gluing_of_start (G := G) (γ := γ) hP ha hΛ hV hC h1 iv iu hne hall hX hbump hft hsec ho hpar hsm hd f.some (fun hys hyb => FaceSetup.hasStart hX hbump hft hsec hP ha hΛ hV hC hne hys hyb)
      (FaceSetup.isFloorGerm_pathGerm_zero G hv hu hg.nv hg.nu M Λ γ iv iu hall hP ha hft.toIsScFredholmSection.isScSmooth.1 hΛ hV 0 (FaceSetup.pathPt_zero G γ Λ (le_refl (0 : ℝ))).symm (fun b => (FaceSetup.pathPtb_zero G γ Λ b (le_refl (0 : ℝ))).symm) f)
      (fun q M₁ f₁ => FaceSetup.isFloorGerm_germQ G Λ γ iv iu hall hP ha hft.toIsScFredholmSection hΛ hV q M₁ f₁) hg
  · exact (exists_isJoinDeco hg.iso.some hd).elim fun e he => ⟨hg.isov.some, hg.isou.some, e, he.map_orbit_N, he.map_orbit_P, fun hys => absurd hys hs⟩

end General

section Limit

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

/-- **From floors without nodes to all floors, for the orientations `limDeco`.** -/
theorem isGluedFloors_limDeco_of_smooth (hsm : IsGluedFloors 𝔉.orbPar Building.IsSmoothFloor (limDeco ha hX hF hft hsec hn hb)) : IsGluedFloors 𝔉.orbPar (fun _ => True) (limDeco ha hX hF hft hsec hn hb) := by
  have p1 := paracompactSpace_rn_prod R.S.A.X.PObj
  have p2 := paracompactSpace_rn_pullback R.S.A.B
  have p3 := paracompactSpace_rn_rn_prod R.S.A.X.PObj
  have p4 := paracompactSpace_rn_rn_pullback R.S.A.B
  have hC := centreContinuous_all ha hX hF hft hsec hn hb
  intro v u
  exact isGluedFloors_of_smooth ha hX hft hsec (admitsBumpFunctions_obj R) (isLawful_limDeco hC)
    (fun T _ _ hy hy' hs hs' _ _ h _ hγ hγT h₀ h₁ => transport_limDeco hC (admitsBumpFunctions_obj R) T hy hy' hs hs' h hγ hγT h₀ h₁) hsm

end Limit

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["isGluedFloors_of_smooth", "isGluedFloors_limDeco_of_smooth"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
