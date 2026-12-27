import SFT.Invariance.JoinSplitting
import SFT.Invariance.FloorGluing

/-!
# The gluing relation at a rigid curve and a rigid block from the relation of two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

`IsGluedFloors` is a relation of orientations at a building with two floors, without a perturbation. At a boundary point joined from a rigid curve and a rigid block the coordinates `FaceBlock` and one pair of related operators exist, so it gives the relations `IsGluedAbove` and `IsGluedBelow`, for every partial matching, the empty one included.

* `isGluedAt_of_related`: the relation at one point from the equation for all coordinates and all related operators;
* `HasFloorGerm`: there is a germ of variations over the joined building whose parts are the floors, along which `Λ` is a product;
* **`isGluedAbove_of_floors`**, **`isGluedBelow_of_floors`**: the two gluing relations of a curve and a block.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q} {par : orbits H → ZMod 2} {bp : orbits H → Q}

section Coordinates

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **The coordinates and one pair of related operators give the relation at the point**, from the relation for these data. -/
theorem isGluedAt_of_related {𝔤 : PartGerm R.S.A R.F x xb G} {bv bu : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet}
    {w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys} {wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu)} {wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv)} {r : ℚ} (honto : 𝔤.Onto) (hc : HasFaceBlock 𝔤 hys hyb honto)
    (hrel : ∀ (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0), ∃ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K),
      S ∈ (𝔤.point hys).linSet R.F ∧ (∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F) ∧ (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb))
    (key : ∀ (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T) (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥),
      (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) →
      ∀ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F), (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) →
        ∃ j m : ℕ, (-1 : ℚ) ^ m = r ∧ Even (j + (1 + Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) + m)) ∧
          Orientation.IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) (readOr hF.2 hys w hS) (readOr hF.2 (hyb bu) wu (hSb bu)) (readOr hF.2 (hyb bv) wv (hSb bv)) j) :
    IsGluedAt 𝔤 hF hne hall hys hyb w wu wv r := by
  refine Exists.intro honto ?_
  refine hc.imp fun ρ c => c.imp fun hρ c => c.imp fun h0 c => ?_
  refine Exists.elim c.1 fun h hh => Nonempty.elim (c.2.2.2 h hh) fun 𝔉 => Exists.elim (hrel ρ hρ h0) fun S q => Exists.elim q fun Sb q => ?_
  refine Exists.intro h (Exists.intro 𝔉 (Exists.intro c.2.2.1 (Exists.intro S (Exists.intro q.1 (Exists.intro Sb (Exists.intro q.2.1 ?_))))))
  exact (key ρ hρ h0 h 𝔉 c.2.2.1 c.2.1 S q.1 Sb q.2.1 q.2.2).imp fun j k => k.imp fun m k => ⟨c.2.1, k⟩

end Coordinates

variable (R) in
/-- **A germ of variations over `join M` whose parts are the floors**: at some object `x` over `join M` there is a germ with the two floors as its parts (`IsFloorGerm`), along which `Λ` is the product of `Λv` and `Λu` (`IsJoinGerm`). `up` says whether the marked sphere lies in the upper part. No orientation occurs. -/
def HasFloorGerm (Λ Λv Λu : FormSpace δ → ℚ≥0) (up : Bool) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) : Prop :=
  ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (𝒥 : Type) (_ : Fintype 𝒥) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
    (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (Λb : 𝒥 → FormSpace δ → ℚ≥0) (bv bu : 𝒥),
    IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu ∧ IsJoinGerm hv hu M T 𝔤 Λ Λb bv bu (if up then bu else bv) ∧ Λb bv = Λv ∧ Λb bu = Λu

section Main

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {Cls : Building H 3 (δ.δ 0).δ → Prop} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h hn hR in
/-- **A rigid curve below a rigid block**: the relation `IsGluedAbove` follows from the relation of two floors and the germs. -/
theorem isGluedAbove_of_floors (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (o : DecoOrientation hF bp) (ho : IsGluedFloors par Cls o) (hv₀ : ∀ {v : Building H 3 (δ.δ 0).δ}, IsRigid R 𝒰₀ Λ₀ v → Cls v) (hβ : ∀ {β : Building H 3 (δ.δ 0).δ}, IsRigidBlock R 𝒰 Λ q₀ β → Cls β)
    (hg : ∀ {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (M : PMatching v β), IsRigid R 𝒰₀ Λ₀ v → IsRigidBlock R 𝒰 Λ q₀ β → HasFloorGerm R Λ Λ₀ Λ true hv hu M) : IsGluedAbove 𝒰₀ 𝒰 Λ₀ Λ par q₀ o o := by
  intro v β hv hu M d d' rv rβ hfit
  obtain ⟨x, T, 𝒥, _, xb, Tb, _, _, 𝔤, Λb, bv, bu, hf, hj, hΛv, hΛu⟩ := hg hv hu M rv rβ
  obtain ⟨fv, fu, e, e1, e2, key⟩ := ho hv hu (hv₀ rv) (hβ rβ) M d d' hfit T Tb 𝔤 hf
  have hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v := (class_bld (Tb bv)).trans (buildingClass_eq.2 ⟨fv.symm⟩)
  have hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ β := (class_bld (Tb bu)).trans (buildingClass_eq.2 ⟨fu.symm⟩)
  obtain ⟨r1, r2, r3⟩ := h.isPartReady_upp hn hR h₀ hv hu rv rβ hj hΛv hΛu hxv hxu
  refine ⟨x, T, 𝒥, _, xb, Tb, _, _, 𝔤, Λb, bv, bu, fv, fu, e, hj, hΛv, hΛu, e1, e2, fun hys hyb => ?_⟩
  exact isGluedAt_of_related hj.ne hj.all hj.onto (hj.exists_faceBlock hF r1 r2 r3 hys hyb) (hj.exists_related hF r1 r2 r3) (key hys hyb hj.onto)

include h hn hR in
/-- **A rigid curve above a rigid block**: the relation `IsGluedBelow` follows from the relation of two floors and the germs. -/
theorem isGluedBelow_of_floors (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (o : DecoOrientation hF bp) (ho : IsGluedFloors par Cls o) (hu₁ : ∀ {u : Building H 3 (δ.δ 0).δ}, IsRigid R 𝒰₁ Λ₁ u → Cls u) (hβ : ∀ {β : Building H 3 (δ.δ 0).δ}, IsRigidBlock R 𝒰 Λ q₀ β → Cls β)
    (hg : ∀ {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (M : PMatching β u), IsRigidBlock R 𝒰 Λ q₀ β → IsRigid R 𝒰₁ Λ₁ u → HasFloorGerm R Λ Λ Λ₁ false hv hu M) : IsGluedBelow 𝒰₁ 𝒰 Λ₁ Λ par q₀ o o := by
  intro β u hv hu M d d' rβ ru hfit
  obtain ⟨x, T, 𝒥, _, xb, Tb, _, _, 𝔤, Λb, bv, bu, hf, hj, hΛv, hΛu⟩ := hg hv hu M rβ ru
  obtain ⟨fv, fu, e, e1, e2, key⟩ := ho hv hu (hβ rβ) (hu₁ ru) M d d' hfit T Tb 𝔤 hf
  have hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ β := (class_bld (Tb bv)).trans (buildingClass_eq.2 ⟨fv.symm⟩)
  have hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u := (class_bld (Tb bu)).trans (buildingClass_eq.2 ⟨fu.symm⟩)
  obtain ⟨r1, r2, r3⟩ := h.isPartReady_low hn hR h₁ hv hu rβ ru hj hΛv hΛu hxv hxu
  refine ⟨x, T, 𝒥, _, xb, Tb, _, _, 𝔤, Λb, bv, bu, fv, fu, e, hj, hΛv, hΛu, e1, e2, fun hys hyb => ?_⟩
  exact isGluedAt_of_related hj.ne hj.all hj.onto (hj.exists_faceBlock hF r1 r2 r3 hys hyb) (hj.exists_related hF r1 r2 r3) (key hys hyb hj.onto)

end Main

end SFT

/-! The statement of this theorem is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "isGluedAt_of_related"
