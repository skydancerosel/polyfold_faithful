import SFT.Orientation.GermPath
import SFT.Orientation.FaceCentreRead
import SFT.Invariance.FaceInward
import SFT.Orientation.VariationsFaceFloors

/-!
# The sign of the first coordinate of the floors at a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 9.3.

At a building with two floors let `ρ` be a functional on the tangent space which is not positive on the inward vectors, for example the outward coordinate of a face germ. The first coordinate of the splitting `floorS` into the parameter of the gluing and the two floors is `-ṙ`.

* `exists_pos_of_inward`: a functional `ℓ` which vanishes on the kernel of `ρ` and is negative on one inward vector is positive together with `ρ` on some vector.
* `FaceSetup.exists_pos_first`: the case of `-ṙ` at a building with two floors.
* `GermFloors.sE`: the splitting `floorS` for the data of the two floors; `GermFloors.r_eq`: its first coordinate is `-ṙ`, read in any chart at the building.
* **`GermFloors.exists_pos_vector`**: the same for the first coordinate of `sE`, in the coordinates `tE` of a chart which is centred at the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

universe v₁

namespace SFT

open SFT.Fredholm (Ambient)
open Perturbation BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

/-- **A vector on which two functionals are positive.** `ρ` is a functional on the tangent space at `x`, read in the chart `p`, which is not positive on the inward vectors; `ℓ` is a functional on the space of a second chart `p'`, which vanishes on the kernel of `ρ` and is negative on an inward vector. -/
theorem exists_pos_of_inward {A : SEP.{v₁}} {x : A.X.PObj.Level 1} (p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {ρ : ↥p.T →L[ℝ] ℝ} {ℓ : p'.c.φ.model.E 0 →L[ℝ] ℝ} (h0 : ∀ t, ρ t = 0 → ℓ (p.transferT p' t).1 = 0)
    (hin : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥p.T), t.1 = chartVec p.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    (h1 : ∃ α : A.X.PObj.tangentFiber x, A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1 ∧ ℓ (chartVec p'.c.isChart α.1) < 0) : ∃ t₀ : ↥p.T, 0 < ρ t₀ ∧ 0 < ℓ (p.transferT p' t₀).1 := by
  obtain ⟨α, hα, h2⟩ := h1
  let t : ↥p.T := ⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩
  have h4 : ℓ (p.transferT p' t).1 < 0 := (congrArg ℓ (chartVec_transferT (p := p) (p' := p') (levelVal_mem x) (congrArg _ α.2)).symm).trans_lt h2
  have h5 : ρ t < 0 := lt_of_le_of_ne (not_lt.1 fun h => hin α t rfl h hα) fun h => h4.ne (h0 t h)
  refine ⟨-t, by rw [map_neg]; exact neg_pos.2 h5, ?_⟩
  have h6 : ℓ (p.transferT p' (-t)).1 = -ℓ (p.transferT p' t).1 := by rw [map_neg]; exact map_neg ℓ _
  rw [h6]; exact neg_pos.2 h4

/-- The same for a function `ℓ'` which agrees with `ℓ`. -/
theorem exists_pos_of_inward' {A : SEP.{v₁}} {x : A.X.PObj.Level 1} (p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {ρ : ↥p.T →L[ℝ] ℝ} {ℓ : p'.c.φ.model.E 0 →L[ℝ] ℝ} {ℓ' : ↥p.T → ℝ} (e : ∀ t, ℓ (p.transferT p' t).1 = ℓ' t) (h0 : ∀ t, ρ t = 0 → ℓ' t = 0)
    (hin : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥p.T), t.1 = chartVec p.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    (h1 : ∃ α : A.X.PObj.tangentFiber x, A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1 ∧ ℓ (chartVec p'.c.isChart α.1) < 0) : ∃ t₀ : ↥p.T, 0 < ρ t₀ ∧ 0 < ℓ' t₀ :=
  (exists_pos_of_inward p p' (fun t h => (e t).trans (h0 t h)) hin h1).imp fun t₀ h => ⟨h.1, (e t₀) ▸ h.2⟩


attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥]

/-- For one interface `-Σ (-r) = r`. -/
theorem neg_sumL_neg {k : ℕ} (h1 : k = 1) (r : ℝ) : -sumL k (fun _ => -r) = r := by
  rw [sumL_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h1, one_smul, neg_neg]

/-- **A vector on which `ρ` and `-ṙ` are positive**, at a building with two floors, for a function `ℓ` on the tangent space which is `-ṙ` in the chart of the face setup. -/
theorem FaceSetup.exists_pos_first (F : FaceSetup a x 𝒥) (h1 : F.B.top = 1) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) {ρ : ↥p.T →L[ℝ] ℝ} {ℓ : ↥p.T → ℝ}
    (hℓ : ∀ t l, F.rOp 0 (p.transferT (F.T.centrePt F.T.mem hys) t).1 l = -ℓ t) (h0 : ∀ t, ρ t = 0 → ℓ t = 0)
    (hin : ∀ (α : a.S.A.X.PObj.tangentFiber x) (t : ↥p.T), t.1 = chartVec p.c.isChart α.1 → 0 < ρ t → ¬ a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x) α.1) :
    ∃ t₀ : ↥p.T, 0 < ρ t₀ ∧ 0 < ℓ t₀ :=
  exists_pos_of_inward' p (F.T.centrePt F.T.mem hys) (ℓ := F.outL)
    (fun t => (F.outL_apply _).trans ((congrArg (fun r => -sumL F.B.top r) (funext (hℓ t))).trans (neg_sumL_neg h1 _))) h0 hin (F.exists_inward h1)

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}

section Coord

variable {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

set_option maxHeartbeats 3200000 in
-- the coordinates are a composition over the data of the chart
/-- The coordinates `tE` keep `ṙ`. -/
theorem GermFace.tE_r (𝔣 : GermFace 𝔠 hx hF) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) (t : ↥p.T) (l : Fin T.i.X.B.top) :
    (𝔣.tE p t).1.1 l = (show T.i.X.Sp 0 from (p.transferT (T.centrePt T.mem hx) t).1).1.1 l := by
  have := 𝔠.noNode
  exact congrFun (tanX_r 𝔣.Fch 𝔣.hV 𝔠.centred hx (p.transferT (T.centrePt T.mem hx) t)) l

/-- The splitting of the parameters at the building: the parameter `-ṙ` and the two floors, the upper one first. -/
abbrev GermFloors.sE [IsEmpty (FloorNode T.i.X.B)] {𝔣 : GermFace 𝔠 hx hF} (𝔩 : GermFloors 𝔣) := floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq

set_option maxHeartbeats 3200000 in
-- the splitting is compared with its definition over the data of the chart
/-- The first coordinate of the splitting `sE` is `-ṙ`, for the coordinates `tE` of the tangent space, read in the chart `p`. -/
theorem GermFloors.r_eq [IsEmpty (FloorNode T.i.X.B)] {𝔣 : GermFace 𝔠 hx hF} (𝔩 : GermFloors 𝔣) (p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 x)) (t : ↥p.T) (l : Fin T.i.X.B.top) :
    (show T.i.X.Sp 0 from (p.transferT (T.centrePt T.mem hx) t).1).1.1 l = -(𝔩.sE (𝔣.tE p t)).1 :=
  (𝔣.tE_r p t l).symm.trans (floorS_r 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq 𝔩.par (𝔣.tE p t) l)

end Coord

set_option maxHeartbeats 3200000 in
-- the coordinates are a composition over the data of the chart
/-- **A vector on which `ρ` and the first coordinate of the splitting into the floors are positive.** `𝔤` is a germ at `x`, `ρ` a functional whose kernel is the image of `Dg(0)`, not positive on the inward vectors, and the variations of the germ do not change the parameter of the gluing (`hc`). -/
theorem GermFloors.exists_pos_vector (F : FaceSetup a x 𝒥) {𝔠 : GermChart F.T 𝔉 hv hu M d d'} [IsEmpty (FloorNode F.T.i.X.B)] {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hys hF} (𝔩 : GermFloors 𝔣)
    {𝒥' : Type} {xb : 𝒥' → a.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm a.S.A x xb G}
    (hc : ∀ w, (𝔩.sE (𝔣.tE (𝔤.point hys) (𝔤.dg hys w))).1 = 0) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t)
    (hin : ∀ (α : a.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x) α.1) :
    ∃ t₀ : ↥(𝔤.point hys).T, 0 < ρ t₀ ∧ 0 < (𝔩.sE (𝔣.tE (𝔤.point hys) t₀)).1 :=
  F.exists_pos_first 𝔠.top hys (𝔤.point hys) (ℓ := fun t => (𝔩.sE (𝔣.tE (𝔤.point hys) t)).1) (fun t l => 𝔩.r_eq (𝔤.point hys) t l)
    (fun t ht => ((hρ t).1 ht).elim fun w e => (congrArg (fun t => (𝔩.sE (𝔣.tE (𝔤.point hys) t)).1) e).symm.trans (hc w)) hin

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_pos_of_inward", "exists_pos_of_inward'", "exists_pos_first", "tE_r", "sE", "r_eq", "exists_pos_vector"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
