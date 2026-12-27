import SFT.Hamiltonian.FaceBlockBuildings

/-!
# The formula for the orientations at a joined building from one reference operator

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on polyfolds and symplectic field theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2 and 9.3.8.

* `ConsistentPerturbation.orientation_of_branch`: from the data of `IsReferenceOrientation`, the formula at one pair of related branches; `orientation_of_exists` is the same with the data under quantifiers.
* **`isProductOrientation_of_reference`**: `IsReferenceOrientation o` implies `IsProductOrientation o`.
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

section Branch

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}

/-- **The formula at one pair of related branches**, from the data at one reference operator. The orientations `w` at `x` and `w_u`, `w_v` at the two pieces are any elements of `Or`. -/
theorem ConsistentPerturbation.orientation_of_branch (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤)
    (hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hTb : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
    {bu bv : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) (wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu)) (wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv))
    {honto : (𝔓.toPartGerm hR hF.1.1.1).Onto} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t} {h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0} {h' : ↥(𝔤.point hys).T}
    (𝔉 : FaceBlock ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0) h') (hc : ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).constVec = ⊥)
    {T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) {Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F)
    {Tc : FredholmOp ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).TC ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).KC} (cc : Orientation.Cpt Tc (𝔉.opC hc)) {oc : Orientation.Or Tc}
    {C₀ : ℝ →L[ℝ] (↥(𝔤.pointb hyb bu).K × ↥(𝔤.pointb hyb bv).K) × ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).KC}
    (nr : Orientation.Near (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (ptOpr hF.2 (𝔤.point hys) hT₀) (Orientation.colsOp C₀ (Orientation.prodOp (Orientation.prodOp (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hTb₀ bv))) Tc))) {m : ℕ} {r : ℚ}
    (hd : (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ Orientation.tr cc oc = Orientation.unitOr (𝔉.isIso_opC hc) ∧ (-1 : ℚ) ^ m = r ∧
      Orientation.glue nr (readOr hF.2 hys w hT₀) = Orientation.sgn (1 + m) (Orientation.colsOr C₀ Orientation.lineK (Orientation.sumRay (Orientation.sumRay (readOr hF.2 (hyb bu) wu (hTb₀ bu)) (readOr hF.2 (hyb bv) wv (hTb₀ bv))) oc)))
    {L : Op R x} (hL : L ∈ branchOps R Λ x) {Lb : ∀ b, Op R (xb b)} (hLb : ∀ b, Lb b ∈ branchOps R Λ (xb b)) (hrel : 𝔤.Related L Lb) :
    ∃ (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) (S : ↥p.T →L[ℝ] ↥p.K) (hS : S ∈ p.linSet R.F) (pb : ∀ b, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (xb b))) (Sb : ∀ b, ↥(pb b).T →L[ℝ] ↥(pb b).K) (hSb : ∀ b, Sb b ∈ (pb b).linSet R.F)
      (ib : ∀ b, Orientation.IsIso (ptOpr hF.2 (pb b) (hSb b))) (h1 : 1 = Module.finrank ℝ (Orientation.Ker (ptOpr hF.2 p hS))) (h0 : 0 = Module.finrank ℝ (Orientation.Coker (ptOpr hF.2 p hS))) (α : R.S.A.X.PObj.tangentFiber x) (k : Orientation.Ker (ptOpr hF.2 p hS)) (hk : k ≠ 0) (m : ℕ),
      Reads p L S ∧ (∀ b, Reads (pb b) (Lb b) (Sb b)) ∧ ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1 ∧ (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 ∧ (-1 : ℚ) ^ m = r ∧
        readOr hF.2 hys w hS = Orientation.sgn (1 + m + (Orientation.isoExp (ib bu) (readOr hF.2 (hyb bu) wu (hSb bu)) + Orientation.isoExp (ib bv) (readOr hF.2 (hyb bv) wv (hSb bv)))) (Orientation.kerLineOr h1 h0 hk) := by
  have h3 := h.reads_branch hR hF hft hT.1.1 (m := 1) (by exact_mod_cast hT.1.2.1) (class_bld T) (𝔤.point hys) hL
  have h4 := fun b => h.reads_branch hR hF hft (hTb b).1.1 (m := 0) (by exact_mod_cast (hTb b).1.2) (class_bld (Tb b)) (𝔤.pointb hyb b) (hLb b)
  have hso := h.supports_onto hR hF 𝔓 hface hT.1.1 fun b => (hTb b).1.1
  have dl := (h.nonempty_localLinData (x := x) (by rw [class_bld T]; exact hT.1.1.1)).some
  have hval := (𝔓.toPartGerm hR hF.1.1.1).value_of_mem_support hF hso.1 dl (fun b => h.nonempty_localLinData (by rw [class_bld (Tb b)]; exact (hTb b).1.1.1)) hL
  have hR' := (𝔓.toPartGerm hR hF.1.1.1).related_blockData hys hyb honto ρ hρ h0 hrel hval h3.choose_spec.2.1 fun b => (h4 b).choose_spec.2.1
  have key2 := (𝔓.toPartGerm hR hF.1.1.1).exists_readOr_eq_of_reference hys hyb hF.2 𝔉 hc hd.1 hne hall w wu wv hT₀ hTb₀ cc hd.2.1 nr hd.2.2.2 h3.choose_spec.1 (fun b => (h4 b).choose_spec.1) hR'
    h3.choose_spec.2.2.1 h3.choose_spec.2.2.2 (fun b => (h4 b).choose_spec.2.2.1) fun b => (h4 b).choose_spec.2.2.2
  refine ⟨𝔤.point hys, h3.choose, h3.choose_spec.1, 𝔤.pointb hyb, fun b => (h4 b).choose, fun b => (h4 b).choose_spec.1, ?_⟩
  exact key2.imp fun ib h5 => h5.imp fun h1 h6 => h6.imp fun h2 h7 => h7.imp fun α h8 => h8.imp fun k h9 => h9.imp fun hk h10 => ⟨m, h3.choose_spec.2.1, fun b => (h4 b).choose_spec.2.1, h10.1, h10.2.1, hd.2.2.1, h10.2.2⟩

/-- **The formula at one pair of related branches**, if there are data at one reference operator. The orientations `w` at `x` and `w_u`, `w_v` at the two pieces are any elements of `Or`. -/
theorem ConsistentPerturbation.orientation_of_exists (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤)
    (hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hTb : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
    {bu bv : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (w : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) (wu : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bu)) (hyb bu)) (wv : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 (xb bv)) (hyb bv))
    {r : ℚ} (hq : ∃ (honto : (𝔓.toPartGerm hR hF.1.1.1).Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T)
                (𝔉 : FaceBlock ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0) h) (hc : ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).constVec = ⊥)
                (T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) (Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F)
                (Tc : FredholmOp ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).TC ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).KC) (cc : Orientation.Cpt Tc (𝔉.opC hc)) (oc : Orientation.Or Tc)
                (C₀ : ℝ →L[ℝ] (↥(𝔤.pointb hyb bu).K × ↥(𝔤.pointb hyb bv).K) × ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).KC)
                (nr : Orientation.Near (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (ptOpr hF.2 (𝔤.point hys) hT₀) (Orientation.colsOp C₀ (Orientation.prodOp (Orientation.prodOp (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hTb₀ bv))) Tc))) (m : ℕ),
                (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ Orientation.tr cc oc = Orientation.unitOr (𝔉.isIso_opC hc) ∧ (-1 : ℚ) ^ m = r ∧
                  Orientation.glue nr (readOr hF.2 hys w hT₀) =
                    Orientation.sgn (1 + m) (Orientation.colsOr C₀ Orientation.lineK (Orientation.sumRay (Orientation.sumRay (readOr hF.2 (hyb bu) wu (hTb₀ bu)) (readOr hF.2 (hyb bv) wv (hTb₀ bv))) oc)))
    {L : Op R x} (hL : L ∈ branchOps R Λ x) {Lb : ∀ b, Op R (xb b)} (hLb : ∀ b, Lb b ∈ branchOps R Λ (xb b)) (hrel : 𝔤.Related L Lb) :
    ∃ (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) (S : ↥p.T →L[ℝ] ↥p.K) (hS : S ∈ p.linSet R.F) (pb : ∀ b, ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 (xb b))) (Sb : ∀ b, ↥(pb b).T →L[ℝ] ↥(pb b).K) (hSb : ∀ b, Sb b ∈ (pb b).linSet R.F)
      (ib : ∀ b, Orientation.IsIso (ptOpr hF.2 (pb b) (hSb b))) (h1 : 1 = Module.finrank ℝ (Orientation.Ker (ptOpr hF.2 p hS))) (h0 : 0 = Module.finrank ℝ (Orientation.Coker (ptOpr hF.2 p hS))) (α : R.S.A.X.PObj.tangentFiber x) (k : Orientation.Ker (ptOpr hF.2 p hS)) (hk : k ≠ 0) (m : ℕ),
      Reads p L S ∧ (∀ b, Reads (pb b) (Lb b) (Sb b)) ∧ ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1 ∧ (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1 ∧ (-1 : ℚ) ^ m = r ∧
        readOr hF.2 hys w hS = Orientation.sgn (1 + m + (Orientation.isoExp (ib bu) (readOr hF.2 (hyb bu) wu (hSb bu)) + Orientation.isoExp (ib bv) (readOr hF.2 (hyb bv) wv (hSb bv)))) (Orientation.kerLineOr h1 h0 hk) := by
  refine Exists.elim hq fun honto hq => ?_
  refine Exists.elim hq fun ρ hq => ?_
  refine Exists.elim hq fun hρ hq => ?_
  refine Exists.elim hq fun h0 hq => ?_
  refine Exists.elim hq fun h' hq => ?_
  refine Exists.elim hq fun 𝔉 hq => ?_
  refine Exists.elim hq fun hc hq => ?_
  refine Exists.elim hq fun T₀ hq => ?_
  refine Exists.elim hq fun hT₀ hq => ?_
  refine Exists.elim hq fun Tb₀ hq => ?_
  refine Exists.elim hq fun hTb₀ hq => ?_
  refine Exists.elim hq fun Tc hq => ?_
  refine Exists.elim hq fun cc hq => ?_
  refine Exists.elim hq fun oc hq => ?_
  refine Exists.elim hq fun C₀ hq => ?_
  refine Exists.elim hq fun nr hq => ?_
  refine Exists.elim hq fun m hq => ?_
  exact h.orientation_of_branch hR hft 𝔓 hface hT hTb hys hyb hne hall w wu wv (hF := hF) (honto := honto) (ρ := ρ) (hρ := hρ) (h0 := h0) (h' := h') 𝔉 hc (T₀ := T₀) hT₀ (Tb₀ := Tb₀) hTb₀ (Tc := Tc) cc (oc := oc) (C₀ := C₀) nr (m := m) (r := r) hq hL hLb hrel

end Branch

theorem forall_of_two {B : Type} {p : B → Prop} {u v : B} (hall : ∀ b, b = u ∨ b = v) (hu : p u) (hv : p v) (b : B) : p b := by
  rcases hall b with rfl | rfl
  exacts [hu, hv]

/-- **The formula for the orientations at all branches follows from one reference operator.** -/
theorem isProductOrientation_of_reference (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hadd : IndexAdditive R) (o : DecoOrientation hF bp)
    (ho : IsReferenceOrientation 𝒰 Λ par hR o) : IsProductOrientation 𝒰 Λ par o := by
  intro v u hv hu M d d' rv ru hM hfit ι _ _ Φ 𝒜 x T 𝒥 _ xb Tb 𝔤 hface 𝔓 hw
  have hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := ((OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩).iso hw.some
  refine (ho hv hu M d d' rv ru hM hfit 𝒜 T xb Tb 𝔤 hface 𝔓 hw).imp fun bv r => r.imp fun bu r => r.imp fun fv r => r.imp fun fu r => r.imp fun e r => r.elim fun hne r => r.elim fun hall r => ?_
  refine ⟨hne.symm, fun b => (hall b).symm, r.1, r.2.1, fun hys hyb L hL Lb hLb hrel => ?_⟩
  have hTb : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))) := forall_of_two hall (ru.iso fu) (rv.iso fv)
  exact h.orientation_of_exists hR hft 𝔓 hface hT hTb hys hyb hne hall (o x T e hys) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hF := hF) (r := faceSign M d d' par) (r.2.2 hys hyb) hL hLb hrel

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "orientation_of_branch"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "orientation_of_exists"
