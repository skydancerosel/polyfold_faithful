import SFT.Hamiltonian.FaceBlockBranches
import SFT.Hamiltonian.SignsOfOrientations
import SFT.Hamiltonian.IndexSolutions

/-!
# The orientation at a building with two floors from one reference operator

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on polyfolds and symplectic field theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2 and 9.3.8.

Let `w` be joined from two rigid curves `v` (below) and `u` (above), and let `Λ` be a consistent perturbation.

* **`ConsistentPerturbation.exists_faceBlock`**: at an object `x` over `w`, with a germ of variations of `w` and its two pieces, the coordinates `T_x ≅ ℝ × (∏_b T_b × T_C)`, `W_x ≅ ∏_b W_b × W_C` of `FaceBlock` exist, and `L_C` is an isomorphism. They do not depend on a branch.
* **`ConsistentPerturbation.near_faceBlock`**: in these coordinates every operator of `Lin(∂̄_J̃, x)` is up to compact operators a column next to `T_u ⊕ T_v ⊕ L_C`.
* `IsReferenceOrientation o`: in such coordinates the orientation `o` at `w` is `-K h ∧ (o_u ⊕ o_v ⊕ o_C)` for one reference operator.

`IsProductOrientation o`, the formula for all branches, follows (`isProductOrientation_of_reference`, SFT/Hamiltonian/FaceBlockOrientation.lean).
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

/-! ## 1. The coordinates at a joined solution -/

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F)

include h hR hF in
/-- The perturbation is in general position at the solutions, for the points of level one. -/
theorem reducedOnto_of_solution {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : IsReducedOntoAtPt R.F (pullΛ R Λ) x := by
  obtain ⟨y, hy, -, -, -, hgp⟩ := h.exists_level hR hF hα hx
  obtain rfl := R.S.A.X.PObj.levelVal_injective 1 hy
  exact hgp

include h hR hF hft in
/-- **An operator of a branch at a solution**, in any chart point: it is an operator of `Lin(∂̄_J̃, x)`, it is onto, and its kernel has the dimension `ind D - 1`. -/
theorem reads_branch {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {m : ℕ} (hi : HasInd R α (m + 1)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) {L : Op R x}
    (hL : L ∈ branchOps R Λ x) : ∃ S : ↥p.T →L[ℝ] ↥p.K, S ∈ p.linSet R.F ∧ Reads p L S ∧ Surjective S ∧ Module.finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) = m := by
  have h2 : R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 x) m := (add_sub_cancel_right (m : ℤ) 1) ▸ h.isIndexAt_of_hasInd hR hF hα hi hx
  exact exists_reads_ker hF (hasScPlusSectionsThrough_rep R) (h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) hα hx) (pos_of_solution hR hF hα hx)) (smooth_of_solution h hR hF hα hx) (h.reducedOnto_of_solution hR hF hα hx) h2 p hL

section Germ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hface : IsFaceGerm T xb Tb 𝔤)

include h hR hF hface in
/-- `Λ` is carried by the pieces, and the variations of the pieces are independent, at a solution whose pieces are solutions. -/
theorem supports_onto (hT : IsSolutionFor 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hTb : ∀ b, IsSolutionFor 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))) :
    (𝔓.toPartGerm hR hF.1.1.1).Supports (pullΛ R Λ) (fun _ => pullΛ R Λ) ∧ (𝔓.toPartGerm hR hF.1.1.1).Onto := by
  have h1 := h.isProductNear hface 𝔓.mem_Vb (by rw [class_bld T]; exact hT.1) fun b => by rw [class_bld (Tb b)]; exact (hTb b).1
  exact ⟨𝔓.supports hR hF.1.1.1 h1, 𝔓.onto hR hF.1.1.1 (T.isLevel_of_smooth T.mem (smooth_of_solution h hR hF hT (class_bld T))) (PieceVariations.vanishes_of_pos hR hF.1.1.1 h1 (pos_of_solution hR hF hT (class_bld T)))⟩

include h hR hF hft hface in
/-- **The coordinates at a boundary point joined from two rigid curves**: for a linear form `ρ` which is `0` exactly on the tangent space of the face and positive only on vectors which are not inward, and every `h` with `ρ h = 1`. -/
theorem exists_faceBlock (hT : IsFace R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hTb : ∀ b, IsRigid R 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))) (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (honto : (𝔓.toPartGerm hR hF.1.1.1).Onto) (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0), (∃ h, ρ h = 1) ∧
      (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → (ρ t = 0 ↔ R.S.A.X.PObj.IsReducedVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ (0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)) ∧
      ((𝔓.toPartGerm hR hF.1.1.1).blockData hx hxb honto ρ hρ h0).constVec = ⊥ ∧ ∀ h, ρ h = 1 → Nonempty (FaceBlock ((𝔓.toPartGerm hR hF.1.1.1).blockData hx hxb honto ρ hρ h0) h) := by
  have hso := h.supports_onto hR hF 𝔓 hface hT.1.1 fun b => (hTb b).1.1
  refine ⟨hso.2, ?_⟩
  have hs := hasScPlusSectionsThrough_rep R
  have hpos := pos_of_solution hR hF hT.1.1 (class_bld T)
  have d := (h.nonempty_localLinData (x := x) (by rw [class_bld T]; exact hT.1.1.1)).some
  have hi := h.isIndexAt_of_hasInd hR hF hT.1.1 hT.1.2.1 (class_bld T)
  have hib : ∀ b, R.S.A.B.IsIndexAt R.F (R.S.A.X.PObj.levelVal 1 (xb b)) 0 := fun b => by
    have := h.isIndexAt_of_hasInd hR hF (hTb b).1.1 (hTb b).1.2 (class_bld (Tb b))
    rwa [sub_self] at this
  norm_num at hi
  refine (𝔓.toPartGerm hR hF.1.1.1).exists_splitting hx hxb (isTame_rep R) hF hs ((degIndex_eq_top (class_bld T)).trans hT.1.2.2) hso.1 hso.2 d (fun b => h.nonempty_localLinData (by rw [class_bld (Tb b)]; exact (hTb b).1.1.1))
    (h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) hT.1.1 (class_bld T)) hpos)
    (fun b => h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) (hTb b).1.1 (class_bld (Tb b))) (pos_of_solution hR hF (hTb b).1.1 (class_bld (Tb b)))) (fun b => h.reducedOnto_of_solution hR hF (hTb b).1.1 (class_bld (Tb b))) (support_nonempty hF d hpos) hi hib

include h hR hF hft hface in
/-- **All operators of `Lin(∂̄_J̃, x)` are in the coordinates `𝔉` up to compact operators a column next to `T_u ⊕ T_v ⊕ L_C`**, for all `T_u`, `T_v` of `Lin(∂̄_J̃, x_u)`, `Lin(∂̄_J̃, x_v)`. A branch of `Λ` is used in the proof and does not occur in the statement. -/
theorem near_faceBlock (hT : IsSolutionFor 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hTb : ∀ b, IsSolutionFor 𝒰 Λ ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))) (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
    {honto : (𝔓.toPartGerm hR hF.1.1.1).Onto} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h' : ↥(𝔤.point hx).T}
    (𝔉 : FaceBlock ((𝔓.toPartGerm hR hF.1.1.1).blockData hx hxb honto ρ hρ h0) h') (hc : ((𝔓.toPartGerm hR hF.1.1.1).blockData hx hxb honto ρ hρ h0).constVec = ⊥) {bu bv : 𝒥} (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    {T₀ : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hT₀ : T₀ ∈ (𝔤.point hx).linSet R.F) {Tu : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K} (hTu : Tu ∈ (𝔤.pointb hxb bu).linSet R.F) {Tv : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K} (hTv : Tv ∈ (𝔤.pointb hxb bv).linSet R.F)
    (C : ℝ →L[ℝ] (↥(𝔤.pointb hxb bu).K × ↥(𝔤.pointb hxb bv).K) × ((𝔓.toPartGerm hR hF.1.1.1).blockData hx hxb honto ρ hρ h0).KC) :
    Orientation.Near (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (ptOpr hF.2 (𝔤.point hx) hT₀) (Orientation.colsOp C (Orientation.prodOp (Orientation.prodOp (ptOpr hF.2 (𝔤.pointb hxb bu) hTu) (ptOpr hF.2 (𝔤.pointb hxb bv) hTv)) (𝔉.opC hc))) := by
  have hso := h.supports_onto hR hF 𝔓 hface hT hTb
  have hpos := pos_of_solution hR hF hT (class_bld T)
  have d := (h.nonempty_localLinData (x := x) (by rw [class_bld T]; exact hT.1)).some
  have h1 := (𝔓.toPartGerm hR hF.1.1.1).exists_related hx hxb hF (hasScPlusSectionsThrough_rep R) hso.1 d (fun b => h.nonempty_localLinData (by rw [class_bld (Tb b)]; exact (hTb b).1)) (h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) hT (class_bld T)) hpos)
    (fun b => h.nonempty_kernelBranching hF hft (mem_classPart_of_solution (R := R) (hTb b) (class_bld (Tb b))) (pos_of_solution hR hF (hTb b) (class_bld (Tb b)))) (support_nonempty hF d hpos) honto ρ hρ h0
  refine Exists.elim h1 fun S h2 => Exists.elim h2 fun Sb h3 => ?_
  exact (𝔓.toPartGerm hR hF.1.1.1).near_of_related hx hxb hF.2 𝔉 hc hne hall h3.1 h3.2.1 h3.2.2 hT₀ hTu hTv C

end Germ

end ConsistentPerturbation

/-! ## 2. The formula from one reference operator -/

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

variable (𝒰 Λ par) in
/-- **The orientation at a joined building at one reference operator.** The data are those of `IsProductOrientation`. In coordinates `𝔉` at the face, with a form `ρ` positive only on vectors which are not inward, there are operators `T₀ ∈ Lin(∂̄_J̃, x)`, `T₀_b ∈ Lin(∂̄_J̃, x_b)` such that `T₀` is up to a compact operator a column next to
`T₀_u ⊕ T₀_v ⊕ T_C`, and the orientation of `det T₀` is `-K h ∧ (o_u ⊕ o_v ⊕ o_C)`, `o_C` transported to `1 ⊗ 1*` over `L_C`. No branch of the perturbation occurs in this statement. -/
def IsReferenceOrientation (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (o : DecoOrientation hF bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), IsRigid R 𝒰 Λ v → IsRigid R 𝒰 Λ u → M.dom.Nonempty → Fits M d d' →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι), IsFaceGerm T xb Tb 𝔤 → ∀ 𝔓 : PieceVariations T xb Tb 𝒜 𝔤, Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))) →
        ∃ (bv bu : 𝒥) (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet),
              ∃ (honto : (𝔓.toPartGerm hR hF.1.1.1).Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T)
                (𝔉 : FaceBlock ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0) h) (hc : ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).constVec = ⊥)
                (T₀ : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hT₀ : T₀ ∈ (𝔤.point hys).linSet R.F) (Tb₀ : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hTb₀ : ∀ b, Tb₀ b ∈ (𝔤.pointb hyb b).linSet R.F)
                (Tc : FredholmOp ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).TC ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).KC) (cc : Orientation.Cpt Tc (𝔉.opC hc)) (oc : Orientation.Or Tc)
                (C₀ : ℝ →L[ℝ] (↥(𝔤.pointb hyb bu).K × ↥(𝔤.pointb hyb bv).K) × ((𝔓.toPartGerm hR hF.1.1.1).blockData hys hyb honto ρ hρ h0).KC)
                (nr : Orientation.Near (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (ptOpr hF.2 (𝔤.point hys) hT₀) (Orientation.colsOp C₀ (Orientation.prodOp (Orientation.prodOp (ptOpr hF.2 (𝔤.pointb hyb bu) (hTb₀ bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hTb₀ bv))) Tc))) (m : ℕ),
                (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) ∧ Orientation.tr cc oc = Orientation.unitOr (𝔉.isIso_opC hc) ∧ (-1 : ℚ) ^ m = faceSign M d d' par ∧
                  Orientation.glue nr (readOr hF.2 hys (o x T e hys) hT₀) =
                    Orientation.sgn (1 + m) (Orientation.colsOr C₀ Orientation.lineK (Orientation.sumRay (Orientation.sumRay (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hTb₀ bu)) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hTb₀ bv))) oc))

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "reads_branch"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "supports_onto"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_faceBlock"
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "near_faceBlock"
