import SFT.Orientation.CurveCentre

/-!
# The orientation at a curve, read on another model of its surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147); Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059).

Let `y` be a smooth object over a building with one floor and without nodes, `S` the choices in a chart centred at `y`, and `e : X₀ ≅ S.T.i.X.Srf` an isomorphism of surfaces with cylindrical ends. The map of the building, composed with `e`, is a map on `X₀` up to a locally constant shift in the direction of `ℝ`.

* `CentreSetup.exists_glue_split`: the orientation at an operator `T ∈ Lin (∂̄_J̃, y)`, compared with the orientation of the floor in the chart of `S`;
* **`CentreSetup.exists_glue_curve`**: the orientation of the operator of the floor `X₀`, given by the trivializations of the orbits, goes to the orientation at `T`. The isomorphisms are those of the variations and of the forms: the element of `X₀` which corresponds to `t ∈ T_yX` has the variation and the values of the element of the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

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
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

section Read

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)

namespace CentreSetup

variable {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}

set_option maxHeartbeats 4000000 in
/-- **The orientation `o (y, d)` at `T ∈ Lin (∂̄_J̃, y)`**, with the operator and the orientation of the floor in the chart of `S` written by the splitting off of the shifts. -/
theorem exists_glue_split (S : CentreSetup R 𝔉 bp hys) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) :
    ∃ n : Orientation.Near (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut))) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _))) (ptOpr hF.2 p hT) (floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).op,
      glue n (readOr hF.2 hys (S.or hd hF hsec) hT) = floorSurfOr S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked (S.T.i.X.pointCon_isTransversal S.𝒜 S.h) S.c (oneFloorOr S.T.i.X.B.top) S.uses S.nodup S.all :=
  S.exists_glue_rd p hd hF hsec hT

variable {X₀ : NodedSurface} {W₀ : EndSystem X₀} [Fintype W₀.Γ] [DecidableEq W₀.Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a₀ : X₀.S → ℝ} {u₀ : X₀.S → Q} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {e : X₀.Iso S.T.i.X.Srf} (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))
  (K : Type) [Fintype K] [DecidableEq K] [Unique K] [Nonempty X₀.S] [Nonempty S.T.i.X.Srf.S]

set_option maxHeartbeats 8000000 in
/-- **The orientation at `y`, read on `X₀`.** The operator of the floor `X₀`, for the data of the chart of `S` composed with `e` and any description `c'` of the constraints, is isomorphic to `T ∈ Lin (∂̄_J̃, y)`; the orientation given by the trivializations of the orbits, for the order `l₀` of the punctures and coordinates with the markers of `S`, goes to
`o (y, d)` at `T`. For `t ∈ T_yX` the element of the floor `X₀` has the variation and the values of the element of the chart. -/
theorem exists_glue_curve (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F)
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c' : ConstraintCut ((S.curveCon 𝒜 hc K).conV 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 S.T.i.X.𝓕.DefPar) X₁)
    {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {l₀ : List W₀.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) (e₁ : S.l = l₀.map (along_map hc 𝒜 hlc hx hu h₀ S.h).pt) (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 hlc hx hu h₀ S.h).pt x))) 0) :
    ∃ (α : LinearMap.ker (cutLevel c' ((S.curveLev hc K).lev 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2)) : X₁ →ₗ[ℝ] K → ℝ) ≃L[ℝ] ↥p.T) (γ : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0 ≃L[ℝ] ↥p.K)
      (nc : Orientation.Near α γ (floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').op (ptOpr hF.2 p hT)),
      (∀ t, (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) t))).1 =
          (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl (α.symm t))).1 ∧
        ∀ z ∉ W₀.pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) t))).2 =
          tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl (α.symm t))).2)) ∧
      (∀ k, ∀ z ∉ W₀.pts, ∀ v, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k) (e.D z v) = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z ((mapBundle 𝒜 h₀).ev (le_refl 2) 0 z (γ.symm k) v)) ∧
      glue nc (floorSurfOr 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) (S.curveCon_isTransversal 𝒜 hc hlc hx hu K) c' (oneNameOr K) hU hl hl') = readOr hF.2 hys (S.or hd hF hsec) hT := by
  have h1 := floorSurfOr_pull_rename 𝒜 h₀ (le_refl 2) 0 (S.nameE K) (oneFloorOr S.T.i.X.B.top) hU hl hl' S.𝒜 hc hlc hx hu S.h S.D₀ S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) (S.pts_subset_curveZ hc) pts_subset_marked (S.curveCon_isTransversal 𝒜 hc hlc hx hu K)
    (S.T.i.X.pointCon_isTransversal S.𝒜 S.h) c' S.c S.uses e₁ S.nodup S.all hϑ
  have hτ : conjOr (renameE (S.nameE K)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (oneFloorOr S.T.i.X.B.top) = oneNameOr K := letI := uniqueFloor S.T.i.X.B.top; conjOr_renameE_one (S.nameE K)
  have h2 := S.exists_glue_split hd hF hsec hT
  have h3 := congrArg (fun τ => floorSurfOr 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) (S.curveCon_isTransversal 𝒜 hc hlc hx hu K) c' τ hU hl hl') hτ
  have h4 := exists_glue_back_rel (P := fun y x => (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl y)).1 =
          (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl x)).1 ∧
        ∀ z ∉ W₀.pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl y)).2 =
          tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl x)).2))
    (P' := fun l k => ∀ z ∉ W₀.pts, ∀ v, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) l (e.D z v) = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z ((mapBundle 𝒜 h₀).ev (le_refl 2) 0 z k v)) h1 h2
  obtain ⟨α, γ, nc, r1, r2, r3⟩ := h4
  exact ⟨α, γ, nc, r1, r2, (congrArg (glue nc) h3.symm).trans r3⟩

end CentreSetup

end Read

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["exists_glue_split", "exists_glue_curve"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
