import SFT.Orientation.VariationsFaceDir

/-!
# The orientation and the directions at a building near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be a building with one floor near a building with two floors. The sign rule at the face compares the orientation at `y` with the ones of the two floors. Two facts about the same isomorphism `aL` are used there: it takes the orientation of `y`, in a reading of the derivative, to the orientation of the elements of the floor with the constraints which are kept near the face; and it takes a tangent vector to an element which is related to it.

* **`CentreSetup.NearFaceCon.exists_faceReal`**: `aL` with both properties exists.

With `CentreSetup.relDir_dirMap` the glued elements `floorGlueFam x` are then related to the directions `Dir x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

section Dir


variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy₀}
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} {C : Perturbation.Change S.T.i.X X' hp' Φ₀}
  {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁)

namespace CentreSetup

omit [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] in
variable {c} in
/-- The relation, for an equal element. -/
private theorem related_congr {w : DomX S.T.i.X S.𝒜 S.h} {ξ ξ' : X₁} (h : IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev w (c.incl ξ) 1) (e : ξ' = ξ) :
    IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev w (c.incl ξ') 1 := by
  subst e; exact h

/-- The shift in other coordinates. -/
private theorem shift_reindex {X F W W' L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {T : FredholmOp X F} (d : ShiftSplit T W L) (e : W ≃L[ℝ] W') (w : W') : (d.reindex e).shift w = d.shift (e.symm w) := by
  have h := d.reindex_shift e (e.symm w)
  rwa [e.apply_symm_apply] at h
/-- **The direction and the orientation at `y` in one map.** Let `R` be a reading of the derivative at `y`, by the charts `α` and `β`. For the constraints which are kept near the face there are the operator `N` which completes the variables of a direction, and an isomorphism `aL` onto the elements of the floor of level `0`, such that
`aL` takes the orientation of `y` to the one of the elements with level (without sign), each tangent vector `e` is related to `aL e`, and the common shift is related to the direction `0`. -/
theorem NearFaceCon.exists_faceReal (h : S.NearFaceCon C hc j) (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt)
    {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p : ChartPoint a.S.A.B y₀} {α : ↥p.T ≃L[ℝ] P} {β : ↥p.K ≃L[ℝ] G} {R : FredholmOp P G} {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p hF.2 α β R) :
    ∃ N : S.Src 0 →L[ℝ] S.Src 0, (∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) ∧
      ∃ (aL : P ≃L[ℝ] LinearMap.ker (cutLevel c ((S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2)) : X₁ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ))
        (n : Orientation.Near aL (S.brkG β) R ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW c).reindex (oneFloorE S.T.i.X.B.top)).op),
        glue n (hR.ofOrx hy₀ hsec (S.or ha hF hsec)) = levelOr ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW c).reindex (oneFloorE S.T.i.X.B.top)) lineK
          (floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW h.trans c (floorConstOr S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all))) ∧
        (∀ e, S.RelDir C hc j N 𝒱 c (Reads.tanChange (p := p) (p' := S.T.centrePt S.T.mem hy₀) α S.M.tan e) (((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW c).reindex (oneFloorE S.T.i.X.B.top)).incl (aL e))) ∧
        S.RelDir C hc j N 𝒱 c 0 (((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) hW c).reindex (oneFloorE S.T.i.X.B.top)).shift 1) := by
  refine S.exists_isCorr.elim fun Pu h1 => h1.2.elim fun hPu p1 => h1.1.elim fun N hN => (S.exists_glue_corr (ha := ha) (hF := hF) hsec hR hPu p1).elim fun k hk => ?_
  have n2 := hN.2
  refine ⟨N, hN.1, (S.exists_glue_points (𝓁 := S.glLevels C hc j) (D₁ := S.D₀) rfl rfl 𝒱 hW h.trans c rfl (fun z => S.glPoint_notMem_special C (X'.keptF_subset z.2)) h.hol).elim fun Θ h' => h'.elim fun hΘ h' => ⟨((S.brkA α).trans Pu).trans Θ, ?_⟩⟩
  refine (exists_glue_reindex (oneFloorE S.T.i.X.B.top) k hΘ (conjOr_oneFloorE S.T.i.X.B.top) hk h'.2).elim fun n hn => ⟨n, hn, fun e => ?_, ?_⟩
  · refine relDir_brk α n2 (fun x => Θ x) (fun x => ?_) e
    exact related_congr (h'.1 x) (ShiftSplit.reindex_incl _ (oneFloorE S.T.i.X.B.top) (Θ x))
  · refine relDir_shift (w := (oneFloorE S.T.i.X.B.top).symm 1) ?_
    exact ((congrArg c.incl (shift_reindex _ (oneFloorE S.T.i.X.B.top) 1)).trans (congrArg c.incl (cutSplit_shift ..))).trans (incl_cutShift _ _ (conV_shift S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j)) _)

end CentreSetup

end Dir

end All

end SFT

/-! The statement of this theorem is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "exists_faceReal"
