import SFT.Orientation.CurveCentreOr
import SFT.Orientation.CentreRelated
import SFT.Orientation.ChartFloorForm

/-!
# The orientation at a curve, with the variables of the tangent vectors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`CentreSetup.exists_glue_curve` gives an isomorphism between the space of a curve and the tangent space at an object `y`, in which `t` corresponds to the element `Λ q` of the chart. The map `t` itself has the variables `Λ (q + N q)`, with the nilpotent compact operator `N` of `CentreSetup.exists_isVarOf`. After the change by `1 + N` the element which corresponds to `t` has the variation and the values of the map `t`; the orientations are the same.

* `Orientation.exists_glue_trans_unip`, `Orientation.exists_rel_unip`: a unipotent change after the coordinates keeps the orientations.
* `CentreSetup.incl_readT`, `CentreSetup.exists_unip_tan`: the element `Λ q` of a tangent vector, and the change `1 + N` on the tangent space.
* **`CentreSetup.exists_glue_curve_var`**.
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

/-- **A unipotent change of the variables after the coordinates** keeps the orientations. -/
theorem Orientation.exists_glue_trans_unip {E₀ F₀ E₁ F₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
    {S : FredholmOp E₀ F₀} {T : FredholmOp E₁ F₁} {b : E₀ ≃L[ℝ] E₁} {g : F₀ ≃L[ℝ] F₁} (h : Orientation.Near b g S T) {N : E₁ →L[ℝ] E₁} (hN : ∀ q, N (N q) = 0) (hc : IsCompactOperator N) :
    ∃ h' : Orientation.Near (b.trans (unip N hN).symm) g S T, ∀ r, glue h' r = glue h r := by
  have hN' : ∀ q, (-N) ((-N) q) = 0 := fun q => by simp [hN]
  obtain ⟨k, hk⟩ := exists_glue_unip T hN' (by simpa using hc.neg)
  have e : ∀ x, (unip N hN).symm x = unip (-N) hN' x := fun x => sub_eq_add_neg _ _
  have h' : Orientation.Near (b.trans (unip N hN).symm) g S T := near_congr₂ (h.trans k) (fun x => (e _).symm) fun _ => rfl
  refine ⟨h', fun r => ?_⟩
  have e1 := (Orientation.glue_congr h' (h.trans k) (fun x => e _) (fun _ => rfl) r).trans (glue_glue h k (h.trans k) r).symm
  rw [e1, hk]

/-- The same for coordinates which are known by relations. -/
theorem Orientation.exists_rel_unip {E₀ F₀ E₁ F₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
    {S : FredholmOp E₀ F₀} {T : FredholmOp E₁ F₁} {o : Orientation.Or S} {o' : Orientation.Or T} {P P₁ : E₁ → E₀ → Prop} {P' : F₁ → F₀ → Prop} {N : E₁ →L[ℝ] E₁} (hN : ∀ q, N (N q) = 0) (hc : IsCompactOperator N) (hP : ∀ t x, P (t + N t) x → P₁ t x)
    (h : ∃ (α : E₀ ≃L[ℝ] E₁) (γ : F₀ ≃L[ℝ] F₁) (nc : Orientation.Near α γ S T), (∀ t, P t (α.symm t)) ∧ (∀ k, P' k (γ.symm k)) ∧ glue nc o = o') :
    ∃ (α : E₀ ≃L[ℝ] E₁) (γ : F₀ ≃L[ℝ] F₁) (nc : Orientation.Near α γ S T), (∀ t, P₁ t (α.symm t)) ∧ (∀ k, P' k (γ.symm k)) ∧ glue nc o = o' := by
  obtain ⟨α, γ, nc, r1, r2, r3⟩ := h
  obtain ⟨nc', h3⟩ := Orientation.exists_glue_trans_unip nc hN hc
  exact ⟨_, γ, nc', fun t => hP t _ (r1 (t + N t)), r2, (h3 _).trans r3⟩

/-- A nilpotent compact operator in other coordinates. -/
theorem Orientation.exists_conj_nilp {T G : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup G] [NormedSpace ℝ G] (a : T ≃L[ℝ] G) {N : G →L[ℝ] G} (hN : ∀ q, N (N q) = 0) (hc : IsCompactOperator N) :
    ∃ N' : T →L[ℝ] T, (∀ t, N' (N' t) = 0) ∧ IsCompactOperator N' ∧ ∀ t, a (t + N' t) = a t + N (a t) := by
  have aN : ∀ t, a (a.symm (N (a t))) = N (a t) := fun t => a.apply_symm_apply _
  refine ⟨(a.symm : G →L[ℝ] T) ∘L N ∘L (a : T →L[ℝ] G), fun t => ?_, (hc.comp_clm (a : T →L[ℝ] G)).clm_comp (a.symm : G →L[ℝ] T), fun t => (map_add a _ _).trans (congrArg (a t + ·) (aN t))⟩
  change a.symm (N (a (a.symm (N (a t))))) = 0
  rw [aN, hN, map_zero]

section Read

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)

namespace CentreSetup

variable {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}

/-- The element of the floor which belongs to a tangent vector `t` in `exists_glue_curve` is `Λ q` for the coordinates `q` of `t`. -/
theorem incl_readT (t : ↥p.T) : S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) t)) = S.lam (S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) t)) := by
  have e : ∀ x, (floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x = (x : S.X₁) := fun x => (congrArg (· + (x : S.X₁)) (map_zero (cutShift S.c (floorShiftMap S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.floorLev)))).trans (zero_add _)
  refine (congrArg S.c.incl (e _)).trans ?_
  exact incl_floorIsoL S.c S.cut (S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) t))

variable (p) in
/-- **The change `1 + N` on the tangent space**: after it the element of the floor which belongs to `t` has the variables of the vector `t`. -/
theorem exists_unip_tan : ∃ N' : ↥p.T →L[ℝ] ↥p.T, (∀ t, N' (N' t) = 0) ∧ IsCompactOperator N' ∧
    ∀ t, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) (t + N' t)))) := by
  have h := S.exists_isVarOf
  refine h.elim fun N h => h.elim fun hN h => ?_
  have h2 := Orientation.exists_conj_nilp ((p.transferT (S.T.centrePt S.T.mem hys)).trans S.M.tan) hN h.1
  refine h2.imp fun N' h2 => ⟨h2.1, h2.2.1, fun t => ?_⟩
  have k2 : S.Dgc (S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) t)) = ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) := congrArg Subtype.val (S.M.tan.symm_apply_apply (p.transferT (S.T.centrePt S.T.mem hys) t))
  have k3 := (S.incl_readT (t + N' t)).trans (congrArg S.lam (h2.2.2 t))
  exact Eq.mp (congrArg₂ (fun v w => IsVarOf S.D₀ v w) k2 k3.symm) (h.2 (S.M.tan (p.transferT (S.T.centrePt S.T.mem hys) t)))

variable {X₀ : NodedSurface} {W₀ : EndSystem X₀} [Fintype W₀.Γ] [DecidableEq W₀.Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a₀ : X₀.S → ℝ} {u₀ : X₀.S → Q} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {e : X₀.Iso S.T.i.X.Srf} (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))
  (K : Type) [Fintype K] [DecidableEq K] [Unique K] [Nonempty X₀.S] [Nonempty S.T.i.X.Srf.S]

set_option maxHeartbeats 8000000 in
/-- **The orientation at `y`, read on `X₀`, with the variables of the tangent vectors.** As `exists_glue_curve`; for `t ∈ T_yX` the corresponding element of the floor `X₀` has the variation and the values of the map `t` itself, in the sense of `IsVarOf`. -/
theorem exists_glue_curve_var (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F)
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c' : ConstraintCut ((S.curveCon 𝒜 hc K).conV 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 S.T.i.X.𝓕.DefPar) X₁)
    {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {l₀ : List W₀.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) (e₁ : S.l = l₀.map (along_map hc 𝒜 hlc hx hu h₀ S.h).pt) (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 hlc hx hu h₀ S.h).pt x))) 0) :
    ∃ (α : LinearMap.ker (cutLevel c' ((S.curveLev hc K).lev 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2)) : X₁ →ₗ[ℝ] K → ℝ) ≃L[ℝ] ↥p.T) (γ : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0 ≃L[ℝ] ↥p.K)
      (nc : Orientation.Near α γ (floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').op (ptOpr hF.2 p hT)),
      (∀ t, ∃ w : DomX S.T.i.X S.𝒜 S.h, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w ∧ w.1 = (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl (α.symm t))).1 ∧
        ∀ z ∉ W₀.pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) w.2 = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl (α.symm t))).2)) ∧
      (∀ k, ∀ z ∉ W₀.pts, ∀ v, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k) (e.D z v) = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z ((mapBundle 𝒜 h₀).ev (le_refl 2) 0 z (γ.symm k) v)) ∧
      glue nc (floorSurfOr 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) (S.curveCon_isTransversal 𝒜 hc hlc hx hu K) c' (oneNameOr K) hU hl hl') = readOr hF.2 hys (S.or hd hF hsec) hT :=
  (S.exists_unip_tan p).elim fun _ H => Orientation.exists_rel_unip
    (P := fun t x => (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) t))).1 = (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl x)).1 ∧
        ∀ z ∉ W₀.pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut)) t))).2 = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl x)).2))
    (P₁ := fun t x => ∃ w : DomX S.T.i.X S.𝒜 S.h, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w ∧ w.1 = (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl x)).1 ∧
        ∀ z ∉ W₀.pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) w.2 = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl x)).2))
    (P' := fun k l => ∀ z ∉ W₀.pts, ∀ v, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k) (e.D z v) = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z ((mapBundle 𝒜 h₀).ev (le_refl 2) 0 z l v))
    H.1 H.2.1 (fun t _ k => ⟨_, H.2.2 t, k.1, k.2⟩) (S.exists_glue_curve 𝒜 h₀ hc hlc hx hu K hd hF hsec hT c' hU hl hl' e₁ hϑ)

end CentreSetup

end Read

end SFT


/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["exists_glue_curve_var", "exists_unip_tan", "incl_readT"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
