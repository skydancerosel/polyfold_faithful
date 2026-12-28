import SFT.Orientation.LevelIndex
import SFT.Orientation.ReadChange
import SFT.Orientation.FloorTransfer

/-!
# The orientation at a curve, read on a part of another building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `S` be the choices for the orientation `o (y, d)` at an object `y` whose building has one floor and no nodes. Let `X₀` be a surface with a map `(a₀, u₀)`, for example the curves of one floor of another building, and `e` an isomorphism of `X₀` with the surface of the chart of `S`, with
`(a₀, u₀) = (a + r, u) ∘ e`. The floor of `X₀` has a name in a type `K` with one element.

* `CentreSetup.curveLev`, `CentreSetup.curveCon`: the anchors and the points with constraints of the chart, composed with `e`. `curveLev_cyl`, `curveZ_eq`, `curveCon_notMem`, `holFields_curveZ`, `curveCon_isTransversal`: the conditions on the points.
* `exists_glue_back_rel`: two isomorphisms to the same operator which respect the orientations, and the relations between the corresponding elements.
* **`CentreSetup.exists_glue_rd`**: the orientation `o (y, d)` at a related operator `T ∈ Lin (∂̄_J̃, y)` goes to the orientation of the operator of the floor in the chart of `S`. The comparison with the floor `X₀` is in `SFT.Orientation.CurveCentreOr`.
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

/-! ## 0. Two readings -/

section Two

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {X₂ Y₂ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]

variable (p) in
/-- The derivative of the transition map from `p` to `p'`, followed by the coordinates of a reading at `p'`. -/
def readT (a' : ↥p'.T ≃L[ℝ] X₂) : ↥p.T ≃L[ℝ] X₂ := (p.transferT p').trans a'

variable (p) in
/-- The map of the fibres from `p` to `p'`, followed by the coordinates of a reading at `p'`. -/
def readK (b' : ↥p'.K ≃L[ℝ] Y₂) : ↥p.K ≃L[ℝ] Y₂ := (p.transferK p').trans b'

/-- `Reads.exists_glue_readOr` for these maps. -/
theorem exists_glue_readT (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs : A.B.HasScPlusSectionsThrough) {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) {a' : ↥p'.T ≃L[ℝ] X₂} {b' : ↥p'.K ≃L[ℝ] Y₂} {T' : FredholmOp X₂ Y₂}
    (h : Reads p' hf a' b' T') {r : Orx f hf (A.X.PObj.levelVal 1 x) hys} {o : Or T'} (hr : h.toOrx hys hs o = r) : ∃ n : Orientation.Near (readT p a') (readK p b') (ptOpr hf p hS) T', glue n (readOr hf hys r hS) = o :=
  h.exists_glue_readOr hf hys hs hS hr

/-- Two isomorphisms with the same target, which take two orientations to the same one. -/
theorem exists_glue_back {E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] {S₁ : FredholmOp E₁ F₁} {S₂ : FredholmOp E₂ F₂} {S₃ : FredholmOp E₃ F₃} {Θ : E₁ ≃L[ℝ] E₂} {Γ : F₁ ≃L[ℝ] F₂} {A : E₃ ≃L[ℝ] E₂} {G : F₃ ≃L[ℝ] F₂}
    (h₁ : Orientation.Near Θ Γ S₁ S₂) (h₃ : Orientation.Near A G S₃ S₂) {o₁ : Or S₁} {o₂ : Or S₂} {o₃ : Or S₃} (e₁ : glue h₁ o₁ = o₂) (e₃ : glue h₃ o₃ = o₂) : ∃ n : Orientation.Near (Θ.trans A.symm) (Γ.trans G.symm) S₁ S₃, glue n o₁ = o₃ := by
  refine ⟨h₁.trans h₃.symm, ?_⟩
  rw [← glue_glue h₁ h₃.symm (h₁.trans h₃.symm), e₁, ← e₃]
  exact glue_symm_glue h₃ _

/-- The same with relations `P`, `P'` between the elements of the first and of the second pair of spaces: they are transported to the third pair. -/
theorem exists_glue_back_rel {E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] {S₁ : FredholmOp E₁ F₁} {S₂ : FredholmOp E₂ F₂} {S₃ : FredholmOp E₃ F₃} {A : E₃ ≃L[ℝ] E₂} {G : F₃ ≃L[ℝ] F₂} {o₁ : Or S₁} {o₂ : Or S₂} {o₃ : Or S₃}
    {P : E₂ → E₁ → Prop} {P' : F₂ → F₁ → Prop} (h₁ : ∃ (Γ : F₁ ≃L[ℝ] F₂) (Θ : E₁ ≃L[ℝ] E₂) (h : Orientation.Near Θ Γ S₁ S₂), (∀ k, P' (Γ k) k) ∧ (∀ t, P (Θ t) t) ∧ glue h o₁ = o₂) (h₃ : ∃ h : Orientation.Near A G S₃ S₂, glue h o₃ = o₂) :
    ∃ (α : E₁ ≃L[ℝ] E₃) (γ : F₁ ≃L[ℝ] F₃) (n : Orientation.Near α γ S₁ S₃), (∀ t, P (A t) (α.symm t)) ∧ (∀ k, P' (G k) (γ.symm k)) ∧ glue n o₁ = o₃ := by
  obtain ⟨Γ, Θ, h, r1, r2, e₁⟩ := h₁
  obtain ⟨h', e₃⟩ := h₃
  obtain ⟨n, hn⟩ := exists_glue_back h h' e₁ e₃
  refine ⟨_, _, n, fun t => ?_, fun k => ?_, hn⟩
  · have := r2 (Θ.symm (A t)); rwa [Θ.apply_symm_apply] at this
  · have := r1 (Γ.symm (G k)); rwa [Γ.apply_symm_apply] at this

end Two

/-- The orientation `+ ∂_a` of the levels of one floor with the name in a type with one element. -/
def oneNameOr (K : Type) [Fintype K] [Unique K] : Or (Orientation.zK (K → ℝ)) := conjOr (ContinuousLinearEquiv.funUnique K ℝ ℝ).symm (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) lineK

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y : R.S.A.Obj} {hy : y ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hy)

/-- The name of the only floor. -/
def nameE (K : Type) [Fintype K] [Unique K] : Fin (S.T.i.X.B.top + 1) ≃ K := letI := uniqueFloor S.T.i.X.B.top; Equiv.ofUnique _ _

variable {X₀ : NodedSurface} {W₀ : EndSystem X₀} [Fintype W₀.Γ] [DecidableEq W₀.Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a₀ : X₀.S → ℝ} {u₀ : X₀.S → Q} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {e : X₀.Iso S.T.i.X.Srf} (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))
  (K : Type) [Fintype K] [DecidableEq K] [Unique K]

/-- The anchors of the chart of `S`, composed with `e`. -/
def curveLev : FloorLevels W₀ K := (S.T.i.X.floorLev.rename (S.nameE K)).pull hc

/-- The points with constraints of the chart of `S`, composed with `e`. -/
def curveCon : PointCon (S.curveLev hc K) ι S.T.i.X.K.pts (fun z => RN (S.T.i.X.K.type z).d × (Fin (levN S.T.i.X z) → ℝ)) := ((S.T.i.X.pointCon S.𝒜).rename (S.nameE K)).pull hc 𝒜 S.𝒜 S.T.i.X.B.u

theorem curveLev_fl {fl : X₀.S → K} : (S.curveLev hc K).fl = fl := funext fun _ => Subsingleton.elim _ _

theorem curveLev_cyl : (S.curveLev hc K).cyl = e.φ ⁻¹' S.T.i.X.floorLev.cyl := rfl

/-- The set of the points with zeros of the vector fields. -/
def curveZ (e : X₀.Iso S.T.i.X.Srf) : Set X₀.S := e.φ ⁻¹' {x : S.T.i.X.Srf.S | x.2 ∈ (markedPieces S.T.i.X.B S.T.i.X.P x.1).Z}

include hc in
theorem pts_subset_curveZ : W₀.pts ⊆ S.curveZ e := fun x hx => pts_subset_marked ((hc.pts x).1 hx)

theorem curveZ_eq : S.curveZ e = e.φ ⁻¹' S.T.i.X.B.special ∪ range (S.curveCon 𝒜 hc K).pt := by
  rw [curveZ, S.T.i.X.marked_eq_union S.𝒜, preimage_union]
  refine congrArg _ (ext fun z => ⟨fun ⟨q, hq⟩ => ⟨q, (congrArg e.φ.symm hq).trans (e.φ.symm_apply_apply z)⟩, ?_⟩)
  rintro ⟨q, rfl⟩
  exact ⟨q, (e.φ.apply_symm_apply _).symm⟩

theorem curveCon_notMem (q : S.T.i.X.K.pts) : (S.curveCon 𝒜 hc K).pt q ∉ e.φ ⁻¹' S.T.i.X.B.special := fun h => S.T.i.X.pointCon_notMem S.𝒜 q (by
  have h1 : e.φ (e.φ.symm ((S.T.i.X.pointCon S.𝒜).pt q)) ∈ S.T.i.X.B.special := h
  rwa [e.φ.apply_symm_apply] at h1)

theorem holFields_curveZ : holFields X₀.j (S.curveZ e) = ⊥ :=
  have := S.T.i.X.nonempty_srf
  have : Nonempty X₀.S := ⟨e.φ.symm (Classical.arbitrary _)⟩
  holFields_pull e S.T.i.X.holFields_condZ

include hlc hx hu in
theorem curveCon_isTransversal : (S.curveCon 𝒜 hc K).IsTransversal Φ a₀ u₀ := ((S.T.i.X.pointCon S.𝒜).rename (S.nameE K)).isTransversal_pull hc 𝒜 S.𝒜 hlc hx hu S.h (S.T.i.X.pointCon_isTransversal S.𝒜 S.h)

end CentreSetup

/-! ## 2. The orientation at a related operator -/

section Read

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)

namespace CentreSetup

variable (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x))

/-- **The orientation `o (y, d)` at `T ∈ Lin (∂̄_J̃, y)`** goes to the orientation of the operator of the floor in the chart of `S`. -/
theorem exists_glue_rd (ha : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F) :
    ∃ n : Orientation.Near (readT p (p' := S.T.centrePt S.T.mem hys) (S.M.tan.trans (floorIso S.c S.cut))) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _))) (ptOpr hF.2 p hT) S.flOp,
      glue n (readOr hF.2 hys (S.or ha hF hsec) hT) = S.flOr :=
  exists_glue_readT (A := R.S.A) (f := R.F) (x := x) hF.2 hys hsec hT (S.reads_flOp ha hF) (S.toOrx_flOr ha hF hsec)

end CentreSetup

end Read

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_glue_readT", "exists_glue_back", "exists_glue_back_rel", "oneNameOr", "nameE", "curveLev", "curveCon", "curveLev_fl", "curveLev_cyl", "curveZ", "pts_subset_curveZ", "curveZ_eq", "curveCon_notMem", "holFields_curveZ", "curveCon_isTransversal", "exists_glue_rd"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
