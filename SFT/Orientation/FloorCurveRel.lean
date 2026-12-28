import SFT.Orientation.CurveRelation
import SFT.Orientation.CurveCentre
import SFT.Perturbation.InductionForms

/-!
# The curves of a floor and an object over this floor: the relations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `S` be the choices for the orientation `o (y, d)` at an object `y` over a building with one floor, and `ε` an isomorphism of the curves `X₀` of a floor of another building with the surface of the chart of `S`.

* `special_of_over`: `ε` respects the special points, and the building of the chart of `S` has no trivial cylinder.
* `CentreSetup.IsReadT`, `CentreSetup.IsReadK`: the element of the floor `X₀` is a given tangent vector at `y`, respectively the form along `X₀` is a given vector of the fibre of the bundle at `y`.
* `Orientation.HasFactor.imp`: the decomposition of an operator for weaker relations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

/-- `oneNameOr` is the orientation `+ ∂_a` of the line of the levels. -/
theorem conjOr_oneNameOr (K : Type) [Fintype K] [Unique K] : conjOr (ContinuousLinearEquiv.funUnique K ℝ ℝ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (oneNameOr K) = lineK :=
  (conjOr_conjOr_congr (A'' := ContinuousLinearEquiv.refl ℝ ℝ) (Γ'' := ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (zK_equiv _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) lineK).trans (conjOr_refl (fun _ => rfl) lineK)

/-- A surjective system of conditions has a description. -/
theorem exists_cut {V E₀ N : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace V] [CompleteSpace E₀] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] (e : (V × E₀) →L[ℝ] N) (he : Surjective e) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X), Nonempty (ConstraintCut e X) := by
  obtain ⟨c, -⟩ := ConstraintCut.exists_ofKer he
  exact ⟨_, _, _, inferInstance, ⟨c⟩⟩

/-- The statement for weaker relations and an equal orientation of the factor. -/
theorem Orientation.HasFactor.imp {E₀ F₀ E₂ F₂ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
    {S₀ : FredholmOp E₀ F₀} {T' : FredholmOp E₂ F₂} {o : Orientation.Or S₀} {o₁ o₂ : Orientation.Or T'} {κ : ZMod 2} {R R' : E₀ → E₂ → Prop} {RF RF' : F₀ → F₂ → Prop} {hol : Prop} (h : Orientation.HasFactor S₀ T' o o₁ κ R RF hol) (hR : ∀ x t, R x t → R' x t) (hRF : ∀ f k, RF f k → RF' f k) (e : o₁ = o₂) :
    Orientation.HasFactor S₀ T' o o₂ κ R' RF' hol := by
  subst e
  cases h with
  | mk Cu A G nu hI ku hku hA hG hop hor => exact .mk Cu A G nu hI ku hku (fun x => hR _ _ (hA x)) (fun f => hRF _ _ (hG f)) hop hor

/-! ## 1. Special points and trivial cylinders of the curves -/

section Over

variable {α β γ v w : Building H 3 (δ.δ 0).δ}

/-- An isomorphism of buildings takes the special points to the special points. -/
theorem mem_special_bldIso (f : Building.Iso α β) (x : α.dom.S) : f.φ.φ x ∈ β.data.special ↔ x ∈ α.data.special :=
  (Set.ext_iff.1 (f.rel.special.symm.trans (BuildingData.special_pull (B := β.data) (e := f.φ))) x).symm

/-- **The curves of a floor and the building `w` over the floor.** `ι` is the inclusion of `v` as a floor of `γ ≅ β`, `f_S : v ≅ w`, and `κ` is a part of `α ≅ β` which `ε` takes to `w`, over `f_S`. If `v` has no trivial cylinder, then `ε` respects the special points, and no point of `w` is on a trivial cylinder. -/
theorem special_of_over {ι : v.dom.S → γ.dom.S} {s : ℕ} (hι : BuildingData.Agree ι v.data γ.data s) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (g : Building.Iso α β) (f : Building.Iso γ β) (fS : Building.Iso v w) {Z : Type} {κ : Z → α.dom.S} {ε : Z → w.dom.S}
    (h : ∀ y z, ε z = fS.φ.φ y → f.φ.φ (ι y) = g.φ.φ (κ z)) (z : Z) : (ε z ∈ w.data.special ↔ κ z ∈ α.data.special) ∧ ¬ w.data.IsTrivialCyl (ε z) := by
  obtain ⟨y, hy⟩ := fS.φ.φ.surjective (ε z)
  have h1 := h y z hy.symm
  rw [← hy]
  refine ⟨(mem_special_bldIso fS y).trans ((hι.special γ.isBuilding.floor_node y).symm.trans ((mem_special_bldIso f _).symm.trans ?_)), fun hc => nv y ((Building.isTrivialCyl_iso fS y).1 hc)⟩
  rw [h1]
  exact mem_special_bldIso g _

end Over

/-! ## 2. The elements of the floor and the tangent vectors at the object -/

section Rel

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {X₀ : NodedSurface} {W₀ : EndSystem X₀} [Fintype W₀.Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a₀ : X₀.S → ℝ} {u₀ : X₀.S → Q} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {e : X₀.Iso S.T.i.X.Srf} (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z)) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀))

/-- **The element `w` of the floor `X₀` is the tangent vector `t ∈ T_yX`**: the map `t`, in the chart of `S`, has the variables `w'` of the floor of `S` (`IsVarOf`), with the variation of `w`, and with the values of `w`, taken to the surface of the chart by `e`. -/
def CentreSetup.IsReadT (t : ↥p.T) (w : S.T.i.X.𝓕.DefPar × Dom (W₀.Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h₀) (le_refl 2)) : Prop :=
  ∃ w' : DomX S.T.i.X S.𝒜 S.h, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w' ∧ w'.1 = w.1 ∧
    ∀ z ∉ W₀.pts, fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) w'.2 = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z w.2)

variable (e) in
/-- **The form `g` along the floor `X₀` is the vector `k` of the fibre of the bundle at `y`**, read in the chart of `S`. -/
def CentreSetup.IsReadK (k : ↥p.K) (g : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0) : Prop :=
  ∀ z ∉ W₀.pts, ∀ v, (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k) (e.D z v) = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z ((mapBundle 𝒜 h₀).ev (le_refl 2) 0 z g v)

end Rel

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["conjOr_oneNameOr", "exists_cut", "special_of_over", "IsReadT", "IsReadK"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
