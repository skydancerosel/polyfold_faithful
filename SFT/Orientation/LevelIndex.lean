import SFT.Orientation.BreakPoints
import SFT.Orientation.FloorIso

/-!
# Other names for the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4 and Lecture 11.1.

The floors of a surface are named by a finite type `I`. The orientation of the operator of a floor contains an orientation `τ` of the space `ℝ^I` of the levels. For a bijection `ε : I ≃ I'` the data can be written with the names `I'`.

* `FloorLevels.rename`, `PointCon.rename`: the floors, the anchors, the trivial cylinders and the constraints with the names `I'`.
* `renameE`: the isomorphism `ℝ^I ≅ ℝ^{I'}`.
* **`floorSurfOr_rename`**: the isomorphism of the variables which does not change the pairs (variation, section) takes the orientation for `(I, τ)` to the one for `(I', ε_* τ)`. No sign occurs.
* `conjOr_renameE_one`: for one floor `+ ∂_a` is taken to `+ ∂_a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-! ## 1. The names -/

/-- `ℝ^I ≅ ℝ^{I'}`, `(w_i) ↦ (w_{ε⁻¹(i')})`. -/
def renameE {I I' : Type} [Fintype I] [Fintype I'] (ε : I ≃ I') : (I → ℝ) ≃L[ℝ] (I' → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ ε.symm).toContinuousLinearEquiv

theorem renameE_apply {I I' : Type} [Fintype I] [Fintype I'] (ε : I ≃ I') (w : I → ℝ) (i : I') : renameE ε w i = w (ε.symm i) := rfl

/-- **For one floor the orientation `+ ∂_a` does not depend on the name.** -/
theorem conjOr_renameE_one {I I' : Type} [Fintype I] [Fintype I'] [Unique I] [Unique I'] (ε : I ≃ I') :
    conjOr (renameE ε) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (conjOr (ContinuousLinearEquiv.funUnique I ℝ ℝ).symm (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) lineK) =
      conjOr (ContinuousLinearEquiv.funUnique I' ℝ ℝ).symm (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) lineK :=
  conjOr_conjOr_congr (zK_equiv _) (zK_equiv _) (zK_equiv _) (fun _ => rfl) (fun _ => rfl) lineK

/-- **The orientation of `T | L` for two splittings with the same shifts**, written with two spaces `W ≅ W'` of levels. -/
theorem exists_levelOr_rename {F W W' X L L' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] {T T' : FredholmOp X F} (d : ShiftSplit T W L) (d' : ShiftSplit T' W' L') (e : W ≃L[ℝ] W')
    (hT : ∀ x, T'.1 (ContinuousLinearEquiv.refl ℝ X x) = ContinuousLinearEquiv.refl ℝ F (T.1 x)) (hs : ∀ w, d.shift w = d'.shift (e w)) (hl : ∀ x, (d'.toE x).1 = e (d.toE x).1) :
    ∃ (Θ : L ≃L[ℝ] L') (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ F) d.op d'.op), (∀ x, d'.incl (Θ x) = d.incl x) ∧
      ∀ (τ : Or (Orientation.zK W)) (r : Or T) (r' : Or T'), conjOr (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) hT r = r' → glue hΘ (levelOr d τ r) = levelOr d' (conjOr e (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv e) τ) r' := by
  let d₁ := d.reindex e
  have hs' : ∀ w, ContinuousLinearEquiv.refl ℝ X (d₁.shift w) = d'.shift w := fun w => by
    obtain ⟨w, rfl⟩ := e.surjective w
    exact (d.reindex_shift e w).trans (hs w)
  have hn : Orientation.Near (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ F) T T' := near_of_eq hT
  have hN := near_of_eq (d.reindex_op e)
  have hN' := near_trans d₁ d' _ hn hs'
  have hΘ : Orientation.Near (d₁.trans d' _ hs') (ContinuousLinearEquiv.refl ℝ F) d.op d'.op := near_congr₂ (hN.trans hN') (fun _ => rfl) fun _ => rfl
  refine ⟨d₁.trans d' _ hs', hΘ, fun x => ?_, fun τ r r' hr => ?_⟩
  · have a1 := d'.shift_add_incl (d.incl x)
    have a2 : (d'.toE (d.incl x)).1 = 0 := (hl _).trans (by rw [d.toE_incl]; exact map_zero _)
    rw [a2, map_zero, zero_add] at a1
    exact (congrArg (fun z => d'.incl (d'.toE z).2) (d.reindex_incl e x)).trans a1
  · have g1 := levelOr_reindex d e τ r
    have g2 := levelOr_near d₁ d' _ hn hs' (conjOr e (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv e) τ) r
    have g3 : glue hΘ (levelOr d τ r) = glue (hN.trans hN') (levelOr d τ r) := Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
    rw [g3, ← glue_glue hN hN' (hN.trans hN'), glue_eq_conjOr hN (d.reindex_op e), ← g1, g2, glue_eq_conjOr hn hT, hr]

section Names

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] {I I' : Type} [Fintype I] [Fintype I'] (ε : I ≃ I')

/-- **Floors, anchors and trivial cylinders with other names for the floors.** -/
def FloorLevels.rename (𝓁 : FloorLevels W I) : FloorLevels W I' where
  fl y := ε (𝓁.fl y)
  clopen i := by
    have h : (fun y => ε (𝓁.fl y)) ⁻¹' {i} = 𝓁.fl ⁻¹' {ε.symm i} := ext fun y => ε.eq_symm_apply.symm
    rw [h]; exact 𝓁.clopen _
  pair x y hxy := congrArg ε (𝓁.pair x y hxy)
  Υ i := 𝓁.Υ (ε.symm i)
  nonempty i := 𝓁.nonempty _
  floor i x hx := (congrArg ε (𝓁.floor _ x hx)).trans (ε.apply_symm_apply i)
  off i := 𝓁.off _
  cyl := 𝓁.cyl
  cyl_clopen := 𝓁.cyl_clopen
  cyl_pair := 𝓁.cyl_pair
  cyl_anchor i := 𝓁.cyl_anchor _

variable {ε} {𝓁 : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)]

variable (ε) in
/-- **The points with constraints**; the linear maps do not change. -/
def PointCon.rename (𝒦 : PointCon 𝓁 ι P N) : PointCon (𝓁.rename ε) ι P N where
  pt := 𝒦.pt
  inj := 𝒦.inj
  off := 𝒦.off
  anchor p _ := 𝒦.anchor p _
  L := 𝒦.L
  inv := 𝒦.inv

theorem FloorLevels.shiftF_rename (w : I → ℝ) (y : X.S) : (𝓁.rename ε).shiftF ι (renameE ε w) y = 𝓁.shiftF ι w y :=
  Prod.ext (congrArg w (ε.symm_apply_apply (𝓁.fl y))) rfl

variable {B : W.EndBundle (ℝ × (ι → ℝ))} {A : X.S → ℝ × (ι → ℝ) →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {ℓ m : ℕ} {hB : B.IsMatched} {Z : B.EndFields A C} {hℓ : 2 ≤ ℓ}

theorem FloorLevels.lev_rename (q : Dom C m hB hℓ) : (𝓁.rename ε).lev m hB Z hℓ q = renameE ε (𝓁.lev m hB Z hℓ q) := rfl

theorem PointCon.con_rename (𝒦 : PointCon 𝓁 ι P N) (q : Dom C m hB hℓ) : (𝒦.rename ε).con m hB Z hℓ q = 𝒦.con m hB Z hℓ q := funext fun p => by
  rw [PointCon.con_apply, PointCon.con_apply, FloorLevels.lev_rename]
  change 𝒦.L p (_ - (𝓁.lev m hB Z hℓ q (ε.symm (ε (𝓁.fl (𝒦.pt p)))), 0)) = _
  rw [ε.symm_apply_apply]; rfl

end Names

/-! ## 2. The orientation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (ε : I ≃ I') {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (τ : Or (Orientation.zK (I → ℝ)))

theorem PointCon.isTransversal_rename {𝒦 : PointCon 𝓁 ι P N} (ht : 𝒦.IsTransversal Φ a u) : (𝒦.rename ε).IsTransversal Φ a u := ht

variable {𝒜 h D₀ hℓ m 𝒦} in
/-- The description of the constraints does not change. -/
def Orientation.ConstraintCut.rename : ConstraintCut ((𝒦.rename ε).conV 𝒜 h D₀ hℓ m V) X₁ := ⟨c.toE, fun w => (c.fst_eq w).trans (𝒦.con_rename w.2).symm⟩

variable (ho : HasOrbitEnds W J a u)

include ho in
/-- The shifts of the floors do not change. -/
theorem floorShiftMap_rename (w : I → ℝ) : floorShiftMap 𝒜 h D₀ hℓ m (𝓁.rename ε) (renameE ε w) = floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w := by
  refine sub_eq_zero.1 (fullEv_injective (hℓ := hℓ) (m := m) (D₀ := D₀) ho fun y hy => ?_)
  rw [map_sub, reps_floorShift 𝒜 h D₀ hℓ m _ _ y hy, reps_floorShift 𝒜 h D₀ hℓ m _ _ y hy, FloorLevels.shiftF_rename, sub_self]

/-- **The orientation of the operator of a floor for other names of the floors.** `Θ` does not change the pairs (variation, section with constants). -/
theorem floorLevelOr_rename :
    ∃ (Θ : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel (c.rename ε) ((𝓁.rename ε).lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I' → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.rename ε) hW (c.rename ε)).op),
      (∀ x, (c.rename ε).incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.rename ε) hW (c.rename ε)).incl (Θ x)) = c.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl x)) ∧
      ∀ o, glue hΘ (floorLevelOr 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW ht c τ o) = floorLevelOr 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.rename ε) hW ht (c.rename ε) (conjOr (renameE ε) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ) o := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := exists_levelOr_rename (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.rename ε) hW (c.rename ε)) (renameE ε) (fun _ => rfl) (fun w => by
    have e1 : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 (𝒦.rename ε) hW (c.rename ε)).shift (renameE ε w) = cutShift (c.rename ε) _ (renameE ε w) := cutSplit_shift ..
    have e2 : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).shift w = cutShift c _ w := cutSplit_shift ..
    rw [e1, e2]
    refine c.incl_injective ?_
    refine (incl_cutShift c _ (conV_shift 𝒜 h D₀ hℓ m 𝒦) w).trans (Eq.trans ?_ (incl_cutShift (c.rename ε) _ (conV_shift 𝒜 h D₀ hℓ m (𝒦.rename ε)) (renameE ε w)).symm)
    rw [floorShiftMap_rename 𝒜 h D₀ hℓ m ε ho]) fun _ => rfl
  exact ⟨Θ, hΘ, fun x => congrArg c.incl (h1 x), fun o => h2 τ _ _ (conjOr_refl _ _)⟩

variable [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **The orientation from the trivializations of the orbits, for other names of the floors.** -/
theorem floorSurfOr_rename :
    ∃ (Θ : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel (c.rename ε) ((𝓁.rename ε).lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I' → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).op (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 (𝒦.rename ε) hW (c.rename ε)).op),
      (∀ x, (c.rename ε).incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 (𝒦.rename ε) hW (c.rename ε)).incl (Θ x)) = c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c).incl x)) ∧
      glue hΘ (floorSurfOr 𝒜 h D₀ hℓ m 𝒱 𝒦 hW ht c τ hU hl hl') = floorSurfOr 𝒜 h D₀ hℓ m 𝒱 (𝒦.rename ε) hW ht (c.rename ε) (conjOr (renameE ε) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ) hU hl hl' := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorLevelOr_rename 𝒜 h D₀ hℓ m 𝒱 ε 𝒦 hW ht c τ 𝒪.hasOrbitEnds
  exact ⟨Θ, hΘ, h1, h2 _⟩

/-- **The data on `Y` composed with an isomorphism `e : X ≅ Y`, with other names of the floors**, and with coordinates at the punctures of `X` which have the same asymptotic markers: `floorSurfOr_iso` and `floorSurfOr_rename`. The isomorphism `Θ` does not change the variation, and the values correspond to each other by `ξ'(e(y)) = g_y ξ(y)`. -/
theorem floorSurfOr_pull_rename {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Φ' : Q → ι' → ℝ} (𝒜' : Ambient J Φ') {Y : NodedSurface} [Nonempty X.S] [Nonempty Y.S] {e : X.Iso Y} {W' : EndSystem Y} [Fintype W'.Γ] [DecidableEq W'.Γ] (hc : CompatOn e W W') {a' : Y.S → ℝ} {u' : Y.S → Q} {r : X.S → ℝ}
    (hlc : IsLocallyConstant r) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + r y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h' : W'.IsSmoothCylMap J.Jtilde a' u') (D₁ : PunctChoice W' J a' u') {Z' : Set Y.S} (𝒱' : DomainVar Y.j Z' V) {𝓁' : FloorLevels W' I} (𝒦' : PointCon 𝓁' ι' P N)
    (hW₀ : W.pts ⊆ e.φ ⁻¹' Z') (hW' : W'.pts ⊆ Z') (ht₀ : ((𝒦'.rename ε).pull hc 𝒜 𝒜' u').IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u') {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    (c₁ : ConstraintCut (((𝒦'.rename ε).pull hc 𝒜 𝒜' u').conV 𝒜 h (D₁.pullL hc hlc ha hu) hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V) X₂) {𝒪' : OrbitData W' J a' u'} (hU' : 𝒪'.Uses 𝔉 m)
    {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hlc ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (𝒪'.φ ((along_map hc 𝒜 hlc ha hu h h').pt x))) 0) :
    ∃ (T : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] (mapBundle 𝒜' h').sp ℓ hℓ m)
      (Θ : LinearMap.ker (cutLevel c₁ (((𝓁'.rename ε).pull hc).lev m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hlc ha hu).fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I' → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ T (floorSplit 𝒜 h 𝒪.hasOrbitEnds (D₁.pullL hc hlc ha hu) hℓ m (𝒱'.pull e) ((𝒦'.rename ε).pull hc 𝒜 𝒜' u') hW₀ c₁).op (floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).op),
      (∀ ξ, ∀ y ∉ W.pts, ∀ v, (mapBundle 𝒜' h').ev hℓ m (e.φ y) (T ξ) (e.D y v) = tanG e 𝒜 𝒜' u' y ((mapBundle 𝒜 h).ev hℓ m y ξ v)) ∧
      (∀ x, (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ x))).1 = (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds (D₁.pullL hc hlc ha hu) hℓ m (𝒱'.pull e) ((𝒦'.rename ε).pull hc 𝒜 𝒜' u') hW₀ c₁).incl x)).1 ∧
        ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ x))).2 =
          tanG e 𝒜 𝒜' u' y (fullEv m (isMatched_mapBundle 𝒜 h) ((D₁.pullL hc hlc ha hu).fields 𝒜 h) hℓ y (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds (D₁.pullL hc hlc ha hu) hℓ m (𝒱'.pull e) ((𝒦'.rename ε).pull hc 𝒜 𝒜' u') hW₀ c₁).incl x)).2)) ∧
      glue hΘ (floorSurfOr 𝒜 h (D₁.pullL hc hlc ha hu) hℓ m (𝒱'.pull e) ((𝒦'.rename ε).pull hc 𝒜 𝒜' u') hW₀ ht₀ c₁ (conjOr (renameE ε) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ) hU hl hl') = floorSurfOr 𝒜' h' D₁ hℓ m 𝒱' 𝒦' hW' ht' c₂ τ hU' hm hm' := by
  obtain ⟨T, Θ, hΘ, t1, t2, t3⟩ := floorSurfOr_iso 𝒜 𝒜' hc hlc ha hu h h' D₁ hℓ m 𝒱' (𝒦'.rename ε) hW₀ hW' ht₀ ht' c₁ (c₂.rename ε) hU' hl hl' e₁ hm hm' (conjOr (renameE ε) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)
  obtain ⟨Θ', hΘ', s1, s2⟩ := floorSurfOr_rename 𝒜' h' D₁ hℓ m 𝒱' ε 𝒦' hW' ht' c₂ τ hU' hm hm'
  have h4 : mapOr 𝒜 h hℓ (hU'.pull hc 𝒜 hlc ha hu h h') hl hl' = mapOr 𝒜 h hℓ hU hl hl' := mapOr_marker hl hl' hU (hU'.pull hc 𝒜 hlc ha hu h h') hϑ
  have h5 := congrArg (floorSecOr 𝒜 h 𝒪.hasOrbitEnds (D₁.pullL hc hlc ha hu) hℓ m (𝒱'.pull e) ((𝒦'.rename ε).pull hc 𝒜 𝒜' u') hW₀ ht₀ c₁ (conjOr (renameE ε) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) τ)) h4
  have hN := hΘ.trans hΘ'.symm
  have hN₁ : Orientation.Near (Θ.trans Θ'.symm) T (floorSplit 𝒜 h 𝒪.hasOrbitEnds (D₁.pullL hc hlc ha hu) hℓ m (𝒱'.pull e) ((𝒦'.rename ε).pull hc 𝒜 𝒜' u') hW₀ c₁).op (floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).op := near_congr₂ hN (fun _ => rfl) fun _ => rfl
  have s3 : ∀ x, c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (Θ'.symm (Θ x))) = (c₂.rename ε).incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' (𝒦'.rename ε) hW' (c₂.rename ε)).incl (Θ x)) := fun x => by
    rw [← s1, Θ'.apply_symm_apply]
  refine ⟨T, Θ.trans Θ'.symm, hN₁, t1, fun x => ⟨(congrArg Prod.fst (s3 x)).trans (t2 x).1, fun y hy => (congrArg (fun q => fullEv m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ (e.φ y) (Prod.snd q)) (s3 x)).trans ((t2 x).2 y hy)⟩, ?_⟩
  have g3 : ∀ o, glue hN₁ o = glue hN o := fun o => Orientation.glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  rw [g3, ← glue_glue hΘ hΘ'.symm hN]
  refine (congrArg (fun o => glue hΘ'.symm (glue hΘ o)) h5.symm).trans ((congrArg (glue hΘ'.symm) t3).trans ?_)
  rw [← s2]
  exact glue_symm_glue hΘ' _

end SFT
