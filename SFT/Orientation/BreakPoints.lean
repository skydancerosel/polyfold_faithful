import SFT.Orientation.BreakRead
import SFT.Orientation.CentreSplit
import SFT.Orientation.FloorIndep

/-!
# The levels as one real number, and other points at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

1. For a building with one floor the space of the levels is `Fin 1 → ℝ`.
* **`levelOr_reindex`**: the orientation of `T | L` does not change if the space of the levels is replaced by an isomorphic one with the corresponding orientation.
* **`conjOr_oneFloorE`**: for the coordinate `(Fin 1 → ℝ) ≃ ℝ` the orientation of the levels is `lineK`, that is `+ ∂_a`: no sign.

2. The operator of the floor at `y`, in a chart centred at `y`, uses the points with constraints, the variations and the anchors of this chart.
* **`ChartData.holFields_condZ`**: there are no holomorphic vector fields which vanish at the marked points of a chart.
* **`CentreSetup.exists_glue_points`**: for any other choice of the points, of the variations, of the anchors on the same floor and of the data at the punctures there is an isomorphism which takes one orientation to the other. It takes a pair to a related one (`IsRelated`).
* **`CentreSetup.exists_glue_real`**: so the reading of `o (y, d)` is taken to the orientation of the operator of the floor for these other choices, with one real number as level. No chart with these points is needed.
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

/-! ## 1. Other coordinates for the levels -/

namespace Orientation

variable {F W W' X L X₁ Y₁ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  {T : FredholmOp X F} (d : ShiftSplit T W L) (e : W ≃L[ℝ] W')

/-- The same splitting with other coordinates for the shifts. -/
def ShiftSplit.reindex : ShiftSplit T W' L where
  toE := d.toE.trans (e.prodCongr (ContinuousLinearEquiv.refl ℝ L))
  zero w := d.zero (e.symm w)

theorem ShiftSplit.reindex_shift (w : W) : (d.reindex e).shift (e w) = d.shift w := by
  change d.toE.symm (e.symm (e w), 0) = d.toE.symm (w, 0)
  rw [e.symm_apply_apply]

theorem ShiftSplit.reindex_toE (x : X) : (d.reindex e).toE x = (e (d.toE x).1, (d.toE x).2) := rfl

theorem ShiftSplit.reindex_incl (y : L) : (d.reindex e).incl y = d.incl y := by
  change d.toE.symm (e.symm 0, y) = d.toE.symm (0, y)
  rw [map_zero]

theorem ShiftSplit.reindex_op (y : L) : (d.reindex e).op.1 (ContinuousLinearEquiv.refl ℝ L y) = ContinuousLinearEquiv.refl ℝ F (d.op.1 y) := congrArg T.1 (d.reindex_incl e y)

theorem ShiftSplit.reindex_op_eq : (d.reindex e).op = d.op := Subtype.ext (ContinuousLinearMap.ext (d.reindex_op e))

/-- **The orientation of `T | L` does not depend on the coordinates of the levels.** -/
theorem levelOr_reindex (τ : Or (zK W)) (r : Or T) :
    levelOr (d.reindex e) (conjOr e (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv e) τ) r = conjOr (ContinuousLinearEquiv.refl ℝ L) (ContinuousLinearEquiv.refl ℝ F) (d.reindex_op e) (levelOr d τ r) := by
  refine levelOr_eq_of ?_
  have h1 : ∀ v, (prodOp (zK W') (d.reindex e).op).1 (e.prodCongr (ContinuousLinearEquiv.refl ℝ L) v) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr (ContinuousLinearEquiv.refl ℝ F) ((prodOp (zK W) d.op).1 v) := fun v => Prod.ext rfl (d.reindex_op e v.2)
  rw [← conj_sumRay e (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv e) (ContinuousLinearEquiv.refl ℝ L) (ContinuousLinearEquiv.refl ℝ F) (d.reindex_op e) h1, levelOr_spec]
  exact conjOr_conjOr_congr d.intertwines h1 (d.reindex e).intertwines (fun _ => rfl) (fun _ => rfl) r

variable {d} in
/-- An isomorphism of an operator with `T | L`, up to compact operators, for the other coordinates. -/
theorem near_reindex {D : FredholmOp X₁ Y₁} {a : X₁ ≃L[ℝ] L} {g : Y₁ ≃L[ℝ] F} (n : Near a g D d.op) : Near a g D (d.reindex e).op := by
  rw [d.reindex_op_eq e]; exact n

variable {d} in
/-- An isomorphism which takes `op` to `levelOr d τ r` takes it to the orientation in the other coordinates. -/
theorem glue_reindex {D : FredholmOp X₁ Y₁} {a : X₁ ≃L[ℝ] L} {g : Y₁ ≃L[ℝ] F} (n : Near a g D d.op) {τ : Or (zK W)} {op : Or D} {r : Or T} (h : glue n op = levelOr d τ r) :
    glue (near_reindex e n) op = levelOr (d.reindex e) (conjOr e (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv e) τ) r := by
  have h1 := near_of_eq (d.reindex_op e)
  have h2 := glue_glue n h1 (n.trans h1) op
  rw [h, glue_eq_conjOr h1 (d.reindex_op e), ← levelOr_reindex] at h2
  rw [h2]
  exact Orientation.glue_congr (near_reindex e n) (n.trans h1) (fun _ => rfl) (fun _ => rfl) op

variable {d} in
/-- The composition of two isomorphisms, the second one with the identity of the targets. -/
theorem exists_glue_reindex {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] {D : FredholmOp X₁ Y₁} {D₀ : FredholmOp X₀ F} {a : X₁ ≃L[ℝ] X₀} {g : Y₁ ≃L[ℝ] F} {Θ : X₀ ≃L[ℝ] L}
    (n : Near a g D D₀) (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ F) D₀ d.op) {τ : Or (zK W)} {τ' : Or (zK W')} (hτ : conjOr e (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv e) τ = τ') {op : Or D} {q : Or D₀} {r : Or T} (h1 : glue n op = q) (h2 : glue hΘ q = levelOr d τ r) :
    ∃ n' : Near (a.trans Θ) g D (d.reindex e).op, glue n' op = levelOr (d.reindex e) τ' r := by
  have n2 : Near (a.trans Θ) g D d.op := by
    have e : g.trans (ContinuousLinearEquiv.refl ℝ F) = g := ContinuousLinearEquiv.ext rfl
    have n3 := n.trans hΘ
    rwa [e] at n3
  have h3 : glue n2 op = levelOr d τ r := by
    rw [← h2, ← h1, glue_glue n hΘ (n.trans hΘ)]
    exact Orientation.glue_congr n2 (n.trans hΘ) (fun _ => rfl) (fun _ => rfl) op
  exact ⟨near_reindex e n2, hτ ▸ glue_reindex e n2 h3⟩

end Orientation

/-- The coordinate `(Fin 1 → ℝ) ≃ ℝ` of the levels of one floor. -/
def oneFloorE (N : ℕ) [IsEmpty (Fin N)] : (Fin (N + 1) → ℝ) ≃L[ℝ] ℝ :=
  letI := uniqueFloor N
  ContinuousLinearEquiv.funUnique (Fin (N + 1)) ℝ ℝ

/-- **It takes `+ ∂_a` to the standard orientation of `ℝ`.** -/
theorem conjOr_oneFloorE (N : ℕ) [IsEmpty (Fin N)] : conjOr (oneFloorE N) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (oneFloorE N)) (oneFloorOr N) = lineK := by
  letI := uniqueFloor N
  exact (conjOr_conjOr_congr (A'' := ContinuousLinearEquiv.refl ℝ ℝ) (Γ'' := ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (oneFloorE N).symm) (zK_equiv (oneFloorE N)) (fun _ => rfl) (fun v => (oneFloorE N).apply_symm_apply v) (fun _ => rfl) lineK).trans (conjOr_refl _ _)

/-! ## 2. The points of a chart -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

namespace ChartData

variable (X : ChartData δ)

theorem finite_condP : X.P.Finite := X.pts_eq ▸ X.K.pts.finite_toSet

theorem disjoint_condP : Disjoint X.P X.B.special := disjoint_left.2 fun z hz => (X.con z (Finset.mem_coe.1 (X.pts_eq.symm ▸ hz))).1

theorem finite_specialPts : X.B.special.Finite := ((X.hB.finite_neg.union X.hB.finite_mark).union X.hB.finite_pos).union (NodedSurface.sigma X.Y).finite_nodalPts

/-- **There are no holomorphic vector fields which vanish at the marked points**: the components are stable with the additional points. -/
theorem holFields_condZ : holFields X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => funext fun x => ?_
  have : Nonempty X.Srf.S := ⟨x⟩
  obtain ⟨c, y⟩ := x
  let e := HolEmb.mkSigma X.Y c
  have h1 : e.pullV ξ ∈ Gamma0 (markedPieces X.B X.P c).Z := e.pullV_mem (fun y hy => hy) hξ.1
  have h2 : IsDbar (X.Y c).j (e.pullV ξ) (0 : Omega01 (X.Y c).j).val := by
    have h3 := e.isDbar_pull (X := X.Srf.conn) hξ.1.1 (A := (0 : Omega01 X.Srf.conn.j)) hξ.2
    have h4 : (e.pullΩ (0 : Omega01 X.Srf.conn.j)).val = (0 : Omega01 (X.Y c).j).val := funext fun y => e.pullΩ_eq_zero rfl
    exact (congrArg (IsDbar (X.Y c).j (e.pullV ξ)) h4).mp h3
  have h4 := MarkedSurface.dbar_injective_of_stable (isStable_markedPieces X.hB X.finite_condP X.disjoint_condP X.stable c) h1 h2
  have h5 := e.tf_tg y (ξ (e.f y))
  have h6 : tf e.g (e.f y) (ξ (e.f y)) = 0 := congrFun h4 y
  rw [h6, map_zero] at h5
  exact h5.symm

/-- The marked points are the special points and the points with constraints. -/
theorem marked_eq_union (𝒜 : Ambient J (emC X.L)) : {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = X.B.special ∪ range (X.pointCon 𝒜).pt := by
  have h1 : range (X.pointCon 𝒜).pt = X.P := (Subtype.range_coe_subtype (p := fun z => z ∈ X.K.pts)).trans X.pts_eq
  rw [h1]; exact Set.ext fun _ => mem_marked_iff

theorem pointCon_notMem (𝒜 : Ambient J (emC X.L)) (p) : (X.pointCon 𝒜).pt p ∉ X.B.special := (X.con p.1 p.2).1

theorem nonempty_srf : Nonempty X.Srf.S := (X.A.nonempty 0).elim fun x _ => ⟨x⟩

theorem pts_subset_specialPts : (endSystem δ X.hB).pts ⊆ X.B.special := fun _ hx => ((mem_pts_iff X.hB).1 hx).elim (fun h1 => BuildingData.punct_subset_special h1) Or.inr

end ChartData

/-! ## 3. The orientation at `y` -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy)

variable {𝓁 : FloorLevels (endSystem δ S.T.i.X.hB) (Fin (S.T.i.X.B.top + 1))} (hfl : 𝓁.fl = S.T.i.X.floorLev.fl) (hcyl : 𝓁.cyl = S.T.i.X.floorLev.cyl)
  {Z : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j Z V)
  {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {𝒦 : PointCon 𝓁 (Fin S.T.i.X.N) P N} {D₁ : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u} {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  (hW : (endSystem δ S.T.i.X.hB).pts ⊆ Z) (ht : 𝒦.IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (c : ConstraintCut (𝒦.conV S.𝒜 S.h D₁ (le_refl 2) 0 V) X₂)

include hfl hcyl in
/-- **The orientation of the operator of the floor at `y` for any other choice of the points with constraints, of the variations, of the anchors and of the data at the punctures.** `Z` are the special points and the new points; `P` stabilizes, that is there are no holomorphic vector fields which vanish on `Z`. -/
theorem exists_glue_points (hZ : Z = S.T.i.X.B.special ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (hol : holFields S.T.i.X.Srf.j Z = ⊥) :
    ∃ (Θ : CutKer S.c ≃L[ℝ] LinearMap.ker (cutLevel c (𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2)) : X₂ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) S.flOp (floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).op),
      (∀ x, IsRelated S.𝒜 S.h S.D₀ D₁ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x))
        (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x))) 1) ∧
      glue hΘ S.flOr = floorSurfOr S.𝒜 S.h D₁ (le_refl 2) 0 𝒱 𝒦 hW ht c (oneFloorOr S.T.i.X.B.top) S.uses S.nodup S.all :=
  have := S.T.i.X.nonempty_srf
  floorSurfOr_indep S.𝒜 S.h (le_refl 2) 0 hfl hcyl S.T.i.X.𝓕.domainVar 𝒱 pts_subset_marked hW (S.T.i.X.pointCon_isTransversal S.𝒜 S.h) ht S.c c (oneFloorOr S.T.i.X.B.top) S.uses S.nodup S.all S.T.i.X.finite_specialPts S.T.i.X.pts_subset_specialPts
    (S.T.i.X.marked_eq_union S.𝒜) hZ (S.T.i.X.pointCon_notMem S.𝒜) hP S.T.i.X.holFields_condZ hol

variable {X₁ Y₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  {p : ChartPoint a.S.A.B y} {α : ↥p.T ≃L[ℝ] X₁} {β : ↥p.K ≃L[ℝ] Y₁} {R : FredholmOp X₁ Y₁}

include hfl hcyl in
/-- **The orientation at `y` in any reading `R`, for any choice of the points at `y`**, with one real number as level: the reading of the orientation of `DET (∂̄_J̃, y)` is taken by `Θ ∘ a` and `g` to `levelOr d (+ ∂_a) o`, where `o` is the orientation of the operator of the floor with the shift, for the new points. No sign appears. -/
theorem exists_glue_real (hZ : Z = S.T.i.X.B.special ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ S.T.i.X.B.special) (hol : holFields S.T.i.X.Srf.j Z = ⊥)
    {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : Reads p hF.2 α β R) :
    ∃ (Θ : CutKer S.c ≃L[ℝ] LinearMap.ker (cutLevel c (𝓁.lev 0 (isMatched_mapBundle S.𝒜 S.h) (D₁.fields S.𝒜 S.h) (le_refl 2)) : X₂ →ₗ[ℝ] Fin (S.T.i.X.B.top + 1) → ℝ))
      (n : Orientation.Near ((S.brkA α).trans Θ) (S.brkG β) R ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).reindex (oneFloorE S.T.i.X.B.top)).op),
      (∀ x, IsRelated S.𝒜 S.h S.D₀ D₁ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x))
        (c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).incl (Θ x))) 1) ∧
      glue n (hR.ofOrx hy hsec (S.or ha hF hsec)) = levelOr ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW c).reindex (oneFloorE S.T.i.X.B.top)) lineK
        (floorOr S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 𝒱 𝒦 hW ht c (floorConstOr S.𝒜 S.h S.𝒪.hasOrbitEnds D₁ (le_refl 2) 0 (mapOr S.𝒜 S.h (le_refl 2) S.uses S.nodup S.all))) := by
  refine (S.exists_glue_points hfl hcyl 𝒱 hW ht c hZ hP hol).elim fun Θ h => h.elim fun hΘ h => ⟨Θ, ?_⟩
  have h3 := exists_glue_reindex (oneFloorE S.T.i.X.B.top) (S.near_brk (ha := ha) (hF := hF) hsec hR) hΘ (conjOr_oneFloorE S.T.i.X.B.top) (S.glue_ofOrx (ha := ha) (hF := hF) hsec hR) h.2
  exact h3.elim fun n hn => ⟨n, h.1, hn⟩

end CentreSetup

end SFT
