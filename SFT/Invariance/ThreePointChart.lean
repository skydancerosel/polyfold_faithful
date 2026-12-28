import SFT.Invariance.SmoothCurvePosition
import SFT.Invariance.SphereGeneralPos

/-!
# Charts at spheres with three special points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 12, §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5.

A sphere with three special points is stable and has no deformations of its complex structure. So a chart of the space of buildings around a map of such a sphere can be chosen without additional points, and the only parameters of the chart are the fields along the map.

* `Building.IsThreePointSphere α`: the domain of `α` is a connected sphere without nodes, and there are three punctures and marked points. The constant spheres are an example, `isThreePointSphere_constSphere`.
* **`Building.exists_threePointChart`**: a chart around `α` without additional points; it has no deformations, `Subsingleton X.𝓕.DefPar`.
* **`Building.IsThreePointSphere.isInGeneralPositionAt`**: general position, if the index number is `1` and the linearized equation for the fields has only the solution `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData Building SFT.Perturbation SFT.Perturbation.Change StrongPolyfoldBundle EndSystem.EndBundle SFT.Filler
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

/-- **A sphere with three special points**, without nodes. -/
structure IsThreePointSphere (α : Building H 3 (δ.δ 0).δ) : Prop where
  conn : ConnectedSpace α.dom.S
  nodes : α.dom.nodes = ∅
  euler : α.dom.nodalEuler univ = 2
  special : α.data.special.ncard = 3
  count : α.data.neg.ncard + α.data.mark.ncard + α.data.pos.ncard = 3

/-- There are no unstable components. -/
theorem IsThreePointSphere.not_isUnstable {α : Building H 3 (δ.δ 0).δ} (h : α.IsThreePointSphere) (x : α.dom.S) : ¬ α.data.IsUnstable x := by
  have := h.conn
  have hc : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  rintro (⟨-, h1⟩ | ⟨-, h1⟩)
  · rw [hc, inter_univ, h.special] at h1; omega
  · rw [hc, inter_univ] at h1
    have h2 := h.special
    rw [h1, ncard_empty] at h2; omega

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

set_option maxHeartbeats 1000000 in
/-- **A chart without additional points and without deformations.** -/
theorem exists_threePointChart {α : Building H 3 (δ.δ 0).δ} (h : α.IsThreePointSphere) :
    ∃ i : CRChart δ fun _ => True, Nonempty (Building.Iso α (bld i.X.hB)) ∧ i.X.P = ∅ ∧ Subsingleton i.X.𝓕.DefPar := by
  obtain ⟨X, -, ⟨e⟩, -, -, -, -, -, h1, -⟩ := Building.exists_nat_chartData_area_anchors_off (fun P => ⟨_, P.1.reps_nonempty.some_mem⟩) δ α (Set.finite_empty (α := Q)) ∅ (fun _ => ∅) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) Neck.isCutoff_stdCutoff
  have hP : X.P = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => h.not_isUnstable _ (h1 e z hz)
  obtain ⟨W, hW, h2⟩ := X.exists_nhds_crData (.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)
  obtain ⟨U, a1, a2, a3, a4, h3, -, h4⟩ := X.exists_isFull hW
  obtain ⟨D⟩ := h2 U a1 a2 a3 a4 h3
  refine ⟨⟨X.withU U a1 a2 a3 a4, h4, trivial, D⟩, ⟨e.symm⟩, hP, ?_⟩
  change Subsingleton X.𝓕.DefPar
  have k1 := finrank_defPar X.hB (by rw [hP]; exact finite_empty) (by rw [hP]; exact empty_disjoint _) X.stable X.𝓕
  have k2 : X.P.ncard = 0 := by rw [hP, ncard_empty]
  have k3 : (NodedSurface.sigma X.Y).nodes = ∅ := e.symm.φ.nodes.symm.trans ((congrArg (Sym2.map e.symm.φ.φ '' ·) h.nodes).trans (image_empty _))
  have k4 : (NodedSurface.sigma X.Y).nodalEuler univ = 2 := (nodalEuler_iso e.symm.φ isClopen_univ).symm.trans h.euler
  have n1 : X.B.neg.ncard = α.data.neg.ncard := (congrArg ncard e.symm.neg.symm).trans (ncard_image_of_injective _ e.symm.φ.φ.injective)
  have n2 : X.B.mark.ncard = α.data.mark.ncard := (congrArg ncard e.symm.mark.symm).trans (ncard_image_of_injective _ e.symm.φ.φ.injective)
  have n3 : X.B.pos.ncard = α.data.pos.ncard := (congrArg ncard e.symm.pos.symm).trans (ncard_image_of_injective _ e.symm.φ.φ.injective)
  rw [k2, n1, n2, n3, k3, k4, ncard_empty] at k1
  have k5 := h.count
  have k6 : finrank ℝ X.𝓕.DefPar = 0 := by omega
  exact finrank_zero_iff.1 k6

/-- In a chart without deformations of the complex structure the kernel is given by the equation for the fields. -/
theorem _root_.SFT.ChartData.IsKerVec.linV_eq_zero {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {w : X.Sp 0} (h : X.IsKerVec 𝒜 w) (h2 : w.2 = 0) :
    ∀ y ∉ (endSystem δ X.hB).pts, ∀ v, 𝒜.aP (glW X X.center y).2 (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w.1.2.2) y v) = 0 := fun y hy v => by
  have h1 := h y hy v
  have h3 : X.defR 𝒜 y v w.2 = 0 := (congrArg _ h2).trans (map_zero _)
  rw [h3, add_zero] at h1
  exact h1

/-- **A centre without additional points and without deformations** over an object of the groupoid. -/
theorem exists_threePointCentre {α : Building H 3 (δ.δ 0).δ} (h : α.IsThreePointSphere) (htop : α.data.top = 0) (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) :
    ∃ (i : CRChart δ fun _ => True) (_ : TrivAt R i x), Nonempty (Building.Iso α (bld i.X.hB)) ∧ i.X.IsCurveCentre ∧ Subsingleton i.X.𝓕.DefPar := by
  obtain ⟨i, ⟨f⟩, -, hS⟩ := exists_threePointChart h
  obtain ⟨T₀⟩ := ChartTriv.nonempty R x
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans hx)
  obtain ⟨t⟩ := exists_trivAt (T₀.rep T₀.mem) (e.trans f)
  refine ⟨i, t, ⟨f⟩, ⟨?_, ?_, fun m => f.isLevel_near (hl m), fun y => ?_⟩, hS⟩
  · exact f.φ.nodes.symm.trans ((congrArg (Sym2.map f.φ.φ '' ·) h.nodes).trans (image_empty _))
  · exact Nat.le_zero.1 (f.symm.top_le.trans htop.le)
  · rw [crSection_eq_zero_iff.2 (f.isHolomorphic_iff.1 hh)]; rfl

set_option maxHeartbeats 1000000 in
/-- **The criterion for spheres with three special points**: if the index number is `1` and the linearized equation for the fields along the map has only the solution `0`, then the sphere is in general position. -/
theorem IsThreePointSphere.isInGeneralPositionAt (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hn : 2 ≤ n) {α : Building H 3 (δ.δ 0).δ} (h : α.IsThreePointSphere) (htop : α.data.top = 0) (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic)
    (hd : α.HasIndexNumber hl 1) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    (hker : ∀ (X : ChartData δ) (_ : Building.Iso α (bld X.hB)) (_ : X.IsCurveCentre) (𝒜 : Ambient J (emC X.L)) (u : X.Var 0), X.IsKerVec 𝒜 (X.dVar u) → (X.dVar u).2 = 0 → ∀ y ∉ X.B.punct, X.fldV u y = 0) :
    IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x) := by
  obtain ⟨i, t, ⟨f⟩, hc, hS⟩ := exists_threePointCentre h htop hl hh hx
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC i.X.L)
  refine isInGeneralPositionAt_of_rigid hR hn hl hh hd hx t hc 𝒜 fun β hβ => ?_
  have h2 : (t.coord β).2 = 0 := Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := t.exists_dVar_eq hc.top (center_smooth_of_isLevel hc.level) β
  refine ⟨fun y hy => ?_, h2⟩
  rw [← hu] at hβ h2
  exact (congrArg (fun w : i.X.Sp 0 => fldA i.X.𝓕.𝔅 i.X.L i.X.v₀ w.1.2.2 y) hu).symm.trans (hker i.X f hc 𝒜 u hβ h2 y hy)

/-- The constant spheres with three marked points are of this kind. -/
theorem isThreePointSphere_constSphere (q₀ : Q) {P : Set S2} (hP : P.ncard = 3) : (constSphere (H := H) q₀ hP (δ.δ 0).δ).IsThreePointSphere := by
  have hm : (constSphere (H := H) q₀ hP (δ.δ 0).δ).data.mark.ncard = 3 := (ncard_image_of_injective _ fun a b h => congrArg (fun z : (spheres Unit).S => z.2) h).trans hP
  have h1 : (constSphere (H := H) q₀ hP (δ.δ 0).δ).data.neg = ∅ := rfl
  have h2 : (constSphere (H := H) q₀ hP (δ.δ 0).δ).data.pos = ∅ := rfl
  have h3 : (constSphere (H := H) q₀ hP (δ.δ 0).δ).dom.nodes = ∅ := nodes_spheres
  refine ⟨inferInstanceAs (ConnectedSpace (spheres Unit).S), h3, nodalEuler_sphere, ?_, by rw [h1, h2, hm, ncard_empty]⟩
  have h4 : (constSphere (H := H) q₀ hP (δ.δ 0).δ).dom.nodalPts = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨p, hp, -⟩ := hz
    rw [h3] at hp; exact hp
  rw [BuildingData.special, h1, h2, h4, empty_union, union_empty, union_empty, hm]

end Building

end SFT
