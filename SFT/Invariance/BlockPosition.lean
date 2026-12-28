import SFT.Invariance.BlockPositionGerm
import SFT.Invariance.BlockFunctor
import SFT.Invariance.SphereSolutions
import SFT.Perturbation.PlainNear

/-!
# General position for the products over the components

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 14, 15 and 18.

* `HasSpherePairs δ`: every chart which is adapted to the marked sphere has a partner at the building with another constant map on the marked sphere, with maps of the parameters and of the forms.
* `HasProductSupports R`: the branches of a product over the components are locally unions of branches of the factors.
* `exists_eq_zero_of_sphereFree`: if a multisection does not depend on the map on the marked sphere, then every value of an operator which vanishes on the marked sphere is the value at a vector whose field is `0` there.
* `isReducedOntoAtPt_of_sphere`: general position if the marked sphere is the only component.
* **`isReducedOntoAtPt_of_product`**: general position at a solution of a product over the components. The linearization is block diagonal up to the values on the marked sphere, the blocks are onto, and the values on the marked sphere are corrected by a field on the sphere. Isomorphic components are allowed.
* **`generalPos_blockΛ`**: general position for the product `Λ` on an open set whose buildings have their parts in the sets of the earlier keys.

`HasSpherePairs` and `HasProductSupports` are hypotheses of these theorems.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData RetractBundle Building Polyfold.SBLocalization StrongPolyfoldBundle
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

variable (δ) in
/-- **Partners of the charts for the replacement of the marked sphere.** For every chart `X` with one floor which is adapted to the marked sphere `C`, with constant areas of the parts near the centre, there are a point `q`, a chart `X'` at the building with the constant map `q` on `C`, and maps of the parameters and of the forms from `X` to `X'` such that
`Λ ∘ r_q` is carried to `Λ` for all `Λ`; the map of the parameters does not depend on the map on `C`, to first order at constant maps. -/
def HasSpherePairs : Prop :=
  ∀ (i : CRChart δ fun _ => True) (j : Fin (i.X.B.top + 1)) (hX : i.X.IsSphereChart j), i.X.AreaNear → i.X.B.top = 0 → (∀ m, (bld i.X.hB).IsLevel δ m) →
    ∃ (q : Q) (i' : CRChart δ fun _ => True) (P : ChartPair i i' i.X.sph), Nonempty (Building.Iso ((bld i.X.hB).setSphere hX.marked q) (bld i'.X.hB)) ∧ (∀ Λ : FormSpace δ → ℚ≥0, P.Carries (viaSphere q Λ) Λ) ∧
      ∀ (r : ℝ) (q₀ : Q), (∀ y ∈ i.X.sph, i.X.B.a y = r) → (∀ y ∈ i.X.sph, i.X.B.u y = q₀) → ∀ {U : Set (i.X.Var 0)}, IsOpen U → (0 : i.X.Var 0) ∈ U → U ⊆ i.X.varDom →
        ∀ η : E, scDeriv (E := i.X.Var) (F := i'.X.Sp) U (fun u => P.m (i.X.var u)) 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ η)) = 0

/-- The building with a constant map on the marked sphere has the levels of the building. -/
theorem Building.isLevel_setSphere {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (q : Q) {m : ℕ} (hl : α.IsLevel δ m) : (α.setSphere h q).IsLevel δ m :=
  BuildingData.isBuilding_constOn hl (by omega) (fun o => ((δ.δ m).pos o).le) h.isClopen_sphereSet (fun _ => h.notMem_punct) (fun _ => h.notMem_nodalPts) fun _ => h.not_unstable

/-- There are objects over the centres of the charts. -/
theorem exists_trivAt_center (i : CRChart δ fun _ => True) (hl : ∀ m, (bld i.X.hB).IsLevel δ m) : ∃ x : R.S.A.X.PObj.Level 1, Nonempty (TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) ∧ R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (bld i.X.hB) := by
  obtain ⟨y, hy⟩ := exists_obj (a := R) (bld i.X.hB)
  obtain ⟨t⟩ := exists_trivAt hy (Building.Iso.refl _)
  refine ⟨⟨y, mem_iInter.1 (t.mem_smoothSet hl) 1⟩, ⟨t⟩, (buildingClass_bld t.toTriv t.toTriv.mem).symm.trans ?_⟩
  have key : ∀ p : i.X.O, p = ⟨i.X.center, i.X.center_mem⟩ → buildingClass δ (i.X.glued p.1 p.2) = buildingClass δ (bld i.X.hB) := by
    rintro _ rfl
    obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
    exact (buildingClass_eq.2 ⟨Φ⟩).symm
  exact key _ (congrArg ULift.down t.center)

/-- **If a multisection does not depend on the map on the marked sphere**, a pair of charts for the replacement carries it to itself. -/
theorem ChartPair.carries_of_sphereFree {D : ClassData δ} (hD : D.SphereFree) (hUp : IsOpen D.Up) {i i' : CRChart δ fun _ => True} {q : Q} {P : ChartPair i i' i.X.sph} (hP : P.Carries (viaSphere q D.Λ) D.Λ) (hα : buildingClass δ (bld i.X.hB) ∈ D.Up) : P.Carries D.Λ D.Λ := by
  filter_upwards [hP, i.full.eventually_class_mem hUp hα] with p h1 h2 hp hd ξ hξ h3
  refine h1 hp hd ξ hξ ?_
  have h4 : formBase (formClass (i.X.glued p hp) (i.D.formOf ⟨p, hp⟩ ξ hξ)) ∈ D.Up := h2 hp
  exact h3.trans_eq (hD.value _ h4 q).symm

set_option maxHeartbeats 1000000 in
/-- **The correction on the marked sphere** for a multisection which does not depend on the map on the marked sphere. -/
theorem exists_eq_zero_of_sphereFree (hpairs : HasSpherePairs δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.E.IsScFredholmSectionFunctor R.F) {D : ClassData δ} (hD : D.SphereFree) (hUp : IsOpen D.Up)
    (hover : (sphereClass R).IsOver (R.over D.Up) (pullΛ R D.Λ)) {i : CRChart δ fun _ => True} {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) (hA : i.X.AreaNear) {x : R.S.A.X.PObj.Level 1} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x))
    (ht : i.X.B.top = 0) (hl : ∀ m, (bld i.X.hB).IsLevel δ m) (hα : buildingClass δ (bld i.X.hB) ∈ D.Up) (hcr : SphereZero (bld i.X.hB).cr) :
    ∀ L ∈ (linearization R.F (pullΛ R D.Λ) x).support, ∀ τ : R.S.A.X.PObj.tangentFiber x, (∀ y ∈ i.X.sph, evF 0 y (show i.X.Fm 0 from t.toTriv.vec (L τ).1) = 0) →
      ∃ τ' : R.S.A.X.PObj.tangentFiber x, L τ' = L τ ∧ ∀ y ∈ i.X.sph, (endSystem δ i.X.hB).ev (ℝ × RN i.X.N) (Nat.le_succ 2) 0 y (ZSp.rest (t.coord τ').1.2.2) = 0 := by
  obtain ⟨q, i', P, ⟨f⟩, hP, hPm⟩ := hpairs i j hX hA ht hl
  obtain ⟨r, q₀, ha, hu⟩ := hX.marked.exists_const hcr
  have hl' : ∀ m, (bld i'.X.hB).IsLevel δ m := fun m => f.isLevel_near (Building.isLevel_setSphere hX.marked q (hl m))
  obtain ⟨x', ⟨t'⟩, hx'⟩ := exists_trivAt_center (R := R) i' hl'
  have h1 : R.g (R.S.A.X.PObj.levelVal 1 x') ∈ D.Up := by
    rw [hx', ← buildingClass_eq.2 ⟨f⟩, ← setSphereClass_buildingClass hX.marked]
    exact (hD.mem_iff _ (mem_markedSet.2 hX.marked) q).2 hα
  have hd : Nonempty (LocalLinData R.S.A (pullΛ R D.Λ) x') := nonempty_localLinData_of_hasRepNear ((sphereClass R).hasRepNear (hover.2 _ h1))
  obtain ⟨𝒜⟩ : Nonempty (Ambient J (SFT.Filler.emC i.X.L)) := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC i.X.L)
  have hcr0 : ∀ y ∈ i.X.sph, (bld i.X.hB).crSection δ y = 0 := fun y hy => by
    obtain ⟨z, hz, hy⟩ := hy
    exact sphereZero_iff.1 hcr z hz y hy
  exact exists_eq_zero_on_sphere hX P t t' 𝒜 hR hf (P.carries_of_sphereFree hD hUp (hP D.Λ) hα) hd ht hl ha hu hcr0 (hPm r q₀ ha hu)

variable (R) in
/-- **The local sections of a product over the components**: if `Λ` is the product over the components near the building of the chart, then its branches are locally unions of branches of the factors. The parts are `Y_k ⊔ C`, one component `Y_k` with the marked sphere `C`. -/
def HasProductSupports : Prop :=
  ∀ {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} [Finite 𝒦] (F : UnionSetup R x 𝒦) {j : Fin (F.X.B.top + 1)}, F.X.IsSphereChart j → F.X.AreaNear → ∀ {U : Set (F.X.Var 0)} (G : F.GermDom U)
    (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsec : IsSection R.S.A.P R.F)
    {𝒟 : Position × BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} (b : 𝒦 → BClass H), (∀ k, (bld (F.hC k)).cls = b k) →
    ∀ c : 𝒦 → F.X.I, (∀ k, ∀ z ∈ F.X.sph, z.1 ≠ c k) → (∀ k, range (F.e k) = {z | z.1 = c k} ∪ F.X.sph) →
    (∀ᶠ u in 𝓝 (0 : F.X.Var 0), u ∈ U → ∀ (h : (F.T.bld ((F.germ G).pt u)).IsMarked) (ht : (F.T.bld ((F.germ G).pt u)).data.top = 0), IsBlockProductFor 𝒟 Λ h ht) →
    (UnionSetup.partGerm G hR hsec).Supports (pullΛ R Λ) fun k => pullΛ R (𝒟 (.block, b k)).Λ

/-- An operator which is onto on the reduced tangent space is onto. -/
theorem surjective_of_isReducedOntoAtPt {Λ : R.S.A.W → ℚ≥0} {x : R.S.A.X.PObj.Level 1} (h : IsReducedOntoAtPt R.F Λ x) : ∀ L ∈ (linearization R.F Λ x).support, Surjective L := fun L hL w => by
  obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨b, hb⟩ := h L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT w
  exact ⟨b.1, hb⟩

/-- If the marked sphere is the only component, then a vector whose form is `0` on the marked sphere is `0`. -/
theorem eq_zero_of_mem_sphereFib {y : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hα : R.g y = buildingClass δ α) (h : α.IsMarked) (h1 : ∀ i, i = sphereIdx h) {w : R.S.A.P ⁻¹' {y}} (hw : w ∈ sphereFib R y) : w = 0 := by
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  obtain ⟨f⟩ := buildingClass_eq.1 (hα.symm.trans (buildingClass_bld T T.mem).symm)
  have h3 : (T.bld y).IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have h4 : ∀ z : (T.bld y).dom.S, (T.bld y).dom.pieceOf z = sphereIdx h3 := fun z => by
    obtain ⟨z, rfl⟩ := f.φ.surjective z
    exact (pieceOf_iso_eq_sphereIdx h h3 f z).2 (h1 _)
  have h5 := (sphereZero_iff_connSet h3).1 ((mem_sphereVec_iff T.mem w).1 hw h3)
  have h6 : T.form y w = 0 := Subtype.ext (funext fun z => h5 z (h4 z))
  exact T.form_injective T.mem (h6.trans (map_zero _).symm)

/-- **General position if the marked sphere is the only component.** -/
theorem isReducedOntoAtPt_of_sphere (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {Λ : R.S.A.W → ℚ≥0} {x : R.S.A.X.PObj.Level 1} (hxb : R.S.A.X.PObj.levelVal 1 x ∉ R.S.A.X.PObj.boundary)
    (hΛ : SphereNear R Λ (R.S.A.X.PObj.levelVal 1 x)) (hpos : 0 < Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h : α.IsMarked) (h1 : ∀ i, i = sphereIdx h) : IsReducedOntoAtPt R.F Λ x := by
  intro L hL φ hφ hx m W T hT w
  obtain ⟨u, hu, h2⟩ := exists_sub_mem_sphereFib hn hR hxb hΛ hpos L hL φ hφ hx m W T hT w
  exact ⟨⟨u, hu⟩, (sub_eq_zero.1 (eq_zero_of_mem_sphereFib hα h h1 h2)).symm⟩

section Parts

local instance pieceIdxFintypePosition (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

variable {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0)

/-- Where the product is positive at the Cauchy–Riemann form, the parts are solutions. -/
theorem parts_of_pos {𝒟 : Position × BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} (hΛ : IsBlockProductFor 𝒟 Λ h ht) (hpos : 0 < Λ (formClass α α.cr)) :
    SphereZero α.cr ∧ ∀ i, i ≠ sphereIdx h → 0 < (𝒟 (.block, (comp h ht i).cls)).Λ (formClass (comp h ht i) (comp h ht i).cr) := by
  classical
  rw [hΛ] at hpos
  by_cases hz : SphereZero α.cr
  · rw [if_pos hz, CanonicallyOrderedAdd.prod_pos] at hpos
    exact ⟨hz, fun i hi => by rw [← resPart_cr (isPart_withSphere h ht i)]; exact hpos ⟨i, hi⟩ (Finset.mem_univ _)⟩
  · rw [if_neg hz] at hpos
    exact absurd hpos (lt_irrefl _)

/-- The Cauchy–Riemann form of a part is `0` on the marked sphere. -/
theorem sphereZero_comp_cr (hz : SphereZero α.cr) (i : α.dom.PieceIdx) : SphereZero (comp h ht i).cr := by
  rw [← resPart_cr (isPart_withSphere h ht i)]
  exact (sphereZero_resPart (isPart_withSphere h ht i) ((mark_subset_sphereIdx h).trans subset_union_right) _).2 hz

theorem sphereZero_cr_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (hz : SphereZero β.cr) : SphereZero α.cr :=
  (sphereZero_iso_iff f).1 (by rw [actCLE_cr f]; exact hz)

theorem mem_connSet_sphereIdx (y : α.dom.S) : α.dom.pieceOf y = sphereIdx h ↔ y ∈ α.sphereSet := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  rw [h.sphereSet_eq hx, ← connSet_sphereIdx h hx]; rfl

end Parts

set_option maxHeartbeats 1000000 in
/-- **General position for the products over the components**: at a solution of the product `Λ` whose parts lie in the sets of their keys. -/
theorem isReducedOntoAtPt_of_product (hpairs : HasSpherePairs δ) (hsupp : HasProductSupports R) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {𝒟 : Position × BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} {x : R.S.A.X.PObj.Level 1}
    {W : Set (BldSpace δ)} (hW : IsOpen W) (hxW : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ W) (hprod : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ h ht)
    (hΛ : SphereNear R (pullΛ R Λ) (R.S.A.X.PObj.levelVal 1 x)) (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h : α.IsMarked) (ht : α.data.top = 0)
    (hD : ∀ i, i ≠ sphereIdx h → (𝒟 (.block, (comp h ht i).cls)).SphereFree ∧ IsOpen (𝒟 (.block, (comp h ht i).cls)).Up ∧ (sphereClass R).IsOver (R.over (𝒟 (.block, (comp h ht i).cls)).Up) (pullΛ R (𝒟 (.block, (comp h ht i).cls)).Λ) ∧
      buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up ∧ ∀ x, R.g x ∈ (𝒟 (.block, (comp h ht i).cls)).U → 0 < pullΛ R (𝒟 (.block, (comp h ht i).cls)).Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R (𝒟 (.block, (comp h ht i).cls)).Λ) x) :
    IsReducedOntoAtPt R.F (pullΛ R Λ) x := by
  obtain ⟨hf, -⟩ := isTameFredholm_rep hn hR
  have hsec : IsSection R.S.A.P R.F := hf.1.1.1
  obtain ⟨hz, hparts⟩ := parts_of_pos h ht (hprod α h ht (hα ▸ hxW)) (by rw [← pullΛ_section hR hsec Λ hα]; exact hpos)
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f₀⟩ := buildingClass_eq.1 (hα.symm.trans (buildingClass_bld T T.mem).symm)
  by_cases hne : ∀ i, i = sphereIdx h
  · refine isReducedOntoAtPt_of_sphere hn hR (fun h1 => ?_) hΛ hpos hα h hne
    have h2 := (mem_boundary_iff R).1 h1
    rw [hα, floors_buildingClass, ht] at h2
    omega
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let 𝒦 : Type := {i : α.dom.PieceIdx // i ≠ sphereIdx h}
  have hcov : ∀ z, ∃ k : 𝒦, z ∈ withSphere h k.1 := fun z => by
    by_cases h1 : α.dom.pieceOf z = sphereIdx h
    · exact ⟨⟨i₀, hi₀⟩, Or.inr h1⟩
    · exact ⟨⟨_, h1⟩, Or.inl rfl⟩
  obtain ⟨F, g, hg, hA, hAb, hX, hXb⟩ := exists_sphereUnionSetup hxs T T.mem f₀ ht h (fun k : 𝒦 => isPart_withSphere h ht k.1) hcov fun k => (mark_subset_sphereIdx h).trans subset_union_right
  choose gk hgk using hg
  -- the parts in the surface of the chart
  have hr : ∀ k z, z ∈ range (F.e k) ↔ α.dom.pieceOf (g.φ.φ z) = k.1 ∨ z ∈ F.X.sph := fun k z => by
    have h2 : z ∈ F.X.sph ↔ α.dom.pieceOf (g.φ.φ z) = sphereIdx h := (mem_sphereSet_iso g).symm.trans (mem_connSet_sphereIdx h _).symm
    rw [h2]
    constructor
    · rintro ⟨y, rfl⟩
      exact (range_compIncl h ht k.1).subset ⟨(gk k).φ.φ y, hgk k y⟩
    · intro h1
      obtain ⟨y, hy⟩ := (range_compIncl h ht k.1).superset h1
      obtain ⟨y, rfl⟩ := (gk k).φ.surjective y
      exact ⟨y, g.φ.injective ((hgk k y).symm.trans hy)⟩
  have hc : ∀ k : 𝒦, ∃ c : F.X.I, ∀ z : F.X.Srf.S, z.1 = c ↔ α.dom.pieceOf (g.φ.φ z) = k.1 := fun k => by
    obtain ⟨y, hy⟩ := α.exists_pieceOf k.1
    obtain ⟨y, rfl⟩ := g.φ.surjective y
    exact ⟨y.1, fun z => (NodedSurface.pieceOf_sigma z y).symm.trans ((pieceOf_iso g.φ z y).symm.trans (iff_of_eq (congrArg (_ = ·) hy)))⟩
  choose c hc using hc
  have hsph : ∀ k : 𝒦, ∀ z ∈ F.X.sph, z.1 ≠ c k := fun k z hz' h1 => k.2 (((hc k z).1 h1).symm.trans ((mem_connSet_sphereIdx h _).2 ((mem_sphereSet_iso g).2 hz')))
  have hrange : ∀ k, range (F.e k) = {z | z.1 = c k} ∪ F.X.sph := fun k => Set.ext fun z => (hr k z).trans (or_congr (hc k z).symm Iff.rfl)
  have hinter : ∀ k k', k ≠ k' → range (F.e k) ∩ range (F.e k') ⊆ F.X.sph := fun k k' hk z hz' => by
    rcases (hr k z).1 hz'.1 with h1 | h1
    · exact ((hr k' z).1 hz'.2).resolve_left fun h2 => hk (Subtype.ext (h1.symm.trans h2))
    · exact h1
  have hm : ∀ k, (bld (F.hC k)).IsMarked := fun k => (hXb k 0).marked
  have hxb : ∀ k, R.g (R.S.A.X.PObj.levelVal 1 (F.xb k)) = buildingClass δ (comp h ht k.1) := fun k => by
    obtain ⟨φ⟩ := F.nonempty_isoCenterb k
    rw [← buildingClass_bld (F.Tb k) (F.Tb k).mem]
    exact buildingClass_eq.2 ⟨φ.symm.trans (gk k)⟩
  have hb : ∀ k, (bld (F.hC k)).cls = (comp h ht k.1).cls := fun k => (cls_eq_of_iso (gk k)).symm
  obtain ⟨U, G, -⟩ := F.exists_germDom univ_mem
  have hS := hsupp F (hX 0) hA G hR hsec (𝒟 := 𝒟) (Λ := Λ) (fun k : 𝒦 => (comp h ht k.1).cls) hb c hsph hrange (by
    have h1 : buildingClass δ (bld F.X.hB) ∈ W := by rw [show buildingClass δ (bld F.X.hB) = buildingClass δ α from buildingClass_eq.2 ⟨g⟩, ← hα]; exact hxW
    filter_upwards [F.tendsto_var.eventually (F.full.eventually_class_mem hW h1)] with u h2 hu h' ht'
    refine hprod _ h' ht' ?_
    have h3 : ∀ p : F.X.O, p.1 = F.X.var u → buildingClass δ (F.X.glued p.1 p.2) ∈ W := by
      rintro ⟨p, hp⟩ rfl; exact h2 hp
    exact h3 _ (UnionSetup.pt_pt G hu))
  refine F.isReducedOntoAtPt_of_parts G hn hR hf hX hm hinter hΛ hpos hS (fun k => ?_) (fun k => ?_) fun k => ?_
  · exact nonempty_localLinData_of_hasRepNear ((sphereClass R).hasRepNear ((hD k.1 k.2).2.2.1.2 (R.S.A.X.PObj.levelVal 1 (F.xb k)) (by change R.g (R.S.A.X.PObj.levelVal 1 (F.xb k)) ∈ (𝒟 (.block, (comp h ht k.1).cls)).Up; rw [hxb k]; exact (hD k.1 k.2).2.2.2.1)))
  · refine surjective_of_isReducedOntoAtPt ?_
    obtain ⟨d1, -, -, d4, d5⟩ := hD k.1 k.2
    have h1 : (buildingClass δ (comp h ht k.1), (1 : ℝ)) ∈ (𝒟 (.block, (comp h ht k.1).cls)).sols := d1.sols (ClassData.mem_sols.2 ⟨d4, ⟨zero_le_one, le_rfl⟩, _, hparts k.1 k.2, (one_smul ℝ _).symm⟩)
    obtain ⟨_, h2⟩ := d5 (R.S.A.X.PObj.levelVal 1 (F.xb k)) (by rw [hxb k]; exact (ClassData.mem_sols.1 h1).1) (by rw [pullΛ_section hR hsec _ (hxb k)]; exact hparts k.1 k.2)
    exact h2
  · obtain ⟨d1, d2, d3, d4, -⟩ := hD k.1 k.2
    have hl : ∀ m, (bld (F.hC k)).IsLevel δ m := fun m => (gk k).isLevel ((isPart_withSphere h ht k.1).isBuilding (f₀.isLevel (T.isLevel_of_smooth T.mem hxs m)) (by omega) (δ.δ m).pos)
    exact exists_eq_zero_of_sphereFree hpairs hR hf d1 d2 d3 (hXb k 0) (hAb k) (F.tb k) (F.𝔮 k).top hl (by rw [show buildingClass δ (bld (F.Xb k).hB) = buildingClass δ (comp h ht k.1) from buildingClass_eq.2 ⟨gk k⟩]; exact d4) (sphereZero_cr_iso (gk k) (sphereZero_comp_cr h ht hz k.1))

attribute [local instance] markedDataKeys

/-- The keys of the parts are not empty and earlier, if the parts lie in the larger sets of their keys and there is not exactly one component besides the sphere. -/
theorem lt_of_mem_Up (hc : ModuliCompact δ) {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hb : Multiset.card b.1.1 ≠ 2) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0)
    (hα : α.cls = b) (hU : ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up) {i : α.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    ¬ Position.Empty δ .block (comp h ht i).cls ∧ DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) := by
  have h1 : ∀ i, i ≠ sphereIdx h → ¬ Position.Empty δ .block (comp h ht i).cls := fun i hi h2 => by
    have h3 := hU i hi
    have h4 : 𝒟 (.block, (comp h ht i).cls) = ClassData.empty := h𝒟.1 (.block, _) h2
    rw [h4] at h3
    exact h3
  refine ⟨h1 i hi, ?_⟩
  obtain ⟨j, hj, hij⟩ : ∃ j, j ≠ sphereIdx h ∧ i ≠ j := by
    by_contra h2
    push Not at h2
    refine hb ?_
    rw [← hα]
    have h3 : Multiset.card α.cls.1.1 = Nat.card α.dom.PieceIdx := by rw [← card_type_eq]; rfl
    rw [h3, Nat.card_eq_two_iff]
    exact ⟨i, sphereIdx h, hi, eq_univ_of_forall fun j => (Classical.em (j = sphereIdx h)).symm.imp (fun h4 => (h2 j h4).symm) id⟩
  subst hα
  exact comp_key_lt hc h ht h1 hi hj hij

/-- **General position for the products over the components** (Eliashberg–Givental–Hofer, 2.3 and 2.4), for a key whose earlier keys satisfy the conditions. -/
theorem generalPos_blockΛ (hpairs : HasSpherePairs δ) (hsupp : HasProductSupports R) (hn : 2 ≤ n) (hc : ModuliCompact δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {𝒟 : Position × BClass H → ClassData δ} {b : BClass H}
    (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2)
    {W : Set (BldSpace δ)} (hW : IsOpen W) (hWm : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ W → ∃ (h : α.IsMarked) (ht : α.data.top = 0), α.cls = b ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up)
    {Λ : FormSpace δ → ℚ≥0} (hover : (sphereClass R).IsOver (R.over W) (pullΛ R Λ)) (hprod : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ W → IsBlockProductFor 𝒟 Λ h ht) :
    ∀ x, R.g x ∈ W → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x := by
  intro y hy hpos
  obtain ⟨α, hα⟩ := exists_buildingClass (R.g y)
  obtain ⟨h, ht, h1, h2⟩ := hWm α (hα ▸ hy)
  obtain ⟨hf, -⟩ := isTameFredholm_rep hn hR
  have h3 := hover.2 y hy
  have hs : y ∈ R.S.A.X.PObj.smoothSet := mem_smoothSet_of_mem_scaledSol hf.2 (Θ := {1}) ((sphereClass R).hasRepNear h3) ((mem_scaledSol_one hf.1.1.1).2 hpos)
  obtain ⟨x, rfl⟩ : ∃ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x = y := ⟨⟨y, mem_iInter.1 hs 1⟩, rfl⟩
  refine ⟨x.2, isReducedOntoAtPt_of_product hpairs hsupp hn hR hW hy hprod h3.2 hpos hs hα.symm h ht fun i hi => ?_⟩
  obtain ⟨h4, h5⟩ := lt_of_mem_Up hc h𝒟 hb h ht h1 h2 hi
  have h6 := h𝒟.2 _ h4 h5
  have h7 := hinv _ h4 h5
  exact ⟨h7.free, h6.isOpen_Up, h7.isOver, h2 i hi, h6.generalPos⟩

end SFT
