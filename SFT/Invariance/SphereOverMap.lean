import SFT.Invariance.BlockCharts
import SFT.Invariance.SphereReplace
import SFT.Invariance.SphereClass

/-!
# The pull-back of a multisection along the replacement of the marked sphere, in a pair of charts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 13.2, 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), Definition 13.2.1.

Let `r_q` replace the map on the marked sphere by the constant map `q`. Let `X` be a chart at `α` and `X'` a chart at `r_q(α)`, and let `m` be a map of the parameters for which `X'(m(p))` is `r_q(X(p))`, on a common surface. If `Λ` has near `r_q(α)` the local sections `s_i`, with forms which vanish on the marked sphere, then `Λ ∘ r_q` has near `α` the local sections `p ↦ A(s_i(m(p)))`, where `A` identifies the forms.

* `agreesAlong_setSphere`: buildings which agree off a set `S` disjoint from the marked sphere agree off `S` after the replacement.
* `SphereMap q i i'`: a map `m` with these properties between two charts.
* **`SphereMap.ebClass_mem`**: `Λ ∘ r_q` is end-blind at `α` if `Λ` belongs to the class of `r_q(α)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Buildings which agree off a set -/

section Agrees

variable {α β : Building H 3 (δ.δ 0).δ} {e : α.dom.Iso β.dom}

theorem mem_sphereSet_dom (hm : ∀ x, e.φ x ∈ β.data.sphereMark ↔ x ∈ α.data.sphereMark) {y : α.dom.S} : e.φ y ∈ β.sphereSet ↔ y ∈ α.sphereSet := by
  have h1 : ∀ x y : α.dom.S, e.φ y ∈ connectedComponent (e.φ x) ↔ y ∈ connectedComponent x := fun x y => by
    rw [← preimage_connectedComponent e x]; rfl
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨x, rfl⟩ := e.φ.surjective x
    exact ⟨x, (hm x).1 hx, (h1 x y).1 hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨e.φ x, (hm x).2 hx, (h1 x y).2 hy⟩

theorem sphereCentres_dom (hm : ∀ x, e.φ x ∈ β.data.sphereMark ↔ x ∈ α.data.sphereMark) (h : α.IsMarked) (h' : β.IsMarked) : e.φ '' α.sphereCentres h = β.sphereCentres h' := by
  rw [coe_sphereCentres, coe_sphereCentres, NodedSurface.centres_iso]
  congr 1
  ext y
  obtain ⟨y, rfl⟩ := e.φ.surjective y
  exact ⟨fun ⟨z, hz, h1⟩ => (hm y).2 (e.φ.injective h1 ▸ hz), fun h1 => ⟨y, (hm y).1 h1, rfl⟩⟩

/-- **The marked points of the sphere of buildings which agree off a set `S`** which does not meet the sphere. -/
theorem sphereMark_dom {S : Set α.dom.S} (h : α.IsMarked) (h' : β.IsMarked) (hS : ∀ y ∈ α.sphereSet, y ∉ S) (he : BuildingData.AgreesAlong e α.data β.data S) (x : α.dom.S) : e.φ x ∈ β.data.sphereMark ↔ x ∈ α.data.sphereMark := by
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hl' : LocallyConnectedSpace β.dom.S := ChartedSpace.locallyConnectedSpace E2 β.dom.S
  have hi : Injective e.φ := e.φ.injective
  have hn : ∀ (A : Set α.dom.S) (A' : Set β.dom.S), (∀ y, e.φ y ∈ A' ↔ y ∈ A) → ∀ W : Set β.dom.S, (A' ∩ W).ncard = (A ∩ e.φ ⁻¹' W).ncard := fun A A' hA W => by
    rw [← ncard_image_of_injective _ hi]
    refine congrArg ncard (Set.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := e.φ.surjective y
    exact (and_congr_left fun _ => hA y).trans (hi.mem_set_image (s := A ∩ e.φ ⁻¹' W)).symm
  have key : ∀ x ∈ α.data.sphereMark, e.φ x ∈ β.data.sphereMark := fun x hx => by
    have hW : IsClopen (connectedComponent (e.φ x)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hp : e.φ ⁻¹' connectedComponent (e.φ x) = connectedComponent x := preimage_connectedComponent e x
    have hu : ∀ y ∈ connectedComponent x, pullOm H.om α.data.u y = pullOm H.om (fun y => β.data.u (e.φ y)) y := fun y hy => pullOm_congr (by
      filter_upwards [isOpen_connectedComponent.mem_nhds hy] with z hz using (he.comm_u z (h.notMem_punct ⟨x, hx, hz⟩) (hS z ⟨x, hx, hz⟩)).symm)
    refine ⟨(he.mark x).2 hx.1, Eq.trans ?_ hx.2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine (surfaceIntegral_clopen_iso e (β.isBuilding.integrable le_rfl (δ.δ 0).pos) ((β.isBuilding.pull e le_rfl (δ.δ 0).pos).integrable le_rfl (δ.δ 0).pos) hW).symm.trans (congrArg α.dom.surfaceIntegral (funext fun y => ?_))
      rw [hp]
      by_cases hy : y ∈ connectedComponent x
      · exact (indicator_of_mem hy _).trans ((hu y hy).symm.trans (indicator_of_mem hy _).symm)
      · exact (indicator_of_notMem hy _).trans (indicator_of_notMem hy _).symm
    · change β.dom.nodalEuler _ - _ = α.dom.nodalEuler _ - _
      rw [← nodalEuler_iso e hW, hn (α.data.neg ∪ α.data.pos) (β.data.neg ∪ β.data.pos) (fun y => or_congr (he.neg y) (he.pos y)), hp]
    · change (β.data.mark ∩ _).ncard = (α.data.mark ∩ _).ncard
      rw [hn _ _ he.mark, hp]
  refine ⟨fun hx => ?_, key x⟩
  have h1 : e.φ '' α.data.sphereMark = β.data.sphereMark := Set.eq_of_subset_of_ncard_le (image_subset_iff.2 key) (by rw [ncard_image_of_injective _ hi, h.marks, h'.marks]) (Set.finite_of_ncard_ne_zero (by rw [h'.marks]; norm_num))
  exact (hi.mem_set_image).1 (h1.superset hx)

/-- **Buildings which agree off `S` agree off `S` after the replacement of the marked sphere**, if `S` does not meet the sphere. -/
theorem agreesAlong_setSphere {S : Set α.dom.S} (h : α.IsMarked) (h' : β.IsMarked) (hS : ∀ y ∈ α.sphereSet, y ∉ S) (he : BuildingData.AgreesAlong e α.data β.data S) (q : Q) :
    BuildingData.AgreesAlong e (α.setSphere h q).data (β.setSphere h' q).data S where
  neg := he.neg
  mark := he.mark
  pos := he.pos
  floor := he.floor
  orbit := he.orbit
  angle := he.angle
  comm_u x hx hxS := by
    by_cases hy : x ∈ α.sphereSet
    · exact (setSphere_u_mem h' ((mem_sphereSet_dom (sphereMark_dom h h' hS he)).2 hy)).trans (setSphere_u_mem h hy).symm
    · exact (setSphere_u_notMem h' fun h1 => hy ((mem_sphereSet_dom (sphereMark_dom h h' hS he)).1 h1)).trans ((he.comm_u x hx hxS).trans (setSphere_u_notMem h hy).symm)
  comm_a := by
    classical
    obtain ⟨c, hc⟩ := he.comm_a
    refine ⟨c, fun x hx hxS => ?_⟩
    by_cases hy : x ∈ α.sphereSet
    · refine (setSphere_a_mem h' ((mem_sphereSet_dom (sphereMark_dom h h' hS he)).2 hy)).trans (Eq.trans ?_ (congrArg (· + c (α.data.floor x)) (setSphere_a_mem h hy).symm))
      have h1 : β.sphereCentres h' = (α.sphereCentres h).image e.φ := Finset.coe_injective (by rw [Finset.coe_image]; exact (sphereCentres_dom (sphereMark_dom h h' hS he) h h').symm)
      have h2 : ((α.sphereCentres h).card : ℝ) ≠ 0 := by rw [card_sphereCentres h]; norm_num
      have hi : Injective e.φ := e.φ.injective
      have h3 : ∑ z ∈ α.sphereCentres h, β.data.a (e.φ z) = ∑ z ∈ α.sphereCentres h, (α.data.a z + c (α.data.floor x)) :=
        Finset.sum_congr rfl fun z hz => (hc z (h.notMem_punct (mem_sphereSet_of_centre h hz)) (hS z (mem_sphereSet_of_centre h hz))).trans (by rw [h.floor_const (mem_sphereSet_of_centre h hz) hy])
      rw [sphereLevel, sphereLevel, h1, Finset.card_image_of_injective _ hi, Finset.sum_image fun x _ y _ h => hi h, h3, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    · exact (setSphere_a_notMem h' fun h1 => hy ((mem_sphereSet_dom (sphereMark_dom h h' hS he)).1 h1)).trans ((hc x hx hxS).trans (congrArg (· + c (α.data.floor x)) (setSphere_a_notMem h hy).symm))

end Agrees

/-- A form which is `0` on the marked sphere is determined by the form on the building with the constant sphere. -/
theorem setSphereForm_injOn {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {q : Q} {e e' : α.Forms} (he : SphereZero e) (he' : SphereZero e') (h1 : α.setSphereForm h q e = α.setSphereForm h q e') : e = e' := by
  refine ULift.ext _ _ (Subtype.ext (funext fun y => ?_))
  by_cases hy : y ∈ α.sphereSet
  · obtain ⟨x, hx, hxy⟩ := hy
    exact (sphereZero_iff.1 he x hx y hxy).trans (sphereZero_iff.1 he' x hx y hxy).symm
  · exact ((setSphereForm_notMem (q := q) h e hy).symm.trans (congrArg (fun f : (α.setSphere h q).Forms => f.down.1 y) h1)).trans (setSphereForm_notMem (q := q) h e' hy)

/-! ## 2. The map between two charts -/

/-- **A map between the parameters of two charts for which `X'(m(p))` is `X(p)` with the constant map `q` on the marked sphere**, on a common surface, with an operator `A` on the forms. -/
structure SphereMap (q : Q) (i i' : CRChart δ fun _ => True) where
  /-- a neighbourhood of the centre -/
  dom : Set (i.X.Sp 0)
  isOpen_dom : IsOpen dom
  center_dom : i.X.center ∈ dom
  /-- the map of the parameters -/
  m : i.X.Sp 0 → i'.X.Sp 0
  smooth : IsScSmooth (E := i.X.Sp) (F := i'.X.Sp) univ m
  center : m i.X.center = i'.X.center
  maps : ∀ p ∈ i.X.O, p ∈ dom → m p ∈ i'.X.O
  /-- the operator on the forms, from the second chart to the first -/
  A : ScOperator i'.X.Fm i.X.Fm
  /-- the marked sphere -/
  C : Set i.X.Srf.S
  /-- the identification of the surfaces -/
  e : i.X.Srf.S → i'.X.Srf.S
  continuous_e : Continuous e
  surjective_e : Surjective e
  nodes : ∀ z ∈ i.X.Srf.nodalPts, e z ∈ i'.X.Srf.nodalPts
  discs : ∀ L : ℝ, e ⁻¹' discPart (X := i'.X.Srf) i'.X.𝓕.𝔅.chart i'.X.freePts L = discPart (X := i.X.Srf) i.X.𝓕.𝔅.chart i.X.freePts L
  disj : ∀ z ∈ C, z ∉ discPart (X := i.X.Srf) i.X.𝓕.𝔅.chart i.X.freePts 0
  dom_iff : ∀ p ∈ i.X.O, p ∈ dom → ∀ y, e y ∈ MultiDisks.dom i'.X.𝓕.𝔅.𝒟 (gluePar (m p).1) ↔ y ∈ MultiDisks.dom i.X.𝓕.𝔅.𝒟 (gluePar p.1)
  sphere : ∀ p (hp : p ∈ i.X.O), p ∈ dom → ∀ y ∈ MultiDisks.dom i.X.𝓕.𝔅.𝒟 (gluePar p.1), i.X.pr p y ∈ (i.X.glued p hp).sphereSet → y ∈ C
  glue : ∀ p (hp : p ∈ i.X.O) (hd : p ∈ dom) (h : (i.X.glued p hp).IsMarked), ∃ f : Building.Iso ((i.X.glued p hp).setSphere h q) (i'.X.glued (m p) (maps p hp hd)),
    (∀ y ∈ MultiDisks.dom i.X.𝓕.𝔅.𝒟 (gluePar p.1), f.φ.φ (i.X.pr p y) = i'.X.pr (m p) (e y)) ∧
    ∀ (ξ' : i'.X.Fm 0) (hξ' : ξ' ∈ i'.D.model.fib ⟨m p, maps p hp hd⟩), ∃ hξ : A 0 ξ' ∈ i.D.model.fib ⟨p, hp⟩, SphereZero (i.D.formOf ⟨p, hp⟩ (A 0 ξ') hξ) ∧
      (SphereZero (i'.D.formOf ⟨m p, maps p hp hd⟩ ξ' hξ') → f.actCLE ((i.X.glued p hp).setSphereForm h q (i.D.formOf ⟨p, hp⟩ (A 0 ξ') hξ)) = i'.D.formOf ⟨m p, maps p hp hd⟩ ξ' hξ')

namespace SphereMap

variable {R : CRRep δ} {q : Q} {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'}

/-- The conditions at a point `p` near the centre, for a set `O` of objects near `r_q(α)`. -/
structure Good (P : SphereMap q T.i T'.i) (O : Set R.S.A.Obj) (p : T.i.X.Sp 0) : Prop where
  mem : p ∈ T.i.X.O
  dom : p ∈ P.dom
  marked : (T.i.X.glued p mem).IsMarked
  tgt : (ULift.up ⟨P.m p, P.maps p mem dom⟩ : T'.i.X.Space) ∈ T'.V'
  obj : T'.objAt (P.m p) ∈ O

variable (P : SphereMap q T.i T'.i)

/-- The branch over the first chart. -/
def sec (s : R.S.A.Obj → R.S.A.W) (p : T.i.X.Sp 0) : T.i.X.Fm 0 := P.A 0 (T'.vec (s (T'.objAt (P.m p))))

variable {P}

theorem Good.vec_mem {O : Set R.S.A.Obj} {p : T.i.X.Sp 0} (h : P.Good O p) (hO : O ⊆ T'.V) {s : R.S.A.Obj → R.S.A.W} (hs : ∀ y ∈ O, R.S.A.P (s y) = y) : T'.vec (s (T'.objAt (P.m p))) ∈ T'.i.D.model.fib ⟨P.m p, P.maps p h.mem h.dom⟩ := by
  have h1 := T'.vec_mem (hO h.obj) (hs _ h.obj)
  rwa [T'.pt_objAt (P.maps p h.mem h.dom) h.tgt] at h1

/-- The conditions hold near the centre. -/
theorem eventually_good (P : SphereMap q T.i T'.i) (hT' : T'.ψ x' = T'.i.X.centerPt) {O : Set R.S.A.Obj} (hO : IsOpen O) (hx : x' ∈ O) (hm : ∀ᶠ p in 𝓝 T.i.X.center, ∀ hp : p ∈ T.i.X.O, (T.i.X.glued p hp).IsMarked) :
    ∀ᶠ p in 𝓝 T.i.X.center, ∀ _ : p ∈ T.i.X.O, P.Good O p := by
  have h1 : Tendsto P.m (𝓝 T.i.X.center) (𝓝 T'.i.X.center) := P.center ▸ (continuous_of_isScSmooth P.smooth).tendsto _
  filter_upwards [h1.eventually (T'.eventually_objAt hT' hO hx), P.isOpen_dom.mem_nhds P.center_dom, hm] with p a1 a2 a3 hp
  exact ⟨hp, a2, a3 hp, (a1 (P.maps p hp a2)).1, (a1 (P.maps p hp a2)).2⟩

/-- **The branches are sc⁺-sections.** -/
theorem isScPlusSectionOn_sec {O : Set R.S.A.Obj} (hO : O ⊆ T'.V) {s : R.S.A.Obj → R.S.A.W} (hs : IsScPlusSectionOn R.S.A s O) {N : Set (T.i.X.Sp 0)} (hN : IsOpen N) (hg : ∀ p ∈ N, p ∈ T.i.X.O → P.Good O p) :
    IsScPlusSectionOn R.S.A (T.ofVec (P.sec s)) (T.V ∩ {y | (T.pt y).1 ∈ N}) := by
  have h0 : IsRelOpenInQuadrant T.i.X.Sp {x | ∀ m, 0 ≤ x.1.1 m} (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := ⟨T.i.X.retr.relOpen.isPartialQuadrant, N, hN, rfl⟩
  have h1 : IsScSmooth (E := T.i.X.Sp) (F := T'.i.X.Sp) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) P.m := IsScSmooth.comp h0.isScDomain (isScDomain_univ _) P.smooth (isScSmooth_id h0.isScDomain) (mapsTo_univ _ _)
  have h2 := isScPlusSectionOn_branch T (K := Unit) (fun _ => T') (Ob := fun _ => O) (fun _ => hO) (s := fun _ => s) (fun _ => hs) hN (κ := fun _ => P.m) (fun _ => h1) (A := fun _ _ => P.A 0) (fun _ => ScFibMap.const h0 P.A)
    (fun _ p hp hpO => ⟨P.maps p hpO (hg p hp hpO).dom, (hg p hp hpO).tgt, (hg p hp hpO).obj⟩) fun _ p hp hpO h ξ hξ => by
      obtain ⟨f, -, hf⟩ := P.glue p hpO (hg p hp hpO).dom (hg p hp hpO).marked
      exact (hf ξ hξ).choose
  have h3 : (fun x => ∑ _b : Unit, P.A 0 (T'.vec (s (T'.objAt (P.m x))))) = P.sec s := funext fun x => by rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [← h3]
  exact h2

set_option maxHeartbeats 1000000 in
open Classical in
/-- **`Λ ∘ r_q` is end-blind at `α`** if `Λ` belongs to the class at `r_q(α)`. -/
theorem ebClass_mem (P : SphereMap q T.i T'.i) (hT : T.ψ x = T.i.X.centerPt) (hT' : T'.ψ x' = T'.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} (hΛ : (sphereClass R).mem (pullΛ R Λ) x') {O₀ : Set R.S.A.Obj} (hO₀ : IsOpen O₀) (hx₀ : x ∈ O₀)
    (hm : ∀ y ∈ O₀, y ∈ T.V → (T.bld y).IsMarked) : (ebClass R).mem (pullΛ R (viaSphere q Λ)) x := by
  obtain ⟨O₁, k, s, σ, W, ℓ, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := T'.exists_blindSections hT' hΛ.1
  obtain ⟨Z, z1, z2, z3⟩ := _root_.mem_nhds_iff.1 hΛ.2
  let O' : Set R.S.A.Obj := O₁ ∩ Z
  have q1 : IsOpen O' := o1.inter z2
  have q3 : O' ⊆ T'.V := fun y hy => o3 hy.1
  have q4 : IsLocalRepOn R.S.A (pullΛ R Λ) O' s σ := ⟨o4.1, fun i => (o4.2.1 i).mono q1 fun y hy => hy.1, o4.2.2.1, fun w hw => o4.2.2.2 w hw.1⟩
  have q5 : ∀ i, ∀ y ∈ O', R.S.A.P (s i y) = y := fun i => (q4.2.1 i).1
  have hmk : ∀ᶠ r in 𝓝 T.i.X.center, ∀ hr : r ∈ T.i.X.O, (T.i.X.glued r hr).IsMarked := by
    filter_upwards [T.eventually_objAt hT hO₀ hx₀] with r hr hrO
    exact T.of_objAt (P := fun r hr => (T.i.X.glued r hr).IsMarked) hrO (hr hrO).1 (hm _ (hr hrO).2 (T.objAt_mem hrO (hr hrO).1))
  obtain ⟨N, hN, n1, n2⟩ := _root_.mem_nhds_iff.1 (P.eventually_good (O := O') hT' q1 ⟨o2, z3⟩ hmk)
  have hgN : ∀ p ∈ N, p ∈ T.i.X.O → P.Good O' p := fun p hp hpO => hN hp hpO
  have hcen : (T.pt x).1 = T.i.X.center := congrArg (fun z : T.i.X.Space => z.down.1) hT
  let O : Set R.S.A.Obj := (T.V ∩ {y | (T.pt y).1 ∈ N}) ∩ O₀
  have hVN : IsOpen (T.V ∩ {y | (T.pt y).1 ∈ N}) := T.iso.base.isScSmoothOn.continuousOn.isOpen_inter_preimage T.iso.base.isOpen_source (n1.preimage (continuous_subtype_val.comp continuous_uliftDown) : IsOpen {y : T.i.X.Space | y.down.1 ∈ N})
  have hO : IsOpen O := hVN.inter hO₀
  have hgood : ∀ y ∈ O, P.Good O' (T.pt y).1 := fun y hy => hgN _ hy.1.2 (T.pt y).2
  -- the building and the forms at a good point
  have key : ∀ p (h : P.Good O' p), ∃ f : Building.Iso ((T.i.X.glued p h.mem).setSphere h.marked q) (T'.i.X.glued (P.m p) (P.maps p h.mem h.dom)), (∀ y ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar p.1), f.φ.φ (T.i.X.pr p y) = T'.i.X.pr (P.m p) (P.e y)) ∧
      ∀ i, ∃ hξ : P.sec (s i) p ∈ T.i.D.model.fib ⟨p, h.mem⟩, SphereZero (T.i.D.formOf ⟨p, h.mem⟩ _ hξ) ∧ f.actCLE ((T.i.X.glued p h.mem).setSphereForm h.marked q (T.i.D.formOf ⟨p, h.mem⟩ _ hξ)) = T'.secForm (s i) (P.m p) (P.maps p h.mem h.dom) := by
    intro p h
    obtain ⟨f, hf, hf'⟩ := P.glue p h.mem h.dom h.marked
    refine ⟨f, hf, fun i => ?_⟩
    have h1 := h.vec_mem q3 (q5 i)
    obtain ⟨hξ, h2, h3⟩ := hf' _ h1
    refine ⟨hξ, h2, ?_⟩
    have h4 : T'.secForm (s i) (P.m p) (P.maps p h.mem h.dom) = T'.i.D.formOf ⟨P.m p, P.maps p h.mem h.dom⟩ _ h1 := T'.wForm_eq h1
    rw [h4]
    refine h3 ?_
    rw [← h4]
    refine T'.of_objAt (P := fun r hr => (T'.i.X.glued r hr).IsMarked → SphereZero (T'.secForm (s i) r hr)) (P.maps p h.mem h.dom) h.tgt (fun hmk => ?_) ((h.marked.setSphere q).iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt)
    have h5 := h.obj
    have h6 := q5 i _ h5
    rw [T'.secForm_pt (q3 h5) ⟨_, h6⟩ rfl]
    refine (mem_sphereVec_iff (q3 h5) ⟨_, h6⟩).1 (z1 h5.2 ⟨_, h6⟩ ?_) hmk
    rw [show pullΛ R Λ (s i (T'.objAt (P.m p))) = _ from q4.2.2.2 _ (by rw [h6]; exact h5), h6]
    exact lt_of_lt_of_le (by rw [if_pos rfl]; exact q4.1 i) (Finset.single_le_sum (f := fun j => if s i (T'.objAt (P.m p)) = s j (T'.objAt (P.m p)) then σ j else 0) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hform : ∀ y (hy : y ∈ O) i (w : R.S.A.P ⁻¹' {y}), w.1 = T.ofVec (P.sec (s i)) y → ∀ hξ, Building.Forms.up _ (T.form y w) = T.i.D.formOf (T.pt y) (P.sec (s i) (T.pt y).1) hξ := fun y hy i w hw hξ => T.up_form_ofVec _ hy.1.1 hξ w hw
  -- the form off the marked sphere
  have hoff : ∀ p (h : P.Good O' p) (f : Building.Iso ((T.i.X.glued p h.mem).setSphere h.marked q) (T'.i.X.glued (P.m p) (P.maps p h.mem h.dom))) i (hξ : P.sec (s i) p ∈ T.i.D.model.fib ⟨p, h.mem⟩),
      f.actCLE ((T.i.X.glued p h.mem).setSphereForm h.marked q (T.i.D.formOf ⟨p, h.mem⟩ _ hξ)) = T'.secForm (s i) (P.m p) (P.maps p h.mem h.dom) → ∀ ζ ∉ (T.i.X.glued p h.mem).sphereSet, ∀ v,
        (T'.secForm (s i) (P.m p) (P.maps p h.mem h.dom)).eval (f.φ.φ ζ) (f.φ.D ζ v) = (T.i.D.formOf ⟨p, h.mem⟩ _ hξ).eval ζ v := fun p h f i hξ h3 ζ hζ v => by
    have h4 : ((T.i.X.glued p h.mem).setSphereForm h.marked q (T.i.D.formOf ⟨p, h.mem⟩ _ hξ)).eval ζ v = (T.i.D.formOf ⟨p, h.mem⟩ _ hξ).eval ζ v := congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) (setSphereForm_notMem (q := q) h.marked _ hζ)
    have h5 := f.corr_act ((T.i.X.glued p h.mem).setSphereForm h.marked q (T.i.D.formOf ⟨p, h.mem⟩ _ hξ)) ζ v
    rw [h3, h4] at h5
    exact h5
  -- the points at which the form is not zero
  have hsupp : ∀ y ∈ O, ∀ i (w : R.S.A.P ⁻¹' {y}), w.1 = T.ofVec (P.sec (s i)) y → ∀ ζ, (T.form y w).1 ζ ≠ 0 →
      ∃ z ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1), T.i.X.pr (T.pt y).1 z = ζ ∧ P.e z ∈ (W ∪ discPart (X := T'.i.X.Srf) T'.i.X.𝓕.𝔅.chart T'.i.X.freePts ℓ)ᶜ := by
    intro y hy i w hw ζ hne
    have h := hgood y hy
    obtain ⟨f, f1, f2⟩ := key _ h
    obtain ⟨hξ, h2, h3⟩ := f2 i
    have e1 := hform y hy i w hw hξ
    have hζ : ζ ∉ (T.i.X.glued _ h.mem).sphereSet := fun ⟨x₀, h4, h5⟩ => hne ((congrArg (fun e : (T.bld y).Forms => e.down.1 ζ) e1).trans (sphereZero_iff.1 h2 x₀ h4 ζ h5))
    obtain ⟨v, hv⟩ : ∃ v, (T.i.D.formOf (T.pt y) _ hξ).eval ζ v ≠ 0 := by
      by_contra h2
      push Not at h2
      exact hne (ContinuousLinearMap.ext fun v => (congrArg (fun e : (T.bld y).Forms => e.eval ζ v) e1).trans (h2 v))
    obtain ⟨z', a1, a2, a3⟩ := o8 i _ (P.maps _ h.mem h.dom) h.tgt h.obj.1 _ _ ((hoff _ h f i hξ h3 ζ hζ v).trans_ne hv)
    obtain ⟨z, rfl⟩ := P.surjective_e z'
    have a4 := (P.dom_iff _ h.mem h.dom z).1 a1
    exact ⟨z, a4, f.φ.φ.injective ((f1 z a4).trans a2), a3⟩
  have hdisc : ∀ {z}, z ∈ discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.freePts (ℓ + 1) → P.e z ∈ discPart (X := T'.i.X.Srf) T'.i.X.𝓕.𝔅.chart T'.i.X.freePts ℓ := fun {z} hz => (P.discs ℓ).ge (discPart_anti _ _ (by linarith) hz)
  refine (ebClass_mem_iff T T.i.X.isDiscs_chart).2 ⟨ℓ + 1, O, k, fun i => T.ofVec (P.sec (s i)), σ, hO, ⟨⟨T.mem, by change (T.pt x).1 ∈ N; rw [hcen]; exact n2⟩, hx₀⟩, fun y hy => hy.1.1,
    ⟨q4.1, fun i => (P.isScPlusSectionOn_sec q3 (q4.2.1 i) n1 hgN).mono hO fun y hy => hy.1, q4.2.2.1, fun w hw => ?_⟩, fun i => ⟨fun y hy w hw ζ hζ => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, P.e ⁻¹' W, o5.preimage P.continuous_e, fun z hz => o6 (P.nodes z hz.1), fun y hy w hw ζ hζ => ?_⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y, y = R.S.A.P w := ⟨_, rfl⟩
    have hyO : y ∈ O := hy ▸ hw
    rw [← hy]
    have h := hgood y hyO
    obtain ⟨f, -, f2⟩ := key _ h
    let e : (T.i.X.glued (T.pt y).1 h.mem).Forms := Building.Forms.up _ (T.form y ⟨w, hy.symm⟩)
    have e1 : pullΛ R (viaSphere q Λ) w = viaSphere q Λ (formClass (T.i.X.glued (T.pt y).1 h.mem) e) := pullΛ_form hyO.1.1 (viaSphere q Λ) ⟨w, hy.symm⟩
    rw [e1, viaSphere_formClass h.marked e]
    have e2 : ∀ i, w = T.ofVec (P.sec (s i)) y ↔ ∀ hξ, e = T.i.D.formOf (T.pt y) (P.sec (s i) (T.pt y).1) hξ := fun i => by
      obtain ⟨hξ, -, -⟩ := f2 i
      have e3 := hform y hyO i ⟨_, T.isSection_ofVec _ y⟩ rfl hξ
      refine ⟨fun h5 _ => ?_, fun h5 => ?_⟩
      · refine Eq.trans ?_ e3
        exact congrArg (fun w' : R.S.A.P ⁻¹' {y} => Building.Forms.up _ (T.form y w')) (Subtype.ext h5)
      · exact congrArg Subtype.val (ChartTriv.form_injective T hyO.1.1 (a₁ := ⟨w, hy.symm⟩) (a₂ := ⟨_, T.isSection_ofVec _ y⟩) (congrArg ULift.down ((h5 hξ).trans e3.symm)))
    by_cases h8 : SphereZero e
    · rw [if_pos h8, ← formClass_iso f, T'.eval_formClass_secForm q3 q4 (P.maps _ h.mem h.dom) h.tgt h.obj]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      obtain ⟨hξ, h2, h3⟩ := f2 i
      rw [e2 i]
      constructor
      · intro h5 _
        exact setSphereForm_injOn (q := q) h.marked h8 h2 (f.actCLE.injective (h5.trans h3.symm))
      · intro h5
        exact (congrArg (fun e' => f.actCLE ((T.i.X.glued _ h.mem).setSphereForm h.marked q e')) (h5 hξ)).trans h3
    · rw [if_neg h8]
      refine (Finset.sum_eq_zero fun i _ => if_neg fun h9 => h8 ?_).symm
      obtain ⟨hξ, h2, -⟩ := f2 i
      rw [(e2 i).1 h9 hξ]; exact h2
  · by_contra hne
    obtain ⟨z, a1, a2, a3⟩ := hsupp y hy i w hw ζ hne
    have h1 := hζ z a1 a2
    rw [add_sub_cancel_right] at h1
    exact a3 (Or.inr ((P.discs ℓ).ge h1))
  · have h := hgood y hy
    have h' := hgood y' hy'
    obtain ⟨f, f1, f2⟩ := key _ h
    obtain ⟨f', f1', f2'⟩ := key _ h'
    obtain ⟨hξ, h2, h3⟩ := f2 i
    obtain ⟨hξ', h2', h3'⟩ := f2' i
    obtain ⟨hdom, e₀, he₀, hal⟩ := ha
    intro e he ζ v
    have e1 := hform y hy i w hw hξ
    have e2 := hform y' hy' i w' hw' hξ'
    have h0 : ∀ ζ, e.φ ζ = e₀.φ ζ := fun ζ => by
      obtain ⟨z, hz, rfl⟩ := T.i.X.exists_pr (T.pt y).1 ζ
      exact (he z hz).trans (he₀ z hz).symm
    have hS : ∀ ζ ∈ (T.i.X.glued _ h.mem).sphereSet, ζ ∉ ChartData.deep (T.pt y).1 (discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.freePts (ℓ + 1)) := fun ζ h9 h10 => by
      obtain ⟨z, hz, rfl⟩ := T.i.X.exists_pr (T.pt y).1 ζ
      exact P.disj z (P.sphere _ h.mem h.dom z hz h9) (discPart_anti _ _ (by linarith) (h10 z hz rfl))
    have hsph : e.φ ζ ∈ (T.i.X.glued _ h'.mem).sphereSet ↔ ζ ∈ (T.i.X.glued _ h.mem).sphereSet := by rw [h0]; exact mem_sphereSet_dom (sphereMark_dom h.marked h'.marked hS hal)
    refine (congrArg (fun f : (T.bld y').Forms => f.eval (e.φ ζ) (e.D ζ v)) e2).trans (Eq.trans ?_ (congrArg (fun f : (T.bld y).Forms => f.eval ζ v) e1).symm)
    by_cases hζ : ζ ∈ (T.i.X.glued _ h.mem).sphereSet
    · obtain ⟨x₁, b1, b2⟩ := hsph.2 hζ
      obtain ⟨x₂, b3, b4⟩ := hζ
      exact (congrArg (fun L : E2 →L[ℝ] ℝ × E => L _) (sphereZero_iff.1 h2' x₁ b1 _ b2)).trans (congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) (sphereZero_iff.1 h2 x₂ b3 _ b4)).symm
    · refine (hoff _ h' f' i hξ' h3' (e.φ ζ) (fun h9 => hζ (hsph.1 h9)) (e.D ζ v)).symm.trans (Eq.trans ?_ (hoff _ h f i hξ h3 ζ hζ v))
      have k1 := agreesAlong_setSphere h.marked h'.marked hS hal q
      have k2 := ((f.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅).trans k1).trans (f'.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)
      have k3 : ∀ (g : (T.i.X.glued _ h.mem).dom.Iso (T.i.X.glued _ h'.mem).dom), (∀ z ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1), g.φ (T.i.X.pr (T.pt y).1 z) = T.i.X.pr (T.pt y').1 z) →
          ∀ z' ∈ MultiDisks.dom T'.i.X.𝓕.𝔅.𝒟 (gluePar (P.m (T.pt y).1).1), ((f.symm.φ.trans g).trans f'.φ).φ (T'.i.X.pr (P.m (T.pt y).1) z') = T'.i.X.pr (P.m (T.pt y').1) z' := fun g hg z' hz' => by
        obtain ⟨z, rfl⟩ := P.surjective_e z'
        have hz := (P.dom_iff _ h.mem h.dom z).1 hz'
        rw [← f1 z hz]
        change f'.φ.φ (g.φ (f.φ.symm.φ (f.φ.φ (T.i.X.pr (T.pt y).1 z)))) = _
        have b1 : f.φ.symm.φ (f.φ.φ (T.i.X.pr (T.pt y).1 z)) = T.i.X.pr (T.pt y).1 z := f.φ.symm_φ_apply _
        exact (congrArg (fun u => f'.φ.φ (g.φ u)) b1).trans ((congrArg f'.φ.φ (hg z hz)).trans (f1' z (hdom ▸ hz)))
      have k4 : AgreesToDepth T'.i.X.𝓕.𝔅.chart ℓ ⟨P.m (T.pt y).1, P.maps _ h.mem h.dom⟩ ⟨P.m (T.pt y').1, P.maps _ h'.mem h'.dom⟩ := by
        refine ⟨?_, _, k3 e₀ he₀, k2.mono ?_⟩
        · ext z'
          obtain ⟨z, rfl⟩ := P.surjective_e z'
          exact (P.dom_iff _ h.mem h.dom z).trans ((Set.ext_iff.1 hdom z).trans (P.dom_iff _ h'.mem h'.dom z).symm)
        · rintro η ((h9 | h9) | h9)
          · exact h9.elim
          · intro z' hz' h10
            obtain ⟨z, rfl⟩ := P.surjective_e z'
            have hz := (P.dom_iff _ h.mem h.dom z).1 hz'
            refine hdisc (h9 z hz ?_)
            rw [← h10, ← f1 z hz]
            exact (f.φ.symm_φ_apply _).symm
          · exact h9.elim
      have k5 := o9 i _ _ (P.maps _ h.mem h.dom) (P.maps _ h'.mem h'.dom) h.tgt h.obj.1 h'.tgt h'.obj.1 k4 _ (k3 e he) (f.φ.φ ζ) (f.φ.D ζ v)
      obtain ⟨c1, c2⟩ := conj_apply f.φ f'.φ e ζ v
      refine Eq.trans ?_ k5
      exact (congrArg₂ (fun z u => (T'.secForm (s i) (P.m (T.pt y').1) (P.maps _ h'.mem h'.dom)).eval z u) c1 c2).symm
  · by_contra hne
    obtain ⟨z, a1, a2, a3⟩ := hsupp y hy i w hw ζ hne
    exact a3 (Or.inl (hζ z a1 a2))

end SphereMap

end SFT
