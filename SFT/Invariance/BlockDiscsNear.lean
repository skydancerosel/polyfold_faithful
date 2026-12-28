import SFT.Invariance.PartsNearChart
import SFT.Invariance.PartDiscStep
import SFT.Invariance.BlockProductNear
import SFT.Invariance.BlockDiscField

/-!
# The discs of the blocks near a product of solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `p` be a product of solutions for the key `(block, b)`, and `d` a field of discs which is coherent near `p`. Let `α` be a building with one floor near `p` whose parts `b_i ⊔ c` are solutions. Then for all buildings `γ` with one floor near `α` the discs of `d` are those of the parts `b_i ⊔ c`, for the fields of their keys. The neighbourhood of `α` depends on `α`: the parts of the buildings near `p` are close to parts of `p` as maps up to the necks only, and in the topology of the space of buildings for the solutions.

* `exists_test_shrink`: tests which lie in the glued surfaces.
* `IsBlockDiscsFor.of_iso`: the passage to isomorphic buildings.
* `exists_form_of_isBlockSol`: a building whose parts are solutions is a solution of the collar formula.
* **`exists_nhds_blockDiscs`**: the statement about the discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. Tests -/

/-- **Every test for a part is implied by a test whose sets `V` lie in the glued surfaces** of the points near the centre. -/
theorem exists_test_shrink {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {P : PartData p} {Xc : ChartData δ} {Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem)} (𝒩 : PartTest Φ P Φc) :
    ∃ 𝒩' : PartTest Φ P Φc, (∀ᶠ x in 𝓝 X.center, ∀ j, ∀ s ∈ 𝒩'.V () j, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) ∧
      ∀ (x : X.Sp 0) (T : (NodedSurface.sigma Xc.Y).S → (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar x.1) (X.𝓕.agrees_parO x)).S), (∀ j, ∀ z ∈ 𝒩'.C () j, ∃ s ∈ 𝒩'.V () j, T z = X.pr x s) → ∀ j, ∀ z ∈ 𝒩.C () j, ∃ s ∈ 𝒩.V () j, T z = X.pr x s := by
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  have hZ : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  have h1 : ∀ j, ∃ L, IsCompact L ∧ partIncl Φ P Φc '' 𝒩.C () j ⊆ interior L ∧ L ⊆ (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := fun j =>
    exists_compact_between ((𝒩.compact () j).image continuous_partIncl) hZ.isClosed.isOpen_compl (by
      rintro _ ⟨z, hz, rfl⟩ h
      exact 𝒩.off () j z hz (partIncl_special_iff.1 h))
  choose L hL hCL hLs using h1
  refine ⟨{ m := 𝒩.m, C := 𝒩.C, V := fun _ j => 𝒩.V () j ∩ interior (L j), compact := 𝒩.compact, off := 𝒩.off, isOpen := fun _ j => (𝒩.isOpen () j).inter isOpen_interior, mem := fun _ j z hz s hs => ⟨𝒩.mem () j z hz s hs, ?_⟩ }, ?_, fun x T h j z hz => ?_⟩
  · have a1 : s = partIncl Φ P Φc z := (readIso Φ).φ.φ.injective (Φ.φ.φ.injective (((apply_readIso Φ s).trans hs).trans (congrArg Φ.φ.φ ((congrArg P.ε (ptAt_symm_eq Φc z)).trans ((readIso Φ).φ.φ.apply_symm_apply _).symm))))
    exact hCL j ⟨z, hz, a1.symm⟩
  · filter_upwards [eventually_all.2 fun j => visible_center' (X := X) (K := L j) ⟨hL j, fun y hy => hLs j hy⟩] with x h j s hs using (h j s (interior_subset hs.2)).1
  · obtain ⟨s, hs, e⟩ := h j z hz
    exact ⟨s, hs.1, e⟩

/-! ## 2. Isomorphic buildings -/

section Data

variable {𝒟 : Position × BClass H → ClassData δ}

/-- **The discs of the parts for isomorphic buildings.** -/
theorem IsBlockDiscsFor.of_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {h : α.IsMarked} {ht : α.data.top = 0} {h' : β.IsMarked} {ht' : β.data.top = 0} {W : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : Natural W d) (hα : α ∈ W) (hβ : IsBlockDiscsFor 𝒟 d h' ht')
    (hN : ∀ i, i ≠ sphereIdx h' → ∃ V, IsDiscField V (𝒟 (.block, (comp h' ht' i).cls)).d ∧ comp h' ht' i ∈ V) : IsBlockDiscsFor 𝒟 d h ht := by
  intro i hi x hx
  obtain ⟨κ, k1, k2⟩ := exists_pieceEquiv f h ht h' ht'
  obtain ⟨g, hg⟩ := k2 i
  have hi' : κ i ≠ sphereIdx h' := fun h2 => hi (κ.injective (h2.trans k1.symm))
  have a2 := hβ (κ i) hi' (g.φ.φ x) ((g.mem_free x).2 hx)
  obtain ⟨V, hV, hV'⟩ := hN (κ i) hi'
  rw [cls_eq_of_iso g] at a2 hV
  have a3 := hV.natural _ _ g (hV.invariant _ _ ⟨g.symm⟩ hV') x hx
  have a4 : DiscAlong (fun y => compIncl h' ht' (κ i) (g.φ.φ y)) x ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x) (d β (compIncl h' ht' (κ i) (g.φ.φ x))) := by
    obtain ⟨k, k', b1, b2, b3⟩ := a2
    exact ⟨CoordAt.pull g.φ k, k', by rw [← a3, b1]; rfl, b2, (g.φ.φ.continuous.tendsto x).eventually b3⟩
  have a5 : ∀ k : (comp h ht i).dom.S → β.dom.S, k = (fun y => compIncl h' ht' (κ i) (g.φ.φ y)) → DiscAlong k x ((𝒟 (.block, (comp h ht i).cls)).d (comp h ht i) x) (d β (k x)) := by rintro _ rfl; exact a4
  have a6 := DiscAlong.pull_right f.φ (a5 _ (funext fun y => (hg y).symm))
  have hpl : α.IsPlain := ⟨ht, fun y => h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht y⟩
  have hfree : compIncl h ht i x ∈ α.data.neg ∪ α.data.pos := (hpl.free_part (isPart_withSphere h ht i) x).2 hx
  rwa [hd _ _ f hα _ hfree] at a6

/-- Over every object of its domain an end-blind multisection has a form of positive weight. -/
theorem exists_form_pos_of_ebClass {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hΛ : (ebClass R).IsOver (R.over 𝒰) (pullΛ R Λ)) {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ 𝒰) : ∃ e : α.Forms, 0 < Λ (formClass α e) := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  obtain ⟨w, hw⟩ := SBLocalization.HasRepNear.exists_pos ((ebClass R).hasRepNear (hΛ.2 x (show R.g x ∈ 𝒰 by rw [hx]; exact hα)))
  refine ⟨f.actCLE (Forms.up _ (T.form x w)), ?_⟩
  rw [formClass_iso]
  exact (pullΛ_form (Λ := Λ) T.mem w) ▸ hw

/-- **A building whose parts are solutions is a solution of the collar formula**, if the product formula holds. -/
theorem exists_form_of_isBlockSol {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hΛ : (ebClass R).IsOver (R.over 𝒰) (pullΛ R Λ)) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (hα : buildingClass δ α ∈ 𝒰) (hp : IsBlockProductFor 𝒟 Λ h ht) {s : ℝ}
    (hs : IsBlockSol 𝒟 h ht s) : ∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e := by
  classical
  obtain ⟨-, h3, h4⟩ := hs
  rcases eq_or_ne s 0 with rfl | h0
  · obtain ⟨e, he⟩ := exists_form_pos_of_ebClass hΛ hα
    refine ⟨e, he, ?_⟩
    rw [zero_smul]
    refine Forms.ext_eval fun x v => ?_
    by_cases hx : α.dom.pieceOf x = sphereIdx h
    · exact congrArg (fun L : E2 →L[ℝ] _ => L v) ((sphereZero_iff_connSet h).1 h3 x hx)
    · obtain ⟨-, -, e', -, h5⟩ := ClassData.mem_sols.1 (h4 _ hx)
      obtain ⟨y, hy⟩ := (range_compIncl h ht (α.dom.pieceOf x)).superset (Or.inl rfl)
      have h6 := resPart_eval (isPart_withSphere h ht (α.dom.pieceOf x)) α.cr y v
      rw [resPart_cr, h5, zero_smul] at h6
      rw [show x = compIncl h ht (α.dom.pieceOf x) y from hy.symm]
      exact h6.symm
  · refine ⟨s⁻¹ • α.cr, ?_, (smul_inv_smul₀ h0 _).symm⟩
    rw [hp, if_pos (h3.smul _), CanonicallyOrderedAdd.prod_pos]
    rintro ⟨i, hi⟩ -
    obtain ⟨-, -, e', h5, h6⟩ := ClassData.mem_sols.1 (h4 i hi)
    have h7 : resComp h ht i (s⁻¹ • α.cr) = e' := by
      refine (Forms.ext_eval fun y v => (resPart_eval _ _ y v).trans (congrArg (s⁻¹ • ·) (resPart_eval _ α.cr y v)).symm : resComp h ht i (s⁻¹ • α.cr) = s⁻¹ • resComp h ht i α.cr).trans ?_
      exact (congrArg (s⁻¹ • ·) ((resPart_cr _).trans h6)).trans (inv_smul_smul₀ h0 e')
    exact h7 ▸ h5

end Data

section Main

attribute [local instance] markedDataKeys

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ} {b : BClass H} {p : Building H 3 (δ.δ 0).δ}

set_option maxHeartbeats 1600000 in
/-- **The discs of the blocks near a product of solutions.** Let `p` be a product of solutions for the key `(block, b)`, and let `d` be a field of discs on a neighbourhood of `p` which is coherent near `p`. There is a neighbourhood `N` of `p` with the property: if `α ∈ N` has one floor and its parts `b_i ⊔ c` are solutions, for one parameter `s`, then for all buildings `γ` with one floor near `α` the discs `d(γ)` at the free punctures are those of the parts `b_i ⊔ c` of `γ`. -/
theorem exists_nhds_blockDiscs (hn : 2 ≤ n) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2)
    (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (hpV : p ∈ V) (hco : IsCoherent stdRho 𝒟 ((.block, b) : Position × BClass H) p d) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0) (s : ℝ), buildingClass δ α ∈ N → IsBlockSol 𝒟 h ht s →
      ∃ N' : Set (BldSpace δ), IsOpen N' ∧ buildingClass δ α ∈ N' ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (h' : γ.IsMarked) (ht' : γ.data.top = 0), buildingClass δ γ ∈ N' → IsBlockDiscsFor 𝒟 d h' ht' := by
  classical
  let _ := p.blockPartition
  obtain ⟨k1, k2, k3, k4⟩ := mem_prodSols.1 hp
  have hm : p.IsMarked := k1.1 rfl
  -- the functor of the collar formula
  have hE : CollarExists (Position × BClass H) R := collarExists_of R (fun p _ V db hd hV => (nearDecompositionCont p hd hV).toId) (fun p => uniqueNearId p) (fun p => hasPieceForms p) hasStraightMembers
  obtain ⟨VΛ, Λ, l1, l2, l3, hΛ, -⟩ := hE hc 𝒟 _ h𝒟 p t hp
  obtain ⟨Np, np1, np2, np3⟩ := exists_isBlockProductFor hc h𝒟 hinv hb hp hΛ
  obtain ⟨X, hX, hA, ⟨Φ⟩⟩ := exists_goodCenter R p
  let U : ∀ b', CompCharts (p.piece b') := fun b' => (nonempty_compCharts (Building.isPlain_piece b')).some
  -- the data at `p`
  let κp : p.floorPieces → Position × BClass H := fun k => (markedDataKeys δ).key ((.block, b) : Position × BClass H) p k
  have hgp : ∀ k, IsGood R stdRho 𝒟 (κp k) := fun k => (h𝒟.isGood_piece hc hp k).2.2
  have hfr : ∀ k, (markedDataKeys δ).free (κp k) := fun k => (markedDataKeys δ).free_key _ p k1 k
  choose Vp hVp hVp' using fun k => (hgp k).disc (hfr k)
  have hVp2 : ∀ k, p.piece k ∈ Vp k := fun k => hVp' k _ ⟨_, k4 k, rfl⟩
  have hVp3 : ∀ k, (U k).X.glued (U k).X.center (U k).X.center_mem ∈ Vp k := fun k => (hVp k).invariant _ _ ⟨(U k).Φ⟩ (hVp2 k)
  have hS : ∀ k, HasStraightCollar (U k).X (𝒟 (κp k)).d (𝒟 (κp k)).Λ := fun k =>
    ((hgp k).blind (hfr k)).exists_oneFloor (U k).full (by rw [← buildingClass_eq.2 ⟨(U k).Φ⟩]; exact (k4 k).1) ((Building.isPlain_piece k).iso (U k).Φ) (hVp k) (hVp3 k) (hasStraightMembers _ _)
  have hEx : NearExact Φ (fun k => (U k).Φ) fun k => (𝒟 (κp k)).d := nearExact_of_nearDecompositionId hA hX (fun k => (U k).full) Φ (fun k => (U k).Φ) hVp hVp2 (nearDecompositionCont p hVp hVp2).toId
  -- the parts of `p`
  obtain ⟨𝒞₀, -⟩ := exists_partCover (Φ := Φ) p.cls k3 (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  have : Finite 𝒞₀.ι := 𝒞₀.fin
  let Good : 𝒞₀.ι → Prop := fun i => p.data.sphereMark ⊆ (𝒞₀.P i).W ∧ (𝒞₀.P i).y.IsMarked ∧ DataKeys.Lt δ ((.block, (𝒞₀.P i).y.cls) : Position × BClass H) (.block, b)
  let _ : ∀ i, (𝒞₀.P i).y.Partition := fun i => (𝒞₀.P i).y.blockPartition
  choose f hf d' c5 using fun i : {i // Good i} => exists_blockDiscStep hc h𝒟 hinv hp (𝒞₀.P i.1) i.2.1 i.2.2.1 i.2.2.2 (𝒞₀.full i.1) Φ (𝒞₀.Φc i.1) U
  have hfin : Finite {i // Good i} := inferInstance
  -- the fields of discs at the parts
  have hfield : ∀ i : {i // Good i}, ∃ W : Set (Building H 3 (δ.δ 0).δ), IsDiscField W (𝒟 (.block, (𝒞₀.P i.1).y.cls)).d ∧ (𝒞₀.P i.1).y ∈ W := fun i => by
    obtain ⟨g1, g2⟩ := key_of_partData hc h𝒟 (fun b' h1 h2 => (hinv b' h1 h2).sols) hp (𝒞₀.P i.1) i.2.1 i.2.2.1
    obtain ⟨W, w1, w2⟩ := (h𝒟.2 _ g1 i.2.2.2).disc (Or.inl rfl)
    exact ⟨W, w1, w2 _ ⟨_, g2 i.2.2.2, rfl⟩⟩
  choose Wd wd1 wd2 using hfield
  -- one scale
  obtain ⟨σ, ⟨s1, s2⟩, ⟨s3, s4⟩, s5, s6⟩ := (((exists_visibleT hA (fun k => (U k).full) Φ (fun k => (U k).Φ) hVp hVp2 hS hEx).and (exists_overTest (ρ := stdRho) Φ (fun k => (U k).Φ) fun k => (U k).full)).and
    (((eventually_discsAt Φ (fun k => (U k).Φ) hVp hVp2 (uniqueEndsNearId p _) hd hpV hco hX fun k => (U k).full).and (eventually_all.2 c5)).and
      ((eventually_all.2 fun k => eventually_isRatio (U k).X (hVp k) (hVp3 k)).and (eventually_ge_atTop (0 : ℝ))))).exists
  obtain ⟨Uo, uo1, uo2, 𝒩o, ho⟩ := s2
  obtain ⟨Uv, uv1, 𝒩v, hv⟩ := s3
  choose Us us1 𝒩s hs using s4
  obtain ⟨𝒩a, hNa⟩ := exists_pieceTest_union 𝒩s
  -- the depth `L`
  obtain ⟨L, ⟨ℓ, t1⟩, t2, t3, hL⟩ := ((s1 (fun k => (Uo k ∩ Uv k) ∩ ((⋂ i, Us i k) ∩ {q | ∀ z (hz : z ∈ (U k).X.B.neg ∪ (U k).X.B.pos), IsRatio (U k).X ((𝒟 (κp k)).d) σ hz q}))
    (fun k => inter_mem (inter_mem (uo1 k) (uv1 k)) (inter_mem (iInter_mem.2 fun i => us1 i k) (s5 k))) ((𝒩o.union 𝒩v).union 𝒩a)).and (hv.and ((eventually_all.2 hs).and (eventually_gt_atTop (0 : ℝ))))).exists
  choose U₁ w1 𝒩₁ w2 using t3
  -- the cover
  have hclP : ∀ i, ∀ᶠ r in 𝓝 (𝒞₀.Xc i).center, ∀ hr : r ∈ (𝒞₀.Xc i).O, ((𝒞₀.Xc i).glued r hr).cls = (𝒞₀.P i).y.cls := fun i => by
    obtain ⟨Θ', -⟩ := (𝒞₀.Xc i).exists_isoCenter
    filter_upwards [(𝒞₀.full i).eventually_class_mem (isClopen_classSet (𝒞₀.P i).y.cls).isOpen (mem_classSet_iff.2 (cls_eq_of_iso ((𝒞₀.Φc i).trans Θ'.symm)))] with r h hr using mem_classSet_iff.1 (h hr)
  have hWP : ∀ i : {i // Good i}, ∀ᶠ r in 𝓝 (𝒞₀.Xc i.1).center, ∀ hr : r ∈ (𝒞₀.Xc i.1).O, (𝒞₀.Xc i.1).glued r hr ∈ Wd i := fun i => by
    obtain ⟨o1, o2⟩ := isOpen_buildingClass_image R (wd1 i).toIsLevelOpen
    obtain ⟨Θ', -⟩ := (𝒞₀.Xc i.1).exists_isoCenter
    filter_upwards [(𝒞₀.full i.1).eventually_class_mem o1 ((o2 _).2 ((wd1 i).invariant _ _ ⟨(𝒞₀.Φc i.1).trans Θ'.symm⟩ (wd2 i)))] with r h hr using (o2 _).1 (h hr)
  choose 𝒩₂ hdom₂ himp using fun i => exists_test_shrink (Φ := Φ) (Φc := 𝒞₀.Φc i) (if h : Good i then 𝒩₁ ⟨i, h⟩ else NearTest.empty _ _ _ _)
  let Uc : ∀ i, Set ((𝒞₀.Xc i).Sp 0) := fun i => interior (({r | ∀ hr : r ∈ (𝒞₀.Xc i).O, ((𝒞₀.Xc i).glued r hr).cls = (𝒞₀.P i).y.cls} ∩ {r | ∀ h : Good i, r ∈ U₁ ⟨i, h⟩ ∧ ∀ hr : r ∈ (𝒞₀.Xc i).O, (𝒞₀.Xc i).glued r hr ∈ Wd ⟨i, h⟩}) ∩
    {r | ∀ k, ∀ z ∈ (𝒩₂ i).C () k, z ∈ MultiDisks.dom (𝒞₀.Xc i).𝓕.𝔅.𝒟 (gluePar r.1)})
  have hUc : ∀ i, Uc i ∈ 𝓝 (𝒞₀.Xc i).center := fun i => interior_mem_nhds.2 (inter_mem (inter_mem (hclP i) (by
      by_cases h : Good i
      · filter_upwards [w1 ⟨i, h⟩, hWP ⟨i, h⟩] with r hr hr' _ using ⟨hr, hr'⟩
      · exact Filter.mem_of_superset univ_mem fun q _ h' => absurd h' h)) (by
      filter_upwards [eventually_all.2 fun k => visible_center' (X := 𝒞₀.Xc i) (K := (𝒩₂ i).C () k) ⟨(𝒩₂ i).compact () k, (𝒩₂ i).off () k⟩] with r h k z hz using (h k z hz).1))
  let 𝒞 : PartCover Φ p.cls := { 𝒞₀ with U := Uc, mem_U := hUc, 𝒩 := 𝒩₂ }
  -- the points of the components
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨F, hF, hF', hF2⟩ := exists_finite_meets (NodedSurface.sigma X.Y) (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts)
  have hFd : ∀ᶠ x in 𝓝 X.center, ∀ s ∈ F, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := (eventually_all_finite hF).2 fun s hs => by
    filter_upwards [visible_center' (X := X) (K := {s}) ⟨isCompact_singleton, fun y hy => (mem_singleton_iff.1 hy) ▸ hF' s hs⟩] with x h using (h s rfl).1
  -- the points of the chart near the centre
  have hgood := ((t1.and t2).and (ho.and (eventually_all.2 w2))).and ((hA.and hFd).and (eventually_all.2 hdom₂))
  obtain ⟨N, n1, n2, n3⟩ := exists_partsNear_in_chart hn hE (collarUnique R) hc h𝒟 hp hΛ hX Φ 𝒞 hgood.eventually_nhds
  obtain ⟨o1, o2⟩ := isOpen_buildingClass_image R hd.toIsLevelOpen
  refine ⟨(N ∩ (VΛ ∩ (Np ∩ buildingClass δ '' V))) ∩ (markedDataKeys δ).memSet ((.block, b) : Position × BClass H), (n1.inter (l1.inter (np1.inter o1))).inter ((markedDataKeys δ).isClopen_memSet _).isOpen, ⟨⟨n2, l2, np2, (o2 _).2 hpV⟩, ((markedDataKeys δ).mem_memSet _ _).2 k1⟩, fun α h ht s hα hsol => ?_⟩
  have hαb : α.cls = b := (((markedDataKeys δ).mem_memSet _ _).1 hα.2).2
  have hmem : PartsMem 𝒟 h ht := fun i hi => (ClassData.mem_sols.1 (hsol.2.2 i hi)).1
  obtain ⟨e, he, hcr⟩ := exists_form_of_isBlockSol l3 h ht hα.1.2.1 (np3 α h ht hα.1.2.2.1 hmem) hsol
  obtain ⟨x₀, hx₀W, hx₀, ⟨g₀⟩, hparts⟩ := n3 α hα.1.1 ⟨s, e, he, hcr⟩
  have hx₀W : ∀ᶠ x in 𝓝 x₀, _ := hx₀W
  obtain ⟨-, ⟨hA₀, hFd₀⟩, hdom₀⟩ := hx₀W.self_of_nhds
  have h₀ : (X.glued x₀ hx₀).IsMarked := h.iso g₀ le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht₀ : (X.glued x₀ hx₀).data.top = 0 := g₀.top.trans ht
  -- the keys of the parts of `Ψ(x₀)`
  obtain ⟨κ, κ1, κ2⟩ := exists_iso_comps h ht h₀ ht₀ g₀
  have hE' : ∀ i, i ≠ sphereIdx h₀ → ¬ Position.Empty δ .block (comp h₀ ht₀ i).cls := fun i hi => by
    obtain ⟨i, rfl⟩ := κ.surjective i
    obtain ⟨g, -⟩ := κ2 i
    rw [cls_eq_of_iso g]
    exact h𝒟.notMem_empty (b := ((.block, _) : Position × BClass H)) ⟨_, hmem i fun h5 => hi (h5 ▸ κ1)⟩
  have hlt : ∀ i, i ≠ sphereIdx h₀ → DataKeys.Lt δ ((.block, (comp h₀ ht₀ i).cls) : Position × BClass H) (.block, b) := fun i hi => by
    have hcl : (X.glued x₀ hx₀).cls = b := (cls_eq_of_iso g₀).trans hαb
    obtain ⟨j, hj, hij⟩ : ∃ j, j ≠ sphereIdx h₀ ∧ i ≠ j := by
      by_contra h2
      push Not at h2
      refine hb ?_
      have h3 : Multiset.card (X.glued x₀ hx₀).cls.1.1 = Nat.card (X.glued x₀ hx₀).dom.PieceIdx := by rw [← card_type_eq]; rfl
      rw [← hcl, h3, Nat.card_eq_two_iff]
      exact ⟨i, sphereIdx h₀, hi, eq_univ_of_forall fun j => (Classical.em (j = sphereIdx h₀)).symm.imp (fun h4 => (h2 j h4).symm) id⟩
    have h4 := comp_key_lt hc h₀ ht₀ hE' hi hj hij
    rwa [hcl] at h4
  -- the parts of `Ψ(x₀)`
  have hG : ∀ i, i ≠ sphereIdx h₀ → ∃ j, Good j ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1), X.pr x₀ y ∈ withSphere h₀ i ↔ y ∈ partSet Φ (𝒞.partChart j).P) ∧ (𝒞.partChart j).Near hx₀ (isPart_withSphere h₀ ht₀ i) := fun i hi => by
    obtain ⟨j, a1, a2, a3⟩ := hparts _ 0 (isPart_withSphere h₀ ht₀ i)
    have a1 := a1 ((mark_subset_sphereIdx h₀).trans subset_union_right)
    have a7 : (𝒞₀.P j).y.IsMarked := isMarked_y_of_range hm hx₀ (hA₀ hx₀) h₀ ht₀ (𝒞.P j) a1 a2
    refine ⟨j, ⟨a1, a7, ?_⟩, a2, a3⟩
    obtain ⟨r, hr, G, hrU, -⟩ := a3
    have a8 : (𝒞₀.P j).y.cls = (comp h₀ ht₀ i).cls := ((interior_subset hrU).1.1 hr).symm.trans (cls_eq_of_iso G).symm
    exact a8 ▸ hlt i hi
  obtain ⟨N', m1, m2, m3⟩ := exists_nhds_near (Φ := Φ) (fun j => 𝒞.partChart j) (fun j => isOpen_interior) (fun j r hr => (interior_subset hr).2) hx₀ (fun j => hdom₀ j) h₀ ht₀ hF hF' hF2 (hx₀W.mono fun x h => h.2.1.2) (G := Good) hG hx₀W
  refine ⟨N' ∩ buildingClass δ '' V, m1.inter o1, ⟨(show buildingClass δ α = _ from buildingClass_eq.2 ⟨g₀⟩) ▸ m2, hα.1.2.2.2⟩, fun γ h' ht' hγ => ?_⟩
  obtain ⟨x, hxW, hx, ⟨g⟩, hparts'⟩ := m3 γ hγ.1
  obtain ⟨⟨⟨x1, x2⟩, x3, x4⟩, -⟩ := hxW
  have h1 : (X.glued x hx).IsMarked := h'.iso g le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have ht1 : (X.glued x hx).data.top = 0 := g.top.trans ht'
  have hcl : ∀ (i) (j : 𝒞₀.ι) (r : (𝒞₀.Xc j).Sp 0) (hr : r ∈ (𝒞₀.Xc j).O), Building.Iso ((𝒞₀.Xc j).glued r hr) (comp h1 ht1 i) → r ∈ Uc j → (𝒞₀.P j).y.cls = (comp h1 ht1 i).cls := fun i j r hr G hrU =>
    ((interior_subset hrU).1.1 hr).symm.trans (cls_eq_of_iso G).symm
  refine IsBlockDiscsFor.of_iso g hd.natural ((o2 _).1 hγ.2) (h' := h1) (ht' := ht1) ?_ fun i hi => ?_
  · -- the discs at `Ψ(x)`
    obtain ⟨q, hq, hqU, D, hD, hN, -⟩ := x1 hx
    have b5 : D.IsExact (fun b' => pullDiscs (Building.Iso.refl ((U b').X.glued (q b') (hq b'))) (normDiscs (U b').X ((𝒟 (κp b')).d) σ (q b') (hq b'))) := hD.mono fun b' x _ h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
    have hr : D.HasRatio (fun b' => Building.Iso.refl ((U b').X.glued (q b') (hq b'))) σ := fun e _ hw => Decomposition.exists_ratio_end b5 (fun b' => (hqU b').2.2) e hw
    have hβ : ∀ b', ((U b').X.glued (q b') (hq b')).IsPlain := fun b' => uo2 b' _ (hqU b').1.1 _
    have hα' : (X.glued x hx).IsPlain := ⟨ht1, fun y => h1.not_isTrivialCyl le_rfl (δ.δ 0).pos ht1 y⟩
    have hcar := (x2 hx _ (Building.Iso.refl _) q hq _ (fun _ => Building.Iso.refl _) D (fun b' => (hqU b').1.2) b5 hN.left.right).1
    intro i hi z hz
    obtain ⟨j, hj, a2, r, hr', G, hrU, a5⟩ := hparts' h1 ht1 i hi
    have a5 : ∀ l, ∀ z ∈ (𝒩₁ ⟨j, hj⟩).C () l, ∃ s ∈ (𝒩₁ ⟨j, hj⟩).V () l, Building.partIncl (isPart_withSphere h1 ht1 i) (G.φ.φ ((𝒞₀.Xc j).pr r z)) = X.pr x s := by
      have h5 := himp j x (fun z => Building.partIncl (isPart_withSphere h1 ht1 i) (G.φ.φ ((𝒞₀.Xc j).pr r z))) a5
      rw [dif_pos hj] at h5
      exact h5
    obtain ⟨P', hd', h6⟩ := x4 ⟨j, hj⟩ hx _ (isPart_withSphere h1 ht1 i) r hr' G ((interior_subset hrU).1.2 hj).1 a2 a5 hα' q hq hβ D hD hL (fun b' => mem_iInter.1 (hqU b').2.1 _) (hNa hN.right _)
      (x3 hx L hL q hq _ D _ (fun b' => (hqU b').1.1) hr hD hN.left.left _ _ (isPart_withSphere h1 ht1 i).clopen (fun y y' hyy => by
        have h7 : (X.glued x hx).dom.pieceOf y = (X.glued x hx).dom.pieceOf y' := (X.glued x hx).dom.pieceOf_eq hyy
        change (_ ∨ _) ↔ (_ ∨ _)
        exact or_congr ⟨fun g => h7.symm.trans g, fun g => h7.trans g⟩ ⟨fun g => h7.symm.trans g, fun g => h7.trans g⟩) (𝒞₀.P j).range.clopen a2)
    rw [← hcl i j r hr' G hrU]
    exact P'.discAlong hβ isStraightening_stdRho hα' hd' hD hL hcar h6 hz
  · obtain ⟨j, hj, -, r, hr, G, hrU, -⟩ := hparts' h1 ht1 i hi
    refine ⟨Wd ⟨j, hj⟩, ?_, (wd1 ⟨j, hj⟩).invariant _ _ ⟨G⟩ (((interior_subset hrU).1.2 hj).2 hr)⟩
    rw [← hcl i j r hr G hrU]
    exact wd1 ⟨j, hj⟩

end Main

end SFT
