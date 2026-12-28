import SFT.Invariance.BlockSections

/-!
# The product of the perturbations of the components of a block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.3.

A building `α` with one floor and a marked sphere `c₀` is the union of its parts `b_i ⊔ c₀`, which have the sphere in common.

* `Building.exists_pieceEquiv`: an isomorphism maps the parts `b_i ⊔ c₀` to such parts, compatible with the inclusions.
* **`exists_comp_near`**: the parts depend continuously on `α`: if `N_i` is an open set which contains the class of `b_i ⊔ c₀`, then for `β` near `α` the parts of `β` correspond to those of `α` and their classes lie in the sets `N_i`.
* **`isOver_prod_comp`**: if the functions `Λ` of the keys of the parts are end-blind multisections without perturbation on the marked sphere, then so is the function which is given by the product formula, `Λ(α, e) = ∏_i Λ_i(b_i ⊔ c₀, e|)` if `e = 0` on the marked sphere and `Λ(α, e) = 0` otherwise.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData SFT.Perturbation StrongPolyfoldBundle PreChart.UnionFam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Isomorphisms and the parts -/

/-- **An isomorphism maps the parts `b_i ⊔ c₀` to the parts of the image.** -/
theorem Building.exists_pieceEquiv {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (h : α.IsMarked) (ht : α.data.top = 0) (h' : β.IsMarked) (ht' : β.data.top = 0) :
    ∃ κ : α.dom.PieceIdx ≃ β.dom.PieceIdx, κ (sphereIdx h) = sphereIdx h' ∧ ∀ i, ∃ g : Iso (comp h ht i) (comp h' ht' (κ i)), ∀ y, compIncl h' ht' (κ i) (g.φ.φ y) = f.φ.φ (compIncl h ht i y) := by
  choose y hy using α.exists_pieceOf
  have h1 : ∀ z, β.dom.pieceOf (f.φ.φ (y (α.dom.pieceOf z))) = β.dom.pieceOf (f.φ.φ z) := fun z => (pieceOf_iso f.φ _ _).2 (hy _)
  let κ : α.dom.PieceIdx ≃ β.dom.PieceIdx := Equiv.ofBijective (fun i => β.dom.pieceOf (f.φ.φ (y i))) ⟨fun i j hij => (hy i).symm.trans (((pieceOf_iso f.φ _ _).1 hij).trans (hy j)), fun j => by
    obtain ⟨z, rfl⟩ := β.exists_pieceOf j
    obtain ⟨z, rfl⟩ := f.φ.surjective z
    exact ⟨_, h1 z⟩⟩
  have h2 : ∀ z, κ (α.dom.pieceOf z) = β.dom.pieceOf (f.φ.φ z) := h1
  have h3 : κ (sphereIdx h) = sphereIdx h' := by
    obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
    rw [← pieceOf_eq_sphereIdx h hx, h2]
    exact (pieceOf_iso_eq_sphereIdx h h' f x).2 (pieceOf_eq_sphereIdx h hx)
  refine ⟨κ, h3, fun i => ?_⟩
  suffices hr : (fun y => f.φ.φ (compIncl h ht i y)) '' univ = range (compIncl h' ht' (κ i)) from
    ⟨isoOfAgree (agree_part (isPart_withSphere h ht i)) (agree_part (isPart_withSphere h' ht' (κ i))) f hr, isoOfAgree_apply (agree_part (isPart_withSphere h ht i)) (agree_part (isPart_withSphere h' ht' (κ i))) f hr⟩
  have h4 : ∀ z, f.φ.φ z ∈ withSphere h' (κ i) ↔ z ∈ withSphere h i := fun z => by
    refine or_congr ?_ (pieceOf_iso_eq_sphereIdx h h' f z)
    change β.dom.pieceOf _ = _ ↔ α.dom.pieceOf z = i
    rw [← h2]; exact κ.injective.eq_iff
  rw [range_compIncl h' ht' (κ i), image_univ]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact (h4 _).2 ((range_compIncl h ht i).subset ⟨w, rfl⟩)
  · intro hz
    obtain ⟨z, rfl⟩ := f.φ.surjective z
    obtain ⟨w, rfl⟩ := (range_compIncl h ht i).superset ((h4 z).1 hz)
    exact ⟨w, rfl⟩

/-! ## 2. The objects over the parts -/

/-- The class of a member of the chart is the class of the object over it. -/
theorem ChartTriv.class_objAt {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) {r : T.i.X.Sp 0} (hr : r ∈ T.i.X.O) (h : (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V') : buildingClass δ (T.i.X.glued r hr) = R.g (T.objAt r) :=
  T.of_objAt (P := fun r' hr' => buildingClass δ (T.i.X.glued r' hr') = R.g (T.objAt r)) hr h (buildingClass_bld T (T.objAt_mem hr h))

theorem ChartTriv.class_center {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) {r : T.i.X.Sp 0} (hr : r ∈ T.i.X.O) (hc : r = T.i.X.center) : buildingClass δ (T.i.X.glued r hr) = R.g x := by
  have h1 : T.pt x = ⟨r, hr⟩ := Subtype.ext ((congrArg (fun z : T.i.X.Space => z.down.1) hT).trans hc.symm)
  exact (congrArg (fun a : T.i.X.O => buildingClass δ (T.i.X.glued a.1 a.2)) h1.symm).trans (buildingClass_bld T T.mem)

namespace BlockCharts

variable {R : CRRep δ} {x : R.S.A.Obj} {G : BlockCharts R x}

theorem pt_center : (G.T.pt x).1 = (G.D.chart G.S).center := congrArg (fun z : G.T.i.X.Space => z.down.1) G.t.center

theorem near_pt : G.F.Near G.S (G.T.pt x).1 := by rw [pt_center]; exact (eventually_near (F := G.F) (S := G.S) G.top).self_of_nhds

/-- The marked points of the sphere of the building over `x` lie on `Y_{c₀}`. -/
theorem marks_pt : ∀ z ∈ (ChartData.glued (G.T.pt x).1 (G.T.pt x).2).data.sphereMark, z.1 = G.c₀ := by
  have h1 : ∀ p, p = (G.D.chart G.S).center → ∀ hp : p ∈ (G.D.chart G.S).O, ∀ z ∈ (ChartData.glued p hp).data.sphereMark, z.1 = G.c₀ := by rintro _ rfl; exact G.marks.self_of_nhds
  exact h1 _ pt_center _

/-- The buildings of the chart have one floor. -/
theorem top_bld (y : R.S.A.Obj) : (G.T.bld y).data.top = 0 := by
  have : IsEmpty (Fin (G.D.chart G.S).B.top) := ⟨fun m => absurd (G.top ▸ m.2 : m.1 < 0) (Nat.not_lt_zero _)⟩
  refine (ChartData.glued_top (G.T.pt y).2).trans ?_
  rw [Finset.univ_eq_empty]; rfl

/-- **The object `x_c` lies over the part `b_c ⊔ c₀` of the building over `x`.** -/
theorem class_xc (h : (G.T.bld x).IsMarked) (c : G.Ix) : buildingClass δ (comp h (top_bld x) (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt x).2 c.1)) = R.g (G.xc c) := by
  obtain ⟨f⟩ := nonempty_iso_comp marks_pt h (top_bld x) (near_pt (G := G)) c.1 G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData
  refine (buildingClass_eq.2 ⟨f⟩).trans ((G.Tc c).class_center (G.t' _ (G.pr_ne c)).center (κ_mem near_pt _ (G.pr_ne c)) ?_)
  change G.F.κ G.S _ _ (G.T.pt x).1 = _
  rw [pt_center]; exact κ_center _ (G.pr_ne c)

/-- **The parts of the building over a point near `x`** lie over the objects of the charts at the parts. -/
theorem Good.class_comp {Oc : G.Ix → Set R.S.A.Obj} {p : (G.D.chart G.S).Sp 0} (h : G.Good Oc p) (c : G.Ix) :
    Nonempty (Iso (comp h.marked h.top (ChartData.idxEquiv (X := G.D.chart G.S) h.mem c.1)) (ChartData.glued _ (h.hq c))) ∧ buildingClass δ (ChartData.glued _ (h.hq c)) = R.g ((G.Tc c).objAt (G.q c p)) :=
  ⟨nonempty_iso_comp h.marks h.marked h.top h.near c.1 G.K.toFormData (G.K' _ (G.pr_ne c)).toFormData, (G.Tc c).class_objAt (h.hq c) (h.tgt c)⟩

open Classical in
/-- **The product formula at a building near `x`**, in terms of the restrictions in the charts, for the keys `b_c` of the parts. -/
theorem Good.prod_value {Oc : G.Ix → Set R.S.A.Obj} {p : (G.D.chart G.S).Sp 0} (h : G.Good Oc p) {𝒟 : Position × BClass H → ClassData δ} {Λ : FormSpace δ → ℚ≥0} (hΛ : IsBlockProductFor 𝒟 Λ h.marked h.top) {b : G.Ix → BClass H} (hb : ∀ c, (ChartData.glued _ (h.hq c)).cls = b c)
    {ξ : (G.D.chart G.S).Fm 0} (hξ : ξ ∈ G.K.model.fib ⟨p, h.mem⟩) (hξ' : ∀ c : G.Ix, G.F.res _ (G.pr_ne c) 0 ξ ∈ (G.K' _ (G.pr_ne c)).model.fib ⟨_, h.hq c⟩) :
    Λ (formClass (ChartData.glued p h.mem) (G.K.formOf ⟨p, h.mem⟩ ξ hξ)) = if G.F.res {G.c₀} (singleton_nonempty _) 0 ξ = 0 then ∏ c : G.Ix, (𝒟 (.block, b c)).Λ (formClass _ ((G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ (hξ' c))) else 0 := by
  have h3 := blockProduct_eq (F := G.F) G.K.toFormData (fun T hT => (G.K' T hT).toFormData) h.marks h.marked h.top h.near hΛ hξ fun c =>
    (h.near.nonempty_pieceIso h.mem _ (pairSet_nonempty G.c₀ c)).elim fun P₁ => (P₁.exists_formOf G.K.toFormData (G.K' _ (pairSet_nonempty G.c₀ c)).toFormData _ hξ).choose
  refine h3.trans (if_congr Iff.rfl (Finset.prod_congr rfl fun c _ => ?_) rfl)
  exact congrArg (fun a => (𝒟 (.block, a)).Λ (formClass _ ((G.K' _ (G.pr_ne c)).formOf ⟨_, h.hq c⟩ _ (hξ' c)))) (hb c)

end BlockCharts

/-! ## 3. Continuity of the parts -/

/-- **The parts `b_i ⊔ c₀` depend continuously on the building.** -/
theorem exists_comp_near {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) {N : α.dom.PieceIdx → Set (BldSpace δ)} (hN : ∀ i, i ≠ sphereIdx h → IsOpen (N i) ∧ buildingClass δ (comp h ht i) ∈ N i) :
    ∃ U : Set (BldSpace δ), IsOpen U ∧ buildingClass δ α ∈ U ∧ ∀ (β : Building H 3 (δ.δ 0).δ) (h' : β.IsMarked) (ht' : β.data.top = 0), buildingClass δ β ∈ U →
      ∃ κ : α.dom.PieceIdx ≃ β.dom.PieceIdx, κ (sphereIdx h) = sphereIdx h' ∧ ∀ i, i ≠ sphereIdx h → buildingClass δ (comp h' ht' (κ i)) ∈ N i := by
  obtain ⟨R, -⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨G⟩ := exists_blockCharts hx.symm h ht
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld G.T G.T.mem).symm)
  have hm : (G.T.bld x).IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  obtain ⟨κ₀, k1, k2⟩ := exists_pieceEquiv f h ht hm (BlockCharts.top_bld x)
  -- the index of `α` which belongs to `c`
  let ι : G.I ≃ α.dom.PieceIdx := (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt x).2).trans κ₀.symm
  have hι : ι G.c₀ = sphereIdx h := by
    change κ₀.symm _ = _
    rw [Equiv.symm_apply_eq, k1]
    exact idxEquiv_sphere BlockCharts.marks_pt hm
  have hιn : ∀ c : G.Ix, ι c.1 ≠ sphereIdx h := fun c hc => c.2 (ι.injective (hc.trans hι.symm))
  let Oc : G.Ix → Set R.S.A.Obj := fun c => R.over (N (ι c.1))
  have o1 : ∀ c, IsOpen (Oc c) := fun c => R.isOpen_over (hN _ (hιn c)).1
  have o2 : ∀ c, G.xc c ∈ Oc c := fun c => by
    change R.g (G.xc c) ∈ N (ι c.1)
    rw [← BlockCharts.class_xc hm c]
    obtain ⟨g, -⟩ := k2 (ι c.1)
    have h1 : κ₀ (ι c.1) = ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt x).2 c.1 := κ₀.apply_symm_apply _
    rw [h1] at g
    rw [← buildingClass_eq.2 ⟨g⟩]
    exact (hN _ (hιn c)).2
  obtain ⟨M, hM, m1, m2⟩ := _root_.mem_nhds_iff.1 (G.eventually_good o1 o2)
  let V : Set R.S.A.Obj := G.T.V ∩ {y | (G.T.pt y).1 ∈ M}
  have hV : IsOpen V := G.T.iso.base.isScSmoothOn.continuousOn.isOpen_inter_preimage G.T.iso.base.isOpen_source (m1.preimage (continuous_subtype_val.comp continuous_uliftDown) : IsOpen {y : G.T.i.X.Space | y.down.1 ∈ M})
  refine ⟨R.g '' V, isOpen_image_g R hV, ⟨x, ⟨G.T.mem, by change (G.T.pt x).1 ∈ M; rw [BlockCharts.pt_center]; exact m2⟩, hx⟩, fun β h' ht' hβ => ?_⟩
  obtain ⟨y, hy, hyβ⟩ := hβ
  obtain ⟨g⟩ := buildingClass_eq.1 ((buildingClass_bld G.T hy.1).trans hyβ)
  have hmy : (G.T.bld y).IsMarked := h'.iso g.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hg : G.Good Oc (G.T.pt y).1 := hM hy.2 (G.T.pt y).2 hmy
  obtain ⟨κ₁, l1, l2⟩ := exists_pieceEquiv g hmy (BlockCharts.top_bld y) h' ht'
  refine ⟨(ι.symm.trans (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt y).2)).trans κ₁, ?_, fun i hi => ?_⟩
  · change κ₁ (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt y).2 (ι.symm (sphereIdx h))) = _
    rw [← hι, ι.symm_apply_apply, ← l1]
    exact congrArg κ₁ (idxEquiv_sphere hg.marks hmy)
  · obtain ⟨c, rfl⟩ := ι.surjective i
    have hc : c ≠ G.c₀ := fun h1 => hi (h1 ▸ hι)
    change buildingClass δ (comp h' ht' (κ₁ (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt y).2 (ι.symm (ι c))))) ∈ N (ι c)
    rw [ι.symm_apply_apply, ← buildingClass_eq.2 ⟨(l2 _).choose⟩]
    obtain ⟨⟨u⟩, h2⟩ := hg.class_comp ⟨c, hc⟩
    rw [show buildingClass δ (comp hmy (BlockCharts.top_bld y) (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt y).2 c)) = _ from buildingClass_eq.2 ⟨u⟩, h2]
    exact hg.obj ⟨c, hc⟩

/-! ## 4. The product -/

set_option maxHeartbeats 1000000 in
/-- **The product of the perturbations of the parts is an end-blind multisection without perturbation on the marked sphere.** Here `𝒰` is an open set of buildings with one floor and a marked sphere all of whose parts `b_i ⊔ c₀` belong to the sets `U⁺` of their keys, and `Λ` satisfies the product formula on `𝒰`. -/
theorem isOver_prod_comp {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) {Λ : FormSpace δ → ℚ≥0} (hm : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → α.IsMarked ∧ α.data.top = 0)
    (hD : ∀ b, IsOpen (𝒟 (.block, b)).Up ∧ (sphereClass R).IsOver (R.over (𝒟 (.block, b)).Up) (pullΛ R (𝒟 (.block, b)).Λ))
    (hΛ : ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ 𝒰 → (∀ i, i ≠ sphereIdx h → buildingClass δ (comp h ht i) ∈ (𝒟 (.block, (comp h ht i).cls)).Up) ∧ IsBlockProductFor 𝒟 Λ h ht) :
    (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) := by
  refine (sphereClass_isOver_iff h𝒰).2 ⟨⟨isWFunctorOn_pullΛ R _ _, fun x hx => ?_⟩, fun α hα h e he => ?_⟩
  · classical
    obtain ⟨T₀⟩ := ChartTriv.nonempty R x
    have h0 := buildingClass_bld T₀ T₀.mem
    obtain ⟨a1, a2⟩ := hm (T₀.bld x) (h0 ▸ hx)
    obtain ⟨G⟩ := exists_blockCharts h0 a1 a2
    have hbx := buildingClass_bld G.T G.T.mem
    have hmx := (hm (G.T.bld x) (hbx ▸ hx)).1
    have hpx := (hΛ _ hmx (BlockCharts.top_bld x) (hbx ▸ hx)).1
    let b : G.Ix → BClass H := fun c => (comp hmx (BlockCharts.top_bld x) (ChartData.idxEquiv (X := G.D.chart G.S) (G.T.pt x).2 c.1)).cls
    have hb : ∀ c, R.g (G.xc c) ∈ (𝒟 (.block, b c)).Up := fun c => BlockCharts.class_xc hmx c ▸ hpx _ (idxEquiv_ne BlockCharts.marks_pt hmx c.2)
    obtain ⟨O, Oc, k, s, σ, L, -, o1, o2, o3, -, -, o4, -, o5⟩ := G.exists_sections (Λc := fun c => (𝒟 (.block, b c)).Λ) (fun c => (hD (b c)).2.2 _ (hb c)) (Oc₀ := fun c => R.over (classSet δ (b c)))
      (fun c => R.isOpen_over (isClopen_classSet _).2) (fun c => by change R.g (G.xc c) ∈ classSet δ (b c); rw [← BlockCharts.class_xc hmx c]; exact mem_classSet_iff.2 rfl) (Λ := Λ) (R.isOpen_over h𝒰) hx
      (fun y hy hyV => (hm _ (by rw [buildingClass_bld G.T hyV]; exact hy)).1) fun y hy hyV h ξ hξ hξ' => by
        have h1 : buildingClass δ (G.T.bld y) ∈ 𝒰 := by rw [buildingClass_bld G.T hyV]; exact hy
        have h2 : ∀ c, (ChartData.glued _ (h.hq c)).cls = b c := fun c => mem_classSet_iff.1 (by rw [(h.class_comp c).2]; exact h.obj c)
        exact h.prod_value (hΛ _ h.marked h.top h1).2 h2 hξ hξ'
    exact (ebClass_mem_iff G.T G.T.i.X.isDiscs_chart).2 ⟨L, O, _, _, _, o1, o2, o3, o4, fun j => o5 _⟩
  · obtain ⟨h1, h2⟩ := hm α hα
    rw [(hΛ α h1 h2 hα).2 e] at he
    by_contra h3
    rw [if_neg h3] at he
    exact lt_irrefl _ he

end SFT
