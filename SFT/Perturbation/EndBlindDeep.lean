import SFT.Perturbation.EndBlindClass

/-!
# Large depth and the nodes under a core-smooth family of isomorphisms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.1.

For the comparison of the conditions of `EndBlindClass.lean` in two charts: let `Φ_t : Ψ(p(t)) → Ψ'(p'(t))` be a core-smooth family of isomorphisms of buildings.

* `exists_good_rep`: points of glued surfaces have representatives which converge.
* `ChartData.MapsDeep`: `Φ(deep W) ⊆ deep W'`.
* **`ChartData.exists_deep_free`**: for every open set `W'` around the free punctures of the target there is an open set `W` around those of the source with `Φ_t(deep W) ⊆ deep W'` for `t` near `t₀`.
* **`ChartData.exists_deep_nodes`**: the same for the nodes and interface pairs of `Ψ(p(t₀))` and `Ψ'(p'(t₀))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Representatives which converge -/

/-- **Representatives which converge**: points `q_n ∈ S°(c_n)`, `c_n → c`, are identified with points `q'_n` which converge to a point `p ∈ S°(c)`; if `p` is nodal, then `q_n → p`. -/
theorem exists_good_rep {ι : Type} {𝒰 : Ultrafilter ι} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {cc : ι → PlumbingPar X} (hc : Tendsto cc 𝒰 (𝓝 c)) {q : ι → X.S}
    (hq : ∀ᶠ n in (𝒰 : Filter ι), q n ∈ 𝒟.dom (cc n)) :
    ∃ p ∈ 𝒟.dom c, ∃ q' : ι → X.S, Tendsto q' 𝒰 (𝓝 p) ∧ (∀ᶠ n in (𝒰 : Filter ι), 𝒟.proj (cc n) (q' n) = 𝒟.proj (cc n) (q n)) ∧ (p ∈ nodalPts X → Tendsto q 𝒰 (𝓝 p)) := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map q) univ_mem
  have hp : Tendsto q 𝒰 (𝓝 p) := hp
  by_cases hd : p ∈ 𝒟.dom c
  · exact ⟨p, hd, q, hp, .of_forall fun _ => rfl, fun _ => hp⟩
  have hd' : ¬ ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.cdisk x ‖c.at' x‖ := hd
  push Not at hd'
  obtain ⟨x, h0, hx⟩ := hd'
  have hx1 : p ∈ 𝒟.cdisk x 1 := ⟨hx.1, hx.2.trans (c.norm_lt x).le⟩
  have h1 := tendsto_at hc x
  have h2 := GWMemoir.General.tendsto_chart (𝒟 := 𝒟) hp hx1.1
  have hd1 : p ∈ 𝒟.disk x 1 := ⟨hx.1, lt_of_le_of_lt hx.2 (c.norm_lt x)⟩
  have e1 : ∀ᶠ n in (𝒰 : Filter ι), q n ∈ 𝒟.disk x 1 := hp.eventually ((𝒟.isOpen_disk x 1).mem_nhds hd1)
  have e2 : ∀ᶠ n in (𝒰 : Filter ι), ‖(cc n).at' x‖ < ‖𝒟.chart x (q n)‖ := by
    filter_upwards [e1, h1.eventually_ne h0, hq] with n a b d
    exact (mem_dom_iff (disk_subset_cdisk _ _ a)).1 d b
  have e3 : ‖𝒟.chart x p‖ = ‖c.at' x‖ := le_antisymm hx.2 (le_of_tendsto_of_tendsto h1.norm h2.norm (e2.mono fun n h => h.le))
  have hz : 𝒟.chart x p ≠ 0 := norm_pos_iff.1 (by rw [e3]; exact norm_pos_iff.2 h0)
  have h3 : ‖c.at' x / 𝒟.chart x p‖ = 1 := by rw [norm_div, e3, div_self (norm_pos_iff.2 h0).ne']
  have h4 : 𝒟.pt (partner x) (c.at' x / 𝒟.chart x p) ∈ 𝒟.dom c := by
    refine (mem_dom_iff (pt_mem_cdisk h3.le h3.le)).2 fun _ => ?_
    rw [chart_pt h3.le, h3, c.at_partner]; exact c.norm_lt x
  refine ⟨_, h4, fun n => 𝒟.trans (cc n) x (q n), tendsto_pt (h1.div h2 hz) h3.le, ?_, fun h => ?_⟩
  · filter_upwards [e1, e2, h1.eventually_ne h0] with n a b d using (relAt_trans d a b).proj_eq.symm
  · exfalso
    have k1 := eq_of_mem (𝒟 := 𝒟) (x := ⟨_, h⟩) (y := partner x) (p := 𝒟.pt (partner x) (c.at' x / 𝒟.chart x p)) ⟨𝒟.mem _, by rw [𝒟.zero ⟨_, h⟩, norm_zero]; exact zero_le_one⟩ (pt_mem_cdisk h3.le h3.le)
    have k2 := chart_pt (𝒟 := 𝒟) (x := partner x) h3.le
    rw [show 𝒟.pt (partner x) (c.at' x / 𝒟.chart x p) = (partner x).1 from congrArg Subtype.val k1, 𝒟.zero] at k2
    rw [← k2, norm_zero] at h3
    exact zero_ne_one h3

namespace ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X X' : ChartData δ}

/-- The points off the discs at the nodal points. -/
def offDiscs (X : ChartData δ) : Set X.Srf.S := {y | y.2 ∉ (X.disks y.1).union}

theorem isOpen_offDiscs (X : ChartData δ) : IsOpen X.offDiscs := isOpen_sigma_iff.2 fun c => (isClosed_union (𝒟 := X.disks c)).isOpen_compl

theorem mem_dom_of_offDiscs {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∈ X.offDiscs) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) :=
  (mem_dom_piece hp (c := y.1) (y := y.2)).2 (mem_dom_of_not_mem fun x hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩))

/-- The points off the discs have only one representative. -/
theorem pr_inj_offDiscs {p : X.Sp 0} (hp : p ∈ X.O) {y y' : X.Srf.S} (hy : y ∈ X.offDiscs) (hy' : y' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (h : pr p y = pr p y') : y = y' := by
  obtain ⟨c, y⟩ := y
  obtain ⟨c', y'⟩ := y'
  obtain rfl : c = c' := congrArg Sigma.fst h
  rcases (proj_eq_iff ((mem_dom_piece hp).1 (mem_dom_of_offDiscs hp hy)) ((mem_dom_piece hp).1 hy')).1 ((pr_eq_iff hp).1 h) with h2 | ⟨x, h2⟩
  · rw [h2]
  · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h2.2.1⟩) hy

theorem marks_offDiscs (X : ChartData δ) : X.B.neg ∪ X.B.mark ∪ X.B.pos ∪ X.P ⊆ X.offDiscs := fun y hy h =>
  Set.disjoint_left.1 (X.𝓕.T.F y.1).off_marks h (mem_marks_markedPieces.2 hy)

theorem freePts_offDiscs (X : ChartData δ) : X.freePts ⊆ X.offDiscs := fun _ hy => X.marks_offDiscs (Or.inl (hy.elim (fun h => Or.inl (Or.inl h)) Or.inr))

variable {T : Type} [TopologicalSpace T] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ : T → P} {t₀ : T}
  {p : T → X.Sp 0} {p' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}

/-- Isomorphisms map the free punctures to the free punctures. -/
theorem freePts_of_iso {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) {x : X.Srf.S} (hx : x ∈ X.freePts) {x' : X'.Srf.S}
    (hx' : x' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p'.1)) (h : Φ.φ.φ (pr p x) = pr p' x') : x' ∈ X'.freePts := by
  rcases hx with hx | hx
  · have h1 : pr p' x' ∈ (glued p' hp').data.neg := by rw [← h, ← Φ.neg]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    obtain ⟨z, hz, h2⟩ := h1
    rw [← pr_inj_offDiscs hp' (X'.freePts_offDiscs (Or.inl hz)) hx' h2]; exact Or.inl hz
  · have h1 : pr p' x' ∈ (glued p' hp').data.pos := by rw [← h, ← Φ.pos]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    obtain ⟨z, hz, h2⟩ := h1
    rw [← pr_inj_offDiscs hp' (X'.freePts_offDiscs (Or.inr hz)) hx' h2]; exact Or.inr hz

/-- `Φ(deep W) ⊆ deep W'`. -/
def MapsDeep {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) (W : Set X.Srf.S) (W' : Set X'.Srf.S) : Prop := ∀ ζ ∈ deep p W, Φ.φ.φ ζ ∈ deep p' W'

theorem MapsDeep.mono {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} {Φ : Building.Iso (glued p hp) (glued p' hp')} {W W₁ : Set X.Srf.S} {W' W₁' : Set X'.Srf.S} (h : MapsDeep Φ W W')
    (h1 : W₁ ⊆ W) (h2 : W' ⊆ W₁') : MapsDeep Φ W₁ W₁' := fun ζ hζ => deep_mono _ h2 (h ζ (deep_mono _ h1 hζ))

/-- **The isomorphisms of a core-smooth family map large depth to large depth** at the free punctures: for every open set `W'` around the free punctures of the target there is an open set `W` around those of the source with `Φ_t(deep W) ⊆ deep W'` for `t` near `t₀`. -/
theorem exists_deep_free (h : SmoothFamilyAt θ p p' (isoRel (hp := hp) (hp' := hp') Φ) t₀) (hθ : ContinuousAt θ t₀) {W' : Set X'.Srf.S} (hW' : IsOpen W') (hs : X'.freePts ⊆ W') :
    ∃ W : Set X.Srf.S, IsOpen W ∧ X.freePts ⊆ W ∧ ∀ᶠ t in 𝓝 t₀, MapsDeep (Φ t) W W' := by
  have hU := hW'.inter X'.isOpen_offDiscs
  have key : ∀ x ∈ X.freePts, ∃ V : Set X.Srf.S, IsOpen V ∧ x ∈ V ∧ ∀ᶠ t in 𝓝 t₀, ∀ y ∈ V, ∃ y' ∈ W' ∩ X'.offDiscs, (Φ t).φ.φ (pr (p t) y) = pr (p' t) y' := fun x hx => by
    obtain ⟨e, h1⟩ := exists_pieceLift (hp := hp') (hp' := hp) (Φ := fun t => (Φ t).symm) (SmoothFamilyAt.symm h)
    obtain ⟨c', x⟩ := x
    obtain ⟨c, rfl⟩ := e.surjective c'
    have hxd := mem_dom_of_offDiscs (hp t₀) (X.freePts_offDiscs hx)
    obtain ⟨F, f1, -, f3⟩ := h1 c x hxd fun h => Set.disjoint_left.1 X.hB.free_nodal (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr) h
    have f4 := f3.self_of_nhds
    have h2 : inPiece X'.Y c (F (θ t₀, x)) ∈ X'.freePts := freePts_of_iso (Φ t₀) hx f4.1 (apply_eq_of_symm f4.2)
    have c1 : ContinuousAt (fun z : T × (X.Y (e c)).S => inPiece X'.Y c (F (θ z.1, z.2))) (t₀, x) :=
      (continuous_sigmaMk (σ := fun c => (X'.Y c).S)).continuousAt.comp (ContinuousAt.comp (g := F) f1.self_of_nhds.continuousAt ((ContinuousAt.comp (g := θ) hθ continuousAt_fst).prodMk continuousAt_snd))
    have h3 := f3.and (c1.eventually (hU.mem_nhds ⟨hs h2, X'.freePts_offDiscs h2⟩))
    rw [nhds_prod_eq] at h3
    obtain ⟨A, hA, V, hV, hAV⟩ := eventually_prod_iff.1 h3
    obtain ⟨V', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 hV
    refine ⟨Sigma.mk (e c) '' V', isOpenMap_sigmaMk _ v2, ⟨x, v3, rfl⟩, hA.mono fun t ht => ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h4 := hAV ht (v1 hy)
    exact ⟨_, h4.2, apply_eq_of_symm h4.1.2⟩
  choose! V v1 v2 v3 using key
  have hfin : X.freePts.Finite := X.hB.finite_neg.union X.hB.finite_pos
  refine ⟨⋃ x ∈ X.freePts, V x, isOpen_biUnion v1, fun x hx => mem_iUnion₂.2 ⟨x, hx, v2 x hx⟩, ?_⟩
  filter_upwards [(hfin.eventually_all).2 v3] with t ht ζ hζ y'' hy'' he
  obtain ⟨y, hy, rfl⟩ := exists_pr (p t) ζ
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hζ y hy rfl)
  obtain ⟨y', hy', h1⟩ := ht x hx y hyx
  rw [← pr_inj_offDiscs (hp' t) hy'.2 hy'' (h1.symm.trans he.symm)]
  exact hy'.1

/-- **The isomorphisms of a core-smooth family near the nodes**: for every open set `W'` around the nodes and interface pairs of `Ψ'(p'(t₀))` there is an open set `W` around those of `Ψ(p(t₀))` with `Φ_t(deep W) ⊆ deep W'` for `t` near `t₀`. -/
theorem exists_deep_nodes (h : SmoothFamilyAt θ p p' (isoRel (hp := hp) (hp' := hp') Φ) t₀) (hθ : ContinuousAt θ t₀) {W' : Set X'.Srf.S} (hW' : IsOpen W') (hs : openNodes (p' t₀) ⊆ W') :
    ∃ W : Set X.Srf.S, IsOpen W ∧ openNodes (p t₀) ⊆ W ∧ ∀ᶠ t in 𝓝 t₀, MapsDeep (Φ t) W W' := by
  classical
  have hfin : (openNodes (p t₀)).Finite := X.Srf.finite_nodalPts.subset inter_subset_left
  suffices H : ∀ᶠ z : Set X.Srf.S × T in (𝓝ˢ (openNodes (p t₀))).smallSets ×ˢ 𝓝 t₀, MapsDeep (Φ z.2) z.1 W' by
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 H
    obtain ⟨V, hV, hVA⟩ := eventually_smallSets.1 hA
    obtain ⟨W, hW, hW1, hW2⟩ := mem_nhdsSet_iff_exists.1 hV
    exact ⟨W, hW, hW1, hB.mono fun t ht => hAB (hVA W hW2) ht⟩
  by_contra hcon
  obtain ⟨𝒰, h𝒰, hbad⟩ : ∃ 𝒰 : Ultrafilter (Set X.Srf.S × T), (𝒰 : Filter (Set X.Srf.S × T)) ≤ (𝓝ˢ (openNodes (p t₀))).smallSets ×ˢ 𝓝 t₀ ∧
      ∀ᶠ z in (𝒰 : Filter (Set X.Srf.S × T)), ¬ MapsDeep (Φ z.2) z.1 W' := by
    let l : Filter (Set X.Srf.S × T) := (𝓝ˢ (openNodes (p t₀))).smallSets ×ˢ 𝓝 t₀ ⊓ 𝓟 {z | ¬ MapsDeep (Φ z.2) z.1 W'}
    have : NeBot l := frequently_mem_iff_neBot.1 (not_eventually.1 hcon)
    exact ⟨Ultrafilter.of l, (Ultrafilter.of_le l).trans inf_le_left, (Ultrafilter.of_le l).trans inf_le_right (mem_principal_self _)⟩
  have hsm : Tendsto (fun z : Set X.Srf.S × T => z.1) 𝒰 (𝓝ˢ (openNodes (p t₀))).smallSets := tendsto_fst.mono_left h𝒰
  have ht : Tendsto (fun z : Set X.Srf.S × T => z.2) 𝒰 (𝓝 t₀) := tendsto_snd.mono_left h𝒰
  -- the points `y'`
  obtain ⟨y₀⟩ : Nonempty X'.Srf.S := by
    obtain ⟨z, hz⟩ := hbad.exists
    unfold MapsDeep at hz
    push Not at hz
    obtain ⟨ζ, -, -⟩ := hz
    exact ⟨(exists_pr (p' z.2) ((Φ z.2).φ.φ ζ)).choose⟩
  have hy : ∀ z : Set X.Srf.S × T, ∃ y' : X'.Srf.S, ¬ MapsDeep (Φ z.2) z.1 W' →
      y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' z.2).1) ∧ y' ∉ W' ∧ (Φ z.2).symm.φ.φ (pr (p' z.2) y') ∈ deep (p z.2) z.1 := fun z => by
    by_cases hz : MapsDeep (Φ z.2) z.1 W'
    · exact ⟨y₀, fun h => absurd hz h⟩
    · unfold MapsDeep at hz
      push Not at hz
      obtain ⟨ζ, h1, h2⟩ := hz
      have h2' : ¬ ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' z.2).1), pr (p' z.2) y = (Φ z.2).φ.φ ζ → y ∈ W' := h2
      push Not at h2'
      obtain ⟨y', a1, a2, a3⟩ := h2'
      exact ⟨y', fun _ => ⟨a1, a3, by rw [symm_apply_eq a2.symm]; exact h1⟩⟩
  choose y' hy' using hy
  obtain ⟨e, h1⟩ := exists_pieceLift (hp := hp) (hp' := hp') (Φ := Φ) h
  obtain ⟨c', hc'⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ z in (𝒰 : Filter (Set X.Srf.S × T)), ∃ c', (y' z).1 = c' from .of_forall fun z => ⟨_, rfl⟩)
  obtain ⟨c, rfl⟩ := e.surjective c'
  let q : Set X.Srf.S × T → (X'.Y (e c)).S := fun z => pieceRetr X'.Y (e c) (y' z)
  have hq : ∀ᶠ z in (𝒰 : Filter (Set X.Srf.S × T)), (⟨e c, q z⟩ : X'.Srf.S) = y' z := hc'.mono fun z hz => by
    have k : ∀ w : X'.Srf.S, w.1 = e c → (⟨e c, pieceRetr X'.Y (e c) w⟩ : X'.Srf.S) = w := by
      rintro ⟨_, w⟩ rfl; rw [pieceRetr_mk]
    exact k _ hz
  have hcc : Tendsto (fun z : Set X.Srf.S × T => (gpar (p' z.2) (e c)).toPlumbing) 𝒰 (𝓝 (gpar (p' t₀) (e c)).toPlumbing) := by
    obtain ⟨e₁, -, h2⟩ := smoothFamilyAt_iff.1 h
    obtain ⟨c₁, hc₁⟩ := e₁.surjective (e c)
    rw [← hc₁]
    exact ((h2 c₁).par'.continuousAt hθ).tendsto.comp ht
  have hqd : ∀ᶠ z in (𝒰 : Filter (Set X.Srf.S × T)), q z ∈ (X'.disks (e c)).dom (gpar (p' z.2) (e c)).toPlumbing := by
    filter_upwards [hq, hbad] with z a b
    exact (mem_dom_piece (hp' z.2)).1 (a ▸ (hy' z b).1)
  obtain ⟨p₁, b1, q', b2, b3, b4⟩ := exists_good_rep hcc hqd
  have b1' := (mem_dom_piece (hp' t₀)).2 b1
  by_cases hn : p₁ ∈ nodalPts (X'.Y (e c))
  · have h2 : Tendsto (fun z => (⟨e c, q z⟩ : X'.Srf.S)) 𝒰 (𝓝 ⟨e c, p₁⟩) := (continuous_sigmaMk (σ := fun c => (X'.Y c).S)).continuousAt.tendsto.comp (b4 hn)
    obtain ⟨z, a1, a2, a3⟩ := ((h2.eventually (hW'.mem_nhds (hs ⟨mem_nodalPts_sigma.2 hn, b1'⟩))).and (hq.and hbad)).exists
    exact (hy' z a3).2.1 (a2 ▸ a1)
  · obtain ⟨F, f1, f2, f3⟩ := h1 c p₁ b1' fun h => hn (mem_nodalPts_sigma.1 h)
    have hlim : Tendsto (fun z : Set X.Srf.S × T => (z.2, q' z)) 𝒰 (𝓝 (t₀, p₁)) := ht.prodMk_nhds b2
    have c1 : ContinuousAt (fun z : T × (X'.Y (e c)).S => inPiece X.Y c (F (θ z.1, z.2))) (t₀, p₁) :=
      (continuous_sigmaMk (σ := fun c => (X.Y c).S)).continuousAt.comp (ContinuousAt.comp (g := F) f1.self_of_nhds.continuousAt ((ContinuousAt.comp (g := θ) hθ continuousAt_fst).prodMk continuousAt_snd))
    have hdis : Disjoint (𝓝ˢ (openNodes (p t₀))) (𝓝 (inPiece X.Y c (F (θ t₀, p₁)))) := disjoint_nhdsSet_nhds.2 fun h => f2 ((hfin.isClosed.closure_eq ▸ h).1)
    obtain ⟨V, hV, V', hV', hVV⟩ := Filter.disjoint_iff.1 hdis
    obtain ⟨z, a1, a2, a3, a4, a5, a6⟩ := ((hsm.eventually (eventually_smallSets_subset.2 hV)).and ((hlim.eventually (c1.eventually hV')).and ((hlim.eventually f3).and (b3.and (hq.and hbad))))).exists
    have k1 : (Φ z.2).symm.φ.φ (pr (p' z.2) (y' z)) = pr (p z.2) (inPiece X.Y c (F (θ z.2, q' z))) := by
      refine symm_apply_eq (a3.2.trans ?_)
      rw [← a5]; exact (pr_eq_iff (hp' z.2)).2 a4
    exact Set.disjoint_left.1 hVV (a1 ((hy' z a6).2.2 _ a3.1 k1.symm)) a2

end ChartData

end SFT
