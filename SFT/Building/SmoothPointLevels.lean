import SFT.Building.GluedTarget
import SFT.Building.BuildingFredholm

/-!
# The points of a chart on level `m` are buildings of class `(3 + m, δ_m)`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2, Lecture 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9.

* `exists_glued_endRep_level`, **`isRegular_glueBuilding_level`**: the regularity of the glued data on level `l`, if the map `ũ` is on level `l`.
* `BuildingData.IsBuilding.of_isRegular`: a building with the regularity of level `l` is a building of level `l`: the other conditions do not contain the class.
* **`ChartData.isLevel_glued`**: a point `p` of the space of a chart, which is on level `l`, gives a building `Ψ(p)` on level `l`.
* **`smoothPointsAreSmooth`**: at the smooth points of the charts `Ψ(p)` is of all classes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The regularity of the glued data on level `l` -/

section Reg

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  [CompactSpace Q] [T2Space Q] {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {R : TargetProj L} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {x : (GSp δ hB N) 0} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hx : x ∈ tgtDom hβ 𝔅 R hB) (ht : tgt hβ 𝔅 R hB x = x) {l : ℕ}

include hx ht

/-- **The asymptotic form of the glued map at a puncture**, in the coordinate of `S`: the one of `ũ`, the constant shifted. -/
theorem exists_glued_endRep_level (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2)
    (e : PEnd B) {P : orbits H} (hd : e.pt ∈ MultiDisks.core 𝔅.𝒟 (gluePar x)) {c : ℝ} {γ : EmbeddedLoop E Q}
    (h3 : (NodedSurface.sigma Y).EndRep (3 + l) ((δ.δ l).δ (some P)) e.sgn P.1 (fun y => (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) y).1) (qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2)) (𝔅.chart e.pt) c γ) :
    ∃ φ', (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsHolChart φ' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk e.pt) ∧
      (∀ v, (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).dφ φ' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk e.pt) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk e.pt v) =
        (NodedSurface.sigma Y).dφ (𝔅.chart e.pt) e.pt v) ∧
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).EndRep (3 + l) ((δ.δ l).δ (some P)) e.sgn P.1 (glueBuilding β 𝔅 L hk x).a (glueBuilding β 𝔅 L hk x).u φ'
        (c + gluedShift x.1 (flo hB e.pt)) γ := by
  have hkp : ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 e.pt, (k y.1).J y.2 = (Y y.1).j.J y.2 := by
    rcases free_or_nodal (Or.inl e.pt_mem) with hz | hz
    · exact hkf _ hz
    · exact eventually_agrees_nodal (𝒟 := 𝔅.𝒟) hk hz
  have hK : e.pt ∈ Kept 𝔅 x := kept_of_offGlued (fun j h0 => by linarith [three_lt_pair hx.1.1 j h0]) ((offGlued_iff (mem_glueDom_of_tauDom hx.1.1)).2 hd)
  obtain ⟨φ', h1, h2, h2'⟩ := exists_coreChart hk hd hkp (chart_hol (𝔅 := 𝔅) e.pt)
  obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_mem
    (((hB.eventually_punct e.pt).mono fun _ h => h.1).and (nhdsWithin_le_nhds (eventually_glue_local hk hx ht hK)))
  refine ⟨φ', h1, h2', ⟨h3.a_cls.congr (s₁ := s) fun p hp => ?_, fun F hF => (h3.u_cls F hF).congr (s₁ := s) fun p hp => ?_⟩⟩
  · rw [h2, show (glueBuilding β 𝔅 L hk x).a _ = _ from ((hs p hp).2.2 (hs p hp).2.1).1]
    ring
  · rw [h2, show (glueBuilding β 𝔅 L hk x).u _ = _ from ((hs p hp).2.2 (hs p hp).2.1).2]

/-- **The glued data of a point of the image of `P` are regular on level `l`**, if `ũ` is on level `l`: the map is of class `H^{3+l}_loc`, of class `(3 + l, δ_l)` at the nodes, and asymptotic to the orbits at the
punctures. -/
theorem isRegular_glueBuilding_level (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2)
    {m : NPar B} (hf : IsMapWith 𝔅 L δ l m (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2))) :
    (glueBuilding β 𝔅 L hk x).IsRegular (3 + l) (δ.δ l).δ := by
  have hxg := mem_glueDom_of_tauDom hx.1.1
  have h3l := three_lt_pair hx.1.1
  have hw := pushV_mem_tgtSet hx ht
  set w := pushV 𝔅 R hB x.2.2 with hwdef
  have hu : ∀ y ∉ B.punct, L.emb (qOf 𝔅 L hB w y) = (mapOf δ 𝔅 L hB w y).2 := fun y hy => emb_qOf hw hy
  have hBs := isShape_withAngles 𝔅 x.2.2
  have hadm := admissible_withAngles (𝔅 := 𝔅) hxg
  have hfree := 𝔅.free_subset_core (gluePar x)
  have hDs := isShape_glueBuilding (β := β) (𝔅 := 𝔅) (L := L) hk hxg
  set D := glueBuilding β 𝔅 L hk x with hD
  have hP : ∀ {p}, p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ D.punct ↔ p ∈ B.punct) := fun hp => hBs.proj_mem_glue_punct hk hadm hfree hp
  have hpc : ∀ {p}, p ∈ B.punct → p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := fun h1 h2 => hBs.punct_subset_core hfree ⟨h1, h2⟩
  have hcK : ∀ {p}, p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) → p ∈ Kept 𝔅 x := fun hp => kept_of_offGlued (fun j h0 => by linarith [h3l j h0]) ((offGlued_iff hxg).2 hp)
  have hrep : ∀ ζ ∉ D.punct, ∃ q ∈ Kept 𝔅 x, q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) ∧ q ∉ B.punct ∧ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q = ζ := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    obtain ⟨q, hq, h1, -, h2, -⟩ := exists_kept hk hxg h3l hp
    exact ⟨q, hq, kept_subset_dom hxg h3l hq, h2 fun h => hζ ((hP hp).2 h), h1⟩
  have hnear : ∀ {q}, q ∈ Kept 𝔅 x → q ∉ B.punct → ∀ᶠ y in 𝓝 q, D.a (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = (mapOf δ 𝔅 L hB w y).1 + gluedShift x.1 (flo hB q) ∧
      D.u (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = qOf 𝔅 L hB w y := fun hq hq' => by
    filter_upwards [eventually_glue_local hk hx ht hq, hB.eventually_nhds hq'] with y h1 h2 using h1 h2.1
  have hca : ∀ {q}, q ∉ B.punct → ∀ᶠ y in 𝓝 q, ContinuousAt (fun z => (mapOf δ 𝔅 L hB w z).1) y := fun hq =>
    (hf.eventually_continuousAt (hB := hB) hq).mono fun y hy => continuous_fst.continuousAt.comp hy
  have hcu : ∀ {q}, q ∉ B.punct → ∀ᶠ y in 𝓝 q, ContinuousAt (qOf 𝔅 L hB w) y := fun hq => hf.eventually_continuousAt_u (hB := hB) hu hq
  have hcont : ∀ ζ ∉ D.punct, ContinuousAt D.a ζ ∧ ContinuousAt D.u ζ := fun ζ hζ => by
    obtain ⟨q, hq, hd, hq', rfl⟩ := hrep ζ hζ
    refine ⟨(MultiDisks.continuousAt_iff_comp_proj hk hd).2 ?_, (MultiDisks.continuousAt_iff_comp_proj hk hd).2 ?_⟩
    · exact ((hca hq').self_of_nhds.add continuousAt_const).congr ((hnear hq hq').mono fun y hy => hy.1.symm)
    · exact (hcu hq').self_of_nhds.congr ((hnear hq hq').mono fun y hy => hy.2.symm)
  have hcev : ∀ {ζ}, ζ ∉ D.punct → ∀ᶠ y in 𝓝 ζ, ContinuousAt D.a y ∧ ContinuousAt D.u y := fun hζ =>
    Filter.Eventually.mono (hDs.finite_punct.isClosed.isOpen_compl.mem_nhds hζ) fun y hy => hcont y hy
  have hends : ∀ (e : PEnd B) (P : orbits H), e.pt ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → B.orbit e.pt = some P →
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).HasEnd (3 + l) ((δ.δ l).δ (some P)) e.sgn P.1 D.a D.u (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk e.pt) := fun e P hd hPo => by
    obtain ⟨γ, hγ, -, h3⟩ := hf.endRep_u (hB := hB) hu e hPo
    obtain ⟨φ', h1, -, h2⟩ := exists_glued_endRep_level hk hx ht hkf e (hpc e.pt_mem hd) h3
    exact h2.hasEnd e.isEndSign (Nat.le_add_right 3 l) h1 (loopRot_mem hγ _)
  refine ⟨fun ζ hζ => (hcont ζ hζ).1.continuousWithinAt, fun ζ hζ => (hcont ζ hζ).2.continuousWithinAt, fun ζ hζ hn => ?_, fun ζ ζ' hζ => ?_, fun ζ hζ P hPo => ?_,
    fun ζ hζ P hPo => ?_⟩
  · obtain ⟨q, hq, hd, hq', rfl⟩ := hrep ζ hζ
    have hn' : q ∉ (NodedSurface.sigma Y).nodalPts := fun h => hn ((MultiDisks.mem_nodalPts_glued hk).2 ⟨q, h, (MultiDisks.nodal_mem_dom_iff h).1 hd, rfl⟩)
    obtain ⟨h1, h2⟩ := hf.hloc_u (hB := hB) hu hq' hn'
    have h3 := (MultiDisks.eventually_nhds_proj hk hd).1 (hcev hζ)
    have h4 : ∀ᶠ y in 𝓝 q, ContinuousAt (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk) y := by
      filter_upwards [MultiDisks.isOpen_dom.mem_nhds hd] with y hy using MultiDisks.continuousAt_proj hk hy
    refine ⟨isHlocNear_of_proj hk hd ?_ ?_, isHlocNear_of_proj hk hd ?_ ?_⟩
    · filter_upwards [h3, h4] with y hy hy' using ContinuousAt.comp (g := D.a) hy.1 hy'
    · exact (h1.add_const (hca hq') (gluedShift x.1 (flo hB q))).congr_near ((hca hq').mono fun y hy => hy.add continuousAt_const) ((hnear hq hq').mono fun y hy => hy.1)
    · filter_upwards [h3, h4] with y hy hy' using ContinuousAt.comp (g := D.u) hy.2 hy'
    · exact h2.congr_near (hcu hq') ((hnear hq hq').mono fun y hy => hy.2)
  · have hζP := hDs.notMem_punct_of_isNode hζ
    obtain ⟨z, z', h1, h0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 hζ.1
    obtain ⟨hc, hc'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) h1 h0
    have hzP : z ∉ B.punct := fun h => hζP ((hP (MultiDisks.core_subset_dom hc)).2 h)
    have hfl : B.IsNode z z' := by
      refine ⟨h1, ?_⟩
      rcases hB.floor_node z z' h1 with h | h | h
      · exact h
      · exact absurd (Or.inl (Or.inr ⟨z', h⟩)) hzP
      · exact absurd (Or.inr (Or.inr ⟨z', h⟩)) hzP
    have hzP' : z' ∉ B.punct := hB.isShape.notMem_punct_of_isNode ⟨Sym2.eq_swap ▸ h1, hfl.2.symm⟩
    have hzn : z ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, h1, Sym2.mem_mk_left _ _⟩
    have e1 := (hnear (hcK hc) hzP).self_of_nhds
    have e2 := (hnear (hcK hc') hzP').self_of_nhds
    have e3 : mapOf δ 𝔅 L hB w z = mapOf δ 𝔅 L hB w z' := hf.node z z' h1 hzP
    have e4 : flo hB z = flo hB z' := Fin.ext hfl.2
    obtain ⟨φ', h2, h3, -⟩ := exists_coreChart hk hc (eventually_agrees_nodal (𝒟 := 𝔅.𝒟) hk (nodal_piece.1 hzn)) (chart_hol (𝔅 := 𝔅) z)
    obtain ⟨h4, h5⟩ := hf.class_u (hB := hB) hu hzP hzn
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) z).exists_polar_mem_nhds (hnear (hcK hc) hzP)
    refine ⟨isClassNear_of_endClass ((δ.δ l).pos _).le h2 ((hcev hζP).mono fun _ h => h.1) ?_,
      isClassNear_of_endClass ((δ.δ l).pos _).le h2 ((hcev hζP).mono fun _ h => h.2) ?_, ?_, ?_⟩
    · refine P1WiEnd.congr (s₁ := s) h4 fun p hp => ?_
      simp only [h3, (hs p hp).1, e1.1, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      ring
    · rw [e1.2]
      refine P1WiEnd.congr (s₁ := s) h5 fun p hp => ?_
      simp only [h3, (hs p hp).2]
    · rw [e1.1, e2.1, e3, e4]
    · rw [e1.2, e2.2]
      exact L.embedding.injective (by rw [hu _ hzP, hu _ hzP', e3])
  · obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := (hBs.glue_posAll hk hadm hfree).subset hζ
    obtain ⟨e, rfl⟩ := PEnd.exists_pt (Or.inl hz : z ∈ B.punct)
    rw [← (e.sgn_eq hB.isShape).1 hz]
    exact hends e P hd ((hBs.glue_orbit hk hfree hd).symm.trans hPo)
  · obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := (hBs.glue_negAll hk hadm hfree).subset hζ
    obtain ⟨e, rfl⟩ := PEnd.exists_pt (Or.inr hz : z ∈ B.punct)
    rw [← (e.sgn_eq hB.isShape).2 hz]
    exact hends e P hd ((hBs.glue_orbit hk hfree hd).symm.trans hPo)

end Reg

/-- The conditions of a building which contain the class are the ones of `IsRegular`. -/
theorem BuildingData.IsBuilding.of_isRegular {X : NodedSurface} {B : BuildingData H X} {κ κ' : ℕ} {d d' : OrbitsStar H → ℝ} (h : B.IsBuilding κ d) (h' : B.IsRegular κ' d') : B.IsBuilding κ' d' :=
  { h with continuousOn_a := h'.continuousOn_a, continuousOn_u := h'.continuousOn_u, regular := h'.regular, nodal := h'.nodal, end_pos := h'.end_pos, end_neg := h'.end_neg }

/-! ## 2. The buildings of a chart -/

section Chart

variable [CompactSpace Q] [T2Space Q]

/-- `(Id × ℛ) ∘ ũ` is on level `l`, if `ũ` is. -/
theorem isMapWith_pushV {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} (𝔅 : BuildingDisks B) {L : BaseLoops B N} (R : TargetProj L) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    {l : ℕ} {v : (ZSp δ hB N) 0} (hv : v ∈ range ((ZSp δ hB N).toBase l)) : IsMapWith 𝔅 L δ l (ZSp.par v) (mapOf δ 𝔅 L hB (pushV 𝔅 R hB v)) := by
  let _ := hB.fintypeFree
  obtain ⟨w, hw⟩ : pushV 𝔅 R hB v ∈ range ((ZSp δ hB N).toBase l) := by
    obtain ⟨w, rfl⟩ := hv
    exact (isScSmooth_pushV 𝔅 R hB).isSc1.isSc0.mem_range l w (mem_univ _)
  have h1 := isMapWith_mapOf (𝔅 := 𝔅) (L := L) hB l (w.1 : NPar B) w.2
  have h2 : pushV 𝔅 R hB v = ZSp.mk (w.1 : NPar B) (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)).toBase l w.2) :=
    hw.symm.trans ((ScBanach.prod_toBase _ _ l w).trans (Prod.ext (ScBanach.const_toBase _ _ _) rfl))
  have h3 : ZSp.par v = (w.1 : NPar B) := (par_pushV (𝔅 := 𝔅) (R := R) (hB := hB) v).symm.trans (congrArg ZSp.par h2)
  rw [h2, h3]; exact h1

namespace ChartData

variable {X : ChartData δ}

/-- The levels of the M-polyfold `O` are the levels of the sc-Banach space. -/
theorem mem_levelSet_iff {m : ℕ} (x : X.Space) : x ∈ X.polyfold.levelSet m ↔ x.down.1 ∈ range (X.Sp.toBase m) :=
  MPolyfold.mem_levelSet_iff _ ((saUPolyR X.isScRetract ⟨_, X.center_mem⟩).isChart_of_mem (mem_singleton _)) (mem_univ _)

/-- **A point `p ∈ O` on level `l` gives a building `Ψ(p)` of class `(3 + l, δ_l)`.** -/
theorem isLevel_glued {p : X.Sp 0} (hp : p ∈ X.O) {l : ℕ} (hl : p ∈ range (X.Sp.toBase l)) : (glued p hp).IsLevel δ l := by
  obtain ⟨q, hq⟩ := hl
  have h1 : p.1.2.2 ∈ range ((ZSp δ X.hB X.N).toBase l) := by
    rw [← hq, ScBanach.prod_toBase]
    exact ⟨q.1.2.2, by rw [ScBanach.prod_toBase, ScBanach.prod_toBase]⟩
  have h2 := isRegular_glueBuilding_level (X.𝓕.agrees_parO p) (tgtDom_of_mem hp) (mem_O_iff.1 hp).1.2.2.2.1 (fun z hz => X.𝓕.agrees_free (X.𝓕.parO p) hz) (isMapWith_pushV X.𝓕.𝔅 X.R X.hB h1)
  exact Building.isLevel_iff.2 ((isBuilding hp).of_isRegular h2)

end ChartData

/-- **The smooth points of the charts are buildings of all classes** (`SmoothPointsAreSmooth`). -/
theorem smoothPointsAreSmooth {𝒞 : ChartData δ → Prop} : SmoothPointsAreSmooth δ 𝒞 := fun _ x hx m =>
  ChartData.isLevel_glued x.down.2 ((ChartData.mem_levelSet_iff x).1 (mem_iInter.1 hx m))

end Chart

end SFT
