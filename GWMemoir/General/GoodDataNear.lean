import GWMemoir.General.GoodDiscsNearbyMap
import GWMemoir.General.SmoothCentreThrough
import GWMemoir.General.GoodParameters

/-!
# Good data centred at a smooth stable map near a given stable map: Theorem 3.8

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.8 (p. 67): let
`α = (S, j, M, D, u)` be a stable map of class `(3, δ₀)`.  There are a stable map
`α' = (S, j, M, D, u')` with smooth `u'` and good data for `α'` such that `α` and `α'` have the same
automorphisms and `u = exp_{u'}(η)` with a section `η` in the open set `U` of the good data.  The
section `η` is invariant under the automorphisms, and `η(z) ∈ H_{u'(z)}` for `z ∈ Σ`; in fact `u' = u`
at the points of `Σ`.

* `GoodDiscs.goodDataOfOpen`: good data with a set `U` which contains given invariant sections.
* `GoodDiscs.eventually_isSmallSection_near`: the sections near `η` satisfy the conditions (5), (8).
* **`exists_goodData_near`** (Theorem 3.8).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodDiscs

/-! ## 1. The set `U` -/

section Open

variable (G : GoodDiscs α) {A : HolAtlas (E := E) α.dom α.u} (hc : IsCentre A δ)
  (h1 : ∀ x, A.neck x = G.family.𝒟.chart x) (h2 : ∀ x, A.neckQ x = G.T.chart (α.u x.1)) {σ : ℝ}
  (h3 : A.DeepNecks σ G.stabSet) [T2Space Q] {V : Set (hc.sections 0)} (hVo : IsOpen V)
  (h0V : 0 ∈ V) (hV : ∀ v ∈ V, G.IsSmallSection (hc.sec v))

/-- **Good data with the open set `U = ⋂_g g⁻¹(V)`**, for an open set `V ∋ 0` of small sections. -/
def goodDataOfOpen : GoodData α :=
  have hUV : ∀ v ∈ ⋂ g : StableMap.Iso α α, hc.act g 0 ⁻¹' V, v ∈ V := fun v hv => by
    have h4 : hc.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv 1
    have h5 : hc.act (1 : StableMap.Iso α α) 0 v = v := hc.push_refl v
    rwa [h5] at h4
  { toGoodDiscs := G
    A := A
    centre := hc
    neck_eq := h1
    neckQ_eq := h2
    σ := σ
    deep := h3
    U := ⋂ g : StableMap.Iso α α, hc.act g 0 ⁻¹' V
    isOpen_U := by
      have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
      exact isOpen_iInter_of_finite fun g => hVo.preimage (hc.act g 0).continuous
    zero_mem_U := mem_iInter.2 fun g => by
      rw [mem_preimage, map_zero]; exact h0V
    invariant_U := fun g v hv => mem_iInter.2 fun g' => by
      have h4 : hc.act (g' * g) 0 v ∈ V := mem_iInter.1 hv (g' * g)
      have h5 : hc.act (g' * g) 0 v = hc.act g' 0 (hc.act g 0 v) :=
        hc.push_trans hc hc g.φ g.comm g'.φ g'.comm v
      rwa [h5] at h4
    inDomain := fun v hv => (hV v (hUV v hv)).1
    small := fun v hv => (hV v (hUV v hv)).2.1
    slice_U := fun v hv => (hV v (hUV v hv)).2.2 }

/-- An invariant section in `V` lies in `U`. -/
lemma mem_goodDataOfOpen_U {t : hc.sections 0} (ht : t ∈ V)
    (hinv : ∀ g : StableMap.Iso α α, hc.act g 0 t = t) :
    t ∈ (G.goodDataOfOpen hc h1 h2 h3 hVo h0V hV).U := mem_iInter.2 fun g => by
  rw [mem_preimage, hinv g]; exact ht

end Open

/-! ## 2. The sections near `η` -/

section Near

variable {G : GoodDiscs α} {v : C(α.dom.S, Q)} (n : G.IsNear v) (h : IsStableMapOn α v)
  {A : HolAtlas (E := E) (replaceMap α v h).dom (replaceMap α v h).u} (hc : IsCentre A δ)
  {t : hc.sections 0} (hO : InDomain G.L v (hc.sec t)) (he : expMap G.L v (hc.sec t) = α.u)

include n in
lemma mem_maximalAtlas_chart {w : Q} (hw : w ∈ sliceValues α G.stabSet) :
    G.T.chart w ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
  (G.T.chart w).mem_maximalAtlas_of_contMDiffOn (G.T.smooth w hw).smooth (G.T.smooth w hw).smooth_symm

include n he in
/-- In the charts at the nodal values and at the points of `u(Σ)` the section `η` is the difference of
the maps `u` and `v`. -/
lemma rd_sec_eq {w : Q} (hw : w ∈ sliceValues α G.stabSet) {p : α.dom.S}
    (hv : v p ∈ chartBall (G.T.chart w) (1 / 2)) :
    HolAtlas.rd (G.T.chart w) (v p) (hc.sec t p) = G.T.chart w (α.u p) - G.T.chart w (v p) := by
  have h1 : α.u p = chartAdd (G.T.chart w) (vecAt v (hc.sec t) p) := by
    rw [← he]
    exact G.ex_eq w hw _ hv.1 ((mem_ball_zero_iff.1 hv.2).trans (by norm_num))
  rw [h1, chartAdd, (G.T.chart w).right_inv (by rw [G.T.target_univ w hw]; exact mem_univ _)]
  exact (add_sub_cancel_left _ _).symm

include n hO he in
/-- **The sections near `η`, `u = exp_v(η)`, satisfy the conditions (5) and (8) of Definition 3.6** for the
good discs of `(S, j, M, D, v)`. -/
theorem eventually_isSmallSection_near [T2Space Q] (hG : G.HasRoom) :
    ∀ᶠ w in 𝓝 t, (G.replace n h).IsSmallSection (hc.sec w) := by
  have hvc : Continuous v := v.continuous
  have hwn : ∀ x : nodalPts α.dom, α.u x.1 ∈ sliceValues α G.stabSet := fun x =>
    mem_image_of_mem _ (Or.inl x.2)
  have hvn : ∀ x : nodalPts α.dom, v x.1 = α.u x.1 := fun x => n.eq_special x.1 (Or.inr x.2)
  have hdisk : ∀ x, ∀ p ∈ G.𝒟.cdisk x 1, v p ∈ chartBall (G.T.chart (α.u x.1)) (1 / 2) :=
    fun x p hp => n.nodal x hp.1
  -- (5)
  have e1 : ∀ᶠ w in 𝓝 t, ∀ y ∈ (univ : Set α.dom.S), vecAt v (hc.sec w) y ∈ G.L.O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    exact (HolAtlas.continuousAt_vecAt (A := A) (h0 := hc.pos.le) (hmono := hc.mono) hvc t
      y).preimage_mem_nhds (G.L.isOpen.mem_nhds (hO y))
  have hsub : Tendsto (fun w : hc.sections 0 => (w - t).1) (𝓝 t) (𝓝 (0 : _)) := by
    have a1 : Tendsto (fun w : hc.sections 0 => w - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto (f := fun w => w - t) t
    exact ((continuous_subtype_val (p := fun x => x ∈ A.sectionSpace δ hc.pos.le hc.mono)).tendsto
      (0 : hc.sections 0)).comp a1
  have hfn := (finite_nodalPts α.dom).to_subtype
  have e2 : ∀ᶠ w in 𝓝 t, ∀ x : nodalPts α.dom, ∀ η : Section E α.dom, IsContSection v η →
      HolAtlas.IsRep (A := A) (h0 := hc.pos.le) (hmono := hc.mono) η (w - t).1 →
        ∀ y ∈ G.𝒟.cdisk x 1, ‖HolAtlas.rd (G.T.chart (α.u x.1)) (v y) (η y)‖ < 1 / 4 :=
    eventually_all.2 fun x => hsub.eventually (HolAtlas.eventually_norm_rd_lt (A := A)
      (h0 := hc.pos.le) (hmono := hc.mono) hvc (mem_maximalAtlas_chart n (hwn x))
      (SmallDiskStructure.isClosed_cdisk x le_rfl) (fun y hy => (hdisk x y hy).1) (by norm_num))
  -- (8)
  obtain ⟨ε, hε, hslice⟩ := G.slice_near
  have e3 : ∀ᶠ w in 𝓝 t, ∀ z ∈ G.stabSet, ∀ η : Section E α.dom, IsContSection v η →
      HolAtlas.IsRep (A := A) (h0 := hc.pos.le) (hmono := hc.mono) η w.1 →
        ∀ y ∈ closedBall (0 : ℂ) G.r, expMap G.L v η ((G.κ z).symm y) ∈
            (G.T.chart (α.u z)).source ∧
          ‖G.T.chart (α.u z) (expMap G.L v η ((G.κ z).symm y)) -
            G.T.chart (α.u z) (expMap G.L v (hc.sec t) ((G.κ z).symm y))‖ < ε ∧
          ‖fderiv ℝ (fun y => G.T.chart (α.u z) (expMap G.L v η ((G.κ z).symm y))) y -
            fderiv ℝ (fun y => G.T.chart (α.u z) (expMap G.L v (hc.sec t) ((G.κ z).symm y))) y‖
              < ε := by
    refine (G.stab.finite.eventually_all).2 fun z hz => ?_
    exact HolAtlas.eventually_close_near_new_disc (A := A) (h0 := hc.pos.le) (hmono := hc.mono) G.L
      hc.smooth hc.regular hc.sep hc.lt (G.κ z) (G.κ_hol z hz) (G.κ_target z hz)
      ((G.κ_special z hz).mono_right subset_union_right)
      (mem_maximalAtlas_chart n (mem_image_of_mem _ (Or.inr hz))) (fun y hy => (n.stab z hz hy).1)
      (hc.isContSection_sec t) (hc.isRep_sec t) hO
      (fun y hy => by rw [he]; exact (hG.stab z hz hy).1)
      (G.r_le.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))) hε
  filter_upwards [e1, e2, e3] with w a1 a2 a3
  have hOw : InDomain G.L v (hc.sec w) := fun y => a1 y (mem_univ y)
  refine ⟨hOw, ⟨⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x p hp => ?_⟩, fun x => ?_,
    fun x p hp => ?_, fun x p hp => ?_⟩, fun z hz => ?_⟩
  · change G.T.chart (v x.1) ∈ _
    rw [hvn x]; exact mem_maximalAtlas_chart n (hwn x)
  · change (G.T.chart (v x.1)).target = univ
    rw [hvn x]; exact G.T.target_univ _ (hwn x)
  · change G.T.chart (v (partner x).1) = G.T.chart (v x.1)
    rw [h.matching _ _ (pair_mem x)]
  · change v p ∈ (G.T.chart (v x.1)).source
    rw [hvn x]; exact (hdisk x p hp).1
  · change G.L.IsAffineIn (G.T.chart (v x.1))
    rw [hvn x]; exact G.affine _ (hwn x)
  · change ‖G.T.chart (v x.1) (v p)‖ < 1
    rw [hvn x]; exact (mem_ball_zero_iff.1 (hdisk x p hp).2).trans (by norm_num)
  · change ‖HolAtlas.rd (G.T.chart (v x.1)) (v p) (hc.sec w p)‖ ≤ 1
    rw [hvn x]
    have b1 := (a2 x _ (hc.isContSection_sec _) (hc.isRep_sec (w - t)) p hp).le
    have b2 : (hc.sec w p : E) = hc.sec (w - t) p + hc.sec t p := by
      rw [map_sub]; exact (sub_add_cancel _ _).symm
    have b3 := rd_sec_eq n h hc he (hwn x) (hdisk x p hp)
    have b4 := (mem_ball_zero_iff.1 (hG.nodal x hp.1).2).le
    have b5 := (mem_ball_zero_iff.1 (hdisk x p hp).2).le
    rw [b2, map_add, b3]
    refine (norm_add_le _ _).trans ?_
    have b6 := norm_sub_le (G.T.chart (α.u x.1) (α.u p)) (G.T.chart (α.u x.1) (v p))
    linarith
  · refine SliceProperty.replace n h hz (hslice z hz _ fun y hy => ?_)
    obtain ⟨b1, b2, b3⟩ := a3 z hz _ (hc.isContSection_sec w) (hc.isRep_sec w) y hy
    rw [he] at b2 b3
    have hyt := G.κ_target z hz (closedBall_subset_closedBall (G.r_le.trans one_le_two) hy)
    have hyn : (G.κ z).symm y ∉ nodalPts α.dom := fun hn =>
      disjoint_left.1 (G.κ_special z hz) ((G.κ z).map_target hyt) (Or.inr hn)
    exact ⟨(contMDiffAt_expMap hc.pos.le (hc.regular.cls 0) (hc.secClass_sec w) hOw
      hyn).mdifferentiableAt one_ne_zero, b1, b2.le, b3.le⟩

end Near

end GoodDiscs

/-! ## 3. Theorem 3.8 -/

/-- **Theorem 3.8.**  Let `α = (S, j, M, D, u)` be a stable map of class `(3, δ₀)` into a closed manifold,
`0 < δ₀ < δ₁ < ⋯ < 2π`, and `Σ` a stabilization of `α`.  There are a map `v : S → Q` and good data for
the stable map `(S, j, M, D, v)` with the same `Σ`, and an element `t` of the open set `U` of the good
data, whose section `η` satisfies

* `u = exp_v(η)`;
* `η` is invariant under the automorphism group;
* `η(z) ∈ H_{v(z)}` for `z ∈ Σ`.

An automorphism of `(S, j, M, D)` preserves `v` if and only if it preserves `u`.  (The map `v` is smooth, as
part of the good data.)  The hypothesis is the memoir's Theorem 2.13, for unordered marked points. -/
theorem exists_goodData_near [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) :
    ∃ (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) (D : GoodData (replaceMap α v h))
      (t : D.centre.sections 0), D.stabSet = A ∧ t ∈ D.U ∧
      expMap D.L v (D.centre.sec t) = α.u ∧
      (∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), D.centre.act g 0 t = t) ∧
      (∀ z ∈ D.stabSet, (D.centre.sec t z : E) ∈ D.T.tangent (v z) (v z)) ∧
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p := by
  obtain ⟨G, rfl, hG⟩ := exists_goodDiscs_with_room h213 α hA
  obtain ⟨ε, hε, hnear⟩ := G.exists_isNear hG
  obtain ⟨ε₀, hε₀, hρ⟩ := exists_expRadius G.L G.g
  obtain ⟨ρ, -⟩ := hρ ε₀ hε₀ le_rfl
  have := finite_autGroup le_rfl α
  have := G.stab.finite.to_subtype
  have hαcl : MapClass (E := E) 3 (δ 0) α.u := StableMap.mapClass le_rfl h0.le α
  have hsp : α.dom.special.Finite := (finite_range α.dom.marked).union (finite_nodalPts α.dom)
  have hspi : ∀ g : α.dom.Iso α.dom, ∀ z ∈ α.dom.special, g.φ z ∈ α.dom.special := by
    rintro g _ (⟨i, rfl⟩ | hz)
    · exact Or.inl ⟨i, (g.marked i).symm⟩
    · exact Or.inr ((isoMap_mem_nodalPts_iff g).2 hz)
  obtain ⟨v, hvs, hvi, hvN, hvP, hvC, η, hη, hO, he, hηi, hηm⟩ := exists_smooth_centre_through ρ h0.le
    hmono hlt hαcl (G := autGroup α) ⟨fun g hg => hg, α.matching⟩
    (P := G.stabSet ∪ α.dom.special) (G.stab.finite.union hsp)
    (fun g hg z hz => hz.imp (fun hz => G.stab.apply_mem ⟨g, hg⟩ hz) (hspi g z)) (I := G.stabSet)
    (fun z => G.κ z.1) (fun z => G.κ_hol z.1 z.2) (fun z => G.κ_target z.1 z.2)
    (fun z => (G.κ_special z.1 z.2).mono_right subset_union_right)
    (fun z => G.T.chart (α.u z.1))
    (fun z => (G.T.chart _).mem_maximalAtlas_of_contMDiffOn
      (G.T.smooth _ (mem_image_of_mem _ (Or.inr z.2))).smooth
      (G.T.smooth _ (mem_image_of_mem _ (Or.inr z.2))).smooth_symm)
    (fun z y hy => (mapsTo_closure_chartBall α.continuous
      (G.T.target_univ _ (mem_image_of_mem _ (Or.inr z.2))) (hG.stab z.1 z.2) hy).1)
    (G.r_le.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))) hε hnear
  have n : G.IsNear v := hvN (fun z hz => hvP z (Or.inl hz)) (fun z hz => hvP z (Or.inr hz))
    (fun z hz y hy => ⟨(hvs.contMDiffAt).mdifferentiableAt (by simp), (hvC ⟨z, hz⟩ y hy).1,
      (hvC ⟨z, hz⟩ y hy).2.1.le, (hvC ⟨z, hz⟩ y hy).2.2.le⟩) fun F hF => hvi.inv F hF
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => h0.le.trans (hmono.monotone (Nat.zero_le k))
  have hvcl : MapClass (E := E) 3 (δ 0) v :=
    (IsRegularMap.of_contMDiff hvs hvi.matching hδ0 hlt).cls 0
  let s := smoothStableMap h0 (hlt 0).le α hvcl hvi.matching hη hO he
  have h : IsStableMapOn α v := ⟨s.nodal, s.regular, s.matching, s.area_nonneg, s.stable⟩
  obtain ⟨B, σ, hc, k1, k2, k3⟩ := (G.replace n h).exists_atlas hvs h0 hmono hlt
  obtain ⟨t, ht⟩ := hc.exists_sec_eq hηm hη
  have hOt : InDomain G.L v (hc.sec t) := by rw [ht]; exact hO
  have het : expMap G.L v (hc.sec t) = α.u := by rw [ht]; exact he
  -- the open set `V`
  let P : hc.sections 0 → Prop := fun w => (G.replace n h).IsSmallSection (hc.sec w)
  have hVo : IsOpen {w | ∀ᶠ w' in 𝓝 w, P w'} := isOpen_setOfPred_eventually_nhds
  have h0V : (0 : hc.sections 0) ∈ {w | ∀ᶠ w' in 𝓝 w, P w'} :=
    (G.replace n h).eventually_isSmallSection hc
  have htV : t ∈ {w | ∀ᶠ w' in 𝓝 w, P w'} :=
    GoodDiscs.eventually_isSmallSection_near n h hc hOt het hG
  have hinv : ∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), hc.act g 0 t = t := fun g => by
    refine (hc.push_eq_iff hc g.φ g.comm t t).2 ?_
    rw [ht]
    have hg : g.φ ∈ autGroup α := (n.preserves_iff g.φ).1 g.comm
    funext z
    have h5 := hηi g.φ hg (g.φ.φ.symm z)
    have h6 : g.φ.φ (g.φ.φ.symm z) = z := g.φ.φ.apply_symm_apply z
    rw [h6] at h5
    exact h5.symm
  refine ⟨v, h, (G.replace n h).goodDataOfOpen hc k1 k2 k3 hVo h0V fun w hw => hw.self_of_nhds, t, rfl,
    GoodDiscs.mem_goodDataOfOpen_U _ hc k1 k2 k3 hVo h0V _ htV hinv, het, hinv, fun z hz => ?_,
    n.preserves_iff⟩
  change (hc.sec t z : E) ∈ G.T.tangent (v z) (v z)
  have hz' : z ∈ G.stabSet := hz
  have hw : α.u z ∈ sliceValues α G.stabSet := TargetCharts.value_mem hz'
  have h5 := GoodDiscs.rd_sec_eq n h hc het hw (n.stab z hz' (G.κ_mem z hz'))
  rw [n.eq_stab z hz', sub_self] at h5
  rw [n.eq_stab z hz']
  change HolAtlas.rd (G.T.chart (α.u z)) (α.u z) (hc.sec t z) ∈ G.T.subspace (α.u z)
  rw [h5]; exact Submodule.zero_mem _

end GWMemoir.General
