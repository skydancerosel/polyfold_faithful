import GWMemoir.General.GoodDataNear
import GWMemoir.General.RegularityExponential

/-!
# Good data with sections within the radius of the exponential map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (5), Lemma 3.7, Theorem 3.8.

In Definition 3.6 the maps `exp_p` are embeddings of the domains `O_p`; the inverse of `(p, v) ↦ (p, exp_p(v))` is
smooth along the vectors in use if the sections in `U` are within a radius of the exponential map
(`GoodData.IsWithinExpRadius`).  Lemma 3.7 and Theorem 3.8 hold with such good data: `U` may be replaced by a
smaller invariant neighbourhood, and in Theorem 3.8 the map `u'` may be chosen so close to `u` that the section
`η` with `u = exp_{u'}(η)` is short.

* `GoodData.metricNorm_sec_lt`: `|η(z)| < ε` for `η ∈ U`, if `(u(z), exp_u(η)(z))` is in the range of the radius `ε`.
* **`GoodData.exists_restrict_isWithinExpRadius`**: the smaller neighbourhood `U'`, which contains a given
  invariant short section; `GoodData.exists_restrict_zero_isWithinExpRadius`: a neighbourhood of `0`.
* `exists_goodData_near_short`: Theorem 3.8 with sections shorter than a given radius;
  **`exists_goodData_near_isWithinExpRadius`**, **`exists_goodData_near_isShort`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-! ## 1. The smaller neighbourhood -/

/-- `exp_p` is injective on `O_p`. -/
private lemma eq_of_ex_eq_of_mem {L : LocalAddition E Q} {x x' : TangentBundle 𝓘(ℝ, E) Q} (hx : x ∈ L.O)
    (hx' : x' ∈ L.O) (hp : x.proj = x'.proj) (he : L.ex x = L.ex x') : x = x' := by
  obtain ⟨p, w⟩ := x
  obtain ⟨p', w'⟩ := x'
  change p = p' at hp
  subst hp
  have h := (L.embedding p).injective (a₁ := ⟨w, hx⟩) (a₂ := ⟨w', hx'⟩) he
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg Subtype.val h))

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- **Sections in `U` whose end points are in the range of the radius are short.** -/
theorem metricNorm_sec_lt (ρ : ExpRadius D.L D.g) {t : D.centre.sections 0} (ht : t ∈ D.U)
    (h : ∀ z, (α.u z, expMap D.L α.u (D.centre.sec t) z) ∈ ρ.pair.target) (z : α.dom.S) :
    metricNorm D.g (vecAt α.u (D.centre.sec t) z) < ρ.ε := by
  have a3 := ρ.metricNorm_log (h z)
  have a5 : ρ.log (α.u z, expMap D.L α.u (D.centre.sec t) z) = vecAt α.u (D.centre.sec t) z :=
    eq_of_ex_eq_of_mem (ρ.subset _ a3) (D.inDomain t ht z) (ρ.log_proj (h z)) (ρ.ex_log (h z))
  rwa [a5] at a3

/-- **A smaller invariant neighbourhood `U'` within the radius of the exponential map**, which contains a given
invariant section `t ∈ U` with `|t(z)| < ε`. -/
theorem exists_restrict_isWithinExpRadius [T2Space Q] (ρ : ExpRadius D.L D.g) {t : D.centre.sections 0} (ht : t ∈ D.U)
    (hinv : ∀ g : StableMap.Iso α α, D.centre.act g 0 t = t)
    (hts : ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec t) z) < ρ.ε) :
    ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
      (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U'),
      (D.restrict U' ho h0 hs hi).IsWithinExpRadius ∧ t ∈ U' := by
  have hsmall : ∀ w : D.centre.sections 0, (∀ z, metricNorm D.g (vecAt α.u (D.centre.sec w) z) < ρ.ε) →
      ∀ᶠ w' in 𝓝 w, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec w') z) < ρ.ε := fun w hw => by
    have h1 : ∀ᶠ w' in 𝓝 w, ∀ y ∈ (univ : Set α.dom.S), vecAt α.u (D.centre.sec w') y ∈
        {x : TangentBundle 𝓘(ℝ, E) Q | metricNorm D.g x < ρ.ε} :=
      isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
        (HolAtlas.continuousAt_vecAt (A := D.A) (h0 := D.centre.pos.le) (hmono := D.centre.mono) α.continuous w
          y).preimage_mem_nhds ((isOpen_lt (continuous_metricNorm D.g) continuous_const).mem_nhds (hw y))
    exact h1.mono fun w' h z => h z (mem_univ z)
  set V : Set (D.centre.sections 0) := {w | ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec w) z) < ρ.ε} with hV
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun w hw => hsmall w hw
  have h0V : (0 : D.centre.sections 0) ∈ V := fun z => by
    rw [map_zero]
    exact (metricNorm_zero D.g (α.u z)).trans_lt ρ.pos
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  refine ⟨D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V,
    D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous),
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩, inter_subset_left,
    fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩, ⟨ρ, fun v hv z => ?_⟩,
    ⟨ht, mem_iInter.2 fun g => by rw [mem_preimage, hinv g]; exact hts⟩⟩
  · have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
    have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
      D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
    rwa [h5] at h4
  · have h4 : D.centre.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv.2 1
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    rw [h5] at h4
    exact h4 z

/-- **After `U` is replaced by a smaller neighbourhood the sections in `U` are within the radius of the exponential
map.** -/
theorem exists_restrict_zero_isWithinExpRadius [CompactSpace Q] [T2Space Q] :
    ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
      (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U'),
      (D.restrict U' ho h0 hs hi).IsWithinExpRadius := by
  obtain ⟨ε₀, hε₀, hρ⟩ := exists_expRadius D.L D.g
  obtain ⟨ρ, -⟩ := hρ ε₀ hε₀ le_rfl
  obtain ⟨U', ho, h0, hs, hi, h, -⟩ := D.exists_restrict_isWithinExpRadius ρ D.zero_mem_U
    (fun g => map_zero _) fun z => by
      rw [map_zero]
      exact (metricNorm_zero D.g (α.u z)).trans_lt ρ.pos
  exact ⟨U', ho, h0, hs, hi, h⟩

end GoodData

/-! ## 2. Theorem 3.8 with short sections -/

section Near

open NodalSurface SmallDiskStructure

/-- **Theorem 3.8 with sections shorter than a given radius.**  Let `α = (S, j, M, D, u)` be a stable map of class
`(3, δ₀)` into a closed manifold and `Σ` a stabilization of `α`.  For each exponential map `L` and metric `g` let a radius
`R(L, g)` be given.  There are a map `v : S → Q`, good data for `(S, j, M, D, v)` whose sections are shorter than
the radius, and an invariant element `t` of the open set `U` whose section `η` satisfies `u = exp_v(η)` and
`η(z) ∈ H_{v(z)}` for `z ∈ Σ`; the automorphisms of `(S, j, M, D)` which preserve `v` are those which preserve `u`. -/
theorem exists_goodData_near_short [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (R : ∀ (L : LocalAddition E Q) (g : RiemMetric E Q), ExpRadius L g)
    (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) :
    ∃ (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) (D : GoodData (replaceMap α v h))
      (t : D.centre.sections 0), D.stabSet = A ∧
      (∀ w ∈ D.U, ∀ z, metricNorm D.g (vecAt v (D.centre.sec w) z) < (R D.L D.g).ε) ∧ t ∈ D.U ∧
      expMap D.L v (D.centre.sec t) = α.u ∧
      (∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), D.centre.act g 0 t = t) ∧
      (∀ z ∈ D.stabSet, (D.centre.sec t z : E) ∈ D.T.tangent (v z) (v z)) ∧
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p := by
  obtain ⟨G, rfl, hG⟩ := exists_goodDiscs_with_room h213 α hA
  obtain ⟨ε, hε, hnear⟩ := G.exists_isNear hG
  let ρ : ExpRadius G.L G.g := R G.L G.g
  have hρN : {w : C(α.dom.S, Q) | ∀ z, (w z, α.u z) ∈ ρ.pair.target} ∈ 𝓝 (GoodDiscs.mapC α) := by
    have h1 : ∀ᶠ w : C(α.dom.S, Q) in 𝓝 (GoodDiscs.mapC α), ∀ z ∈ (univ : Set α.dom.S),
        (w z, α.u z) ∈ ρ.pair.target :=
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
        have h3 : Continuous fun p : C(α.dom.S, Q) × α.dom.S => (p.1 p.2, α.u p.2) :=
          continuous_eval.prodMk (α.continuous.comp continuous_snd)
        exact h3.continuousAt.preimage_mem_nhds (ρ.pair.open_target.mem_nhds (ρ.diag_mem (α.u z)))
    exact h1.mono fun w hw z => hw z (mem_univ z)
  have := finite_autGroup le_rfl α
  have := G.stab.finite.to_subtype
  have hαcl : MapClass (E := E) 3 (δ 0) α.u := StableMap.mapClass le_rfl h0.le α
  have hsp : α.dom.special.Finite := (finite_range α.dom.marked).union (finite_nodalPts α.dom)
  have hspi : ∀ g : α.dom.Iso α.dom, ∀ z ∈ α.dom.special, g.φ z ∈ α.dom.special := by
    rintro g _ (⟨i, rfl⟩ | hz)
    · exact Or.inl ⟨i, (g.marked i).symm⟩
    · exact Or.inr ((isoMap_mem_nodalPts_iff g).2 hz)
  obtain ⟨v, hvs, hvi, ⟨hvN, hvρ⟩, hvP, hvC, η, hη, hO, he, hηi, hηm⟩ := exists_smooth_centre_through ρ h0.le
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
    (G.r_le.trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))) hε (inter_mem hnear hρN)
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
  have hsmall : ∀ w : hc.sections 0, (∀ z, metricNorm G.g (vecAt v (hc.sec w) z) < ρ.ε) →
      ∀ᶠ w' in 𝓝 w, ∀ z, metricNorm G.g (vecAt v (hc.sec w') z) < ρ.ε := fun w hw => by
    have h1 : ∀ᶠ w' in 𝓝 w, ∀ y ∈ (univ : Set α.dom.S), vecAt v (hc.sec w') y ∈
        {x : TangentBundle 𝓘(ℝ, E) Q | metricNorm G.g x < ρ.ε} :=
      isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
        (HolAtlas.continuousAt_vecAt (A := B) (h0 := hc.pos.le) (hmono := hc.mono) v.continuous w
          y).preimage_mem_nhds ((isOpen_lt (continuous_metricNorm G.g) continuous_const).mem_nhds (hw y))
    exact h1.mono fun w' h z => h z (mem_univ z)
  -- `η` is the short logarithm
  have hts : ∀ z, metricNorm G.g (vecAt v (hc.sec t) z) < ρ.ε := fun z => by
    have a1 := hvρ z
    have a2 : vecAt v (logSec ρ v α.u) z = ρ.pair.symm (v z, α.u z) := vecAt_logSec a1
    have a3 : metricNorm G.g (vecAt v (logSec ρ v α.u) z) < ρ.ε := by
      have := ρ.pair.map_target a1
      rw [ρ.source_eq] at this
      rw [a2]; exact this
    have a4 : G.L.ex (vecAt v (logSec ρ v α.u) z) = G.L.ex (vecAt v (hc.sec t) z) :=
      (congrFun (expMap_logSec hvρ) z).trans (congrFun het z).symm
    have a5 := (G.L.embedding (v z)).injective (a₁ := ⟨_, ρ.subset _ a3⟩) (a₂ := ⟨_, hOt z⟩) a4
    have a6 : vecAt v (logSec ρ v α.u) z = vecAt v (hc.sec t) z :=
      Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg Subtype.val a5))
    rwa [a6] at a3
  let P : hc.sections 0 → Prop := fun w => (G.replace n h).IsSmallSection (hc.sec w) ∧
    ∀ z, metricNorm G.g (vecAt v (hc.sec w) z) < ρ.ε
  have hVo : IsOpen {w | ∀ᶠ w' in 𝓝 w, P w'} := isOpen_setOfPred_eventually_nhds
  have h0V : (0 : hc.sections 0) ∈ {w | ∀ᶠ w' in 𝓝 w, P w'} :=
    ((G.replace n h).eventually_isSmallSection hc).and (hsmall 0 fun z => by
      rw [map_zero]
      exact (metricNorm_zero G.g (v z)).trans_lt ρ.pos)
  have htV : t ∈ {w | ∀ᶠ w' in 𝓝 w, P w'} :=
    (GoodDiscs.eventually_isSmallSection_near n h hc hOt het hG).and (hsmall t hts)
  have hinv : ∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), hc.act g 0 t = t := fun g => by
    refine (hc.push_eq_iff hc g.φ g.comm t t).2 ?_
    rw [ht]
    have hg : g.φ ∈ autGroup α := (n.preserves_iff g.φ).1 g.comm
    funext z
    have h5 := hηi g.φ hg (g.φ.φ.symm z)
    have h6 : g.φ.φ (g.φ.φ.symm z) = z := g.φ.φ.apply_symm_apply z
    rw [h6] at h5
    exact h5.symm
  have hkey : ∀ w ∈ ⋂ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h),
      hc.act g 0 ⁻¹' {w | ∀ᶠ w' in 𝓝 w, P w'}, ∀ z, metricNorm G.g (vecAt v (hc.sec w) z) < ρ.ε := fun w hw => by
    have h4 : ∀ᶠ w' in 𝓝 (hc.act (1 : StableMap.Iso (replaceMap α v h) (replaceMap α v h)) 0 w), P w' :=
      mem_iInter.1 hw 1
    have h5 : hc.act (1 : StableMap.Iso (replaceMap α v h) (replaceMap α v h)) 0 w = w := hc.push_refl w
    rw [h5] at h4
    exact h4.self_of_nhds.2
  refine ⟨v, h, (G.replace n h).goodDataOfOpen hc k1 k2 k3 hVo h0V fun w hw => hw.self_of_nhds.1, t,
    rfl, hkey, GoodDiscs.mem_goodDataOfOpen_U _ hc k1 k2 k3 hVo h0V _ htV hinv, het, hinv, fun z hz => ?_,
    n.preserves_iff⟩
  change (hc.sec t z : E) ∈ G.T.tangent (v z) (v z)
  have hz' : z ∈ G.stabSet := hz
  have hw : α.u z ∈ sliceValues α G.stabSet := TargetCharts.value_mem hz'
  have h5 := GoodDiscs.rd_sec_eq n h hc het hw (n.stab z hz' (G.κ_mem z hz'))
  rw [n.eq_stab z hz', sub_self] at h5
  rw [n.eq_stab z hz']
  change HolAtlas.rd (G.T.chart (α.u z)) (α.u z) (hc.sec t z) ∈ G.T.subspace (α.u z)
  rw [h5]; exact Submodule.zero_mem _

/-- **Theorem 3.8 with sections within the radius of the exponential map.** -/
theorem exists_goodData_near_isWithinExpRadius [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) :
    ∃ (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) (D : GoodData (replaceMap α v h))
      (t : D.centre.sections 0), D.IsWithinExpRadius ∧ D.stabSet = A ∧ t ∈ D.U ∧
      expMap D.L v (D.centre.sec t) = α.u ∧
      (∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), D.centre.act g 0 t = t) ∧
      (∀ z ∈ D.stabSet, (D.centre.sec t z : E) ∈ D.T.tangent (v z) (v z)) ∧
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p := by
  choose R hR using fun (L : LocalAddition E Q) (g : RiemMetric E Q) =>
    let ⟨ε₀, h, hρ⟩ := exists_expRadius L g
    hρ ε₀ h le_rfl |>.imp fun _ _ => trivial
  obtain ⟨v, h, D, t, h1, h2, h3⟩ := exists_goodData_near_short h213 R α h0 hmono hlt hA
  exact ⟨v, h, D, t, ⟨_, h2⟩, h1, h3⟩

/-- **Theorem 3.8 with short sections within the radius of the exponential map.**  Let `α = (S, j, M, D, u)` be a stable
map of class `(3, δ₀)` into a closed manifold and `Σ` a stabilization of `α`.  There are a map `v : S → Q`, good data
for `(S, j, M, D, v)` with short sections within the radius of the exponential map, and an invariant element `t` of the
open set `U` whose section `η` satisfies `u = exp_v(η)` and `η(z) ∈ H_{v(z)}` for `z ∈ Σ`; the automorphisms of
`(S, j, M, D)` which preserve `v` are those which preserve `u`. -/
theorem exists_goodData_near_isShort [CompactSpace Q] [T2Space Q] (h213 : Theorem_2_13 Unit .exponential)
    (J : AlmostComplexStructure E Q)
    (α : StableMap om m 3 (δ 0)) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {A : Set α.dom.S} (hA : IsStabilization α A) :
    ∃ (v : C(α.dom.S, Q)) (h : IsStableMapOn α v) (D : GoodData (replaceMap α v h))
      (t : D.centre.sections 0), D.IsShort J ∧ D.IsWithinExpRadius ∧ t ∈ D.U ∧
      expMap D.L v (D.centre.sec t) = α.u ∧
      (∀ g : StableMap.Iso (replaceMap α v h) (replaceMap α v h), D.centre.act g 0 t = t) ∧
      (∀ z ∈ D.stabSet, (D.centre.sec t z : E) ∈ D.T.tangent (v z) (v z)) ∧
      ∀ F : α.dom.Iso α.dom, (∀ p, v (F.φ p) = v p) ↔ ∀ p, α.u (F.φ p) = α.u p := by
  choose R hR using fun (L : LocalAddition E Q) (g : RiemMetric E Q) => exists_radius_transportUnits J L g
  obtain ⟨v, h, D, t, -, h2, h3⟩ := exists_goodData_near_short h213 R α h0 hmono hlt hA
  exact ⟨v, h, D, t, ⟨_, hR _ _, h2⟩, ⟨_, h2⟩, h3⟩

end Near

end GWMemoir.General
