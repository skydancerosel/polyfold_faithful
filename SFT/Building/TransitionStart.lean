import SFT.Building.TargetRetraction
import SFT.Building.GluedLift

/-!
# Two points with the same glued map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 2.21 and Theorem 3.13;
blueprint for the stable buildings, 7.4 (iii) and 12.1 (Step 5).

* **`mem_coreNhd_of_mid`**: the domain of the retraction at one interface depends only on `r`, the parameters and the values of the glued map on the middle loop of the neck.
* **`mem_tauDom_of_glueAt_eq`**: if `x` lies in the domain of `τ`, and `x'` has the same `r`, `a`, the same real parameters and the same glued map, then `x'` lies in the domain of `τ`.
* `translG`: the addition of integers to the real representatives of the angles; **`glueAt_translG`**: the glued map does not change.
* **`exists_translG_tau_eq`**: if `x` lies in the image of `τ`, and `x'` has the same `r`, `a`, the same glued map, the same parameters where `r_m ≠ 0` and the same angles where `r_m = 0`, then
  after the addition of integers `x'` lies in the domain of `τ`, and `τ` maps it to `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. One interface -/

section Core

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ : C(AddCircle (1 : ℝ), RN N)}
  (hγ : ContDiff ℝ ∞ fun t : ℝ => γ (t : AddCircle (1 : ℝ))) {A : AveragingCoordinate γ} {ε : ℝ} (hε : A.GoodRadius ε) (k : ℤ) {T : ℝ}

include hβ in
/-- The middle curve and the shift are determined by the values of the glued map on the middle loop. -/
theorem avg_congr_mid (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} (hp : (r, p) ∈ corePar T) {h h' : (orbitSc N δ h0 hmono) 0} {a : ℂ} (e : coreGl T (r, p) = a) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4)
    (hg : ∀ t, gluedMap β T (expProfile r) γ k a p h' (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t) = gluedMap β T (expProfile r) γ k a p h (midP (glLength_nonneg' ha0 ha) t) (midP_le _ t)) :
    avgCurve δ h0 hmono a h' = avgCurve δ h0 hmono a h ∧ avgShift δ h0 hmono a h' = avgShift δ h0 hmono a h := by
  subst e
  have key : ∀ t, (midVal ha0 ha h' t).1 = (midVal ha0 ha h t).1 ∧ avgCurve δ h0 hmono (coreGl T (r, p)) h' t = avgCurve δ h0 hmono (coreGl T (r, p)) h t := fun t => by
    have h1 := hg t
    rw [gluedMap_mid hβ k hT hr hp h' ha0, gluedMap_mid hβ k hT hr hp h ha0] at h1
    exact ⟨add_left_cancel (congrArg Prod.fst h1), add_left_cancel (congrArg Prod.snd h1)⟩
  refine ⟨ContinuousMap.ext fun t => (key t).2, ?_⟩
  rw [avgShift_eq ha0 ha, avgShift_eq ha0 ha]
  simp only [(key _).1]

/-- **The domain of the retraction** depends only on `r`, `p` and the glued map on the middle loop. -/
theorem mem_coreNhd_of_mid (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} {h h' : (orbitSc N δ h0 hmono) 0} (hx : ((r, p), h) ∈ coreNhd N δ h0 hmono hβ hγ hε k T)
    (ha0 : coreGl T (r, p) ≠ 0)
    (hg : ∀ t, gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h' (midP (glLength_nonneg' ha0 hx.1.1.2) t) (midP_le _ t) =
      gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h (midP (glLength_nonneg' ha0 hx.1.1.2) t) (midP_le _ t)) :
    ((r, p), h') ∈ coreNhd N δ h0 hmono hβ hγ hε k T := by
  have hp : (r, p) ∈ corePar T := hx.1.1
  obtain ⟨e1, e2⟩ := avg_congr_mid hβ k hT hr hp rfl ha0 hp.2 hg
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · change ‖avgCurve δ h0 hmono (coreGl T (r, p)) h'‖ < _
    rw [e1]; exact hx.1.2
  have hP : avgPar hε k (coreGl T (r, p)) p h' = avgPar hε k (coreGl T (r, p)) p h := by
    rw [avgPar, avgPar, avgPhase, avgPhase, e1, e2]
  have h2 := hx.2
  rw [coreMap_eq] at h2 ⊢
  rw [hP]
  have h3 : (r, avgPar hε k (coreGl T (r, p)) p h) ∈ corePar T := h2.1
  have e3 : coreGl T (r, avgPar hε k (coreGl T (r, p)) p h) = coreGl T (r, p) := coreGl_avgPar hε k T r p _ h
  have h4 := fun (h : (orbitSc N δ h0 hmono) 0) t => gluedMap_coreMap hβ hγ hε k hT hr hp h (midP (glLength_nonneg' ha0 hp.2) t) (midP_le _ t)
  obtain ⟨e4, -⟩ := avg_congr_mid hβ k hT hr h3 (h := coreVal hβ hγ hε k (coreGl T (r, p)) p h) (h' := coreVal hβ hγ hε k (coreGl T (r, p)) p h') e3 ha0 hp.2 fun t => by
    have h5 := (h4 h' t).trans ((hg t).trans (h4 h t).symm)
    rw [coreMap_eq, coreMap_eq, hP] at h5
    exact h5
  refine ⟨h3, ?_⟩
  change ‖avgCurve δ h0 hmono (coreGl T (r, avgPar hε k (coreGl T (r, p)) p h)) _‖ < _
  rw [e3, e4]
  have h6 := h2.2
  change ‖avgCurve δ h0 hmono (coreGl T (r, avgPar hε k (coreGl T (r, p)) p h)) _‖ < _ at h6
  rwa [e3] at h6

end Core

/-! ## 2. The domain of `τ` -/

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x x' : (GSp δ hB N) 0}

/-- **The domain of `τ`** depends only on `r`, `a`, the parameters and the glued map. -/
theorem mem_tauDom_of_glueAt_eq (hx : x ∈ tauDom hβ 𝔅 L hB) (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1) (hp : ZSp.par x'.2.2 = ZSp.par x.2.2)
    (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q) : x' ∈ tauDom hβ 𝔅 L hB := by
  have hpz : ∀ z, ifPar hB z x'.2.2 = ifPar hB z x.2.2 := fun z => congrFun (congrArg Prod.fst hp) z
  have hd := mem_glueDom_of_tauDom hx
  have hd' : x' ∈ glueDom hB := ⟨⟨fun e => by rw [ha]; exact hd.1.1 e, fun m => by rw [hr]; exact hd.1.2.1 m, fun z => by rw [hr, hpz]; exact hd.1.2.2 z⟩, fun m => by rw [hr]; exact hd.2 m⟩
  refine ⟨⟨hd'.1, fun e => by rw [ha]; exact hx.1.2.1 e, fun z => ?_⟩, hd'.2⟩
  rw [ifIn, hr, hpz]
  by_cases h0 : x.1 (ifaceIdx hB z) = 0
  · rw [h0]; exact zero_mem_coreNhd hβ _ (ifRad_good L hB z) _ (ifaceOrb δ L hB z).T_pos _ _
  have hpos : 0 < x.1 (ifaceIdx hB z) := (hx.2 _).lt_of_ne' h0
  have hxz := hx.1.2.2 z
  rw [ifIn] at hxz
  have hj0 : pairGl x (.inl z) ≠ 0 := (pairGl_iface_ne hd).2 h0
  have hj : pairGl x' (.inl z) = pairGl x (.inl z) := by rw [pairGl, pairGl, hr, hpz]
  have hR : 0 < glLength (pairGl x (.inl z)) := by
    have h9 : 3 < glLength (pairGl x (.inl z)) / 2 := three_lt_iface hx z h0
    linarith
  have hls : lowShift x' z = lowShift x z := by rw [lowShift, lowShift, hr]
  refine mem_coreNhd_of_mid hβ _ (ifRad_good L hB z) _ (ifaceOrb δ L hB z).T_pos hpos hxz hj0 fun t => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  set p : ℝ × ℝ := (glLength (pairGl x (.inl z)) / 2, t) with hpd
  have hp0 : 0 ≤ p.1 := by simp only [hpd]; linarith
  have hp1 : p.1 < glLength (pairGl x (.inl z)) := by simp only [hpd]; linarith
  have h1 := (glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hd z h0 hp0 hp1).1
  have h2 := (glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hd' z (by rwa [hr]) hp0 (by rwa [hj])).1
  have h3 := h _ (polar_mem_dom (j := .inl z) (b := false) hd hj0 hp0 hp1) (polar_pair_notMem (hB := hB) (.inl z) false hp0)
  rw [hls, hr, hpz] at h2
  have h4 := tShift_injective _ (h2.symm.trans (h3.trans h1))
  have hz : (upP p).1.1 ≤ glLength (coreGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)) := (max_eq_left hp0).le.trans hp1.le
  rw [ifNeck_eq_gluedMap (mem_ifaceOrb δ L hB z) hβ _ _ _ hp0 hp1.le hz, ifNeck_eq_gluedMap (mem_ifaceOrb δ L hB z) hβ _ _ _ hp0 hp1.le hz] at h4
  have h5 : upP p = midP (glLength_nonneg' hj0 hxz.1.1.2) (t : AddCircle (1 : ℝ)) := Prod.ext (Subtype.ext (max_eq_left hp0)) rfl
  have key : ∀ (h : (orbitSc N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono) 0) (z₁ z₂ : HalfP) (_ : z₁ = z₂) (a1 a2),
      gluedMap β (ifaceOrb δ L hB z).T (expProfile (x.1 (ifaceIdx hB z))) (orbitLoop (mem_ifaceOrb δ L hB z)) (ifaceOrb δ L hB z).k (coreGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)) (ifPar hB z x.2.2) h z₁ a1 =
        gluedMap β (ifaceOrb δ L hB z).T (expProfile (x.1 (ifaceIdx hB z))) (orbitLoop (mem_ifaceOrb δ L hB z)) (ifaceOrb δ L hB z).k (coreGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)) (ifPar hB z x.2.2) h z₂ a2 := by
    rintro h _ _ rfl _ _; rfl
  exact (key _ _ _ h5 hz _).symm.trans (h4.trans (key _ _ _ h5 hz _))

/-! ## 3. The integers -/

/-- **The map as a function on all of `S`** depends only on the values off the punctures. -/
theorem mapOf_ext_all {v v' : (ZSp δ hB N) 0} (h : ∀ q ∉ B.punct, mapOf δ 𝔅 L hB v q = mapOf δ 𝔅 L hB v' q) : mapOf δ 𝔅 L hB v = mapOf δ 𝔅 L hB v' := by
  obtain ⟨h1, h2⟩ := (mapOf_eq_iff hB).1 h
  exact funext fun q => by rw [mapOf_eq, mapOf_eq, h1, stdMap_congr h2]

/-- **The glued map** depends only on `r`, the plumbing parameters and the map. -/
theorem glueAt_congr (hr : x'.1 = x.1) (ha : gluePar x' = gluePar x) (h : ∀ q ∉ B.punct, mapOf δ 𝔅 L hB x'.2.2 q = mapOf δ 𝔅 L hB x.2.2 q) (q : (NodedSurface.sigma Y).S) :
    glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q := by
  have h1 : shiftedMap 𝔅 L x' = shiftedMap 𝔅 L x := mapOf_ext_all fun q hq => by
    have h2 := shiftedMap_apply 𝔅 L x' hq
    have h3 := shiftedMap_apply 𝔅 L x hq
    rw [shiftedMap] at h2 h3
    rw [h2, h3, hr, h q hq]
  have key : ∀ (a a' : MultiPar Y) (_ : a' = a) (U U' : (NodedSurface.sigma Y).S → Tgt N) (_ : U' = U),
      vecGlue (𝔅.𝒟 q.1) (a' q.1) β (fun p => U' ⟨q.1, p⟩) (MultiDisks.proj 𝔅.𝒟 a' hk q).2 = vecGlue (𝔅.𝒟 q.1) (a q.1) β (fun p => U ⟨q.1, p⟩) (MultiDisks.proj 𝔅.𝒟 a hk q).2 := by
    rintro a _ rfl U _ rfl; rfl
  exact key _ _ ha _ _ h1

/-- **The addition of integers** `-l` to the representatives of the angles. -/
def translG (l : Latt B) (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := (x.1, x.2.1, ZSp.mk (ZSp.par x.2.2 - l.vec) (ZSp.rest x.2.2))

theorem mapOf_translG (l : Latt B) (x : (GSp δ hB N) 0) (q : (NodedSurface.sigma Y).S) (hq : q ∉ B.punct) : mapOf δ 𝔅 L hB (translG l x).2.2 q = mapOf δ 𝔅 L hB x.2.2 q :=
  (((same_iff (L := L) (𝔅 := 𝔅) hB (v := x.2.2) (v' := (translG l x).2.2)).2 ⟨l, by rw [translG, ZSp.par_mk, ZSp.rest_mk, sub_add_cancel]; rfl⟩).1 q hq).symm

theorem glPar_translG (l : Latt B) (x : (GSp δ hB N) 0) (p : Sym2 (NodedSurface.sigma Y).S) : glPar (translG l x) p = glPar x p := by
  have h1 : ∀ z : IfacePair B, parGl (perOf B z.1.1) ((translG l x).1 (ifaceIdx hB z), ifPar hB z (translG l x).2.2) = parGl (perOf B z.1.1) (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) := fun z => by
    have h2 : ifPar hB z (translG l x).2.2 = ifPar hB z x.2.2 - (0, 0, ((l.1 z).1 : ℝ), ((l.1 z).2 : ℝ)) := rfl
    have h3 : (((ifPar hB z x.2.2).2.2.2 - (l.1 z).2 : ℝ) : AddCircle (1 : ℝ)) = (ifPar hB z x.2.2).2.2.2 := circle_eq_iff.2 ⟨-(l.1 z).2, by push_cast; ring⟩
    rw [h2]
    change orbitGluing _ _ ((ifPar hB z x.2.2).2.1 - 0 - ((ifPar hB z x.2.2).1 - 0)) ((ifPar hB z x.2.2).2.2.2 - (l.1 z).2) = orbitGluing _ _ ((ifPar hB z x.2.2).2.1 - (ifPar hB z x.2.2).1) (ifPar hB z x.2.2).2.2.2
    rw [sub_zero, sub_zero, orbitGluing, orbitGluing]
    have := ray_congr h3
    refine congrArg _ ?_
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (((ifPar hB z x.2.2).2.2.2 - (l.1 z).2 : ℝ) : ℂ) = -2 * Real.pi * (((ifPar hB z x.2.2).2.2.2 - (l.1 z).2 : ℝ) : ℂ) * Complex.I by ring, this]
    ring_nf
  simp only [glPar, h1]
  rfl

theorem gluePar_translG (l : Latt B) (x : (GSp δ hB N) 0) : gluePar (translG l x) = gluePar x := funext fun c =>
  Subtype.ext (funext fun p => by simp only [gluePar, glPar_translG])

/-- **The glued map does not change.** -/
theorem glueAt_translG (l : Latt B) (x : (GSp δ hB N) 0) (q : (NodedSurface.sigma Y).S) : glueAt β 𝔅 L hk (translG l x) q = glueAt β 𝔅 L hk x q := by
  have h1 : (translG l x).1 = x.1 := rfl
  have h2 := gluePar_translG l x
  have h3 : ∀ q ∉ B.punct, mapOf δ 𝔅 L hB (translG l x).2.2 q = mapOf δ 𝔅 L hB x.2.2 q := mapOf_translG l x
  generalize translG l x = x' at h1 h2 h3 ⊢
  exact glueAt_congr hk h1 h2 h3 q

/-- **The map on the disc of a puncture determines the constant and the phase modulo `ℤ`.** -/
theorem cst_phase_of_disc (hB : B.IsBuilding 3 (δ.δ 0).δ) {v v' : (ZSp δ hB N) 0} (a : PEnd B)
    (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p) = mapOf δ 𝔅 L hB v' ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p)) :
    a.cst (ZSp.par v) = a.cst (ZSp.par v') ∧ ((a.phase (ZSp.par v) : ℝ) : AddCircle (1 : ℝ)) = a.phase (ZSp.par v') := by
  set D : (NodedSurface.sigma Y).S → ℝ × RN N := fun y => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y (ZSp.rest v') -
    (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest v) with hD
  have hDc : Continuous D := (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v'))).1.sub (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v))).1
  have hD0 : D a.pt = 0 := by
    have h1 := (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v))).2.1 a.pt a.pt_mem
    have h2 := (EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v'))).2.1 a.pt a.pt_mem
    rw [hD]; simp only [h1, h2, sub_zero]
  have h1 : stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v)) (a.phase (ZSp.par v)) (1, 0) =
      stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v')) (a.phase (ZSp.par v')) (1, 0) := by
    have h2 := (hDc.tendsto a.pt).comp ((chart_hol (𝔅 := 𝔅) a.pt).tendsto_polar 0)
    rw [hD0] at h2
    refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2)
    filter_upwards [eventually_ge_atTop 1] with r hr1
    have h3 := h (r, 0) (zero_le_one.trans hr1)
    rw [mapOf_eq, mapOf_eq, stdMap_polar hB _ a (by simp only; linarith), stdMap_polar hB _ a (by simp only; linarith), Real.smoothTransition.one_of_one_le hr1, one_smul, one_smul] at h3
    have h4 : stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v)) (a.phase (ZSp.par v)) (r, 0) -
        stdVal a.sgn (perOf B a.pt) (covOf B a.pt) (L.emb ∘ L.γ a.pt) (a.cst (ZSp.par v')) (a.phase (ZSp.par v')) (r, 0) = D ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) (r, 0)) :=
      sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans h3)
    refine Eq.trans (Prod.ext ?_ ?_) h4
    · simp only [stdVal, Prod.fst_sub]; ring
    · simp only [stdVal, Prod.snd_sub]
  refine ⟨add_left_cancel (congrArg Prod.fst h1), ?_⟩
  obtain ⟨P, γ, -, -, h2, -⟩ := L.exists_rep (z := a.pt) fun h => (hB.orbit_none _).1 h a.pt_mem
  have h3 := L.embedding.injective (congrArg Prod.snd h1)
  rw [h2] at h3
  simpa only [mul_zero, zero_add] using γ.2.inj h3

/-! ## 4. The two points -/

/-- **Two points with the same glued map**: after the addition of integers, `τ` maps `x'` to `x`. -/
theorem exists_translG_tau_eq (hx : x ∈ tauDom hβ 𝔅 L hB) (ht : tau hβ 𝔅 L hB x = x) (hx' : x' ∈ glueDom hB) (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1)
    (hp : ∀ z : IfacePair B, x.1 (ifaceIdx hB z) ≠ 0 → ifPar hB z x'.2.2 = ifPar hB z x.2.2)
    (hϑ : ∀ z : IfacePair B, x.1 (ifaceIdx hB z) = 0 → (((ifPar hB z x'.2.2).2.2.2 : ℝ) : AddCircle (1 : ℝ)) = (ifPar hB z x.2.2).2.2.2)
    (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q) :
    ∃ l : Latt B, translG l x' ∈ tauDom hβ 𝔅 L hB ∧ tau hβ 𝔅 L hB (translG l x') = x := by
  have hd := mem_glueDom_of_tauDom hx
  -- the discs of the punctures which are not glued
  have hj : ∀ j, pairGl x' j = 0 ↔ pairGl x j = 0 := by
    rintro (z | e)
    · by_cases h0 : x.1 (ifaceIdx hB z) = 0
      · rw [pairGl, pairGl, hr, h0]; exact iff_of_true (orbitGluing_zero _ _ _) (orbitGluing_zero _ _ _)
      · rw [pairGl, pairGl, hr, hp z h0]
    · rw [pairGl, pairGl, ha]
  have off : ∀ a : PEnd B, (∀ j b, pairGl x j ≠ 0 → a.pt ≠ pairPt (j, b)) → a.cst (ZSp.par x'.2.2) = a.cst (ZSp.par x.2.2) ∧ ((a.phase (ZSp.par x'.2.2) : ℝ) : AddCircle (1 : ℝ)) = a.phase (ZSp.par x.2.2) := fun a hne =>
    cst_phase_of_disc (𝔅 := 𝔅) (L := L) hB a fun p hp0 => by
      have hq := polar_mem_disc (𝔅.chart a.pt) (p := p) hp0
      have h1 : OffGlued 𝔅 x ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p) := fun j h0 b h2 => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl a.pt_mem) (pairPt_mem _) (hne j b h0)) hq h2
      have h1' : OffGlued 𝔅 x' ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p) := fun j h0 => h1 j fun h => h0 ((hj j).2 h)
      have hnp : (NodedSurface.sigma Y).polar (𝔅.chart a.pt) p ∉ B.punct := fun h => (𝔅.isDisk hB ((mem_pts_iff hB).2 (Or.inl a.pt_mem))).polar_notMem hp0 ((mem_pts_iff hB).2 (Or.inl h))
      have h2 := h _ (MultiDisks.core_subset_dom ((offGlued_iff hd).1 h1)) hnp
      rw [glueAt_off hβ hk hd h1 hnp, glueAt_off hβ hk hx' h1' hnp, hr] at h2
      exact tShift_injective _ h2
  have offz : ∀ z : IfacePair B, x.1 (ifaceIdx hB z) = 0 → ∀ b, ∀ j b', pairGl x j ≠ 0 → pairPt (B := B) (.inl z, b) ≠ pairPt (j, b') := fun z h0 b j b' hj0 he => by
    obtain rfl : Sum.inl z = j := congrArg Prod.fst (pairPt_injective hB he)
    exact hj0 (by rw [pairGl, h0]; exact orbitGluing_zero _ _ _)
  have hI : ∀ z : IfacePair B, ∃ m : ℤ × ℤ, ifPar hB z x'.2.2 = ifPar hB z x.2.2 + (0, 0, (m.1 : ℝ), (m.2 : ℝ)) := fun z => by
    by_cases h0 : x.1 (ifaceIdx hB z) = 0
    · obtain ⟨c1, c2⟩ := off (.inl z) (offz z h0 false)
      obtain ⟨c3, -⟩ := off (.inr (.inl z)) (offz z h0 true)
      obtain ⟨m1, hm1⟩ := circle_eq_iff.1 c2
      obtain ⟨m2, hm2⟩ := circle_eq_iff.1 (hϑ z h0)
      exact ⟨(m1, m2), Prod.ext (c1.trans (add_zero _).symm) (Prod.ext (c3.trans (add_zero _).symm) (Prod.ext hm1 hm2))⟩
    · exact ⟨0, by rw [hp z h0]; simp⟩
  have hF : ∀ z : FreePunct B, ∃ m : ℤ, (ZSp.par x'.2.2).2 z = (ZSp.par x.2.2).2 z + (0, (m : ℝ)) := fun z => by
    obtain ⟨c1, c2⟩ := off (.inr (.inr z)) fun j b _ he => by
      rcases j with w | e
      · cases b
        · exact absurd (PEnd.pt_injective hB (a₁ := .inr (.inr z)) (a₂ := .inl w) he) (by simp)
        · exact absurd (PEnd.pt_injective hB (a₁ := .inr (.inr z)) (a₂ := .inr (.inl w)) he) (by simp)
      · have hz : (PEnd.pt (.inr (.inr z) : PEnd B)) ∈ B.punct := PEnd.pt_mem _
        cases b
        · exact nodeL_notMem e (Eq.mp (congrArg (· ∈ B.punct) he) hz)
        · exact nodeR_notMem e (Eq.mp (congrArg (· ∈ B.punct) he) hz)
    obtain ⟨m, hm⟩ := circle_eq_iff.1 c2
    exact ⟨m, Prod.ext (c1.trans (add_zero _).symm) hm⟩
  choose l₁ hl₁ using hI
  choose l₂ hl₂ using hF
  have hpar : ZSp.par (translG (l₁, l₂) x').2.2 = ZSp.par x.2.2 := by
    rw [translG, ZSp.par_mk, sub_eq_iff_eq_add]
    exact Prod.ext (funext hl₁) (funext hl₂)
  have hg : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk (translG (l₁, l₂) x') q = glueAt β 𝔅 L hk x q := fun q hq hqp => (glueAt_translG hk _ _ _).trans (h q hq hqp)
  have hm := mem_tauDom_of_glueAt_eq hβ hk (x' := translG (l₁, l₂) x') hx hr ha hpar hg
  exact ⟨(l₁, l₂), hm, tau_eq_of_glueAt_eq hβ hk hx hm ht hr ha hpar hg⟩

end SFT
