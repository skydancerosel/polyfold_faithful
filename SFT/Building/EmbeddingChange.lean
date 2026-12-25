import SFT.Building.GluedLift
import SFT.Building.TargetRetraction
import SFT.Building.FormAction

/-!
# The change of the embedding of `Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28; blueprint for the stable buildings, 12.4.

Let `L`, `L'` be base parametrizations over the same building with embeddings of `Q` in `ℝᴺ` and `ℝᴹ`, and let `g : ℝᴺ → ℝᴹ` be a smooth map which carries the loops of `L` to those of `L'`. The space
of maps is a different one for the two embeddings, and `Id × g` does not commute with the gluing of maps, since `g` is not affine.

* **`exists_changeEmb`**: there is an sc-smooth map `x = (r, a, ũ) ↦ G(x)`, defined also for `r_m = 0` or `a_e = 0`, such that the glued map of `(r, a, G(x))` is `(Id × g)` of the glued map of `x`.
  The parameters `r`, `a`, `(c, c', m, ϑ)` do not change. The cut-off functions `β`, `β'` for the two gluings may be different. No condition on the size of `ũ` is needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N N' : ℕ} {δ : WeightSequence J}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (L' : BaseLoops B N') (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The point `(r, a, v)` with the parameters of `x` and another map `v`, perhaps in another space `ℝᴹ`. -/
def withMap (x : (GSp δ hB N) 0) (v : (ZSp δ hB N') 0) : (GSp δ hB N') 0 := (x.1, x.2.1, v)

variable {hB} {x : (GSp δ hB N) 0} {v : (ZSp δ hB N') 0}

theorem glPar_withMap (h : ZSp.par v = ZSp.par x.2.2) (p : Sym2 (NodedSurface.sigma Y).S) : glPar (withMap hB x v) p = glPar x p := by
  have h1 : ∀ z, ifPar hB z (withMap hB x v).2.2 = ifPar hB z x.2.2 := fun z => congrFun (congrArg Prod.fst h) z
  simp only [glPar, h1]; rfl

theorem gluePar_withMap (h : ZSp.par v = ZSp.par x.2.2) : gluePar (withMap hB x v) = gluePar x := funext fun c =>
  Subtype.ext (funext fun p => by simp only [gluePar, glPar_withMap h])

theorem hatPar_withMap (h : ZSp.par v = ZSp.par x.2.2) : hatPar (withMap hB x v) = hatPar x := funext fun p => glPar_withMap h p.1

theorem withMap_mem_glueDom (h : ZSp.par v = ZSp.par x.2.2) (hx : x ∈ glueDom hB) : withMap hB x v ∈ glueDom hB := by
  have h1 : ∀ z, ifPar hB z (withMap hB x v).2.2 = ifPar hB z x.2.2 := fun z => congrFun (congrArg Prod.fst h) z
  refine ⟨⟨hx.1.1, hx.1.2.1, fun z => ?_⟩, hx.2⟩
  rw [h1]; exact hx.1.2.2 z

theorem withMap_mem_hatDom (h : ZSp.par v = ZSp.par x.2.2) (hx : x ∈ hatDom hB) : withMap hB x v ∈ hatDom hB := ⟨withMap_mem_glueDom h hx.1, hx.2⟩

variable (hB) {β β' : ℝ → ℝ}

/-- **The change of the embedding.** -/
theorem exists_changeEmb (hβ : IsCutoff β) (hβ' : IsCutoff β') {g : RN N → RN N'} (hg : ContDiff ℝ ∞ g) (hL : ∀ z ∈ B.punct, ∀ t, g (L.emb (L.γ z t)) = L'.emb (L'.γ z t))
    {U : Set ((GSp δ hB N) 0)} (hU : IsScDomain (GSp δ hB N) U) (hUd : U ⊆ hatDom hB) :
    ∃ G : (GSp δ hB N) 0 → (ZSp δ hB N') 0, IsScSmooth (E := GSp δ hB N) (F := ZSp δ hB N') U G ∧ (∀ x, ZSp.par (G x) = ZSp.par x.2.2) ∧
      (∀ x ∈ U, hatPar x = 0 → ∀ y ∉ B.punct, mapOf δ 𝔅 L' hB (G x) y = ((mapOf δ 𝔅 L hB x.2.2 y).1, g (mapOf δ 𝔅 L hB x.2.2 y).2)) ∧
      ∀ x ∈ U, ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct →
        glueAt β' 𝔅 L' hk (withMap hB x (G x)) q = ((glueAt β 𝔅 L hk x q).1, g (glueAt β 𝔅 L hk x q).2) := by
  obtain ⟨Γ, hΓ, hΓp, hΓ0, hΓv⟩ := exists_lift 𝔅 L hB hβ hU hUd
  obtain ⟨G, hG, hGp, hGv⟩ := exists_mapPush 𝔅 L L' hB hg hL
  have hpar : ∀ x, ZSp.par (G (Γ x)) = ZSp.par x.2.2 := fun x => (hGp _).trans (hΓp x)
  refine ⟨fun x => G (Γ x), IsScSmooth.comp hU (isScDomain_univ _) hG hΓ (mapsTo_univ _ _), hpar, fun x hx h0 y hy => ?_, fun x hx k hk q hq hqp => ?_⟩
  · rw [hGv _ y hy, hΓ0 x hx h0]
  have hxd := hUd hx
  have hxd' := withMap_mem_hatDom (hpar x) hxd
  -- the values at the points which are used
  have key : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → shiftedMap 𝔅 L' (withMap hB x (G (Γ x))) y = ((glueAt β 𝔅 L hk x y).1, g (glueAt β 𝔅 L hk x y).2) := fun y hy hyk => by
    rw [shiftedMap_apply 𝔅 L' _ (pts_of_punct' hB hy), glueAt, hΓv x hx k hk y hy hyk]
    change tShift _ (mapOf δ 𝔅 L' hB (G (Γ x)) y) = _
    rw [hGv _ y (pts_of_punct' hB hy)]; rfl
  by_cases hqa : q ∈ (𝔅.necks hB).active (hatPar x)
  · obtain ⟨i, h0, h⟩ := mem_iUnion₂.1 hqa
    obtain ⟨b, hb⟩ : ∃ b, q ∈ (𝔅.necks hB).disc (i, b) := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    have h0' : hatPar (withMap hB x (G (Γ x))) i ≠ 0 := by rw [hatPar_withMap (hpar x)]; exact h0
    have hlen := Necks.NeckGluing.len_pos (hatPar_mem hxd)
    have hR := five_lt_glLength h0 (hatPar_mem hxd i)
    rw [← below_eq_dom 𝔅 hB hxd] at hq
    obtain ⟨⟨s, t⟩, hs, rfl⟩ := (𝔅.necks hB).exists_polar hb fun h => by
      rw [h] at hq
      have h3 := ((𝔅.necks hB).φ (i, b)).left_inv ((𝔅.necks hB).disk (i, b)).hol.1
      rw [((𝔅.necks hB).disk (i, b)).hol.2.1] at h3
      exact hq i h0 b ⟨0, mem_closedBall_self (Real.exp_pos _).le, h3⟩
    have hs' : s < glLength (hatPar x i) := (Necks.polar_mem_below h0 b (p := (s, t)) hs hlen).1 hq
    simp only at hs
    have e1 := glueMap_neckT 𝔅 L hB hβ hk hxd.1 i h0 b (t := t) hs hs'
    have e2 := glueMap_neckT 𝔅 L' hB hβ' hk hxd'.1 i h0' b (t := t) hs (by rw [hatPar_withMap (hpar x)]; exact hs')
    rw [hatPar_withMap (hpar x)] at e2
    refine e2.trans ?_
    set R := glLength (hatPar x i) with hRd
    set y := (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t) with hyd
    set y' := (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (R - s, glTwist (hatPar x i) - t) with hyd'
    have hy : y ∉ (endSystem δ hB).pts := ((𝔅.necks hB).disk (i, b)).polar_notMem (p := (_, _)) hs
    have hy' : y' ∉ (endSystem δ hB).pts := ((𝔅.necks hB).disk (i, !b)).polar_notMem (p := (_, _)) (by simp only; linarith)
    have k1 : s < R / 2 + 3 → y ∈ (𝔅.necks hB).kept (hatPar x) := fun h => Necks.polar_mem_kept (𝔅.necks hB) (p := (s, t)) hs h
    have k2 : R - s < R / 2 + 3 → y' ∈ (𝔅.necks hB).kept (hatPar x) := fun h => Necks.polar_mem_kept (𝔅.necks hB) (p := (R - s, _)) (by simp only; linarith) h
    -- the glued map takes the same value at the two points
    have e3 : 0 < s → glueAt β 𝔅 L hk x y' = glueAt β 𝔅 L hk x y := fun hs0 => by
      have e4 := glueMap_neckT 𝔅 L hB hβ hk hxd.1 i h0 (!b) (s := R - s) (t := glTwist (hatPar x i) - t) (by linarith) (by rw [← hRd]; linarith)
      rw [Bool.not_not, ← hRd, sub_sub_cancel, sub_sub_cancel, ← hyd, ← hyd', show R - s - R / 2 = -(s - R / 2) by ring, neg_neg] at e4
      exact e4.trans ((add_comm _ _).trans e1.symm)
    have hsum := hβ'.symm (s - R / 2)
    rcases le_or_gt s (R / 2 - 1) with h1 | h1
    · rw [hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]
      exact key y hy (k1 (by linarith))
    · have h3 := (key y' hy' (k2 (by linarith))).trans (by rw [e3 (by linarith)])
      rw [h3]
      rcases le_or_gt (R / 2 + 1) s with h2 | h2
      · rw [hβ'.zero_of_ge (by linarith), hβ'.one_of_le _ (by linarith), one_smul, zero_smul, zero_add]
      · rw [key y hy (k1 (by linarith)), ← add_smul, add_comm (β' _), hsum, one_smul]
  · -- the points off the necks
    have hc : ∀ y ∉ (𝔅.necks hB).active (hatPar x), y ∉ B.punct → glueAt β 𝔅 L hk x y = tShift (gluedShift x.1 (flo hB y)) (mapOf δ 𝔅 L hB x.2.2 y) := fun y hy hyp =>
      (glueMap_core 𝔅 L hk hβ x (mem_core_of_notMem_active 𝔅 hxd.1 hy)).trans (shiftedMap_apply 𝔅 L x hyp)
    have hv : mapOf δ 𝔅 L hB (Γ x) q = mapOf δ 𝔅 L hB x.2.2 q := by
      have h1 : ∀ y ∉ (endSystem δ hB).pts, y ∉ (𝔅.necks hB).active (hatPar x) → mapOf δ 𝔅 L hB (Γ x) y = mapOf δ 𝔅 L hB x.2.2 y := fun y hy hya => by
        have h2 := (hΓv x hx k hk y hy ((𝔅.necks hB).kept_of_notMem_active hya)).symm.trans (hc y hya (pts_of_punct' hB hy))
        have h7 := congrArg Prod.snd h2
        exact Prod.ext (add_right_cancel (congrArg Prod.fst h2)) h7
      have hcl : IsClosed ((𝔅.necks hB).active (hatPar x)) := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        (isClosed_disc ((𝔅.necks hB).disk (i, true)).target).union (isClosed_disc ((𝔅.necks hB).disk (i, false)).target)
      have hne : NeBot (𝓝[≠] q) := by
        have hq1 := (chart_hol (𝔅 := 𝔅) q).1
        have h2 : Tendsto (𝔅.chart q).symm (𝓝[≠] (𝔅.chart q q)) (𝓝[≠] q) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := ((𝔅.chart q).continuousAt_symm ((𝔅.chart q).map_source hq1)).tendsto
            rw [(𝔅.chart q).left_inv hq1] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((𝔅.chart q).open_target.mem_nhds ((𝔅.chart q).map_source hq1))] with z hz hz' h
            exact hz (by rw [← (𝔅.chart q).right_inv hz', h]; rfl)
        exact h2.neBot
      have hct : ∀ v : (ZSp δ hB N) 0, Tendsto (fun y => mapOf δ 𝔅 L hB v y) (𝓝[≠] q) (𝓝 (mapOf δ 𝔅 L hB v q)) := fun v =>
        ((continuousAt_mapOf 𝔅 (L := L) hB hqp v).tendsto.comp ((continuous_const.prodMk continuous_id).tendsto' q (v, q) rfl)).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique_of_eventuallyEq (hct (Γ x)) (hct x.2.2) ?_
      have h3 : ((endSystem δ hB).pts \ {q})ᶜ ∈ 𝓝 q := ((endSystem δ hB).finite_pts.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3, nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hqa)] with y h4 h5 h6
      exact h1 y (fun h => h5 ⟨h, h4⟩) h6
    have h1 : glueAt β' 𝔅 L' hk (withMap hB x (G (Γ x))) q = tShift (gluedShift x.1 (flo hB q)) (mapOf δ 𝔅 L' hB (G (Γ x)) q) :=
      (glueMap_core 𝔅 L' hk hβ' _ (mem_core_of_notMem_active 𝔅 hxd'.1 (by rw [hatPar_withMap (hpar x)]; exact hqa))).trans (shiftedMap_apply 𝔅 L' _ hqp)
    rw [h1, hc q hqa hqp, hGv _ q hqp, hv]; rfl

end SFT
