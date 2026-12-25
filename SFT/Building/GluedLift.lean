import SFT.Building.GluedMapFamily
import SFT.Building.GluedValues

/-!
# The glued maps as maps on the surface before gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2 to 8.4 and 11.1 to 11.3.

* `shMap`: the map `ũ = q_n + h` with the first component of `h` in place of that of `ũ`. Its ends are asymptotic to loops, and at the two ends of a glued pair the loops agree:
  **`neckRead_shMap`**.
* `endGap`: the difference `ũ - shMap`, the first component of `q_n`; with the shifts of the floors it takes the same values at the two ends of a glued pair, `shiftGap_rev`.
* `glueMap_neckT`: the glued map on the necks.
* **`exists_lift`**: an sc-smooth map `x = (r, a, ũ) ↦ Γ(x) = (n, h̃)` into the space of maps on the surface before gluing, which is defined also for parameters `r_m = 0` or `a_e = 0`, such
  that the map of `Γ(x)`, shifted on every floor, is the glued map `w_x` at the points which are used for the glued surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem
open SFT.Orbit (SobModel)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-! ## 1. The map without the linear part -/

section Read

include hB in
lemma pts_of_punct' {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) : y ∉ B.punct := fun h => hy ((mem_pts_iff hB).2 (Or.inl h))

/-- The coordinates of `ℝ × ℝᴺ`, the first one with the index `none`. -/
def crdO (N : ℕ) : Tgt N ≃L[ℝ] (Option (Fin N) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdN N)).trans (SFT.Orbit.vecE (Fin N)).symm

/-- The map with the components of `h` in `ℝ` and of `ũ` in `ℝᴺ`. -/
def shMap (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : Tgt N :=
  (((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 y (ZSp.rest v)).1, (mapOf δ 𝔅 L hB v y).2)

/-- `ũ - shMap`: the first component of `q_n`. -/
def endGap (m : NPar B) (y : (NodedSurface.sigma Y).S) : Tgt N := ((stdMap 𝔅 L m y).1, 0)

lemma mapOf_eq_shMap (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : mapOf δ 𝔅 L hB v y = endGap 𝔅 L (ZSp.par v) y + shMap 𝔅 L hB v y := by
  rw [endGap, shMap, mapOf_eq]
  exact Prod.ext (add_comm _ _) (zero_add _).symm

variable {ε : ℝ} {I' J' : Set ℝ} (hs : IsSide ε I' J') (hI : MeasurableSet I') {w : ℕ → ℝ} (h0 : 0 ≤ w 0) (hw : StrictMono w)

include hs in
/-- **The map `shMap` at a puncture**, in positive or negative coordinates. -/
theorem exists_punctReadT (e : PEnd B) (hwx : ∀ m, w m ≤ (endSystem δ hB).w m e.pt) :
    ∃ h : (ZSp δ hB N) 0 → (vecSc (Option (Fin N)) (scRestrOff 3 w h0 hw I' hI)) 0,
      IsScSmooth (E := ZSp δ hB N) (F := vecSc (Option (Fin N)) (scRestrOff 3 w h0 hw I' hI)) univ h ∧
      ∀ v (s : J') (t : ℝ), shMap 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (ε * s, ε * t)) = (0, punctLoop L e (ZSp.par v, ε * t)) +
        (crdO N).symm fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) (h v j) (s, (t : S1)) := by
  let _ := hB.fintypeFree
  have hx := (mem_pts_iff hB).2 (Or.inl e.pt_mem)
  have hk : ∀ m, 2 ≤ (SobModel.restr 3 w h0 hw I' hI).k m := fun m => show 2 ≤ 3 + m by omega
  obtain ⟨T, hT⟩ := EndSystem.exists_resOp (𝔅.isDisk hB hx) hs (M := SobModel.restr 3 w h0 hw I' hI) hk (crdO N) (Nat.le_succ 2) hx (fun m => le_rfl) hwx
  have hsg : ∀ s ∈ J', |s| = ε * s := fun s hsJ => by
    have h1 := hs.nonneg hsJ
    rcases hs.sign with h | h <;> rw [h] at h1 ⊢
    · rw [one_mul] at h1 ⊢; exact abs_of_nonneg h1
    · rw [neg_one_mul] at h1 ⊢; exact abs_of_nonpos (by linarith)
  have hper : ∀ (m : NPar B) (t : ℝ), punctLoop L e (m, ε * (t + 1)) = punctLoop L e (m, ε * t) := fun m t => by
    rcases hs.sign with h | h <;> rw [h]
    · rw [one_mul, one_mul, punctLoop_per]
    · have := punctLoop_per L e m (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      rw [neg_one_mul, neg_one_mul, this]
  have hf : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℝ => crdO N ((0 : ℝ), (β₀ (ε * q.2.1) - 1) • punctLoop L e (q.1, ε * q.2.2)) :=
    (crdO N).contDiff.comp (contDiff_const.prodMk (((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).sub contDiff_const).smul
      ((contDiff_punctLoop L hB e).comp (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))))
  obtain ⟨G, hG, hGv⟩ := exists_smoothFamily (P := NPar B) (δ := w) (h0 := h0) (hmono := hw) (ℓ := 3) (κ := Option (Fin N)) (S := 1) hs.half hI (Nat.le_succ 2) isOpen_univ
    (f := fun j q => crdO N ((0 : ℝ), (β₀ (ε * q.2.1) - 1) • punctLoop L e (q.1, ε * q.2.2)) j) (fun j => (contDiff_pi.1 hf j).contDiffOn)
    (fun j p _ s t => by simp only [hper]) fun j p _ s hsI h1 t => by
      rw [hsg s (hs.half.sub hsI)] at h1
      simp only [Real.smoothTransition.one_of_one_le h1, sub_self, zero_smul]
      exact congrFun (map_zero (crdO N)) j
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  refine ⟨fun v => T 0 (ZSp.rest v) + G (ZSp.par v), (IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) (isScSmooth_rest hB)
    (mapsTo_univ _ _)).add hu (IsScSmooth.comp hu (isScDomain_univ _) hG hpar (mapsTo_univ _ _)), fun v s t => ?_⟩
  have h1 : ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 e.pt (ZSp.rest v)) = 0 := (EndSystem.ev_mem (ZSp.rest v)).2.1 _ e.pt_mem
  have h2 : (fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) ((T 0 (ZSp.rest v) + G (ZSp.par v)) j) (s, (t : S1))) =
      crdO N ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (ε * s, ε * t)) (ZSp.rest v) +
        ((0 : ℝ), (β₀ (ε * s) - 1) • punctLoop L e (ZSp.par v, ε * t))) := funext fun j => by
    refine (map_add (fnL (M := SobModel.restr 3 w h0 hw I' hI) hk hs.half (s, (t : S1))) _ _).trans ?_
    rw [map_add]
    refine congrArg₂ (· + ·) ((hT 0 _ j s t).trans ?_) (hGv _ (mem_univ _) j s t)
    rw [h1, sub_zero]
  rw [h2, (crdO N).symm_apply_apply, shMap, mapOf_eq, stdMap_polar hB _ e (hs.nonneg s.2)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, zero_add, add_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, punctLoop_eq, sub_smul, one_smul]
    abel

include hs in
/-- **The map `shMap` at a nodal point inside a floor.** -/
theorem exists_nodeReadT {x : (NodedSurface.sigma Y).S} (hx : x ∈ (NodedSurface.sigma Y).nodalPts) (hx' : x ∉ B.punct) (hwx : ∀ m, w m ≤ (endSystem δ hB).w m x) :
    ∃ h : (ZSp δ hB N) 0 → (vecSc (Option (Fin N)) (scRestrOff 3 w h0 hw I' hI)) 0,
      IsScSmooth (E := ZSp δ hB N) (F := vecSc (Option (Fin N)) (scRestrOff 3 w h0 hw I' hI)) univ h ∧
      ∀ v (s : J') (t : ℝ), shMap 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart x) (ε * s, ε * t)) =
        (endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 x (ZSp.rest v) +
        (crdO N).symm fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) (h v j) (s, (t : S1)) := by
  have hxp := (mem_pts_iff hB).2 (Or.inr hx)
  have hk : ∀ m, 2 ≤ (SobModel.restr 3 w h0 hw I' hI).k m := fun m => show 2 ≤ 3 + m by omega
  obtain ⟨T, hT⟩ := EndSystem.exists_resOp (𝔅.isDisk hB hxp) hs (M := SobModel.restr 3 w h0 hw I' hI) hk (crdO N) (Nat.le_succ 2) hxp (fun m => le_rfl) hwx
  have hu := isScDomain_univ (ZSp δ hB N)
  refine ⟨fun v => T 0 (ZSp.rest v), IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) (isScSmooth_rest hB) (mapsTo_univ _ _), fun v s t => ?_⟩
  have h2 : (fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) (T 0 (ZSp.rest v) j) (s, (t : S1))) =
      crdO N ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart x) (ε * s, ε * t)) (ZSp.rest v) -
        (endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 x (ZSp.rest v)) := funext fun j => hT 0 _ j s t
  have h3 := polar_mem_disc (𝔅.chart x) (z := (ε * s, ε * t)) (hs.nonneg s.2)
  rw [h2, (crdO N).symm_apply_apply, add_sub_cancel, shMap, mapOf_eq, stdMap_of_notMem, add_zero]
  exact fun z hz h => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl hz) (Or.inr hx) fun h => hx' (h ▸ hz)) h h3

end Read

/-! ## 2. The two ends of a neck -/

section Necks

/-- The parameters: those of `q_n`, and the values at the nodal points. -/
abbrev LPar (N : ℕ) (B : BuildingData H (NodedSurface.sigma Y)) : Type := NPar B × ((NodedSurface.sigma Y).nodes × Bool → Tgt N)

/-- The parameters of the map. -/
def lpar (x : (GSp δ hB N) 0) : LPar N B := (ZSp.par x.2.2, fun q => (endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 (nodePt hB q) (ZSp.rest x.2.2))

/-- **On all necks `shMap` has coordinates with loops which agree at the two ends.** -/
theorem neckRead_shMap {U : Set ((GSp δ hB N) 0)} (hU : IsScDomain (GSp δ hB N) U) (hUd : U ⊆ glueDom hB) (i : (NodedSurface.sigma Y).nodes) :
    let _ := hB.fintypeFree
    (𝔅.necks hB).NeckRead U (fun x => shMap 𝔅 L hB x.2.2) (lpar hB) hatPar i := by
  intro _
  have hV : IsScSmooth (E := GSp δ hB N) (F := ZSp δ hB N) U fun x => x.2.2 := IsScSmooth.of_subset hU (subset_univ _) isScSmooth_gV
  have cv : ∀ {F : ScBanach} {f : (ZSp δ hB N) 0 → F 0}, IsScSmooth (E := ZSp δ hB N) (F := F) univ f → IsScSmooth (E := GSp δ hB N) (F := F) U fun x => f x.2.2 := fun hf =>
    IsScSmooth.comp hU (isScDomain_univ _) hf hV (mapsTo_univ _ _)
  let ℓp : PEnd B → LPar N B × ℝ → Tgt N := fun e z => (0, punctLoop L e (z.1.1, z.2))
  have sp : ∀ e, ContDiff ℝ ∞ (ℓp e) := fun e => contDiff_const.prodMk ((contDiff_punctLoop L hB e).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
  have pp : ∀ e p t, ℓp e (p, t + 1) = ℓp e (p, t) := fun e p t => congrArg (Prod.mk (0 : ℝ)) (punctLoop_per L e _ t)
  let ℓn : (NodedSurface.sigma Y).nodes × Bool → LPar N B × ℝ → Tgt N := fun q z => z.1.2 q
  have sn : ∀ q, ContDiff ℝ ∞ (ℓn q) := fun q => (contDiff_apply ℝ (Tgt N) q).comp (contDiff_snd.comp contDiff_fst)
  have hwt : ∀ m, (𝔅.necks hB).wt i m = (endSystem δ hB).w m ((𝔅.necks hB).pt (i, false)) := fun m => ((𝔅.necks hB).weight i m).symm
  rcases nodes_cases hB i with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨e1, e2⟩ := necks_iface hB 𝔅 z
    obtain ⟨h, h1, h2⟩ := exists_punctReadT 𝔅 L hB isSide_pos measurableSet_Ioi ((𝔅.necks hB).wt_nonneg _) ((𝔅.necks hB).wt_mono _) (.inl z)
      fun m => (congrArg ((endSystem δ hB).w m) e1).le
    obtain ⟨g, g1, g2⟩ := exists_punctReadT 𝔅 L hB isSide_neg measurableSet_Iio ((𝔅.necks hB).wt_nonneg _) ((𝔅.necks hB).wt_mono _) (.inr (.inl z))
      fun m => ((hwt m).trans (congrArg ((endSystem δ hB).w m) e2)).le
    refine ⟨Option (Fin N), inferInstance, crdO N, ℓp (.inl z), ℓp (.inr (.inl z)), fun x => (h x.2.2, g x.2.2), sp _, sp _, pp _, pp _,
      IsScSmooth.scPair hU (cv h1) (cv g1), fun x _ s t => ?_, fun x _ s t => ?_, fun x hx h0 t => ?_⟩
    · have h3 := h2 x.2.2 s t
      rw [one_mul, one_mul] at h3
      exact (congrArg (fun y => shMap 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart y) _)) e1).trans h3
    · have h3 := g2 x.2.2 s t
      rw [neg_one_mul, neg_one_mul] at h3
      exact (congrArg (fun y => shMap 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart y) _)) e2).trans h3
    · have hxd := hUd hx
      have hr : x.1 (ifaceIdx hB z) ≠ 0 := fun h => h0 ((hatPar_iface_eq_zero_iff hxd z).2 h)
      have h3 := congrArg Prod.snd (endVal_rev (B := B) L hxd z hr (a := hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩) rfl (0, t))
      exact congrArg (Prod.mk (0 : ℝ)) h3.symm
  · set i : (NodedSurface.sigma Y).nodes := ⟨e.1, e.2.1⟩ with hi
    have p1 : ∀ b, (𝔅.necks hB).pt (i, b) ∉ B.punct := necks_node hB 𝔅 e
    have n1 : ∀ b, (𝔅.necks hB).pt (i, b) ∈ (NodedSurface.sigma Y).nodalPts := fun b => nodePt_nodal hB (i, b)
    obtain ⟨h, h1, h2⟩ := exists_nodeReadT 𝔅 L hB isSide_pos measurableSet_Ioi ((𝔅.necks hB).wt_nonneg i) ((𝔅.necks hB).wt_mono i) (n1 true) (p1 true) fun m => le_rfl
    obtain ⟨g, g1, g2⟩ := exists_nodeReadT 𝔅 L hB isSide_neg measurableSet_Iio ((𝔅.necks hB).wt_nonneg i) ((𝔅.necks hB).wt_mono i) (n1 false) (p1 false) fun m => (hwt m).le
    refine ⟨Option (Fin N), inferInstance, crdO N, ℓn (i, true), ℓn (i, false), fun x => (h x.2.2, g x.2.2), sn _, sn _, fun p t => rfl, fun p t => rfl,
      IsScSmooth.scPair hU (cv h1) (cv g1), fun x _ s t => ?_, fun x _ s t => ?_, fun x hx h0 t => ?_⟩
    · have h3 := h2 x.2.2 s t
      rw [one_mul, one_mul] at h3
      exact h3
    · have h3 := g2 x.2.2 s t
      rw [neg_one_mul, neg_one_mul] at h3
      exact h3
    · have hD : s((𝔅.necks hB).pt (i, true), (𝔅.necks hB).pt (i, false)) ∈ (endSystem δ hB).D := by
        rw [← necks_pair hB 𝔅 i]
        exact ⟨e.2.1, e.2.2⟩
      exact (EndSystem.ev_mem (ZSp.rest x.2.2)).2.2.1 _ _ hD

/-- The floor of the points of a disc. -/
lemma flo_polar {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    flo hB ((NodedSurface.sigma Y).polar (𝔅.chart x) p) = flo hB x := by
  have h1 := 𝔅.isHolChart ((mem_pts_iff hB).1 hx)
  exact Fin.ext (hB.floor_const.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart x).continuousOn_symm.mono h1.2))
    (polar_mem_disc _ hp) (𝔅.mem_disc ((mem_pts_iff hB).1 hx)))

/-- `endGap` with the shift of the floor. -/
def shiftGap (x : (GSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : Tgt N := tShift (gluedShift x.1 (flo hB y)) (endGap 𝔅 L (ZSp.par x.2.2) y)

/-- **With the shifts of the floors the linear parts agree at the two ends of a glued pair.** -/
theorem shiftGap_rev {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x i ≠ 0) (b : Bool) {s t : ℝ} (hs : 1 ≤ s)
    (hs' : 1 ≤ glLength (hatPar x i) - s) : shiftGap 𝔅 L hB x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)) =
      shiftGap 𝔅 L hB x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t)) := by
  rcases nodes_cases hB i with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨e1, e2⟩ := necks_iface hB 𝔅 z
    have hr : x.1 (ifaceIdx hB z) ≠ 0 := fun h => h0 ((hatPar_iface_eq_zero_iff hx z).2 h)
    have key : ∀ (e : PEnd B) (p : ℝ × ℝ), 1 ≤ p.1 → shiftGap 𝔅 L hB x ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) =
        ((tShift (gluedShift x.1 (flo hB e.pt)) (endVal L e (ZSp.par x.2.2) p)).1, 0) := fun e p hp => by
      rw [shiftGap, flo_polar 𝔅 hB ((mem_pts_iff hB).2 (Or.inl e.pt_mem)) (zero_le_one.trans hp), endGap, stdMap_polar hB _ e (zero_le_one.trans hp),
        Real.smoothTransition.one_of_one_le hp, one_smul]
      rfl
    have h3 := fun p => endVal_rev (B := B) L hx z hr (a := hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩) rfl p
    cases b
    · rw [necks_φ, necks_φ, Bool.not_false, e1, e2]
      have h4 := h3 (glLength (hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩) - s, glTwist (hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩) - t)
      simp only [sub_sub_cancel] at h4
      refine (key (.inr (.inl z)) (s, t) hs).trans (Eq.trans ?_ (key (.inl z) (_, _) hs').symm)
      exact congrArg (fun v : Tgt N => ((v.1, 0) : Tgt N)) h4
    · rw [necks_φ, necks_φ, Bool.not_true, e1, e2]
      refine (key (.inl z) (s, t) hs).trans (Eq.trans ?_ (key (.inr (.inl z)) (_, _) hs').symm)
      exact congrArg (fun v : Tgt N => ((v.1, 0) : Tgt N)) (h3 (s, t)).symm
  · set i : (NodedSurface.sigma Y).nodes := ⟨e.1, e.2.1⟩ with hi
    have p1 : ∀ b, (𝔅.necks hB).pt (i, b) ∉ B.punct := necks_node hB 𝔅 e
    have n1 : ∀ b, (𝔅.necks hB).pt (i, b) ∈ (NodedSurface.sigma Y).nodalPts := fun b => nodePt_nodal hB (i, b)
    have key : ∀ b (p : ℝ × ℝ), 0 ≤ p.1 → shiftGap 𝔅 L hB x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) p) =
        tShift (gluedShift x.1 (flo hB ((𝔅.necks hB).pt (i, b)))) 0 := fun b p hp => by
      have h3 := polar_mem_disc (𝔅.chart ((𝔅.necks hB).pt (i, b))) (z := p) hp
      rw [necks_φ, shiftGap, flo_polar 𝔅 hB ((mem_pts_iff hB).2 (Or.inr (n1 b))) hp, endGap, stdMap_of_notMem]
      · rfl
      · exact fun z hz h => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl hz) (Or.inr (n1 b)) fun h => p1 b (h ▸ hz)) h h3
    have hf : flo hB ((𝔅.necks hB).pt (i, true)) = flo hB ((𝔅.necks hB).pt (i, false)) := by
      have hn : s((𝔅.necks hB).pt (i, true), (𝔅.necks hB).pt (i, false)) ∈ (NodedSurface.sigma Y).nodes := by rw [← necks_pair hB 𝔅 i]; exact i.2
      refine Fin.ext ?_
      rcases hB.floor_node _ _ hn with h | h | h
      · exact h
      · exact absurd (Or.inl (Or.inr ⟨_, h⟩)) (p1 true)
      · exact absurd (Or.inr (Or.inr ⟨_, h⟩)) (p1 true)
    rw [key b _ (zero_le_one.trans hs), key (!b) _ (zero_le_one.trans hs')]
    cases b
    · rw [Bool.not_false, hf]
    · rw [Bool.not_true, hf]

end Necks

/-! ## 3. The lift -/

section Lift

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The glued map on the necks.** -/
theorem glueMap_neckT {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
    (i : (NodedSurface.sigma Y).nodes) (h0 : hatPar x i ≠ 0) (b : Bool) {s t : ℝ} (hs : 0 ≤ s) (hs' : s < glLength (hatPar x i)) :
    glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t))) =
      β (s - glLength (hatPar x i) / 2) • shiftedMap 𝔅 L x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)) +
        β (-(s - glLength (hatPar x i) / 2)) •
          shiftedMap 𝔅 L x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t)) := by
  obtain ⟨c, y, h1, h2, h3, -⟩ := necks_piece 𝔅 hx i b
  have e1 : ∀ p, (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) p = ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ := fun p => by
    rw [necks_φ, h1, polar_chart 𝔅 y p hB]
  have e2 : ∀ p, (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) p = ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩ := fun p => by
    rw [necks_φ, h2, polar_chart 𝔅 (partner y) p hB]
  rw [e1, e2, glueMap_neck 𝔅 L hk hβ hx y h3 h0 (p := (s, t)) hs hs']

include hβ in
/-- **The lift `Γ(x) = (n, h̃)` of the glued map**: it is sc-smooth in `x = (r, a, ũ)`, also at `r_m = 0` and `a_e = 0`, it has the same parameters `n` as `ũ`, and the map of `Γ(x)`, shifted on
every floor by `s_i(r)`, is the glued map `w_x` at the points which are used for the glued surface. It does not depend on the complex structure of the domain. For `r = 0`, `a = 0` it
is `ũ`. -/
theorem exists_lift {U : Set ((GSp δ hB N) 0)} (hU : IsScDomain (GSp δ hB N) U) (hUd : U ⊆ hatDom hB) :
    ∃ Γ : (GSp δ hB N) 0 → (ZSp δ hB N) 0, IsScSmooth (E := GSp δ hB N) (F := ZSp δ hB N) U Γ ∧ (∀ x, ZSp.par (Γ x) = ZSp.par x.2.2) ∧
      (∀ x ∈ U, hatPar x = 0 → Γ x = x.2.2) ∧
      ∀ x ∈ U, ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
        glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = tShift (gluedShift x.1 (flo hB y)) (mapOf δ 𝔅 L hB (Γ x) y) := by
  classical
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hWd
  have hUg : U ⊆ glueDom hB := hUd.trans inter_subset_left
  have hsm : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ((NodedSurface.sigma Y).nodes → ℂ)) U hatPar :=
    IsScSmooth.of_subset hU (hUd.trans fun _ hx => hx.1.1) isScSmooth_hatPar
  have ha : ∀ i, IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ℂ) U fun p => hatPar p i := fun i =>
    isScSmooth_contDiffOn_comp hU hsm isOpen_univ (contDiff_apply ℝ ℂ i).contDiffOn fun _ _ => mem_univ _
  choose C hC c1 c2 c3 c4 c5 using fun i => (neckRead_shMap 𝔅 L hB hU hUg i).exists_change (𝔅.necks hB) hβ hU (ha i) fun p hp => hatPar_mem (hUd hp) i
  have hV : IsScSmooth (E := GSp δ hB N) (F := ZSp δ hB N) U fun x => x.2.2 := IsScSmooth.of_subset hU (subset_univ _) isScSmooth_gV
  have hu := isScDomain_univ (ZSp δ hB N)
  have hp : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  have h1 : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (NPar B)) U fun x => ZSp.par x.2.2 :=
    IsScSmooth.comp hU hu hp hV (mapsTo_univ _ _)
  have h2 : IsScSmooth (E := GSp δ hB N) (F := W.sp (Tgt N) 3 (Nat.le_succ 2)) U fun x => ZSp.rest x.2.2 + ∑ i, C i x :=
    (IsScSmooth.comp hU hu (isScSmooth_rest hB) hV (mapsTo_univ _ _)).add hU (IsScSmooth.finsetSum hU _ fun i _ => hC i)
  refine ⟨fun x => ZSp.mk (ZSp.par x.2.2) (ZSp.rest x.2.2 + ∑ i, C i x), IsScSmooth.scPair hU h1 h2, fun x => rfl, fun x hx h0 => ?_, fun x hx k hk y hy hyk => ?_⟩
  · refine ZSp.ext rfl ?_
    rw [ZSp.rest_mk, Finset.sum_eq_zero fun i _ => c2 i x hx (congrFun h0 i), add_zero]
  have hxg := hUg hx
  have hyp := pts_of_punct' hB hy
  have h3 : mapOf δ 𝔅 L hB (ZSp.mk (ZSp.par x.2.2) (ZSp.rest x.2.2 + ∑ i, C i x)) y = mapOf δ 𝔅 L hB x.2.2 y + ∑ i, W.ev (Tgt N) (Nat.le_succ 2) 0 y (C i x) := by
    rw [mapOf_eq, mapOf_eq, ZSp.par_mk, ZSp.rest_mk, map_add, map_sum]
    abel
  rw [h3]
  by_cases hya : y ∈ (𝔅.necks hB).active (hatPar x)
  swap
  · have h4 : ∀ i, W.ev (Tgt N) (Nat.le_succ 2) 0 y (C i x) = 0 := fun i => by
      by_cases h0 : hatPar x i = 0
      · rw [c2 i x hx h0, map_zero]
      · exact c1 i x hx y (fun h => hya (mem_iUnion₂.2 ⟨i, h0, Or.inl h⟩)) fun h => hya (mem_iUnion₂.2 ⟨i, h0, Or.inr h⟩)
    rw [Finset.sum_eq_zero fun i _ => h4 i, add_zero, glueMap_core 𝔅 L hk hβ x (mem_core_of_notMem_active 𝔅 hxg hya), shiftedMap_apply 𝔅 L x hyp]
  obtain ⟨i, h0, h⟩ := mem_iUnion₂.1 hya
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (𝔅.necks hB).disc (i, b) := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨⟨s, t⟩, hs, rfl⟩ := (𝔅.necks hB).exists_polar hb fun h => hy (h ▸ (𝔅.necks hB).mem _)
  have hs' : s < glLength (hatPar x i) / 2 + 3 := hyk i h0 b (s, t) hs rfl
  have hR := five_lt_glLength h0 (hatPar_mem (hUd hx) i)
  set y := (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t) with hyd
  set y' := (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t) with hyd'
  have hy' : y' ∉ W.pts := ((𝔅.necks hB).disk (i, !b)).polar_notMem (p := (_, _)) (by simp only; linarith)
  have h4 : ∑ j, W.ev (Tgt N) (Nat.le_succ 2) 0 y (C j x) = W.ev (Tgt N) (Nat.le_succ 2) 0 y (C i x) :=
    Finset.sum_eq_single i (fun j _ hj => c1 j x hx y (fun h => Set.disjoint_left.1 ((𝔅.necks hB).disj (j, true) (i, b) fun h => hj (congrArg Prod.fst h)) h hb)
      fun h => Set.disjoint_left.1 ((𝔅.necks hB).disj (j, false) (i, b) fun h => hj (congrArg Prod.fst h)) h hb) fun h => absurd (Finset.mem_univ i) h
  have h5 := c4 i x hx h0 b s t hs hs'.le
  rw [← hyd, ← hyd'] at h5
  rw [h4, glueMap_neckT 𝔅 L hB hβ hk hxg i h0 b hs (by linarith), ← hyd, ← hyd', shiftedMap_apply 𝔅 L x hyp, shiftedMap_apply 𝔅 L x (pts_of_punct' hB hy'), mapOf_eq_shMap,
    mapOf_eq_shMap 𝔅 L hB _ y', add_assoc, h5, tShift_add_right, tShift_add_right, tShift_add_right]
  have hb1 : β (s - glLength (hatPar x i) / 2) + β (-(s - glLength (hatPar x i) / 2)) = 1 := (add_comm _ _).trans (hβ.symm _)
  have h6 : β (-(s - glLength (hatPar x i) / 2)) • shiftGap 𝔅 L hB x y' = β (-(s - glLength (hatPar x i) / 2)) • shiftGap 𝔅 L hB x y := by
    by_cases h7 : s ≤ glLength (hatPar x i) / 2 - 1
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_smul]
    · rw [hyd, hyd', ← shiftGap_rev 𝔅 L hB hxg h0 b (by linarith) (by linarith)]
  change β _ • (shiftGap 𝔅 L hB x y + _) + β _ • (shiftGap 𝔅 L hB x y' + _) = shiftGap 𝔅 L hB x y + _
  rw [smul_add, smul_add, h6]
  have h8 : shiftGap 𝔅 L hB x y = β (s - glLength (hatPar x i) / 2) • shiftGap 𝔅 L hB x y + β (-(s - glLength (hatPar x i) / 2)) • shiftGap 𝔅 L hB x y := by
    rw [← add_smul, hb1, one_smul]
  conv_rhs => rw [h8]
  abel

end Lift

end SFT
