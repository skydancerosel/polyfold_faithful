import SFT.Building.GluedFamily

/-!
# The bundle over the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1, 11.2.

The main instance of `HatProjection.lean`: the base is a retract `O` of the space of `(r, a, ũ)` of `BuildingGlue.lean`, the maps `w_x` are the glued maps `glueMap`.

* `exists_punctRead`, `exists_nodeRead`: the component of `ũ` in `ℝᴺ` in the polar coordinates of the discs, with sc-smooth remainders.
* **`exists_mapFamily`**: this component is an sc-smooth family of maps on the surface before gluing, with coordinates on all necks.
* **`exists_glueData`**: for every sc-smooth retraction `r` with domain in `hatDom` such that the glued maps `w_x`, `x ∈ O`, have values in `ℝ × Q`, there are data `(O, a, ŵ_x)` as in
  `HatProjection.lean`, and `ŵ_x` is the glued map `w_x` at all points which are used for the glued surface.
* **`exists_isStrongBundleRetraction_glue`**: the hat retraction followed by `Pr(w_x)` is a strong bundle retraction.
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

/-! ## 1. The component in `ℝᴺ` on the discs -/

section Read

variable (N) in
/-- The coordinates of `ℝᴺ`. -/
def crdN : RN N ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ

/-- The rest of the map, component in `ℝᴺ`. -/
def restQ : ScOperator ((endSystem δ hB).sp (Tgt N) 3 (Nat.le_succ 2)) ((endSystem δ hB).sp (RN N) 3 (Nat.le_succ 2)) :=
  ((endSystem δ hB).exists_clmOp (Nat.le_succ 2) (ContinuousLinearMap.snd ℝ ℝ (RN N))).choose

lemma ev_restQ (v : ((endSystem δ hB).sp (Tgt N) 3 (Nat.le_succ 2)) 0) (y : (NodedSurface.sigma Y).S) :
    (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 y (restQ hB 0 v) = ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 y v).2 :=
  ((endSystem δ hB).exists_clmOp (Nat.le_succ 2) (ContinuousLinearMap.snd ℝ ℝ (RN N))).choose_spec 0 v y

/-- The loops at a puncture. -/
def punctLoop (e : PEnd B) (z : NPar B × ℝ) : RN N := (stdVal e.sgn (perOf B e.pt) (covOf B e.pt) (L.emb ∘ L.γ e.pt) (e.cst z.1) (e.phase z.1) (0, z.2)).2

lemma punctLoop_eq (e : PEnd B) (m : NPar B) (s t : ℝ) :
    (stdVal e.sgn (perOf B e.pt) (covOf B e.pt) (L.emb ∘ L.γ e.pt) (e.cst m) (e.phase m) (s, t)).2 = punctLoop L e (m, t) := rfl

lemma punctLoop_per (e : PEnd B) (m : NPar B) (t : ℝ) : punctLoop L e (m, t + 1) = punctLoop L e (m, t) :=
  congrArg Prod.snd (stdVal_add_one e.isEndSign _ _ _ _)

include hB in
lemma contDiff_punctLoop [Fintype (FreePunct B)] (e : PEnd B) : ContDiff ℝ ∞ (punctLoop L e) :=
  (L.contDiff hB e.pt_mem).comp ((contDiff_const.mul contDiff_snd).add (e.contDiff_phase.comp contDiff_fst))

variable {ε : ℝ} {I' J' : Set ℝ} (hs : IsSide ε I' J') (hI : MeasurableSet I') {w : ℕ → ℝ} (h0 : 0 ≤ w 0) (hw : StrictMono w)

lemma isScSmooth_rest : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (Tgt N) 3 (Nat.le_succ 2)) univ fun v => ZSp.rest v :=
  haveI := hB.fintypeFree; (sndSc _ _).isScSmooth (isScDomain_univ (ZSp δ hB N))

lemma isScSmooth_restQ : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (RN N) 3 (Nat.le_succ 2)) univ fun v => restQ hB 0 (ZSp.rest v) :=
  IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) ((restQ hB).isScSmooth (isScDomain_univ _)) (isScSmooth_rest hB) (mapsTo_univ _ _)

include hs in
/-- **The map at a puncture**, in positive or negative coordinates. -/
theorem exists_punctRead (e : PEnd B) (hwx : ∀ m, w m ≤ (endSystem δ hB).w m e.pt) :
    ∃ h : (ZSp δ hB N) 0 → (vecSc (Fin N) (scRestrOff 3 w h0 hw I' hI)) 0, IsScSmooth (E := ZSp δ hB N) (F := vecSc (Fin N) (scRestrOff 3 w h0 hw I' hI)) univ h ∧
      ∀ v (s : J') (t : ℝ), (mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (ε * s, ε * t))).2 = punctLoop L e (ZSp.par v, ε * t) +
        (crdN N).symm fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) (h v j) (s, (t : S1)) := by
  let _ := hB.fintypeFree
  have hx := (mem_pts_iff hB).2 (Or.inl e.pt_mem)
  have hk : ∀ m, 2 ≤ (SobModel.restr 3 w h0 hw I' hI).k m := fun m => show 2 ≤ 3 + m by omega
  obtain ⟨T, hT⟩ := EndSystem.exists_resOp (𝔅.isDisk hB hx) hs (M := SobModel.restr 3 w h0 hw I' hI) hk (crdN N) (Nat.le_succ 2) hx (fun m => le_rfl) hwx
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
  have hf : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℝ => crdN N ((β₀ (ε * q.2.1) - 1) • punctLoop L e (q.1, ε * q.2.2)) :=
    (crdN N).contDiff.comp (((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).sub contDiff_const).smul
      ((contDiff_punctLoop L hB e).comp (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))))
  obtain ⟨G, hG, hGv⟩ := exists_smoothFamily (P := NPar B) (δ := w) (h0 := h0) (hmono := hw) (ℓ := 3) (κ := Fin N) (S := 1) hs.half hI (Nat.le_succ 2) isOpen_univ
    (f := fun j q => crdN N ((β₀ (ε * q.2.1) - 1) • punctLoop L e (q.1, ε * q.2.2)) j) (fun j => (contDiff_pi.1 hf j).contDiffOn)
    (fun j p _ s t => by simp only [hper]) fun j p _ s hsI h1 t => by
      rw [hsg s (hs.half.sub hsI)] at h1
      simp only [Real.smoothTransition.one_of_one_le h1, sub_self, zero_smul, map_zero, Pi.zero_apply]
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  refine ⟨fun v => T 0 (restQ hB 0 (ZSp.rest v)) + G (ZSp.par v), (IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) (isScSmooth_restQ hB)
    (mapsTo_univ _ _)).add hu (IsScSmooth.comp hu (isScDomain_univ _) hG hpar (mapsTo_univ _ _)), fun v s t => ?_⟩
  have h1 : ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 e.pt (ZSp.rest v)) = 0 := (EndSystem.ev_mem (ZSp.rest v)).2.1 _ e.pt_mem
  have h2 : (fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) ((T 0 (restQ hB 0 (ZSp.rest v)) + G (ZSp.par v)) j) (s, (t : S1))) =
      crdN N (((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (ε * s, ε * t)) (ZSp.rest v)).2 +
        (β₀ (ε * s) - 1) • punctLoop L e (ZSp.par v, ε * t)) := funext fun j => by
    refine (map_add (fnL (M := SobModel.restr 3 w h0 hw I' hI) hk hs.half (s, (t : S1))) _ _).trans ?_
    rw [map_add]
    refine congrArg₂ (· + ·) ((hT 0 _ j s t).trans ?_) (hGv _ (mem_univ _) j s t)
    rw [ev_restQ, ev_restQ, h1, Prod.snd_zero, sub_zero]
  rw [h2, (crdN N).symm_apply_apply, mapOf_eq, stdMap_polar hB _ e (hs.nonneg s.2), Prod.snd_add, Prod.smul_snd, punctLoop_eq, sub_smul, one_smul]
  abel

include hs in
/-- **The map at a nodal point inside a floor.** -/
theorem exists_nodeRead {x : (NodedSurface.sigma Y).S} (hx : x ∈ (NodedSurface.sigma Y).nodalPts) (hx' : x ∉ B.punct) (hwx : ∀ m, w m ≤ (endSystem δ hB).w m x) :
    ∃ h : (ZSp δ hB N) 0 → (vecSc (Fin N) (scRestrOff 3 w h0 hw I' hI)) 0, IsScSmooth (E := ZSp δ hB N) (F := vecSc (Fin N) (scRestrOff 3 w h0 hw I' hI)) univ h ∧
      ∀ v (s : J') (t : ℝ), (mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart x) (ε * s, ε * t))).2 =
        (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 x (restQ hB 0 (ZSp.rest v)) +
        (crdN N).symm fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) (h v j) (s, (t : S1)) := by
  have hxp := (mem_pts_iff hB).2 (Or.inr hx)
  have hk : ∀ m, 2 ≤ (SobModel.restr 3 w h0 hw I' hI).k m := fun m => show 2 ≤ 3 + m by omega
  obtain ⟨T, hT⟩ := EndSystem.exists_resOp (𝔅.isDisk hB hxp) hs (M := SobModel.restr 3 w h0 hw I' hI) hk (crdN N) (Nat.le_succ 2) hxp (fun m => le_rfl) hwx
  have hu := isScDomain_univ (ZSp δ hB N)
  refine ⟨fun v => T 0 (restQ hB 0 (ZSp.rest v)), IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) (isScSmooth_restQ hB) (mapsTo_univ _ _), fun v s t => ?_⟩
  have h2 : (fun j => fnC J' (SobModel.restr 3 w h0 hw I' hI) (m := 0) (Nat.le_succ 2) (T 0 (restQ hB 0 (ZSp.rest v)) j) (s, (t : S1))) =
      crdN N ((endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart x) (ε * s, ε * t)) (restQ hB 0 (ZSp.rest v)) -
        (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 x (restQ hB 0 (ZSp.rest v))) := funext fun j => hT 0 _ j s t
  have h3 := polar_mem_disc (𝔅.chart x) (z := (ε * s, ε * t)) (hs.nonneg s.2)
  rw [h2, (crdN N).symm_apply_apply, add_sub_cancel, ev_restQ, mapOf_eq, stdMap_of_notMem, add_zero]
  exact fun z hz h => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl hz) (Or.inr hx) fun h => hx' (h ▸ hz)) h h3

end Read

/-! ## 2. The family of maps -/

section Family

/-- A family of vectors is sc-smooth if its components are. -/
theorem isScSmooth_pi_const {Z : ScBanach} {U : Set (Z 0)} (hU : IsScDomain Z U) {κ V : Type} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : Z 0 → κ → V} (hf : ∀ i, IsScSmooth (E := Z) (F := ScBanach.const V) U fun p => f p i) : IsScSmooth (E := Z) (F := ScBanach.const (κ → V)) U f := by
  classical
  let S : κ → V →L[ℝ] (κ → V) := fun i => ContinuousLinearMap.single ℝ (fun _ => V) i
  have h1 : f = fun x => ∑ i, S i (f x i) := by
    funext x i
    simp only [S, Finset.sum_apply, ContinuousLinearMap.single_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h1]
  exact IsScSmooth.finsetSum (F := ScBanach.const (κ → V)) hU Finset.univ fun i _ =>
    isScSmooth_contDiffOn_comp hU (hf i) isOpen_univ (S i).contDiff.contDiffOn fun _ _ => mem_univ _

/-- A pair of sc-smooth maps into finite-dimensional spaces. -/
theorem isScSmooth_pair_const {Z : ScBanach} {U : Set (Z 0)} (hU : IsScDomain Z U) {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {f : Z 0 → V} {g : Z 0 → V'} (hf : IsScSmooth (E := Z) (F := ScBanach.const V) U f)
    (hg : IsScSmooth (E := Z) (F := ScBanach.const V') U g) : IsScSmooth (E := Z) (F := ScBanach.const (V × V')) U fun p => (f p, g p) := by
  have h1 := isScSmooth_contDiffOn_comp hU hf isOpen_univ (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun v : V => (v, (0 : V'))).contDiffOn fun _ _ => mem_univ _
  have h2 := isScSmooth_contDiffOn_comp hU hg isOpen_univ (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun v : V' => ((0 : V), v)).contDiffOn fun _ _ => mem_univ _
  exact (h1.add hU h2).congr hU fun p _ => Prod.ext (add_zero _) (zero_add _)

lemma farCut_one_eq_zero {z : ℂ} (hz : Real.exp (-2 * Real.pi) < ‖z‖) : farCut 1 z = 0 := by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 ((Real.exp_pos _).trans hz))
  rw [GWMemoir.norm_expPolar, Real.exp_lt_exp] at hz
  rw [farCut_expPolar]
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [Real.pi_pos])

/-- **The map in the space of maps which is `ũ` off the discs `{s ≥ 1}`.** -/
theorem exists_coreMap : ∃ c : (ZSp δ hB N) 0 → ((endSystem δ hB).sp (RN N) 3 (Nat.le_succ 2)) 0,
    IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (RN N) 3 (Nat.le_succ 2)) univ c ∧
      ∀ v, ∀ y ∉ (endSystem δ hB).pts, (∀ x ∈ (endSystem δ hB).pts, y ∈ (𝔅.chart x).source → Real.exp (-2 * Real.pi) < ‖𝔅.chart x y‖) →
        (mapOf δ 𝔅 L hB v y).2 = (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 y (c v) := by
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hW
  let χ : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ∑ x ∈ W.finite_pts.toFinset, surfCut (farCut 1) (𝔅.chart x) y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (contMDiff_finsetSum fun x hx =>
    contMDiff_surfCut (𝔅.isDisk hB (W.finite_pts.mem_toFinset.1 hx)) (isCut_farCut (W.finite_pts.mem_toFinset.1 hx) zero_le_one))
  have near : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx => by
    have hd := 𝔅.isDisk hB hx
    have h1 : (𝔅.chart x) ⁻¹' ball 0 (Real.exp (-2 * Real.pi * 2)) ∈ 𝓝 x :=
      ((𝔅.chart x).continuousAt hd.hol.1).preimage_mem_nhds (by rw [hd.hol.2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
    filter_upwards [h1, (𝔅.chart x).open_source.mem_nhds hd.hol.1] with y hy hys
    have hy1 := mem_ball_zero_iff.1 hy
    have h2 : surfCut (farCut 1) (𝔅.chart x) y = 1 := by
      rw [surfCut, if_pos hys]
      by_cases h0 : 𝔅.chart x y = 0
      · rw [h0, farCut_zero]
      · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
        rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at hy1
        rw [← hp, farCut_expPolar]
        exact Real.smoothTransition.one_of_one_le (by nlinarith [Real.pi_pos])
    have h3 : y ∈ (𝔅.chart x).symm '' closedBall 0 1 :=
      ⟨_, mem_closedBall_zero_iff.2 (hy1.le.trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))), (𝔅.chart x).left_inv hys⟩
    simp only [χ]
    rw [Finset.sum_eq_single x, h2, sub_self]
    · intro x' hx' hne
      have hx' := W.finite_pts.mem_toFinset.1 hx'
      exact surfCut_eq_zero (isCut_farCut hx' zero_le_one) fun h =>
        Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) ((mem_pts_iff hB).1 hx') hne.symm) h3 h
    · exact fun h => absurd (W.finite_pts.mem_toFinset.2 hx) h
  have hf : ContMDiffOn (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, RN N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => χ q.2 • (stdMap 𝔅 L q.1 q.2).2) (univ ×ˢ univ) := by
    rintro ⟨m, y⟩ -
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hy : y ∈ B.punct
    · have h1 : ∀ᶠ q : NPar B × (NodedSurface.sigma Y).S in 𝓝 (m, y), χ q.2 = 0 := 
        (continuous_snd.tendsto (m, y)).eventually (near y ((mem_pts_iff hB).2 (Or.inl hy)))
      refine (contMDiffAt_const (c := (0 : RN N))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with q hq
      rw [hq, zero_smul]
    · have h1 := contMDiffAt_stdMap hB (𝔅 := 𝔅) (L := L) (q := (m, y)) hy
      have h2 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, RN N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => (stdMap 𝔅 L q.1 q.2).2) (m, y) :=
        ContMDiffAt.comp (g := (ContinuousLinearMap.snd ℝ ℝ (RN N))) (m, y) (ContinuousLinearMap.snd ℝ ℝ (RN N)).contDiff.contMDiff.contMDiffAt h1
      exact ((hχ.comp contMDiff_snd).contMDiffAt).smul h2
  obtain ⟨T, hT, hT'⟩ := W.exists_family (RN N) (Nat.le_succ 2) isOpen_univ (f := fun m y => χ y • (stdMap 𝔅 L m y).2) hf (N := {y | χ y = 0})
    (fun x hx => near x hx) fun p _ y hy => by rw [show χ y = 0 from hy, zero_smul]
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  refine ⟨fun v => restQ hB 0 (ZSp.rest v) + T (ZSp.par v), (isScSmooth_restQ hB).add hu (IsScSmooth.comp hu (isScDomain_univ _) hT hpar (mapsTo_univ _ _)), fun v y hy h => ?_⟩
  have h1 : χ y = 1 := by
    simp only [χ]
    rw [Finset.sum_eq_zero, sub_zero]
    intro x hx
    rw [surfCut]
    split_ifs with hs
    · exact farCut_one_eq_zero (h x (W.finite_pts.mem_toFinset.1 hx) hs)
    · rfl
  rw [map_add, hT' _ (mem_univ _), h1, one_smul, ev_restQ, mapOf_eq]
  rfl

variable (δ) in
include hB in
lemma exists_nodePt {x : (NodedSurface.sigma Y).S} (hx : x ∈ (NodedSurface.sigma Y).nodalPts) : ∃ q, nodePt hB q = x := by
  obtain ⟨p, hp, hxp⟩ := hx
  have h1 := nodePair_eq hB ⟨p, hp⟩
  change p = _ at h1
  rw [h1] at hxp
  rcases Sym2.mem_iff.1 hxp with h | h
  · exact ⟨(⟨p, hp⟩, true), h.symm⟩
  · exact ⟨(⟨p, hp⟩, false), h.symm⟩

/-- **The maps `ũ`, component in `ℝᴺ`, as an sc-smooth family of maps on the surface before gluing**, with coordinates on all necks; on the necks the loops agree, because the parameters
of the domain and of the map at the interface pairs are related. -/
theorem exists_mapFamily {U : Set ((GSp δ hB N) 0)} (hU : IsScDomain (GSp δ hB N) U) (hUd : U ⊆ glueDom hB) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P) (𝓕 : (endSystem δ hB).MapFamily (GSp δ hB N) U (RN N) P),
      (∀ x y, 𝓕.w x y = (mapOf δ 𝔅 L hB x.2.2 y).2) ∧ 𝓕.φ = 𝔅.chart ∧ ∀ i, (𝔅.necks hB).NeckRead U 𝓕.w 𝓕.par hatPar i := by
  let _ := hB.fintypeFree
  let P := NPar B × ((NodedSurface.sigma Y).nodes × Bool → RN N)
  let par : (GSp δ hB N) 0 → P := fun x => (ZSp.par x.2.2, fun q => (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 (nodePt hB q) (restQ hB 0 (ZSp.rest x.2.2)))
  have hV : IsScSmooth (E := GSp δ hB N) (F := ZSp δ hB N) U fun x => x.2.2 := IsScSmooth.of_subset hU (subset_univ _) isScSmooth_gV
  have cv : ∀ {F : ScBanach} {f : (ZSp δ hB N) 0 → F 0}, IsScSmooth (E := ZSp δ hB N) (F := F) univ f → IsScSmooth (E := GSp δ hB N) (F := F) U fun x => f x.2.2 := fun hf =>
    IsScSmooth.comp hU (isScDomain_univ _) hf hV (mapsTo_univ _ _)
  have hpar1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth (isScDomain_univ (ZSp δ hB N))
  have hpar : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const P) U par := isScSmooth_pair_const hU (cv hpar1) (isScSmooth_pi_const hU fun q =>
    cv (F := ScBanach.const (RN N)) (f := fun v => (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 (nodePt hB q) (restQ hB 0 (ZSp.rest v)))
      (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_ev _ (isScDomain_univ _)) (isScSmooth_restQ hB) (mapsTo_univ _ _)))
  obtain ⟨c, hc, hc'⟩ := exists_coreMap 𝔅 L hB
  -- the loops at the punctures and at the nodal points
  let ℓp : PEnd B → P × ℝ → RN N := fun e z => punctLoop L e (z.1.1, z.2)
  have sp : ∀ e, ContDiff ℝ ∞ (ℓp e) := fun e => (contDiff_punctLoop L hB e).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  let ℓn : (NodedSurface.sigma Y).nodes × Bool → P × ℝ → RN N := fun q z => z.1.2 q
  have sn : ∀ q, ContDiff ℝ ∞ (ℓn q) := fun q => (contDiff_apply ℝ (RN N) q).comp (contDiff_snd.comp contDiff_fst)
  have wpos : ∀ x, 0 ≤ (endSystem δ hB).w 0 x := fun x => ((endSystem δ hB).pos x).le
  refine ⟨P, inferInstance, inferInstance, inferInstance,
    { w := fun x y => (mapOf δ 𝔅 L hB x.2.2 y).2
      φ := 𝔅.chart
      disk := fun x hx => 𝔅.isDisk hB hx
      disj := fun x hx x' hx' h => 𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) ((mem_pts_iff hB).1 hx') h
      par := par
      par_smooth := hpar
      core := fun x => c x.2.2
      core_smooth := cv hc
      core_eq := fun x _ y hy h => hc' x.2.2 y hy h
      ends := fun x hx => ?_ }, fun _ _ => rfl, rfl, fun i => ?_⟩
  · by_cases hxp : x ∈ B.punct
    · obtain ⟨e, rfl⟩ := PEnd.exists_pt hxp
      obtain ⟨h, h1, h2⟩ := exists_punctRead 𝔅 L hB isSide_pos measurableSet_Ioi (wpos e.pt) ((endSystem δ hB).mono e.pt) e fun m => le_rfl
      exact ⟨Fin N, inferInstance, crdN N, 1, Ioi 0, Ici 0, isSide_pos, measurableSet_Ioi, _, SobModel.restr 3 _ _ _ _ measurableSet_Ioi, fun m => le_rfl,
        ℓp e, fun x => h x.2.2, sp e, fun p t => punctLoop_per L e _ t, cv h1, fun x _ s t => (h2 x.2.2 s t).trans (by rw [one_mul])⟩
    · have hxn := ((mem_pts_iff hB).1 hx).resolve_left hxp
      obtain ⟨q, rfl⟩ := exists_nodePt δ hB hxn
      obtain ⟨h, h1, h2⟩ := exists_nodeRead 𝔅 L hB isSide_pos measurableSet_Ioi (wpos (nodePt hB q)) ((endSystem δ hB).mono (nodePt hB q)) hxn hxp fun m => le_rfl
      exact ⟨Fin N, inferInstance, crdN N, 1, Ioi 0, Ici 0, isSide_pos, measurableSet_Ioi, _, SobModel.restr 3 _ _ _ _ measurableSet_Ioi, fun m => le_rfl,
        ℓn q, fun x => h x.2.2, sn q, fun p t => rfl, cv h1, fun x _ s t => h2 x.2.2 s t⟩
  · have hwt : ∀ m, (𝔅.necks hB).wt i m = (endSystem δ hB).w m ((𝔅.necks hB).pt (i, false)) := fun m => ((𝔅.necks hB).weight i m).symm
    rcases nodes_cases hB i with ⟨z, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨e1, e2⟩ := necks_iface hB 𝔅 z
      obtain ⟨h, h1, h2⟩ := exists_punctRead 𝔅 L hB isSide_pos measurableSet_Ioi ((𝔅.necks hB).wt_nonneg _) ((𝔅.necks hB).wt_mono _) (.inl z)
        fun m => (congrArg ((endSystem δ hB).w m) e1).le
      obtain ⟨g, g1, g2⟩ := exists_punctRead 𝔅 L hB isSide_neg measurableSet_Iio ((𝔅.necks hB).wt_nonneg _) ((𝔅.necks hB).wt_mono _) (.inr (.inl z))
        fun m => ((hwt m).trans (congrArg ((endSystem δ hB).w m) e2)).le
      refine ⟨Fin N, inferInstance, crdN N, ℓp (.inl z), ℓp (.inr (.inl z)), fun x => (h x.2.2, g x.2.2), sp _, sp _, fun p t => punctLoop_per L _ _ t, fun p t => punctLoop_per L _ _ t,
        IsScSmooth.scPair hU (cv h1) (cv g1), fun x _ s t => ?_, fun x _ s t => ?_, fun x hx h0 t => ?_⟩
      · have h3 := h2 x.2.2 s t
        rw [one_mul, one_mul] at h3
        exact (congrArg (fun y => (mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart y) _)).2) e1).trans h3
      · have h3 := g2 x.2.2 s t
        rw [neg_one_mul, neg_one_mul] at h3
        exact (congrArg (fun y => (mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart y) _)).2) e2).trans h3
      · have hxd := hUd hx
        have hr : 0 < x.1 (ifaceIdx hB z) := (hxd.2 _).lt_of_ne' fun h => h0 ((hatPar_iface_eq_zero_iff hxd z).2 h)
        have eo := hB.orbit_iface _ _ z.2
        have ek : covOf B z.1.2 = covOf B z.1.1 := by rw [covOf, covOf, eo]
        have eγ : L.γ z.1.2 = L.γ z.1.1 := (L.iface _ _ z.2).symm
        have h3 := congrArg Prod.snd (stdEnd_rev (γ := loopR (L.emb ∘ L.γ z.1.1)) (k := covOf B z.1.1) (P := ifPar hB z x.2.2) (loopR_per _) (perOf_pos (B := B) z.1.1) hr
          (lengthDomain_subset_rhoDomain (perOf_pos (B := B) z.1.1) (lengthDomain_of_mem hxd z)) 0 (0, t))
        rw [← hatPar_iface x z] at h3
        simp only [stdEnd, loopR, Prod.snd_sub, sub_zero, Int.cast_zero, add_zero, Int.cast_neg, Int.cast_natCast] at h3
        change (L.emb ∘ L.γ z.1.1) ((1 * covOf B z.1.1 * t + ((ZSp.par x.2.2).1 z).2.2.1 : ℝ) : S1) = (L.emb ∘ L.γ z.1.2)
          ((-1 * covOf B z.1.2 * (glTwist (hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩) - t) + (((ZSp.par x.2.2).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par x.2.2).1 z).2.2.2) : ℝ) : S1)
        rw [ek, eγ, one_mul, neg_one_mul]
        exact h3.symm
    · set i : (NodedSurface.sigma Y).nodes := ⟨e.1, e.2.1⟩ with hi
      have p1 : ∀ b, (𝔅.necks hB).pt (i, b) ∉ B.punct := necks_node hB 𝔅 e
      have n1 : ∀ b, (𝔅.necks hB).pt (i, b) ∈ (NodedSurface.sigma Y).nodalPts := fun b => nodePt_nodal hB (i, b)
      obtain ⟨h, h1, h2⟩ := exists_nodeRead 𝔅 L hB isSide_pos measurableSet_Ioi ((𝔅.necks hB).wt_nonneg i) ((𝔅.necks hB).wt_mono i) (n1 true) (p1 true) fun m => le_rfl
      obtain ⟨g, g1, g2⟩ := exists_nodeRead 𝔅 L hB isSide_neg measurableSet_Iio ((𝔅.necks hB).wt_nonneg i) ((𝔅.necks hB).wt_mono i) (n1 false) (p1 false) fun m => (hwt m).le
      refine ⟨Fin N, inferInstance, crdN N, ℓn (i, true), ℓn (i, false), fun x => (h x.2.2, g x.2.2), sn _, sn _, fun p t => rfl, fun p t => rfl,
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
        exact (EndSystem.ev_mem (restQ hB 0 (ZSp.rest x.2.2))).2.2.1 _ _ hD

end Family

/-! ## 3. The glued maps -/

namespace EndSystem.Necks

variable {X : NodedSurface} {W : EndSystem X} {I₀ : Type} (N₀ : W.Necks I₀)

lemma chart_polar (q : I₀ × Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : N₀.φ q (X.polar (N₀.φ q) p) = expPolar p := by
  obtain ⟨z, hz, h⟩ := polar_mem_disc (N₀.φ q) hp
  have h1 : expPolar p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  exact (N₀.φ q).right_inv ((N₀.disk q).target h1)

/-- A point of the closed discs has only one description by polar coordinates, up to the angle. -/
lemma polar_unique {q q' : I₀ × Bool} {p p' : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : 0 ≤ p'.1) (h : X.polar (N₀.φ q) p = X.polar (N₀.φ q') p') : q = q' ∧ p.1 = p'.1 := by
  have h1 : q = q' := by
    by_contra hne
    exact Set.disjoint_left.1 (N₀.disj q q' hne) (polar_mem_disc _ hp) (h ▸ polar_mem_disc _ hp')
  subst h1
  have h2 := congrArg (fun y => ‖N₀.φ q y‖) h
  simp only [N₀.chart_polar q hp, N₀.chart_polar q hp', GWMemoir.norm_expPolar, Real.exp_eq_exp] at h2
  exact ⟨rfl, by nlinarith [Real.pi_pos]⟩

/-- A point of a closed disc, other than the centre, has polar coordinates with `s ≥ 0`. -/
lemma exists_polar {q : I₀ × Bool} {y : X.S} (hy : y ∈ N₀.disc q) (hne : y ≠ N₀.pt q) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ X.polar (N₀.φ q) p = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hz0 : z ≠ 0 := by
    rintro rfl
    have h3 := (N₀.φ q).left_inv (N₀.disk q).hol.1
    rw [(N₀.disk q).hol.2.1] at h3
    exact hne h3
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz0
  rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hz
  exact ⟨p, by nlinarith [Real.pi_pos], rfl⟩

lemma kept_of_notMem_active {a : I₀ → ℂ} {y : X.S} (hy : y ∉ N₀.active a) : y ∈ N₀.kept a := fun i h0 b p hp h =>
  absurd (mem_iUnion₂.2 ⟨i, h0, by cases b; exacts [Or.inr (h ▸ polar_mem_disc _ hp), Or.inl (h ▸ polar_mem_disc _ hp)]⟩) hy

lemma polar_mem_kept {a : I₀ → ℂ} {i : I₀} {b : Bool} {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < glLength (a i) / 2 + 3) : X.polar (N₀.φ (i, b)) p ∈ N₀.kept a :=
  fun j _ b' p' h0 h => by
    obtain ⟨h1, h2⟩ := N₀.polar_unique hp h0 h
    obtain rfl := congrArg Prod.fst h1
    exact h2 ▸ hp'

end EndSystem.Necks

section Glued

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)

/-- The two points of the neck `i`, in both orders. -/
lemma necks_mem_nodes (i : (NodedSurface.sigma Y).nodes) (b : Bool) : s((𝔅.necks hB).pt (i, b), (𝔅.necks hB).pt (i, !b)) = i.1 := by
  cases b
  · exact Sym2.eq_swap.trans (necks_pair hB 𝔅 i).symm
  · exact (necks_pair hB 𝔅 i).symm

variable {hB}
include hx

/-- The two points of a neck on the pieces, with the plumbing parameter. -/
lemma necks_piece (i : (NodedSurface.sigma Y).nodes) (b : Bool) : ∃ c, ∃ y : nodalPts (Y c), (𝔅.necks hB).pt (i, b) = ⟨c, y.1⟩ ∧ (𝔅.necks hB).pt (i, !b) = ⟨c, (partner y).1⟩ ∧
    hatPar x i = glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∧ (gluePar x c).at' y = gluingConst (hatPar x i) := by
  have h0 := necks_mem_nodes 𝔅 hB i b
  obtain ⟨c, y, h1, h2⟩ := mem_nodes_sigma.1 (h0.symm ▸ i.2)
  have h3 : hatPar x i = glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) := by rw [hatPar, ← h0, h1, h2]
  exact ⟨c, y, h1, h2, h3, by rw [gluePar_at hx, h3]⟩

/-- The points off the discs of the glued necks lie in the core. -/
lemma mem_core_of_notMem_active {y : (NodedSurface.sigma Y).S} (hy : y ∉ (𝔅.necks hB).active (hatPar x)) : y ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := by
  obtain ⟨c, q⟩ := y
  intro y h0 hq
  have hn : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩
  have h1 : hatPar x ⟨_, hn⟩ ≠ 0 := fun h => h0 (by rw [gluePar_at hx, ← gluingConst_zero, ← h]; rfl)
  have h2 : ∃ b, (𝔅.necks hB).pt (⟨_, hn⟩, b) = ⟨c, y.1⟩ := by
    have h3 := necks_pair hB 𝔅 ⟨_, hn⟩
    rcases Sym2.eq_iff.1 h3 with h | h
    · exact ⟨true, h.1.symm⟩
    · exact ⟨false, h.1.symm⟩
  obtain ⟨b, hb⟩ := h2
  have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
  have h4 : (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.necks hB).disc (⟨_, hn⟩, b) := by
    change _ ∈ (𝔅.chart ((𝔅.necks hB).pt (⟨_, hn⟩, b))).symm '' closedBall 0 1
    rw [hb, chart_nodal' y hf, image_nodal]
    exact ⟨q, hq, rfl⟩
  exact hy (mem_iUnion₂.2 ⟨_, h1, by cases b; exacts [Or.inr h4, Or.inl h4]⟩)


include hβ

/-- The component of the glued map in `ℝᴺ` off the glued necks is that of `ũ`. -/
theorem glueMap_snd_core {y : (NodedSurface.sigma Y).S} (hy : y ∉ (𝔅.necks hB).active (hatPar x)) (hyp : y ∉ B.punct) :
    (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 = (mapOf δ 𝔅 L hB x.2.2 y).2 := by
  rw [glueMap_core 𝔅 L hk hβ x (mem_core_of_notMem_active 𝔅 hx hy), shiftedMap_apply 𝔅 L x hyp]; rfl

/-- **The component of the glued map in `ℝᴺ` on the necks.** -/
theorem glueMap_snd_neck (i : (NodedSurface.sigma Y).nodes) (h0 : hatPar x i ≠ 0) (b : Bool) {s t : ℝ} (hs : 0 ≤ s) (hs' : s < glLength (hatPar x i)) :
    (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)))).2 =
      β (s - glLength (hatPar x i) / 2) • (mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t))).2 +
        β (-(s - glLength (hatPar x i) / 2)) •
          (mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t))).2 := by
  obtain ⟨c, y, h1, h2, h3, -⟩ := necks_piece 𝔅 hx i b
  have e1 : ∀ p, (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) p = ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ := fun p => by
    rw [necks_φ, h1, polar_chart 𝔅 y p hB]
  have e2 : ∀ p, (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) p = ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩ := fun p => by
    rw [necks_φ, h2, polar_chart 𝔅 (partner y) p hB]
  have hR : 0 ≤ glLength (hatPar x i) - s := by linarith
  rw [e1, e2, glueMap_neck 𝔅 L hk hβ hx y h3 h0 (p := (s, t)) hs hs', Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
    shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 y (p := (s, t)) hs hB), shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 (partner y) (p := (_, _)) hR hB)]
  rfl

end Glued

/-! ## 4. The data of the bundle and the strong bundle retraction -/

section Main

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {C : Set ((GSp δ hB N) 0)} (r : ScRetraction (GSp δ hB N) C)

include hβ in
/-- **The data `(O, a, ŵ_x)` over the glued buildings.** Let `r` be an sc-smooth retraction with domain in `hatDom` and image `O`, such that the component in `ℝᴺ` of the glued maps
`w_x`, `x ∈ O`, has values in `A` (for the retraction of the local model `A` is the image of `Q`). Then there are data over `O` with the discs of `𝔅`, the gluing parameters
`hatPar`, and maps `ŵ_x` on the surface before gluing, which are the glued maps `w_x` at all points used for the glued surface. -/
theorem exists_glueData (hr : r.U ⊆ hatDom hB) {A : Set (RN N)} (hA : ∀ x ∈ r.U, r x = x → ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
      (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 ∈ A) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P) (𝒟 : PullData (𝔅.necks hB) r (RN N) P), 𝒟.a = hatPar ∧ 𝒟.A = A ∧
      ∀ x ∈ r.U, ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → 𝒟.w x y = (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 := by
  have hrd : r.U ⊆ glueDom hB := hr.trans inter_subset_left
  obtain ⟨P, i1, i2, i3, 𝓕, h1, h2, h3⟩ := exists_mapFamily 𝔅 L hB r.isScDomain hrd
  have hsm : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ((NodedSurface.sigma Y).nodes → ℂ)) r.U hatPar :=
    IsScSmooth.of_subset r.isScDomain (hr.trans fun _ hx => hx.1.1) isScSmooth_hatPar
  have hpt : ∀ y ∉ (endSystem δ hB).pts, y ∉ B.punct := fun y hy h => hy ((mem_pts_iff hB).2 (Or.inl h))
  have hφ : ∀ q, 𝓕.φ ((𝔅.necks hB).pt q) = (𝔅.necks hB).φ q := fun q => by rw [h2, necks_φ]
  -- the values of the formulas are values of the glued maps
  have core : ∀ x ∈ r.U, ∀ y ∉ (endSystem δ hB).pts, y ∉ (𝔅.necks hB).active (hatPar x) →
      𝓕.w x y = (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 := fun x hx y hy hya => by
    rw [h1, glueMap_snd_core 𝔅 L hβ hk (hrd hx) hya (hpt y hy)]
  have neck : ∀ x ∈ r.U, ∀ i, hatPar x i ≠ 0 → ∀ b, ∀ s t : ℝ, 0 ≤ s → s < glLength (hatPar x i) / 2 + 3 →
      β (s - glLength (hatPar x i) / 2) • 𝓕.w x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)) +
        β (-(s - glLength (hatPar x i) / 2)) • 𝓕.w x ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) (glLength (hatPar x i) - s, glTwist (hatPar x i) - t)) =
      (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)))).2 := fun x hx i h0 b s t hs hs' => by
    have h5 := five_lt_glLength h0 (hatPar_mem (hr hx) i)
    rw [h1, h1, glueMap_snd_neck 𝔅 L hβ hk (hrd hx) i h0 b hs (by linarith)]
  obtain ⟨𝒟, e1, e2, e3, e4⟩ := 𝓕.exists_pullData (𝔅.necks hB) hφ hβ hsm (fun x hx => hatPar_mem (hr hx)) h3 (A := A)
    (fun x hx hrx y hy hya => by rw [core x hx y hy hya]; exact hA x hx hrx y hy ((𝔅.necks hB).kept_of_notMem_active hya))
    (fun x hx hrx i h0 b s t hs hs' => by
      rw [neck x hx i h0 b s t hs hs']
      exact hA x hx hrx _ (((𝔅.necks hB).disk (i, b)).polar_notMem (p := (s, t)) hs) ((𝔅.necks hB).polar_mem_kept (p := (s, t)) hs hs'))
  refine ⟨P, i1, i2, i3, 𝒟, e1, e2, fun x hx y hy hyk => ?_⟩
  by_cases hya : y ∈ (𝔅.necks hB).active (hatPar x)
  · obtain ⟨i, h0, h⟩ := mem_iUnion₂.1 hya
    obtain ⟨b, hb⟩ : ∃ b, y ∈ (𝔅.necks hB).disc (i, b) := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    obtain ⟨p, hp, rfl⟩ := (𝔅.necks hB).exists_polar hb fun h => hy (h ▸ (𝔅.necks hB).mem _)
    have h5 := hyk i h0 b p hp rfl
    exact (e4 x hx i h0 b p.1 p.2 hp h5.le).trans (neck x hx i h0 b p.1 p.2 hp h5)
  · rw [e3 x hx y hya, core x hx y hy hya]

include hβ in
/-- **The hat retraction followed by `c(w_x)` is a strong bundle retraction** over the glued buildings: for a smooth family `c` of complex linear maps of `(ℝ × ℝᴺ) ⊗ ℂ` which are
projections at the points of `A`, and an sc-smooth retraction `r` of the base such that the glued maps `w_x`, `r(x) = x`, have their component in `ℝᴺ` in `A`. The retraction is
`(x, ξ) ↦ (r(x), Π_{r(x)} ξ)`, and `Π_x ξ = c(w_x) · ρ_{a(x)} ξ` at the points which are used for the glued surface. The fibre over
`x`, `r(x) = x`, consists of the `ξ` with `ρ_{a(x)} ξ = ξ` and `c(w_x) ξ = ξ` at these points. -/
theorem exists_isStrongBundleRetraction_glue {A : Set (RN N)} (hr : r.U ⊆ hatDom hB) (hA : ∀ x ∈ r.U, r x = x → ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
      (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 ∈ A)
    {c : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (hc : ContDiff ℝ ∞ c) (hcJ : ∀ q v, c q (mulI (RN N) v) = mulI (RN N) (c q v)) (hcc : ∀ q ∈ A, ∀ v, c q (c q v) = c q v)
    {ι : Type} [Fintype ι] (e : Cx (RN N) ≃L[ℝ] (ι → ℝ)) :
    ∃ R : (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0 → (GSp δ hB N) 0 × (((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) 0,
      IsStrongBundleRetraction (E := GSp δ hB N) (F := ((endSystem δ hB).cxBundle (V := RN N)).sp 2 le_rfl) r.U R ∧ (∀ y, (R y).1 = r y.1) ∧
      (∀ x ∈ r.U, r x = x → ∀ ξ, ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
        ((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y (R (x, ξ)).2 = (c (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2).comp
          (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ((𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (V := RN N)) le_rfl e hβ (hatPar x) 0 ξ))) ∧
      ∀ x ∈ r.U, ∀ ξ, R (x, ξ) = (x, ξ) ↔ r x = x ∧ (𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (V := RN N)) le_rfl e hβ (hatPar x) 0 ξ = ξ ∧
        ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → (c (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2).comp
          (((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ξ) = ((endSystem δ hB).cxBundle (V := RN N)).ev le_rfl 0 y ξ := by
  obtain ⟨P, i1, i2, i3, 𝒟, e1, e2, e3⟩ := exists_glueData 𝔅 L hB hβ hk r hr hA
  refine ⟨𝒟.proj mulI_mulI e hβ hc hcJ, 𝒟.isStrongBundleRetraction mulI_mulI e hβ hc hcJ fun q hq => hcc q (e2 ▸ hq), fun _ => rfl, fun x hx hrx ξ y hy hyk => ?_,
    fun x hx ξ => ?_⟩
  swap
  · refine (𝒟.proj_eq_self_iff mulI_mulI e hβ hc hcJ hx ξ).trans ?_
    rw [e1]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hyk => by rw [e3 x hx y hy hyk]
  change EndBundle.ev _ _ _ _ (𝒟.mul mulI_mulI hc hcJ (r x, (𝔅.necks hB).hatOp _ le_rfl e hβ (𝒟.a (r x)) 0 ξ)) = _
  rw [hrx, 𝒟.ev_mul mulI_mulI hc hcJ hx _ hy, e1, e3 x hx y hy hyk]

end Main

end SFT
