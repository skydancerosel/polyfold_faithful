import SFT.Building.FilledFredholm

/-!
# The linear conditions in the variables of the patching

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The space `KSrc` of the parameters `((r, a, k), v)`, `k ∈ ker conOp`, is compared with the space of the variables `(b, (c, x))` of the patching.

* `conA`: the linear conditions as a bounded linear map of `(c, x)`; **`conMap_secV`**: these are the conditions on the point with the variables `(b, (c, x))`, because the shears change nothing off the discs.
* `invE`: the variables `(b, (c, x))` of a point of `KSrc`; `isScSmooth_invE`.
* `invE_srcE`, `srcE_invE`, `conA_invE`: `srcE` is a bijection from `{conA = 0}` onto `KSrc`, with the inverse `invE`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} {x₀ : ∀ m, secF 𝒜 h m}
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-! ## 1. The linear conditions -/

variable (X 𝒜 h) in
/-- The section `w + x` with the values `w` at the nodes, as an operator of `(c, x)`. -/
def secVOp : ScOperator (VarS 𝒜 h) (SecSp 𝒜 h) where
  lvl m := (ContinuousLinearMap.inr ℝ (NPar X.B) (secM 𝒜 h m)).comp ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).toContinuousLinearMap.comp
    ((((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).comp (ContinuousLinearMap.fst ℝ (CV X 𝒜 h) (secF 𝒜 h m))).prod (ContinuousLinearMap.snd ℝ (CV X 𝒜 h) (secF 𝒜 h m))))
  incl_comm m x := Prod.ext rfl ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)).incl_comm m (x.1.2.2.2, x.2))

variable (X 𝒜 h) in
/-- **The linear conditions on `(c, x)`.** -/
def conA : (VarS 𝒜 h) 0 →L[ℝ] (Fin (X.B.top + 1) → ℝ) × ((z : X.K.pts) → RN (X.K.type z).d × ℝ) := (conMap 𝒜 h X.K).comp (secVOp X 𝒜 h 0)

/-- The shears change nothing off the discs. -/
theorem sev_secShear_off (χ : Pr X.B → ℝ → ℝ) (θ : Pr X.B → ℝ) (z : secF 𝒜 h 0) {y : X.Srf.S} (hd : ∀ x ∈ X.B.punct ∪ X.Srf.nodalPts, y ∉ X.𝓕.𝔅.disc x) (hp : y ∉ (endSystem δ X.hB).pts) :
    sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y ((pairSystem (h := h) 𝒯).secShear M χ θ 0 z) = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y z := by
  have h1 := patchAct_apply (fun n => (M n).ρ) (fun n => (M n).η) (fun n => pairShear 3 ((pairSystem (h := h) 𝒯).δ n) ((pairSystem (h := h) 𝒯).h0 n) ((pairSystem (h := h) 𝒯).hmono n) (Option (Fin (finrank ℝ E))) (χ n)) θ 0 z
  refine (congrArg (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y) h1).trans ?_
  rw [map_add, map_sum]
  refine (congrArg _ (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  obtain ⟨g, hg⟩ := exists_isRep_one (show 2 ≤ 2 + 1 + 0 by omega) (pairShear 3 ((pairSystem (h := h) 𝒯).δ j) ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j) (Option (Fin (finrank ℝ E))) (χ j) (θ j) 0 ((M j).ρ 0 z) - (M j).ρ 0 z)
  exact ((M j).η_spec 0 (by omega) _ g hg).2 y (by rw [EndSystem.free_pts]; exact hp) fun b p hpp e => hd _ (pairPt_mem (j, !b)) (e ▸ polar_mem_disc (X.𝓕.𝔅.chart (pairPt (j, !b))) hpp.le)

/-- **The conditions do not see the parameters `b`, nor the shears.** -/
theorem conMap_secV (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m) (n : NPar X.B) (x : (VarS 𝒜 h) 0) : conMap 𝒜 h X.K (mkM 𝒜 h 0 (n, secV M χ x₀ 0 x.1 x.2)) = conA X 𝒜 h x := by
  refine conMap_congr X.anchorsOff X.K fun y hy hd => ?_
  have hp : y ∉ (endSystem δ X.hB).pts := fun h1 => ((mem_pts_iff X.hB).1 h1).elim hy fun h2 => hd y (Or.inr h2) (X.𝓕.𝔅.mem_disc (Or.inr h2))
  change sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (x.1.2.2.2, shF M χ x₀ 0 x.1 x.2)) = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (x.1.2.2.2, x.2))
  rw [splitNodes_sev, splitNodes_sev]
  congr 1
  have h1 := sev_secShear_off M χ (thB x.1) (HAdd.hAdd (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) x.2 (x₀ 0)) hd hp
  refine (map_sub (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y) ((pairSystem (h := h) 𝒯).secShear M χ (thB x.1) 0 (HAdd.hAdd (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) x.2 (x₀ 0))) (x₀ 0)).trans ?_
  refine (congrArg (fun w => w - sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y (x₀ 0)) (h1.trans (map_add _ _ _))).trans ?_
  exact add_sub_cancel_right _ _

/-! ## 2. The inverse of the change of variables -/

/-- The part `(b, c)` without the values at the nodes, linear in `(r, a, n, v)`, with the values `w`. -/
def bcL : ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × NPar X.B × X.𝓕.DefPar × (mapBundle 𝒜 h).nodVal) →L[ℝ] (PV X × CV X 𝒜 h) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ((q.1, ((fun z => ((q.2.2.1.1 z).1, (q.2.2.1.1 z).2.1)), q.2.1)), ((fun z => ((q.2.2.1.1 z).2.2.1, (q.2.2.1.1 z).2.2.2)), (q.2.2.1.2, (q.2.2.2.1, q.2.2.2.2))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable (𝒜 h) in
/-- The parameters and the section of a point of `KSrc`, with the values at the nodes split off. -/
def parK (p : (KSrc X 𝒜 h) 0) : ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × NPar X.B × X.𝓕.DefPar × (mapBundle 𝒜 h).nodVal) × secF 𝒜 h 0 :=
  let ξ : (SecSp 𝒜 h) 0 := kerIncl X 𝒜 h 0 p.1.2.2 - SecSp.cen 𝒜 h X.v₀
  let s := (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm ξ.2
  ((p.1.1, p.1.2.1, ξ.1, p.2, s.1), s.2)

/-- **The variables of a point of `KSrc`.** -/
def invE (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m) (p : (KSrc X 𝒜 h) 0) : (AllS 𝒜 h) 0 :=
  let q := bcL (𝒜 := 𝒜) (h := h) (parK 𝒜 h p).1
  (q.1, (q.2, HSub.hSub (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) ((pairSystem (h := h) 𝒯).secShear M χ (-thB q.2) 0 ((parK 𝒜 h p).2 + x₀ 0)) (x₀ 0)))

variable (hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m) (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)

include hχ in
theorem shF_shear (c : CV X 𝒜 h) (x : secF 𝒜 h 0) :
    shF M χ x₀ 0 c (HSub.hSub (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) ((pairSystem (h := h) 𝒯).secShear M χ (-thB c) 0 (x + x₀ 0)) (x₀ 0)) = x := by
  let S := (pairSystem (h := h) 𝒯).secShear M χ
  have h1 : S (thB c) 0 (S (-thB c) 0 (x + x₀ 0)) = x + x₀ 0 := ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).apply_neg (thB c) 0 _
  have h2 : ∀ z : secF 𝒜 h 0, HAdd.hAdd (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) (z - x₀ 0) (x₀ 0) = z := fun z => sub_add_cancel z _
  exact (congrArg (fun w : secF 𝒜 h 0 => HSub.hSub (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) w (x₀ 0)) ((congrArg (S (thB c) 0) (h2 _)).trans h1)).trans (add_sub_cancel_right x (x₀ 0))

include hχ in
theorem shear_shF (c : CV X 𝒜 h) (x : secF 𝒜 h 0) :
    HSub.hSub (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) ((pairSystem (h := h) 𝒯).secShear M χ (-thB c) 0 (shF M χ x₀ 0 c x + x₀ 0)) (x₀ 0) = x := by
  let S := (pairSystem (h := h) 𝒯).secShear M χ
  have h1 : S (-thB c) 0 (S (thB c) 0 (x + x₀ 0)) = x + x₀ 0 := ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).neg_apply (thB c) 0 _
  have h2 : ∀ z : secF 𝒜 h 0, HAdd.hAdd (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) (z - x₀ 0) (x₀ 0) = z := fun z => sub_add_cancel z _
  exact (congrArg (fun w : secF 𝒜 h 0 => HSub.hSub (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) w (x₀ 0)) ((congrArg (S (-thB c) 0) (h2 _)).trans h1)).trans (add_sub_cancel_right x (x₀ 0))

theorem conMap_cen (C : SecCoord X 𝒜 h) : conMap 𝒜 h X.K (SecSp.cen 𝒜 h X.v₀) = 0 := C.cen_mem_core.2.2

include hΦ in
/-- On `{conA = 0}` the projection `Φ` changes nothing. -/
theorem kerIncl_srcE (C : SecCoord X 𝒜 h) {q : (AllS 𝒜 h) 0} (hq : conA X 𝒜 h q.2 = 0) :
    kerIncl X 𝒜 h 0 (srcE M χ x₀ Φ q).1.2.2 = SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL (q.1, q.2.1), secV M χ x₀ 0 q.2.1 q.2.2) := by
  set ξ := SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL (q.1, q.2.1), secV M χ x₀ 0 q.2.1 q.2.2) with hξ
  have h1 : conMap 𝒜 h X.K ξ = 0 := by rw [hξ, map_add, conMap_cen C, conMap_secV M χ x₀, hq, add_zero]
  change kerIncl X 𝒜 h 0 (Φ 0 ξ) = ξ
  rw [← kerIncl_proj h1, hΦ]

include hΦ hχ in
/-- **`invE` is a left inverse of `srcE` on `{conA = 0}`.** -/
theorem invE_srcE (C : SecCoord X 𝒜 h) {q : (AllS 𝒜 h) 0} (hq : conA X 𝒜 h q.2 = 0) : invE M χ x₀ (srcE M χ x₀ Φ q) = q := by
  have h1 : kerIncl X 𝒜 h 0 (srcE M χ x₀ Φ q).1.2.2 - SecSp.cen 𝒜 h X.v₀ = mkM 𝒜 h 0 (nL (q.1, q.2.1), secV M χ x₀ 0 q.2.1 q.2.2) := by rw [kerIncl_srcE M hΦ C hq, add_sub_cancel_left]
  have h2 : parK 𝒜 h (srcE M χ x₀ Φ q) = ((q.1.1, q.1.2.2, nL (q.1, q.2.1), q.2.1.2.2.1, q.2.1.2.2.2), shF M χ x₀ 0 q.2.1 q.2.2) := by
    have h3 : (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (secV M χ x₀ 0 q.2.1 q.2.2) = (q.2.1.2.2.2, shF M χ x₀ 0 q.2.1 q.2.2) := (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm_apply_apply _
    unfold parK
    simp only [h1]
    change ((_, _, _, _, ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (secV M χ x₀ 0 q.2.1 q.2.2)).1), ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (secV M χ x₀ 0 q.2.1 q.2.2)).2) = _
    rw [h3]; rfl
  unfold invE
  simp only [h2]
  exact Prod.ext rfl (Prod.ext rfl (shear_shF M hχ q.2.1 q.2.2))

/-- The section of the point with the variables `invE p`. -/
theorem mkM_invE (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (p : (KSrc X 𝒜 h) 0) :
    mkM 𝒜 h 0 (nL ((invE M χ x₀ p).1, (invE M χ x₀ p).2.1), secV M χ x₀ 0 (invE M χ x₀ p).2.1 (invE M χ x₀ p).2.2) = kerIncl X 𝒜 h 0 p.1.2.2 - SecSp.cen 𝒜 h X.v₀ := by
  refine Prod.ext rfl ?_
  change splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 ((parK 𝒜 h p).1.2.2.2.2, shF M χ x₀ 0 (invE M χ x₀ p).2.1 (invE M χ x₀ p).2.2) = _
  rw [show shF M χ x₀ 0 (invE M χ x₀ p).2.1 (invE M χ x₀ p).2.2 = (parK 𝒜 h p).2 from shF_shear M hχ _ _]
  exact (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).apply_symm_apply _

include hχ in
theorem conA_invE (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) : conA X 𝒜 h (invE M χ x₀ p).2 = 0 := by
  rw [← conMap_secV M χ x₀ (nL ((invE M χ x₀ p).1, (invE M χ x₀ p).2.1)), mkM_invE M hχ, map_sub, conMap_kerIncl, conMap_cen C, sub_zero]

include hΦ hχ in
/-- **`invE` is a right inverse of `srcE`.** -/
theorem srcE_invE (p : (KSrc X 𝒜 h) 0) : srcE M χ x₀ Φ (invE M χ x₀ p) = p := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  change Φ 0 (SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL ((invE M χ x₀ p).1, (invE M χ x₀ p).2.1), secV M χ x₀ 0 (invE M χ x₀ p).2.1 (invE M χ x₀ p).2.2)) = _
  rw [mkM_invE M hχ, add_sub_cancel, hΦ]

/-! ## 3. Smoothness -/

variable (X 𝒜 h) in
/-- The linear part of `parK`. -/
def parKOp : ScOperator (KSrc X 𝒜 h) ((ScBanach.const ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × NPar X.B × X.𝓕.DefPar × (mapBundle 𝒜 h).nodVal)).prod (secFS 𝒜 h)) where
  lvl m :=
    let k : (KSrc X 𝒜 h) m →L[ℝ] (kerSp X 𝒜 h) m := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) m)).comp ((ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) _).comp (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar))
    let ξ : (KSrc X 𝒜 h) m →L[ℝ] NPar X.B × secM 𝒜 h m := (show (kerSp X 𝒜 h) m →L[ℝ] NPar X.B × secM 𝒜 h m from kerIncl X 𝒜 h m).comp k
    let s : (KSrc X 𝒜 h) m →L[ℝ] (mapBundle 𝒜 h).nodVal × secF 𝒜 h m := (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ (NPar X.B) (secM 𝒜 h m)).comp ξ)
    (((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) _).comp (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)).prod (((ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) m)).comp ((ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) _).comp (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar))).prod
      (((ContinuousLinearMap.fst ℝ (NPar X.B) (secM 𝒜 h m)).comp ξ).prod ((ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar).prod ((ContinuousLinearMap.fst ℝ _ (secF 𝒜 h m)).comp s))))).prod ((ContinuousLinearMap.snd ℝ (mapBundle 𝒜 h).nodVal (secF 𝒜 h m)).comp s)
  incl_comm m x := by
    have h1 := (kerIncl X 𝒜 h).incl_comm m x.1.2.2
    have h2 : (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).incl m (kerIncl X 𝒜 h (m + 1) x.1.2.2).2 = (kerIncl X 𝒜 h m ((kerSp X 𝒜 h).incl m x.1.2.2)).2 := congrArg Prod.snd h1
    have h3 := (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)).symm.toScOperator.incl_comm m (kerIncl X 𝒜 h (m + 1) x.1.2.2).2
    have h4 := h3.trans (congrArg ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).symm) h2)
    have h5 : (kerIncl X 𝒜 h (m + 1) x.1.2.2).1 = (kerIncl X 𝒜 h m ((kerSp X 𝒜 h).incl m x.1.2.2)).1 := (congrArg Prod.fst h1 :)
    have h6 : ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) (m + 1)).symm (kerIncl X 𝒜 h (m + 1) x.1.2.2).2).1 = ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).symm (kerIncl X 𝒜 h m ((kerSp X 𝒜 h).incl m x.1.2.2)).2).1 := (congrArg Prod.fst h4 :)
    have h7 : (secFS 𝒜 h).incl m ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) (m + 1)).symm (kerIncl X 𝒜 h (m + 1) x.1.2.2).2).2 = ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).symm (kerIncl X 𝒜 h m ((kerSp X 𝒜 h).incl m x.1.2.2)).2).2 := (congrArg Prod.snd h4 :)
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext h5 (Prod.ext rfl h6)))) h7

theorem parK_eq (p : (KSrc X 𝒜 h) 0) : parK 𝒜 h p = parKOp X 𝒜 h 0 p - ((0, 0, ZSp.par X.v₀, 0, 0), 0) := by
  have h1 : (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (kerIncl X 𝒜 h 0 p.1.2.2 - SecSp.cen 𝒜 h X.v₀).2 = (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (kerIncl X 𝒜 h 0 p.1.2.2).2 :=
    congrArg _ (sub_zero (kerIncl X 𝒜 h 0 p.1.2.2).2)
  unfold parK
  simp only [h1]
  refine Prod.ext (Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm (Prod.ext rfl (Prod.ext (sub_zero _).symm (sub_zero _).symm)))) (sub_zero _).symm

include hx₀ hχ in
/-- **`invE` is sc-smooth.** -/
theorem isScSmooth_invE : IsScSmooth (E := KSrc X 𝒜 h) (F := AllS 𝒜 h) univ (invE M χ x₀) := by
  have hd : IsScDomain (KSrc X 𝒜 h) univ := isScDomain_univ _
  let Pp := (Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × NPar X.B × X.𝓕.DefPar × (mapBundle 𝒜 h).nodVal
  have h0 : IsScSmooth (E := KSrc X 𝒜 h) (F := (ScBanach.const Pp).prod (secFS 𝒜 h)) univ (parK 𝒜 h) := by
    have c0 : (((0, 0, ZSp.par X.v₀, 0, 0), 0) : ((ScBanach.const Pp).prod (secFS 𝒜 h)) 0) ∈ ((ScBanach.const Pp).prod (secFS 𝒜 h)).smooth :=
      (ScScale.mem_smooth_iff _).2 fun m => ⟨((0, 0, ZSp.par X.v₀, 0, 0), 0), (ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (map_zero _))⟩
    exact (((parKOp X 𝒜 h).isScSmooth hd).sub hd (isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) hd c0)).congr hd fun p _ => (parK_eq p).symm
  let bc : (Pp × (secFS 𝒜 h) 0) → PV X × CV X 𝒜 h := fun q => bcL q.1
  have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (PV X × CV X 𝒜 h)) univ fun p => bcL (𝒜 := 𝒜) (h := h) (parK 𝒜 h p).1 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((cOp (bcL (X := X) (𝒜 := 𝒜) (h := h))).isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.fstOp (ScBanach.const Pp) (secFS 𝒜 h)).isScSmooth (isScDomain_univ _)) h0 fun _ _ => mem_univ _) fun _ _ => mem_univ _
  have h2 : IsScSmooth (E := KSrc X 𝒜 h) (F := secFS 𝒜 h) univ fun p => (parK 𝒜 h p).2 := IsScSmooth.comp hd (isScDomain_univ _) ((ScBanach.sndOp (ScBanach.const Pp) (secFS 𝒜 h)).isScSmooth (isScDomain_univ _)) h0 fun _ _ => mem_univ _
  have hb : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (PV X)) univ fun p => (bcL (𝒜 := 𝒜) (h := h) (parK 𝒜 h p).1).1 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((cOp (ContinuousLinearMap.fst ℝ (PV X) (CV X 𝒜 h))).isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _
  have hc : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (CV X 𝒜 h)) univ fun p => (bcL (𝒜 := 𝒜) (h := h) (parK 𝒜 h p).1).2 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((cOp (ContinuousLinearMap.snd ℝ (PV X) (CV X 𝒜 h))).isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _
  have ht : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (Pr X.B → ℝ)) univ fun p => -thB (bcL (𝒜 := 𝒜) (h := h) (parK 𝒜 h p).1).2 :=
    IsScSmooth.comp hd (isScDomain_univ _) ((cOp (-(thL (X := X) (𝒜 := 𝒜) (h := h)))).isScSmooth (isScDomain_univ _)) hc fun _ _ => mem_univ _
  have x0 := isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) hd (x₀_smooth hx₀)
  have h3 := (isScSmooth_family_comp hd isOpen_univ ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).fam ht (h2.add hd x0) fun _ _ => mem_univ _).sub hd x0
  exact hb.scPair hd (hc.scPair hd h3)

end SFT.Filler
