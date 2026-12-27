import SFT.Orientation.GluedLine
import SFT.Orientation.NeckBuildingFamily

/-!
# The derivative of the glued maps near the building: all directions and the limit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4.

This continues `GluedLine`. Let `u` be a point near the centre `c` of a chart at a building, in the coordinates by sections, and `y` a point off the punctures and off the necks.

* **`IsEq.eq_of_level_one`**: continuous linear maps which agree on the directions of level `1` without a change of the domain agree on all such directions.
* `gVel_eq_fldA`: off the necks `Ẇ` is the field of the direction. **`FaceChart.gVel_low₀`**: the formula of `gVel_low` for the directions of level `0`.
* `dTot`: the derivative of the field `E_n + h` as a continuous linear map in the direction. **`tendsto_dTot`**: it is continuous in the point, in the operator norm; `dTot_off`: off the discs of the punctures it does not depend on the point.
* **`tot_glued_centre`**: at the point `P(r, a, v₀)` the field `E_n + h` vanishes off the necks. **`FaceChart.gVel_centre`**: at these points `Ẇ` is the derivative of `E_n + h`, without a further factor.
* **`exists_faceChart_small`**, **`exists_faceChart_centre`**: charts in small neighbourhoods, for which the condition of smallness in `gVel_low` and these formulas hold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck (IsCutoff glLength glTwist)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Orientation

open SFT SFT.Filler SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData
open SFT.Filler.SecCoord
open _root_.SFT.RetractBundle (trRetr)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The directions of level `0` -/

variable (X 𝒜 h) in
/-- The components of a direction which change the domain. -/
def eqL : (KSrc X 𝒜 h) 0 →L[ℝ] ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × X.𝓕.DefPar × (IfacePair X.B → ℝ × ℝ) :=
  let a₁ : (KSrc X 𝒜 h) 0 →L[ℝ] (Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0 := ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar
  let a₂ : (KSrc X 𝒜 h) 0 →L[ℝ] (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0 := (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L a₁
  let p : (KSrc X 𝒜 h) 0 →L[ℝ] NPar X.B := (SecSp.parL 𝒜 h) ∘L (kerIncl X 𝒜 h 0) ∘L (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L a₂
  let q : IfacePair X.B → ((KSrc X 𝒜 h) 0 →L[ℝ] ℝ × ℝ × ℝ × ℝ) := fun z => (ContinuousLinearMap.proj z) ∘L (ContinuousLinearMap.fst ℝ (IfacePair X.B → ℝ × ℝ × ℝ × ℝ) (FreePunct X.B → ℝ × ℝ)) ∘L p
  let s : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘L (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) - ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) ∘L (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  (((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L a₁).prod ((ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L a₂)).prod
    ((ContinuousLinearMap.snd ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar).prod (ContinuousLinearMap.pi fun z => s ∘L q z))

theorem eqL_apply (w : (KSrc X 𝒜 h) 0) : eqL X 𝒜 h w = ((w.1.1, w.1.2.1), w.2, fun z => (((SecSp.par (kerIncl X 𝒜 h 0 w.1.2.2)).1 z).2.1 - ((SecSp.par (kerIncl X 𝒜 h 0 w.1.2.2)).1 z).1, ((SecSp.par (kerIncl X 𝒜 h 0 w.1.2.2)).1 z).2.2.2)) := rfl

theorem isEq_iff (w : (KSrc X 𝒜 h) 0) : IsEq w ↔ eqL X 𝒜 h w = 0 := by
  rw [eqL_apply]
  constructor
  · intro hw
    exact Prod.ext (Prod.ext hw.r hw.a) (Prod.ext hw.v (funext fun z => Prod.ext (sub_eq_zero.2 (hw.shift z)) (hw.twist z)))
  · intro hw
    have h1 := congrArg Prod.fst hw
    have h2 := congrArg Prod.snd hw
    have h3 := fun z => congrFun (congrArg Prod.snd h2) z
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2, fun z => sub_eq_zero.1 (congrArg Prod.fst (h3 z)), fun z => congrArg Prod.snd (h3 z)⟩

/-- **The directions of level `1` are dense**: continuous linear maps which agree on the directions of level `1` without a change of the domain agree on all such directions. -/
theorem IsEq.eq_of_level_one {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T T' : (KSrc X 𝒜 h) 0 →L[ℝ] Z} (hT : ∀ w : (KSrc X 𝒜 h) 1, IsEq ((KSrc X 𝒜 h).toBase 1 w) → T ((KSrc X 𝒜 h).toBase 1 w) = T' ((KSrc X 𝒜 h).toBase 1 w))
    {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) : T w = T' w := by
  obtain ⟨Y, i, -, -, -, -, hi⟩ := exists_kernelSpace (G := KSrc X 𝒜 h) (eqL X 𝒜 h)
  obtain ⟨y, rfl⟩ : w ∈ range (i 0) := (hi 0 w).2 ((isEq_iff w).1 hw)
  refine congrFun ((Y.denseRange_inclK 0 1).equalizer (T.continuous.comp (i 0).continuous) (T'.continuous.comp (i 0).continuous) (funext fun z => ?_)) y
  change T (i 0 (Y.toBase 1 z)) = T' (i 0 (Y.toBase 1 z))
  rw [← i.toBase_comm]
  exact hT _ ((isEq_iff _).2 ((hi 1 _).1 ⟨z, rfl⟩))

/-! ## 2. The values off the necks -/

/-- **Off the necks `Ẇ` is the field of the direction**, `s < R/2 - 1`. -/
theorem gVel_eq_fldA {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hl : IsLow X p y) (w : (ZSp δ X.hB X.N) 0) : gVel X p w (ChartData.pr p y) = fldA X.𝓕.𝔅 X.L p.1.2.2 w y := by
  have hx := mem_glueDom hp
  by_cases ha : y ∈ (X.𝓕.𝔅.necks X.hB).active (hatPar p.1)
  · obtain ⟨i, h0, b, hz⟩ : ∃ i, hatPar p.1 i ≠ 0 ∧ ∃ b, y ∈ (X.𝓕.𝔅.necks X.hB).disc (i, b) := by
      simp only [Necks.active, mem_iUnion] at ha
      obtain ⟨i, h0, h1 | h1⟩ := ha
      exacts [⟨i, h0, true, h1⟩, ⟨i, h0, false, h1⟩]
    obtain ⟨z, h2, rfl⟩ := exists_polar_image (r := 0) ((X.𝓕.𝔅.necks X.hB).φ (i, b)) (by simpa [Necks.disc] using hz) (neck_pt_ne hy i b)
    have h3 := hl i b z rfl h0
    obtain ⟨c, x, h4, -, h5, -⟩ := necks_piece X.𝓕.𝔅 hx i b
    have e1 : SFT.Filler.neckPt X i b z = ⟨c, (X.𝓕.𝔅.𝒟 c).pt x (expPolar z)⟩ := by
      have h6 := polar_chart X.𝓕.𝔅 x z X.hB
      change (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart ((X.𝓕.𝔅.necks X.hB).pt (i, b))) z = _
      rw [h4]; exact h6
    change gVel X p w (ChartData.pr p (SFT.Filler.neckPt X i b z)) = fldA X.𝓕.𝔅 X.L p.1.2.2 w (SFT.Filler.neckPt X i b z)
    rw [e1, gVel_neck hp w x h5 h0 h2 (by linarith), X.hβ.one_of_le _ (by linarith), X.hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]
  · exact gVel_core w (mem_core_of_notMem_active X.𝓕.𝔅 hx ha)

variable (C) in
/-- **The derivative of the field `E_n + h`** at `u`, as a continuous linear map in the direction. -/
def dTot (u : (KSrc X 𝒜 h) 0) (y : X.Srf.S) : (KSrc X 𝒜 h) 0 →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  ((fderiv ℝ (fun m => C.D.fld 𝒜 m y) (SecSp.par (secO u))) ∘L (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y) ∘L (kerIncl X 𝒜 h 0) ∘L (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L
    (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar)

theorem dTot_apply (u q : (KSrc X 𝒜 h) 0) (y : X.Srf.S) : dTot C u y q = totD C u q y := rfl

/-- **The derivative of the field is continuous in the point, in the operator norm**, so uniformly in all directions. -/
theorem tendsto_dTot (C : SecCoord X 𝒜 h) {y : X.Srf.S} (hy : y ∉ X.B.punct) {I : Type*} {l : Filter I} {u : I → (KSrc X 𝒜 h) 0} {u₀ : (KSrc X 𝒜 h) 0} (hu : Tendsto u l (𝓝 u₀)) : Tendsto (fun i => dTot C (u i) y) l (𝓝 (dTot C u₀ y)) := by
  let q : (KSrc X 𝒜 h) 0 →L[ℝ] (SecSp 𝒜 h) 0 := (kerIncl X 𝒜 h 0) ∘L (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L
    (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar)
  have h1 : Continuous fun u : (KSrc X 𝒜 h) 0 => fderiv ℝ (fun m => C.D.fld 𝒜 m y) ((SecSp.parL 𝒜 h) (q u)) := ((C.D.contDiff_fld 𝒜 hy).continuous_fderiv (by simp)).comp ((SecSp.parL 𝒜 h).continuous.comp q.continuous)
  have h2 : Continuous fun u : (KSrc X 𝒜 h) 0 => ((fderiv ℝ (fun m => C.D.fld 𝒜 m y) ((SecSp.parL 𝒜 h) (q u))) ∘L (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y) ∘L q := ((h1.clm_comp continuous_const).add continuous_const).clm_comp continuous_const
  exact (h2.tendsto u₀).comp hu

/-- **Off the discs of the punctures it does not depend on the point.** -/
theorem dTot_off (C : SecCoord X 𝒜 h) {y : X.Srf.S} (hy : ∀ e : PEnd X.B, y ∉ (X.𝓕.𝔅.chart e.pt).symm '' closedBall 0 1) (u u' : (KSrc X 𝒜 h) 0) : dTot C u y = dTot C u' y := by
  have h1 : (fun m => C.D.fld 𝒜 m y) = fun _ => 0 := funext fun m => C.D.fld_off 𝒜 m hy
  unfold dTot
  rw [h1, fderiv_const_apply, fderiv_const_apply]

/-- The derivative of the field is tangent. -/
theorem totD_tan (C : SecCoord X 𝒜 h) {y : X.Srf.S} (hy : y ∉ X.B.punct) (u q : (KSrc X 𝒜 h) 0) : ∃ v : E, (totD C u q y).2 = tanMap E (emC X.L) (X.B.u y) v := by
  let l : ℝ × (Fin X.N → ℝ) →L[ℝ] (Fin X.N → ℝ) := ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ)
  have h1 : HasFDerivAt (fun m => (C.D.fld 𝒜 m y).2) (l ∘L fderiv ℝ (fun m => C.D.fld 𝒜 m y) (SecSp.par (secO u))) (SecSp.par (secO u)) := l.hasFDerivAt.comp _ ((C.D.contDiff_fld 𝒜 hy).differentiable (by simp) (SecSp.par (secO u))).hasFDerivAt
  have h2 : HasFDerivAt (fun m => 𝒜.pr (emC X.L (X.B.u y)) (C.D.fld 𝒜 m y).2) ((𝒜.pr (emC X.L (X.B.u y))) ∘L (l ∘L fderiv ℝ (fun m => C.D.fld 𝒜 m y) (SecSp.par (secO u)))) (SecSp.par (secO u)) := (𝒜.pr (emC X.L (X.B.u y))).hasFDerivAt.comp _ h1
  have h3 : (fun m => 𝒜.pr (emC X.L (X.B.u y)) (C.D.fld 𝒜 m y).2) = fun m => (C.D.fld 𝒜 m y).2 := funext fun m => by
    obtain ⟨v, hv⟩ := C.D.fld_tan 𝒜 m y
    rw [hv, 𝒜.pr_tan]
  rw [h3] at h2
  have h5 := congrArg (fun T : NPar X.B →L[ℝ] (Fin X.N → ℝ) => T (SecSp.par (secO q))) (h1.unique h2)
  obtain ⟨v, hv⟩ := 𝒜.pr_mem (X.B.u y) (fderiv ℝ (fun m => C.D.fld 𝒜 m y) (SecSp.par (secO u)) (SecSp.par (secO q))).2
  obtain ⟨v', hv'⟩ := SecSp.val_tan (secO q) y
  exact ⟨v + v', by rw [map_add, ← hv, ← hv']; exact congrArg (· + (SecSp.val (secO q) y).2) h5⟩

/-! ## 3. The glued centre -/

/-- **At the point `P(r, a, v₀)` the field `E_n + h` vanishes off the necks**, since there the map is still the one of the building. The constants of the point need not be those of the building: the retraction adds to them the averages over the middle loops. -/
theorem tot_glued_centre (C : SecCoord X 𝒜 h) : ∃ ρ > 0, ∀ {ρ₀ ρ₁ : ℝ}, ρ₀ ≤ ρ → ∀ {u : (KSrc X 𝒜 h) 0}, u ∈ kquad X 𝒜 h → C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK u).1 → ∀ {w : GlPar X}, cenP X w ∈ X.retr.U → C.fwd (inclK u) = X.retr.toFun (cenP X w) →
    ∀ {y : X.Srf.S}, y ∉ (endSystem δ X.hB).pts → IsLow X (C.fwd (inclK u)) y → SecSp.tot C.D (secO u) y = 0 := by
  obtain ⟨ρ, hρ, hM⟩ := C.M.left_at
  refine ⟨ρ, hρ, fun {ρ₀ ρ₁} hρ₀ {u} hu hs {w} hw he {y} hy hl => ?_⟩
  have hyp : y ∉ X.B.punct := fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  obtain ⟨hp, hx⟩ := cen_mem X hw
  have hxd : cenX X w ∈ glueDom X.hB := mem_glueDom_of_tauDom hx.1
  have e0 : (C.fwd (inclK u)).1 = tgt X.hβ X.𝓕.𝔅 X.R X.hB (cenX X w) := congrArg Prod.fst (he.trans (retr_cen X w))
  have e1 : ∀ i, hatPar (C.fwd (inclK u)).1 i = hatPar (cenX X w) i := fun i => by rw [e0]; exact glPar_tgt _ _
  have er : (C.fwd (inclK u)).1.1 = w.1 := congrArg Prod.fst e0
  -- the glued map at `y`
  have h1 := glW_core hu hs hy hl
  have hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (cenX X w)) := by
    have := mem_dom_of_mid (he ▸ hp) (IsLow.mid hy hl)
    rwa [e0, gluePar_tgt] at this
  have h2 : gluedAt X.𝓕.𝔅 X.L X.hB X.β (X.𝓕.agrees_parO (C.fwd (inclK u))) (C.fwd (inclK u)).1 y = tShift (gluedShift w.1 (flo X.hB y)) (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y) := by
    have k1 : glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (C.fwd (inclK u))) (cenX X w) y = tShift (gluedShift w.1 (flo X.hB y)) (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y) :=
      (glueMap_low _ hxd hy fun i b z e h0 => by rw [← e1] at h0 ⊢; exact (hl i b z e h0).le).trans (shiftedMap_apply X.𝓕.𝔅 X.L _ hyp)
    refine (congrArg (fun z => glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (C.fwd (inclK u))) z y) e0).trans ((glueAt_tgt _ hx hd hyp).trans ?_)
    rw [k1]
    refine Prod.ext rfl ?_
    change X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2
    rw [X.h₀.1 y hyp]
    exact X.R.apply_emb _
  -- so the map of `u` at `y` is the map of the building
  set ξ := kerIncl X 𝒜 h 0 u.1.2.2 with hξ
  have hO : SecSp.par (C.T.coS X.hβ u.1.1 u.1.2.1 ξ) ∈ C.M.O := hs.dom.1.1.2
  have h3 : SecSp.tot C.D (C.T.coS X.hβ u.1.1 u.1.2.1 ξ) y = SecSp.tot C.D ξ y := tot_coS hu hs.dom.1.1.1.2 hy fun j b z e h0 => by
    obtain ⟨i, b', e2, e3⟩ := SFT.Filler.exists_side (C := C) j b
    have := hl i b' z (e.trans (e2 z).symm) (by rwa [e3 u])
    rw [e3 u] at this; exact this.le
  have h4 : mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y = mapOf δ X.𝓕.𝔅 X.L X.hB (C.M.fwd (C.T.coS X.hβ u.1.1 u.1.2.1 ξ)) y := by
    refine Eq.trans ?_ (C.M.mapOf_fwd _ hO y hyp).symm
    change _ = cvT X.N (C.S.map X.B.a y (SecSp.tot C.D (C.T.coS X.hβ u.1.1 u.1.2.1 ξ) y))
    rw [h3]
    rw [glW, h2] at h1
    have h5 := congrArg (cvT X.N) h1
    rw [ContinuousLinearEquiv.apply_symm_apply] at h5
    have er' : u.1.1 = w.1 := er
    rw [er'] at h5
    have h6 : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).1 + gluedShift w.1 (flo X.hB y) = (cvT X.N (C.S.map X.B.a y (SecSp.tot C.D ξ y))).1 + gluedShift w.1 (flo X.hB y) := (congrArg Prod.fst h5 :)
    have h7 : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = (cvT X.N (C.S.map X.B.a y (SecSp.tot C.D ξ y))).2 := (congrArg Prod.snd h5 :)
    exact Prod.ext (add_right_cancel h6) h7
  have h6 := hM _ X.v₀ hO C.M.mem_O y hyp ((hs.small₀ y hyp).trans_le hρ₀) h4
  rw [SFT.Filler.SecSplice.inv_cen C.M X.h₀] at h6
  exact h3.symm.trans (h6.symm.trans (tot_cen C hyp))

section Curve

variable {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r)
  {ρ₀ ρ₁ : ℝ} (h𝒰 : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hl : IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y)

/-- The derivative of the maps before gluing, for a direction of level `0`. -/
def velL (v : (KSrc X 𝒜 h) 1) : (KSrc X 𝒜 h) 0 →L[ℝ] (ZSp δ X.hB X.N) 0 :=
  ((ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L
      (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0) X.𝓕.DefPar)) ∘L scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) (trU Fch.r) Fch.par v

theorem velL_toBase (v w : (KSrc X 𝒜 h) 1) : velL Fch v ((KSrc X 𝒜 h).toBase 1 w) = velC Fch v w := rfl

/-- The derivative of the retraction. -/
abbrev retL (v : (KSrc X 𝒜 h) 1) : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0 :=
  scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) v

include hv h𝒰 hy hl in
/-- **The derivative of the glued maps off the necks, for all directions of level `0`** without a change of the domain. -/
theorem _root_.SFT.FaceChart.gVel_low₀ {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) :
    gVel X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (velL Fch v w) (ChartData.pr (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y) =
      fderiv ℝ (C.S.map X.B.a y) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y) (dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) y (retL Fch v w)) := by
  have hp := Fch.par_mem hv
  let T : (KSrc X 𝒜 h) 0 →L[ℝ] ℝ × (Fin X.N → ℝ) := (cvT X.N).symm.toContinuousLinearMap ∘L derMap X.𝓕.𝔅 X.L (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1.2.2 y ∘L velL Fch v
  let T' : (KSrc X 𝒜 h) 0 →L[ℝ] ℝ × (Fin X.N → ℝ) := fderiv ℝ (C.S.map X.B.a y) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y) ∘L dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) y ∘L retL Fch v
  rw [gVel_eq_fldA hp hy hl]
  refine IsEq.eq_of_level_one (T := T) (T' := T') (fun w₁ hw₁ => ?_) hw
  have h1 := Fch.gVel_low hv hw₁ (line_small Fch hv hw₁ h𝒰) hy (by rw [ptL_zero]; exact hl)
  rw [ptL_zero, gVel_eq_fldA hp hy hl] at h1
  exact h1

include hv h𝒰 hy hl in
/-- **At the glued centre `P(r, a, v₀)` the derivative of the glued maps off the necks is the derivative of the field `E_n + h`**, without a further factor. -/
theorem _root_.SFT.FaceChart.gVel_centre (hρ : ∀ {u : (KSrc X 𝒜 h) 0}, u ∈ kquad X 𝒜 h → C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK u).1 → ∀ {w : GlPar X}, cenP X w ∈ X.retr.U → C.fwd (inclK u) = X.retr.toFun (cenP X w) →
      ∀ {y : X.Srf.S}, y ∉ (endSystem δ X.hB).pts → IsLow X (C.fwd (inclK u)) y → SecSp.tot C.D (secO u) y = 0)
    {w' : GlPar X} (hw' : cenP X w' ∈ X.retr.U) (he : Fch.par ((KSrc X 𝒜 h).toBase 1 v) = X.retr.toFun (cenP X w')) {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) :
    gVel X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (velL Fch v w) (ChartData.pr (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y) = dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) y (retL Fch v w) := by
  have hyp : y ∉ X.B.punct := fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  have hr := Fch.r.apply_mem_retract hv
  have k1 := hr
  rw [Fch.retract_eq] at k1
  have k2 : C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))).1 := by
    have := h𝒰 _ ⟨Fch.dom_sub k1.1, k1.2.1⟩
    rwa [kfix_eq_self C k1.2] at this
  rw [Fch.gVel_low₀ hv h𝒰 hy hl hw, hρ k1.2.1 k2 hw' he hy hl]
  obtain ⟨e, he⟩ := totD_tan C hyp (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (retL Fch v w)
  rw [dTot_apply, show totD C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (retL Fch v w) y = ((totD C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (retL Fch v w) y).1, tanMap E (emC X.L) (X.B.u y) e) from Prod.ext rfl he]
  exact C.S.fderiv_map y _ e

end Curve

/-! ## 4. Small charts -/

/-- **Charts in small neighbourhoods**, on which the smallness in `gVel_low` holds. -/
theorem exists_faceChart_small (Fc : FibreChange C) (D : X.CRData) {𝒱₀ : Set (X.Sp 0)} (h𝒱 : 𝒱₀ ∈ 𝓝 X.center) {𝒰' : Set ((KSrc X 𝒜 h) 0)} (h𝒰' : 𝒰' ∈ 𝓝 (kcen X 𝒜 h)) {ρ₀ ρ₁ : ℝ} (h0 : 0 < ρ₀) (h1 : 0 < ρ₁) :
    ∃ 𝒰 ⊆ 𝒰', Nonempty (FaceChart C Fc D 𝒱₀ 𝒰) ∧ ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1 := by
  obtain ⟨V, hV, hV'⟩ := (eventually_nhdsWithin_iff.1 (eventually_kfix Fc h0 h1 (N := univ) univ_mem)).exists_mem
  exact ⟨𝒰' ∩ V, inter_subset_left, nonempty_faceChart C Fc D h𝒱 (inter_mem h𝒰' hV), fun p hp => (hV' p hp.1.2 hp.2).2.2.2⟩

/-- **The values at the glued centres.** In every neighbourhood there are charts so that at all points `P(r, a, v₀)` which they contain, for all directions of level `0` without a change of the domain, and at all points `y` off the punctures and off the necks, `Ẇ(y)` is the derivative of the field `E_n + h` at the point. -/
theorem exists_faceChart_centre (Fc : FibreChange C) (D : X.CRData) {𝒱₀ : Set (X.Sp 0)} (h𝒱 : 𝒱₀ ∈ 𝓝 X.center) {𝒰' : Set ((KSrc X 𝒜 h) 0)} (h𝒰' : 𝒰' ∈ 𝓝 (kcen X 𝒜 h)) {ρ₁ : ℝ} (h1 : 0 < ρ₁) :
    ∃ 𝒰 ⊆ 𝒰', Nonempty (FaceChart C Fc D 𝒱₀ 𝒰) ∧ (∃ ρ₀ > 0, ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1) ∧
      ∀ (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {v : (KSrc X 𝒜 h) 1}, (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar X}, cenP X w' ∈ X.retr.U → Fch.par ((KSrc X 𝒜 h).toBase 1 v) = X.retr.toFun (cenP X w') →
        ∀ {y : X.Srf.S}, y ∉ (endSystem δ X.hB).pts → IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y = 0 ∧ ∀ {w : (KSrc X 𝒜 h) 0}, IsEq w →
          gVel X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (velL Fch v w) (ChartData.pr (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y) = dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) y (retL Fch v w) := by
  obtain ⟨ρ, hρ, H⟩ := tot_glued_centre C
  obtain ⟨𝒰, a1, a2, a3⟩ := exists_faceChart_small Fc D h𝒱 h𝒰' hρ h1
  refine ⟨𝒰, a1, a2, ⟨ρ, hρ, a3⟩, fun Fch v hv w' hw' he y hy hl => ⟨?_, fun hw => Fch.gVel_centre hv a3 hy hl (H le_rfl) hw' he hw⟩⟩
  have k1 := Fch.r.apply_mem_retract hv
  rw [Fch.retract_eq] at k1
  have k2 := a3 _ ⟨Fch.dom_sub k1.1, k1.2.1⟩
  rw [kfix_eq_self C k1.2] at k2
  exact H le_rfl k1.2.1 k2 hw' he hy hl

end SFT.Orientation
