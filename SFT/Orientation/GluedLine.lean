import SFT.Orientation.GluedSectionDeriv
import SFT.Orientation.ValueTransport
import SFT.Orientation.NeckGlueLocal

/-!
# The derivative of the glued maps in the coordinates by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4.

Let `p = c + v` be a point near a building, in the coordinates by sections, and `w` a direction in which `r`, `a` and the complex structure do not change, and with equal constants at both ends of every neck. Then `t ↦ F(r(p + t w))` is a curve for which the domain is fixed (`FixCurve`), and the theorem `FixCurve.gam_deriv_sec` applies.

* `IsEq`: these directions; `aK_line`: the gluing parameters do not change along the line.
* **`FaceChart.fixCurve`**: the curve.
* **`crdL_cxData`**: the projection of `cxData` is `½ (P a + K b)`, as it is assumed in `gam_deriv_sec`.
* **`FaceChart.gam_deriv`**: the projected derivative of the Cauchy–Riemann section along the line is `(∂̄ + A) Ẇ`.
* `totD`: the derivative of the field `E_n + h`. **`FaceChart.gVel_low`**: off the necks the derivative `Ẇ` of the glued maps is `D e_y` at `E_n(y) + h(y)`, applied to this derivative. The maps `e_y` are not linear, so the first factor is not the identity; **`tendsto_fderiv_map`**: it tends to the identity on the tangent vectors for `p → c`.
* **`FaceChart.gVel_glueS`**: the comparison with the gluing map of the sections of a surface with necks.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- **The projection of the bundle data `cxData`** in the coordinates of `ℝ × ℝᴺ`. -/
theorem crdL_cxData (D₀ : X.FormData) (𝒜 : Ambient J (emC X.L)) (q : Q) (z) : crdL X.N ((cxData D₀ 𝒜).Pr (X.L.emb q) z) = cxT 𝒜 (emC X.L q) (crdL X.N z) :=
  cxPr_apply (φ := X.L.emb) 𝒜 q z

/-! ## 1. The directions -/

/-- **The directions without a change of the domain**: `r`, `a` and the parameter of the complex structure are constant, the constants in `ℝ` at both ends of an interface pair are equal, and the twist is constant. -/
structure IsEq (w : (KSrc X 𝒜 h) 0) : Prop where
  r : w.1.1 = 0
  a : w.1.2.1 = 0
  v : w.2 = 0
  shift : ∀ z : IfacePair X.B, ((SecSp.par (kerIncl X 𝒜 h 0 w.1.2.2)).1 z).2.1 = ((SecSp.par (kerIncl X 𝒜 h 0 w.1.2.2)).1 z).1
  twist : ∀ z : IfacePair X.B, ((SecSp.par (kerIncl X 𝒜 h 0 w.1.2.2)).1 z).2.2.2 = 0

/-- **The gluing parameters do not change along the line.** -/
theorem aK_line (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) (t : ℝ) (j : Pr X.B) : aK C j (p + t • w) = aK C j p := by
  have hr : (p + t • w).1.1 = p.1.1 := (congrArg (fun x => p.1.1 + t • x) hw.r).trans (by rw [smul_zero, add_zero])
  have ha : (p + t • w).1.2.1 = p.1.2.1 := (congrArg (fun x => p.1.2.1 + t • x) hw.a).trans (by rw [smul_zero, add_zero])
  cases j with
  | inr e => exact congrFun ha e
  | inl z =>
    have h1 : (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (p + t • w)).1 = (SecSp.par (secO p)).1 z + t • (SecSp.par (secO w)).1 z :=
      (C.T.rd_par z _).trans (congrArg (fun ξ : (SecSp 𝒜 h) 0 => (SecSp.par ξ).1 z) (secO_line p w t))
    have h2 : (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1 = (SecSp.par (secO p)).1 z := C.T.rd_par z _
    change parGl (perOf X.B z.1.1) ((p + t • w).1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (p + t • w)).1) =
      parGl (perOf X.B z.1.1) (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1)
    rw [h1, h2, hr]
    have h3 := hw.shift z
    have h4 := hw.twist z
    change orbitGluing _ _ ((((SecSp.par (secO p)).1 z).2.1 + t * ((SecSp.par (secO w)).1 z).2.1) - (((SecSp.par (secO p)).1 z).1 + t * ((SecSp.par (secO w)).1 z).1)) (((SecSp.par (secO p)).1 z).2.2.2 + t * ((SecSp.par (secO w)).1 z).2.2.2) =
      orbitGluing _ _ (((SecSp.par (secO p)).1 z).2.1 - ((SecSp.par (secO p)).1 z).1) ((SecSp.par (secO p)).1 z).2.2.2
    rw [h3, h4, mul_zero, add_zero, add_sub_add_right_eq_sub]

/-- The gluing parameters of the glued surface, after the retraction with fixed parameters. -/
theorem glPar_line (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) (t : ℝ) : glPar (C.fwd (inclK (kfix C (p + t • w)))).1 = glPar (C.fwd (inclK (kfix C p))).1 := by
  have key : ∀ q j, pairGl (C.fwd (inclK (kfix C q))).1 j = aK C j q := fun q j => by
    refine (C.T.pairGl_toG X.hβ C.M (inclK (kfix C q)).1 j).trans ?_
    rw [inclK_kfix]
    exact (C.T.glE_rd_md _ _ j).trans (glE_pjE C)
  exact funext fun i => SFT.Filler.glPar_congr (fun j => by rw [key, key, aK_line C p hw t j]) i

/-! ## 2. The curve -/

section Curve

variable {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

variable {v w : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r) (hw : IsEq ((KSrc X 𝒜 h).toBase 1 w))

/-- The points of the line. -/
abbrev ptL (v w : (KSrc X 𝒜 h) 1) (t : ℝ) : (KSrc X 𝒜 h) 0 := (KSrc X 𝒜 h).toBase 1 (v + t • w)

lemma ptL_eq (v w : (KSrc X 𝒜 h) 1) (t : ℝ) : kcen X 𝒜 h + ptL v w t = (kcen X 𝒜 h + ptL v w 0) + t • (KSrc X 𝒜 h).toBase 1 w := by
  rw [ptL, ptL, zero_smul, add_zero, map_add, map_smul, add_assoc]

include hv hw in
/-- The line stays in the domain of the chart. -/
theorem line_mem : ∀ᶠ t in 𝓝 (0 : ℝ), ptL v w t ∈ trU Fch.r := by
  obtain ⟨G, hG, e⟩ := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen.relOpen
  have hv' : (KSrc X 𝒜 h).toBase 1 v ∈ G ∩ kquad X 𝒜 h := e ▸ hv
  have c1 : Continuous fun t : ℝ => (KSrc X 𝒜 h).toBase 1 (v + t • w) := ((KSrc X 𝒜 h).toBase 1).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have c2 := c1.tendsto 0
  rw [zero_smul, add_zero] at c2
  filter_upwards [c2.eventually (hG.mem_nhds hv'.1)] with t ht
  change (KSrc X 𝒜 h).toBase 1 (v + t • w) ∈ (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).U
  rw [e]
  refine ⟨ht, fun m => ?_⟩
  have e3 : ((KSrc X 𝒜 h).toBase 1 (v + t • w)).1.1 = ((KSrc X 𝒜 h).toBase 1 v).1.1 := by
    rw [map_add, map_smul]
    exact (congrArg (fun x => ((KSrc X 𝒜 h).toBase 1 v).1.1 + t • x) hw.r).trans (by rw [smul_zero, add_zero])
  rw [e3]
  exact hv'.2 m

/-- The direction of the maps before gluing. -/
def velC (v w : (KSrc X 𝒜 h) 1) : (ZSp δ X.hB X.N) 0 := (scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) (trU Fch.r) Fch.par v ((KSrc X 𝒜 h).toBase 1 w)).1.2.2

include hv hw in
/-- **The curve `t ↦ F(r(p + t w))` has a fixed domain.** -/
theorem _root_.SFT.FaceChart.fixCurve : FixCurve X (fun t => Fch.par (ptL v w t)) (velC Fch v w) where
  mem := (line_mem Fch hv hw).mono fun t ht => Fch.par_mem ht
  gl := Eventually.of_forall fun t => by
    rw [FaceChart.par, FaceChart.par, Fch.eq_kfix, Fch.eq_kfix, ptL_eq v w t]
    exact glPar_line C _ hw t
  r := Eventually.of_forall fun t => by
    have h1 : ∀ q, (Fch.par q).1.1 = (kcen X 𝒜 h + q).1.1 := fun q => by rw [FaceChart.par, Fch.eq_kfix]; rfl
    rw [h1, h1, ptL_eq v w t]
    exact (congrArg (fun x => (kcen X 𝒜 h + ptL v w 0).1.1 + t • x) hw.r).trans (by rw [smul_zero, add_zero])
  v := Eventually.of_forall fun t => by
    have h1 : ∀ q, (Fch.par q).2 = (kcen X 𝒜 h + q).2 := fun q => by rw [FaceChart.par, Fch.eq_kfix]; rfl
    rw [h1, h1, ptL_eq v w t]
    exact (congrArg (fun x => (kcen X 𝒜 h + ptL v w 0).2 + t • x) hw.v).trans (by rw [smul_zero, add_zero])
  der := by
    have h1 := hasDerivAt_scDeriv Fch.smooth_par.isSc1 hv w (line_mem Fch hv hw)
    exact ((ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L
      (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0) X.𝓕.DefPar)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

/-- The line begins at `v`. -/
lemma ptL_zero (v w : (KSrc X 𝒜 h) 1) : ptL v w 0 = (KSrc X 𝒜 h).toBase 1 v := by rw [ptL, zero_smul, add_zero]

include hv hw in
/-- **The projected derivative of the Cauchy–Riemann section along the line** is `(∂̄ + A) Ẇ`, with the operator of the glued map, at all points of the glued surface off the punctures and the nodal points. The left side is the expression in `FaceChart.floorOp_apply`. -/
theorem _root_.SFT.FaceChart.gam_deriv (D₀ : X.FormData) {𝒲 : EndSystem (ChartData.glued (Fch.par (ptL v w 0)) (Fch.fixCurve hv hw).mem.self_of_nhds).dom}
    (h' : 𝒲.IsSmoothCylMap J.Jtilde (ChartData.glued (Fch.par (ptL v w 0)) (Fch.fixCurve hv hw).mem.self_of_nhds).data.a (ChartData.glued (Fch.par (ptL v w 0)) (Fch.fixCurve hv hw).mem.self_of_nhds).data.u)
    {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (Fch.par (ptL v w 0)).1)) (hy' : ChartData.pr (Fch.par (ptL v w 0)) y ∉ 𝒲.pts) (e : E2) :
    crdL X.N (evF 0 y ((cxData D₀ 𝒜).model.gam (Fch.par (ptL v w 0)) (scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v ((KSrc X 𝒜 h).toBase 1 w))) (chP X (Fch.par (ptL v w 0)) y e)) =
      upC 𝒜.aP 𝒜.aK (glW X (Fch.par (ptL v w 0)) y).2
        ((mapBundle 𝒜 h').cr (mapTerm 𝒜 (ChartData.glued (Fch.par (ptL v w 0)) (Fch.fixCurve hv hw).mem.self_of_nhds).data.a (ChartData.glued (Fch.par (ptL v w 0)) (Fch.fixCurve hv hw).mem.self_of_nhds).data.u) (gVel X (Fch.par (ptL v w 0)) (velC Fch v w)) (ChartData.pr (Fch.par (ptL v w 0)) y)
          (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar (Fch.par (ptL v w 0)).1) (X.𝓕.agrees_parO (Fch.par (ptL v w 0))) y e)) := by
  have hU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen.isScDomain
  have hsm : IsSc1 (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) fun q => D.s (Fch.par q) := by
    have k1 := IsScSmooth.comp hU X.retr.isScDomain D.smooth Fch.smooth_par fun q hq' => X.retr.retract_subset (Fch.par_mem hq')
    exact (k1.congr hU fun q hq' => congrArg D.s (X.retr.apply_eq_self_of_mem_retract (Fch.par_mem hq'))).isSc1
  exact (Fch.fixCurve hv hw).gam_deriv_sec D 𝒜 (cxData D₀ 𝒜) (crdL_cxData D₀ 𝒜) (hasDerivAt_scDeriv hsm hv w (line_mem Fch hv hw)) h' hy hym hy' e

/-! ## 3. The values off the necks -/

variable (C) in
/-- **The derivative of the field `E_n + h`** at `p` in the direction `q`. -/
def totD (p q : (KSrc X 𝒜 h) 0) (y : X.Srf.S) : ℝ × (Fin X.N → ℝ) := fderiv ℝ (fun m => C.D.fld 𝒜 m y) (SecSp.par (secO p)) (SecSp.par (secO q)) + SecSp.val (secO q) y

/-- The derivative of the retraction in the direction of `w`. It is `w` if `w` is tangent to the image. -/
def dirR (v w : (KSrc X 𝒜 h) 1) : (KSrc X 𝒜 h) 0 :=
  scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) v ((KSrc X 𝒜 h).toBase 1 w)

/-- It is `w` if `w` is in the image of the projection of the data of the filler. -/
theorem dirR_eq {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData (dShift f Fch.r Fch.𝓜 v)) (hp : d.p = scDeriv (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (trRetr Fch.r kcen_mem_smooth kcen_add_mem) v)
    (hw' : d.p ((KSrc X 𝒜 h).toBase 1 w) = (KSrc X 𝒜 h).toBase 1 w) : dirR Fch v w = (KSrc X 𝒜 h).toBase 1 w := by
  rw [hp] at hw'; exact hw'

include hv hw in
/-- The points of the line are small, if the chart was chosen in a small neighbourhood `𝒰`, see `eventually_kfix`. -/
theorem line_small {ρ₀ ρ₁ : ℝ} (h𝒰 : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1) : ∀ᶠ t in 𝓝 (0 : ℝ), C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (Fch.r (kcen X 𝒜 h + ptL v w t))).1 := by
  filter_upwards [line_mem Fch hv hw] with t ht
  rw [Fch.eq_kfix]
  obtain ⟨-, G, -, e⟩ := Fch.r.relOpen
  have ht' : kcen X 𝒜 h + ptL v w t ∈ Fch.r.U := ht
  exact h𝒰 _ ⟨Fch.dom_sub ht', (e ▸ ht' : _ ∈ G ∩ kquad X 𝒜 h).2⟩

include hv hw in
/-- The derivative of the field `E_n + h` along the line. -/
theorem hasDerivAt_tot {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) :
    HasDerivAt (fun t => SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + ptL v w t))) y) (totD C (Fch.r (kcen X 𝒜 h + ptL v w 0)) (dirR Fch v w) y) 0 := by
  let _ := X.hB.fintypeFree
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h1 := hasDerivAt_scDeriv (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).isScSmooth.isSc1 hv w (line_mem Fch hv hw)
  let l : (KSrc X 𝒜 h) 0 →L[ℝ] (SecSp 𝒜 h) 0 := (kerIncl X 𝒜 h 0) ∘L (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L
      (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar)
  have h2 : HasDerivAt (fun t => secO (Fch.r (kcen X 𝒜 h + ptL v w t))) (secO (dirR Fch v w)) 0 := by
    have h3 := l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.const_add (kcen X 𝒜 h))
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change _ = l (kcen X 𝒜 h + (Fch.r (kcen X 𝒜 h + ptL v w t) - kcen X 𝒜 h))
    rw [add_sub_cancel]; rfl
  have h4 := ((C.D.contDiff_fld 𝒜 hyp).differentiable (by simp) (SecSp.par (secO (Fch.r (kcen X 𝒜 h + ptL v w 0))))).hasFDerivAt
  have h5 := (ContinuousLinearMap.fst ℝ (NPar X.B) ((sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  exact (h4.comp_hasDerivAt (0 : ℝ) h5).add ((SecSp.valL 𝒜 h y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)

/-- The maps `e_y` are smooth. -/
theorem contDiff_map (C : SecCoord X 𝒜 h) (y : X.Srf.S) : ContDiff ℝ ∞ (C.S.map X.B.a y) :=
  (contDiff_const.add contDiff_fst).prodMk (C.S.F.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))

section Low

variable {ρ₀ ρ₁ : ℝ} (hs : ∀ᶠ t in 𝓝 (0 : ℝ), C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (Fch.r (kcen X 𝒜 h + ptL v w t))).1) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hl : IsLow X (Fch.par (ptL v w 0)) y)

include hv hw hs hy hl in
/-- **The derivative of the glued maps off the necks**, `s < R/2 - 1`: it is `D e_y` at the point `E_n(y) + h(y)` of `p`, applied to the derivative of `E_n + h`. -/
theorem _root_.SFT.FaceChart.gVel_low :
    gVel X (Fch.par (ptL v w 0)) (velC Fch v w) (ChartData.pr (Fch.par (ptL v w 0)) y) =
      fderiv ℝ (C.S.map X.B.a y) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + ptL v w 0))) y) (totD C (Fch.r (kcen X 𝒜 h + ptL v w 0)) (dirR Fch v w) y) := by
  have hc := Fch.fixCurve hv hw
  have h1 := (hc.vder_glW hy (mem_dom_of_mid hc.mem.self_of_nhds (IsLow.mid hy hl))).val
  have h2 := (((contDiff_map C y).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_tot Fch hv hw hy)).add_const (gluedShift (Fch.par (ptL v w 0)).1.1 (flo X.hB y), (0 : Fin X.N → ℝ))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [hs, line_mem Fch hv hw, hc.r, hc.gl] with t k1 k2 k3 k4
  have k5 : Fch.r (kcen X 𝒜 h + ptL v w t) ∈ kquad X 𝒜 h := by
    have := Fch.r.apply_mem_retract k2
    rw [Fch.retract_eq] at this
    exact this.2.1
  have k6 : IsLow X (C.fwd (inclK (Fch.r (kcen X 𝒜 h + ptL v w t)))) y := by
    intro i b z e h0
    have k7 : hatPar (Fch.par (ptL v w t)).1 i = hatPar (Fch.par (ptL v w 0)).1 i := congrFun k4 i.1
    change hatPar (Fch.par (ptL v w t)).1 i ≠ 0 at h0
    change z.1 < glLength (hatPar (Fch.par (ptL v w t)).1 i) / 2 - 1
    rw [k7] at h0 ⊢
    exact hl i b z e h0
  refine (glW_core k5 k1 hy k6).trans ?_
  exact Prod.ext (congrArg (fun r => _ + gluedShift r (flo X.hB y)) k3) (add_zero _).symm

open SFT.Fredholm NeckSurf

variable {X' : NodedSurface} {W' : EndSystem X'} {B' : W'.EndBundle (ℝ × (Fin X.N → ℝ))} {A' : X'.S → (ℝ × (Fin X.N → ℝ)) →L[ℝ] E2 →L[ℝ] (ℝ × (Fin X.N → ℝ))}
  {al : SurfLoc (mapBundle 𝒜 h.free) B' (mapTerm 𝒜 X.B.a X.B.u) A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, (mapBundle 𝒜 h.free).Frame (V i) (mapTerm 𝒜 X.B.a X.B.u)} {Jn : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} {N : NeckSurf al Φ Jn R} {ℓ m : ℕ} {δ' : 𝒩 → ℝ} {hδ : ∀ i, 0 ≤ δ' i}
  {hBn : (mapBundle 𝒜 h.free).IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, (endSystem δ X.hB).free.w m (Φ b i).x = δ' i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (Jn i) (S i).1)] [Fintype 𝒩]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (Jn i) (S i).1}
  {β : Csts Jn S →L[ℝ] (sec hBn (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts Jn S × (sec hBn (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti Jn S (ℓ + m + 1) hδ}

include hv hw hs hy hl in
/-- **The comparison with the gluing map `T` of the sections**: if `(k, ξ)` has at `y` the value of the derivative of `E_n + h`, then `Ẇ` at the image of `y` is `D e_y`, applied to the value of `T (k, ξ)`. -/
theorem _root_.SFT.FaceChart.gVel_glueS (hT : N.GlueS hδ hBn hB' hℓ eδ hM lam β T) (hyt : y ∈ al.τ.target) {x : Csts Jn S × (sec hBn (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m}
    (hx : sev hBn (hℓ.trans (Nat.le_succ ℓ)) m y (x.2 + β x.1) = totD C (Fch.r (kcen X 𝒜 h + ptL v w 0)) (dirR Fch v w) y) :
    gVel X (Fch.par (ptL v w 0)) (velC Fch v w) (ChartData.pr (Fch.par (ptL v w 0)) y) =
      fderiv ℝ (C.S.map X.B.a y) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + ptL v w 0))) y) (sev hB' (hℓ.trans (Nat.le_succ ℓ)) m (al.τ.symm y) (T x).1) := by
  rw [Fch.gVel_low hv hw hs hy hl, hT.core x _ (al.τ.map_target hyt), al.τ.right_inv hyt, hx]

end Low

end Curve

/-- **The first factor tends to the identity on the tangent vectors** as the point tends to `0`. -/
theorem tendsto_fderiv_map (C : SecCoord X 𝒜 h) (y : X.Srf.S) {I : Type*} {l : Filter I} {τ : I → ℝ × (Fin X.N → ℝ)} (hτ : Tendsto τ l (𝓝 0)) {ζ : ℝ × (Fin X.N → ℝ)} (hζ : ∃ v : E, ζ.2 = tanMap E (emC X.L) (X.B.u y) v) :
    Tendsto (fun i => fderiv ℝ (C.S.map X.B.a y) (τ i) ζ) l (𝓝 ζ) := by
  obtain ⟨b, ζ⟩ := ζ
  obtain ⟨v, rfl⟩ : ∃ v : E, ζ = tanMap E (emC X.L) (X.B.u y) v := hζ
  have h1 := ((contDiff_map C y).continuous_fderiv (by simp)).tendsto 0
  have h2 := ((ContinuousLinearMap.apply ℝ (ℝ × (Fin X.N → ℝ)) (b, tanMap E (emC X.L) (X.B.u y) v)).continuous.tendsto _).comp (h1.comp hτ)
  have h3 : fderiv ℝ (C.S.map X.B.a y) 0 (b, tanMap E (emC X.L) (X.B.u y) v) = (b, tanMap E (emC X.L) (X.B.u y) v) := C.S.fderiv_map y b v
  have h4 : Tendsto (fun i => fderiv ℝ (C.S.map X.B.a y) (τ i) (b, tanMap E (emC X.L) (X.B.u y) v)) l (𝓝 (fderiv ℝ (C.S.map X.B.a y) 0 (b, tanMap E (emC X.L) (X.B.u y) v))) := h2
  rwa [h3] at h4

end SFT.Orientation
