import SFT.Orientation.FloorPath
import SFT.Orientation.NeckBuildingFamily
import SFT.Orientation.ValueTransport

/-!
# The path from a building with several floors through the glued buildings of its centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 13.5, 15.1–15.5, 18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6.

Let `T` be a chart centred at the object `x`, with the map `v₀` of its building. The points `P(r, a, v₀)` of the chart, `P` its retraction, are the buildings which arise from the building of `x` by gluing with the parameters `(r, a)`, without another change of the map. Here these points with `r_m = a_e = s` are taken as
a path: with `s = s₀ σ(t)`, `σ` the smooth step, one obtains an sc-smooth path `γ` with `γ(0) = x`, whose buildings have one floor and no nodes for `t > 0`. In the coordinates around the centre `γ(t)` is `kcen + v(t)`, and the parameter `F(r(kcen + v(t)))` of the chart is `P(r, a, v₀)`.

* `rayW`: the parameters `(s, s)`.
* `inv_retr_twist`: the coordinates of `P(r, a, v₀)` have the twists of the building.
* `mem_rayPts_of_retr`: they are in the set `rayPts` of the points with positive gluing parameters and the twists of the building.
* **`FaceChart.exists_retrPath`**: the path `γ`, in every neighbourhood of `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. The coordinates of the points `P(r, a, v₀)` -/

section Ray

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable (X) in
/-- The parameters `r_m = a_e = s`. -/
def rayW (s : ℝ) : GlPar X := (fun _ => s, fun _ => (s : ℂ))

theorem rayW_pos {s : ℝ} (hs : 0 < s) : (rayW X s).Pos := ⟨fun _ => hs, fun _ => ⟨hs, Complex.ofReal_im s⟩⟩

theorem rayW_zero : rayW X 0 = 0 := Prod.ext rfl (funext fun _ => Complex.ofReal_zero)

theorem continuous_rayW : Continuous (rayW X) := (continuous_pi fun _ => continuous_id).prodMk (continuous_pi fun _ => Complex.continuous_ofReal)

variable (C : SecCoord X 𝒜 h)

/-- The map `τ` does not change the twists. -/
theorem tauV_twist (x : (GSp δ X.hB X.N) 0) (z : IfacePair X.B) : ((ZSp.par (tauV X.hβ X.𝓕.𝔅 X.L X.hB x)).1 z).2.2.2 = ((ZSp.par x.2.2).1 z).2.2.2 := by rw [par_tauV]; rfl

/-- The map `F` of the coordinates does not change the twists. -/
theorem fwd_twist (p : (PSrc X 𝒜 h) 0) (z : IfacePair X.B) : ((ZSp.par (C.fwd p).1.2.2).1 z).2.2.2 = ((SecSp.par p.1.2.2).1 z).2.2.2 := by
  refine (tauV_twist (p.1.1, p.1.2.1, C.M.fwd (C.T.coS X.hβ p.1.1 p.1.2.1 p.1.2.2)) z).trans ?_
  rw [C.M.par_fwd]
  have h1 : (SecSp.par (C.T.coS X.hβ p.1.1 p.1.2.1 p.1.2.2)).1 z = (coE C.Λ _ X.hβ p.1.1 p.1.2.1 (.inl z) (C.T.rd (.inl z) p.1.2.2)).1 := congrFun (congrArg Prod.fst (C.T.par_md _ _)) z
  rw [h1, ← C.T.rd_par z p.1.2.2]
  rfl

/-- The retraction `P` does not change the twists. -/
theorem tgt_twist (x : (GSp δ X.hB X.N) 0) (z : IfacePair X.B) : ((ZSp.par (tgt X.hβ X.𝓕.𝔅 X.R X.hB x).2.2).1 z).2.2.2 = ((ZSp.par x.2.2).1 z).2.2.2 := by
  change ((ZSp.par (tauV X.hβ X.𝓕.𝔅 X.L X.hB (pushG X.𝓕.𝔅 X.R X.hB (tau X.hβ X.𝓕.𝔅 X.L X.hB x)))).1 z).2.2.2 = _
  rw [tauV_twist]
  change ((ZSp.par (pushV X.𝓕.𝔅 X.R X.hB (tauV X.hβ X.𝓕.𝔅 X.L X.hB x))).1 z).2.2.2 = _
  rw [par_pushV, tauV_twist]

variable {C} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

/-- **The points `P(r, a, v₀)` with positive parameters are in `rayPts`**, in the coordinates around the centre. -/
theorem mem_rayPts_of_retr {U : Set ((KSrc X 𝒜 h) 0)} {w : GlPar X} (hw : w.Pos) (hp : X.retr.toFun (cenP X w) ∈ X.O ∩ Fch.N) {v : (KSrc X 𝒜 h) 1} (hv : projK (C.inv (X.retr.toFun (cenP X w))) = kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)
    (hU : (KSrc X 𝒜 h).toBase 1 v ∈ U) : v ∈ rayPts U := by
  have h0 : (KSrc X 𝒜 h).toBase 1 v = projK (C.inv (X.retr.toFun (cenP X w))) - kcen X 𝒜 h := eq_sub_of_add_eq' hv.symm
  have h1 := (Fch.g_inv _ hp).2
  have hr : (X.retr.toFun (cenP X w)).1.1 = w.1 := by rw [retr_cen]; rfl
  have ha : (X.retr.toFun (cenP X w)).1.2.1 = w.2 := by rw [retr_cen]; rfl
  refine ⟨hU, fun z => ?_, fun j => ?_⟩
  · have e1 : kerIncl X 𝒜 h 0 ((KSrc X 𝒜 h).toBase 1 v).1.2.2 = kerIncl X 𝒜 h 0 (projK (C.inv (X.retr.toFun (cenP X w)))).1.2.2 - kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 := by rw [h0]; exact map_sub (kerIncl X 𝒜 h 0) _ _
    have e3 : kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 = SecSp.cen 𝒜 h X.v₀ := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kcen C)
    have e4 : ((SecSp.par (kerIncl X 𝒜 h 0 (projK (C.inv (X.retr.toFun (cenP X w)))).1.2.2)).1 z).2.2.2 = ((ZSp.par X.v₀).1 z).2.2.2 := by
      refine (fwd_twist C (inclK (projK (C.inv (X.retr.toFun (cenP X w))))) z).symm.trans ?_
      rw [h1, retr_cen]; exact tgt_twist (cenX X w) z
    unfold Filler.twL
    rw [e1, e3]
    exact sub_eq_zero.2 e4
  · change Filler.evN X (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 v)) j ∈ rayP X j
    rw [h0]
    cases j with
    | inl z => change 0 < (X.retr.toFun (cenP X w)).1.1 _ - 0; rw [hr, sub_zero]; exact hw.1 _
    | inr e => change 0 < ((X.retr.toFun (cenP X w)).1.2.1 e - 0).re ∧ ((X.retr.toFun (cenP X w)).1.2.1 e - 0).im = 0; rw [ha, sub_zero]; exact hw.2 e

end Ray

/-! ## 2. The path -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
  {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}

/-- The points `(s, s, v₀)` depend sc-smoothly on `s`, if the centre is smooth. -/
theorem isScSmooth_cenP {X : ChartData δ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {σ : (Fin 1 → ℝ) → ℝ} (hσ : ContDiff ℝ ∞ σ) : IsScSmooth (E := rnSc 1) (F := X.Sp) univ fun q => cenP X (rayW X (σ q)) := by
  let _ := X.hB.fintypeFree
  have hU1 := isScDomain_univ (rnSc 1)
  have h1 : X.v₀ ∈ (ZSp δ X.hB X.N).smooth := (ZSp δ X.hB X.N).mem_smooth_iff.2 fun m => by
    obtain ⟨η, hη⟩ := (((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).mem_smooth_iff.1 (rest_smooth hB)) m
    exact ⟨(ZSp.par X.v₀, η), (ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) hη)⟩
  have h2 : IsScSmooth (E := rnSc 1) (F := ScBanach.const (Fin X.B.top → ℝ)) univ fun q => (rayW X (σ q)).1 := IsScSmooth.of_contDiffOn_finiteDimensional hU1 (contDiff_pi.2 fun _ => hσ).contDiffOn
  have h3 : IsScSmooth (E := rnSc 1) (F := ScBanach.const (FloorNode X.B → ℂ)) univ fun q => (rayW X (σ q)).2 := IsScSmooth.of_contDiffOn_finiteDimensional hU1 (contDiff_pi.2 fun _ => Complex.ofRealCLM.contDiff.comp hσ).contDiffOn
  have h4 : IsScSmooth (E := rnSc 1) (F := ZSp δ X.hB X.N) univ fun _ => X.v₀ := isScSmooth_const_of_mem_smooth hU1 h1
  have h5 : IsScSmooth (E := rnSc 1) (F := ScBanach.const X.𝓕.DefPar) univ fun _ => (0 : X.𝓕.DefPar) := isScSmooth_const_of_mem_smooth hU1 (zero_mem _)
  exact IsScSmooth.scPair hU1 (IsScSmooth.scPair hU1 h2 (IsScSmooth.scPair hU1 h3 h4)) h5

/-- **A path from the centre of a chart through its glued buildings.** Let `x` be the centre of the chart `T`, `N` a neighbourhood of `x`, `U` a neighbourhood of `0` in the coordinates around the centre and `𝒲` a neighbourhood of `0` in the parameters `(r, a)`. There is an sc-smooth path `γ` in `N` with `γ(0) = x` such that
`γ(t)` is the point `P(w(t), v₀)` of the chart, with `w(t) = (s(t), s(t))` in `𝒲`, `s(0) = 0` and `s(t) > 0` for `t > 0`. For `t > 0` the building of `γ(t)` has one floor and no nodes. In the coordinates `γ(t)` is `kcen + v(t)`, where `v` is sc-smooth, `v(0) = 0`, `v(t)` is in `rayPts U` for `t > 0`,
and `P(w(t), v₀) = F(r(kcen + v(t)))`. -/
theorem FaceChart.exists_retrPath (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hc : (T.pt x).1 = T.i.X.center)
    {U : Set ((KSrc T.i.X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc T.i.X 𝒜 h) (kquad T.i.X 𝒜 h) U) (h0 : 0 ∈ U) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) {𝒲 : Set (GlPar T.i.X)} (h𝒲 : 𝒲 ∈ 𝓝 0) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) (s : (Fin 1 → ℝ) → ℝ), ContDiff ℝ ∞ s ∧ s (pt1 0) = 0 ∧ (∀ q, 0 ≤ s q) ∧ (∀ t : ℝ, 0 < t → 0 < s (pt1 t)) ∧ (∀ q, rayW T.i.X (s q) ∈ 𝒲 ∧ cenP T.i.X (rayW T.i.X (s q)) ∈ T.i.X.retr.U) ∧
      (∀ q, (T.pt (γ q)).1 = T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X (s q)))) ∧
      (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ ∧ γ (pt1 0) = x ∧ (∀ q, γ q ∈ N ∩ T.V ∧ (T.pt (γ q)).1 ∈ Fch.N) ∧
      (∀ t : ℝ, 0 < t → γ (pt1 t) ∈ floorSet a) ∧ IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ (fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ Continuous v ∧ v (pt1 0) = 0 ∧
      (∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts U) ∧ (∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧
      ∀ q, kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q) ∈ Fch.r.retract ∧ Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 (v q)) = T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X (s q))) := by
  classical
  have hd := T.iso.base
  have hU1 := isScDomain_univ (rnSc 1)
  -- the points of the chart
  let g : ℝ → T.i.X.Sp 0 := fun s => T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X s))
  let P : ℝ → T.i.X.Space := fun s => T.i.X.coordChart.symm (g s)
  have hgO : ∀ {s}, cenP T.i.X (rayW T.i.X s) ∈ T.i.X.retr.U → g s ∈ T.i.X.O := fun hs => (SFT.Orientation.cen_mem T.i.X hs).1
  have hP : ∀ {s} (hs : cenP T.i.X (rayW T.i.X s) ∈ T.i.X.retr.U), P s = ULift.up ⟨g s, hgO hs⟩ := fun hs => coordChart_symm _
  have hc0 : cenP T.i.X (rayW T.i.X 0) = T.i.X.center := by rw [rayW_zero]; rfl
  have hg0 : g 0 = T.i.X.center := by
    change T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X 0)) = _
    rw [hc0]; exact T.i.X.retr.apply_eq_self_of_mem_retract T.i.X.center_mem
  have hU0 : cenP T.i.X (rayW T.i.X 0) ∈ T.i.X.retr.U := by rw [hc0]; exact T.i.X.retr.retract_subset T.i.X.center_mem
  have hP0 : P 0 = T.ψ x := (hP hU0).trans (congrArg ULift.up (Subtype.ext (hg0.trans hc.symm)))
  have hPV0 : P 0 ∈ T.V' := by rw [hP0]; exact hd.mapsTo T.mem
  have hPc : T.ψinv (P 0) = x := by rw [hP0]; exact hd.left_inv x T.mem
  -- continuity at `s = 0`
  have t0 : Tendsto (fun s => cenP T.i.X (rayW T.i.X s)) (𝓝[≥] 0) (𝓝[T.i.X.retr.U] (cenP T.i.X (rayW T.i.X 0))) := by
    have k1 : Tendsto (fun s => cenP T.i.X (rayW T.i.X s)) (𝓝[≥] 0) (𝓝 (cenP T.i.X (rayW T.i.X 0))) := (((continuous_cenP T.i.X).comp continuous_rayW).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨k1, ?_⟩
    have k2 : Tendsto (rayW T.i.X) (𝓝[≥] 0) (𝓝 0) := by
      have := (continuous_rayW (X := T.i.X)).tendsto 0
      rw [rayW_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [k2.eventually (eventually_cenP T.i.X), self_mem_nhdsWithin] with s hs hs0 using hs fun _ => hs0
  have ev0 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), cenP T.i.X (rayW T.i.X s) ∈ T.i.X.retr.U := (tendsto_nhdsWithin_iff.1 t0).2
  have hrs := T.i.X.retr.isScSmooth
  have tg : Tendsto g (𝓝[≥] 0) (𝓝 T.i.X.center) := by
    have := (hrs.isSc1.isSc0.continuousOn_base _ hU0).tendsto.comp t0
    change Tendsto g _ (𝓝 (g 0)) at this
    rwa [hg0] at this
  have evN : ∀ᶠ s in 𝓝[≥] (0 : ℝ), g s ∈ Fch.N := tg.eventually (Fch.isOpen_N.mem_nhds Fch.center_mem)
  have hPV : ∀ {s}, cenP T.i.X (rayW T.i.X s) ∈ T.i.X.retr.U → g s ∈ Fch.N → P s ∈ T.V' := fun hs h1 => hV _ (by rw [hP hs]; exact Fch.sub_N h1)
  have ev1 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), T.ψinv (P s) ∈ N := by
    have k1 : IsInducing fun p : T.i.X.Space => p.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    have k2 : Tendsto P (𝓝[≥] 0) (𝓝 (P 0)) := by
      refine k1.tendsto_nhds_iff.2 ?_
      have k3 : (P 0).down.1 = T.i.X.center := by rw [hP hU0]; exact hg0
      rw [k3]
      refine tg.congr' ?_
      filter_upwards [ev0] with s hs
      change g s = (P s).down.1
      rw [hP hs]
    have k4 : Tendsto P (𝓝[≥] 0) (𝓝[T.V'] (P 0)) := tendsto_nhdsWithin_iff.2 ⟨k2, by filter_upwards [ev0, evN] with s hs h1 using hPV hs h1⟩
    exact ((hd.isScSmoothOn_inv.continuousOn _ hPV0).tendsto.comp k4).eventually (hN.mem_nhds (by rw [hPc]; exact hx))
  -- the coordinates around the centre
  let y : ℝ → (KSrc T.i.X 𝒜 h) 0 := fun s => projK (C.inv (g s)) - kcen T.i.X 𝒜 h
  have hy0 : projK (C.inv (g 0)) = kcen T.i.X 𝒜 h := by rw [hg0, C.inv_cen]; rfl
  obtain ⟨G₂, hG₂, e₂⟩ := hU.relOpen
  have ev2 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), y s ∈ G₂ := by
    have k1 : ContinuousAt (fun w => projK (C.inv w)) T.i.X.center := (Fch.smooth_inv.isSc1.isSc0.continuousOn_base).continuousAt (Fch.isOpen_N.mem_nhds Fch.center_mem)
    have k2 : Tendsto y (𝓝[≥] 0) (𝓝 (projK (C.inv T.i.X.center) - kcen T.i.X 𝒜 h)) := (k1.tendsto.comp tg).sub_const _
    rw [← hg0, hy0, sub_self] at k2
    exact k2.eventually (hG₂.mem_nhds (e₂ ▸ h0 : (0 : (KSrc T.i.X 𝒜 h) 0) ∈ G₂ ∩ kquad T.i.X 𝒜 h).1)
  have ev3 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), rayW T.i.X s ∈ 𝒲 := by
    have := (continuous_rayW (X := T.i.X)).tendsto 0
    rw [rayW_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually h𝒲
  obtain ⟨s₀, hs₀, hs⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := (0 : ℝ))).1 (ev0.and (evN.and (ev1.and (ev2.and ev3))))
  replace hs₀ : 0 < s₀ := hs₀
  -- the path
  let σ : (Fin 1 → ℝ) → ℝ := fun q => s₀ * Real.smoothTransition (q 0)
  have hσ : ∀ q, σ q ∈ Icc 0 s₀ := fun q => ⟨mul_nonneg hs₀.le (Real.smoothTransition.nonneg _), mul_le_of_le_one_right hs₀.le (Real.smoothTransition.le_one _)⟩
  have hσ0 : σ (pt1 0) = 0 := by change s₀ * Real.smoothTransition 0 = 0; rw [Real.smoothTransition.zero, mul_zero]
  have hσp : ∀ t : ℝ, 0 < t → 0 < σ (pt1 t) := fun t ht => mul_pos hs₀ (Real.smoothTransition.pos_of_pos ht)
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1)))
  have a0 : ∀ q, cenP T.i.X (rayW T.i.X (σ q)) ∈ T.i.X.retr.U := fun q => (hs (hσ q)).1
  have aN : ∀ q, g (σ q) ∈ Fch.N := fun q => (hs (hσ q)).2.1
  have hS : IsScSmooth (E := rnSc 1) (F := T.i.X.Sp) univ fun q => g (σ q) := IsScSmooth.comp hU1 T.i.X.retr.isScDomain hrs (isScSmooth_cenP hB hσs) fun q _ => a0 q
  have hV1 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => y (σ q) := by
    have h1 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => projK (C.inv (g (σ q))) := IsScSmooth.comp hU1 (Orbit.isScDomain_of_isOpen Fch.isOpen_N) Fch.smooth_inv hS fun q _ => aN q
    have h2 : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun _ => -kcen T.i.X 𝒜 h := isScSmooth_const_of_mem_smooth hU1 (neg_mem kcen_mem_smooth)
    exact (h1.add hU1 h2).congr hU1 fun q _ => (sub_eq_add_neg _ _).symm
  have h01 := hV1.isSc1.isSc0
  let v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1 := levelMap (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) (fun q => y (σ q)) 1
  have hv : ∀ q, (KSrc T.i.X 𝒜 h).toBase 1 (v q) = y (σ q) := fun q => h01.toBase_levelMap (m := 1) (x := q) (mem_univ _)
  have hv' : ∀ q, projK (C.inv (g (σ q))) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q) := fun q => by rw [hv]; exact (add_sub_cancel _ _).symm
  have hψ : ∀ q, T.ψ (T.ψinv (P (σ q))) = ULift.up ⟨g (σ q), hgO (a0 q)⟩ := fun q => (hd.right_inv _ (hPV (a0 q) (aN q))).trans (hP (a0 q))
  have hγV : ∀ q, T.ψinv (P (σ q)) ∈ T.V := fun q => hd.symm.mapsTo (hPV (a0 q) (aN q))
  have hpt : ∀ q, (T.pt (T.ψinv (P (σ q)))).1 = g (σ q) := fun q => by
    change (T.ψ (T.ψinv (P (σ q)))).down.1 = _
    rw [hψ q]
  have hgr : ∀ q, projK (C.inv (g (σ q))) ∈ Fch.r.retract ∧ C.fwd (inclK (projK (C.inv (g (σ q))))) = g (σ q) := fun q => Fch.g_inv _ ⟨hgO (a0 q), aN q⟩
  refine ⟨fun q => T.ψinv (P (σ q)), v, σ, hσs, hσ0, fun q => (hσ q).1, hσp, fun q => ⟨(hs (hσ q)).2.2.2.2, a0 q⟩, hpt, ?_, ?_, fun q => ⟨⟨(hs (hσ q)).2.2.1, hγV q⟩, ?_⟩, fun t ht => ?_, ?_, ?_, ?_, fun t ht => ?_, fun q => ?_, fun q => ⟨?_, ?_⟩⟩
  · have h1 : (rnPolyfold 1).IsScSmoothMap T.i.X.polyfold fun q => P (σ q) := isScSmoothMap_rn_chart_symm isChart_coordChart hS fun q => hgO (a0 q)
    exact hd.isScSmoothOn_inv.comp h1 fun q _ => hPV (a0 q) (aN q)
  · change T.ψinv (P (σ (pt1 0))) = x
    rw [hσ0, hPc]
  · change (T.pt (T.ψinv (P (σ q)))).1 ∈ Fch.N
    rw [hpt]; exact aN q
  · refine (mem_floorSet_iff_unbroken T (hγV _)).2 ?_
    rw [hψ]
    have h1 : ∀ s, (g s).1.1 = (rayW T.i.X s).1 := fun s => by change (T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X s))).1.1 = _; rw [retr_cen]; rfl
    have h2 : ∀ s, (g s).1.2.1 = (rayW T.i.X s).2 := fun s => by change (T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X s))).1.2.1 = _; rw [retr_cen]; rfl
    refine ⟨fun m => ?_, fun e => ?_⟩
    · change (g (σ (pt1 t))).1.1 m ≠ 0
      rw [h1]; exact (hσp t ht).ne'
    · change (g (σ (pt1 t))).1.2.1 e ≠ 0
      rw [h2]; exact Complex.ofReal_ne_zero.2 (hσp t ht).ne'
  · exact hV1.congr hU1 fun q _ => (hv q).symm
  · exact continuousOn_univ.1 ((h01.continuousOn 1).mono fun q _ => mem_univ _)
  · refine (KSrc T.i.X 𝒜 h).toBase_injective 1 ?_
    rw [hv, hσ0, map_zero]
    change projK (C.inv (g 0)) - _ = _
    rw [hy0, sub_self]
  · refine mem_rayPts_of_retr Fch (rayW_pos (hσp t ht)) ⟨hgO (a0 _), aN _⟩ (hv' _) ?_
    rw [hv, e₂]
    refine ⟨(hs (hσ _)).2.2.2.1, fun m => ?_⟩
    have h1 : (g (σ (pt1 t))).1.1 = (rayW T.i.X (σ (pt1 t))).1 := by change (T.i.X.retr.toFun (cenP T.i.X (rayW T.i.X _))).1.1 = _; rw [retr_cen]; rfl
    change 0 ≤ (g (σ (pt1 t))).1.1 m - 0
    rw [h1, sub_zero]; exact (hσ _).1
  · change projK (C.inv (T.pt (T.ψinv (P (σ q)))).1) = _
    rw [hpt, hv']
  · rw [← hv']; exact (hgr q).1
  · change C.fwd (inclK (Fch.r (kcen T.i.X 𝒜 h + _))) = g (σ q)
    rw [← hv', Fch.r.apply_eq_self_of_mem_retract (hgr q).1, (hgr q).2]

end SFT
