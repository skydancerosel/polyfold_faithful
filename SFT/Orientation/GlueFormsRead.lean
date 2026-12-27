import SFT.Orientation.NeckChartStab
import SFT.Orientation.BreakFormValues
import SFT.Orientation.FillGlue

/-!
# The glued forms, read at the break

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`IsRead` (`NeckChartStab.lean`) says that a stabilization `𝒮'` of a glued surface is the stabilization `𝒮` of the centre, read in the chart. This file compares the forms of the two stabilizations with the total gluing map of the target at the break.

* `FillData.totG_of_fix`: the total gluing map of the target on the image of `q`.
* `exists_partner`, `mem_dom_of_outer`: the points of the necks which the two descriptions of the glued surface identify.
* `IsRead.form_mid`: the first component of `B(p) (c x)` in the middle of the discs is the value of the form of `𝒮'` on the glued surface.
* **`IsRead.embed_form`**: the total gluing map sends the form `c x` of `𝒮` to the form of `𝒮'` on the glued surface, and the anti-glued part is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff)
open SFT.Fredholm (Ambient tanMap SumV sumCS)

noncomputable section

namespace SFT.Orientation

section Fix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F}

/-- **The total gluing map of the target on the image of `q`**: an element with `q y = y` has the second component `0`, and the first is `y`. -/
theorem FillData.totG_of_fix (d : FillData L) {y : F} (hy : d.q y = y) : ((d.totG y).1 : F) = y ∧ (d.totG y).2 = 0 := by
  have h2 : (d.totG y).2 = 0 := Subtype.ext (by rw [d.totG_snd, hy, sub_self]; rfl)
  refine ⟨?_, h2⟩
  have h3 : (split d.q d.idem_q y).2 = 0 := h2
  rw [d.totG_fst, h3, map_zero, sub_zero]
  exact hy

end Fix

open EndSystem EndBundle BuildingDisks NodedSurface ChartData SFT.Filler SecCoord Building SFT.Glue NeckSurf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX
attribute [-instance] fintypePr

variable {X : ChartData δ}

/-- The gluing parameter of a neck is the one of its pair. -/
theorem hatPar_eq_pairGl (x : (GSp δ X.hB X.N) 0) (i : (NodedSurface.sigma X.Y).nodes) : hatPar x i = pairGl x (pairOf X i) := by
  obtain ⟨b1, h1⟩ := pairOf_spec X i true
  obtain ⟨b2, h2⟩ := pairOf_spec X i false
  have hne : b1 ≠ b2 := fun e => by
    have h3 : (X.𝓕.𝔅.necks X.hB).pt (i, true) = (X.𝓕.𝔅.necks X.hB).pt (i, false) := by rw [← h1, ← h2, e]
    exact Bool.noConfusion (congrArg Prod.snd (nodePt_injective X.hB (a₁ := (i, true)) (a₂ := (i, false)) h3))
  have e2 : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
  subst e2
  rw [← glPar_pair x (pairOf X i) b1, h1, h2, ← necks_pair X.hB X.𝓕.𝔅 i]; rfl

/-- If two points of the pieces with the same image are different and one of them has `s < R/2 + 1`, the other one is a point with `s' > R/2 - 1` on the disc of a pair. -/
theorem exists_partner (D' : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O) {z z' : X.Srf.S} (hz : z ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (hz' : z' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (h : ChartData.pr p z = ChartData.pr p z') (hne : z ≠ z') :
    ∃ j b, ∃ q : ℝ × ℝ, z' = pairPol X j b q ∧ glLength (pairGl p.1 j) / 2 - 1 < q.1 ∧ 5 < glLength (pairGl p.1 j) / 2 := by
  have G := neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D'.good p hp).free (isBuilding hp)
  rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hp)] at hz'
  obtain h1 | ⟨i, h0, b, s, t, h1, h2, h3, h4⟩ := G.inj z (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) hz) z' hz' h
  · exact absurd h1 hne
  have h5 : s < glLength (hatPar p.1 i) / 2 + 1 := by
    by_contra hc
    refine hz i h0 b ⟨expPolar (s, t), ?_, h3.symm⟩
    rw [mem_closedBall_zero_iff, show ‖expPolar (s, t)‖ = Real.exp (-2 * Real.pi * s) from by rw [expPolar, Complex.norm_exp]; simp, Real.exp_le_exp]
    nlinarith [Real.pi_pos, not_lt.1 hc]
  obtain ⟨b', hb'⟩ := pairOf_spec X i (!b)
  refine ⟨pairOf X i, b', (glLength (hatPar p.1 i) - s, glTwist (hatPar p.1 i) - t), h4.trans ?_, ?_, ?_⟩
  · change _ = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (pairOf X i, b'))) _; rw [hb']; rfl
  · rw [← hatPar_eq_pairGl]; change _ < glLength (hatPar p.1 i) - s; linarith
  · rw [← hatPar_eq_pairGl]; linarith [EndSystem.ten_lt (hatPar_mem (mem_hatDom hp)) h0]

/-- The points off the caps lie in the domain of the projection. -/
theorem mem_dom_of_outer {p : X.Sp 0} (hp : p ∈ X.O) {z : X.Srf.S} (hz : ∀ j b, z ≠ pairPt (j, b) ∧ ∀ q : ℝ × ℝ, z = pairPol X j b q → 10 < glLength (pairGl p.1 j) → q.1 < glLength (pairGl p.1 j)) : z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := by
  rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hp)]
  by_contra hc
  obtain ⟨i, h0, b, h1⟩ := Necks.of_notMem_below hc
  obtain ⟨b', hb'⟩ := pairOf_spec X i b
  have h2 : z ≠ ((X.𝓕.𝔅.necks X.hB).φ (i, b)).symm 0 := fun e => (hz (pairOf X i) b').1 (by
    rw [e, hb', ← ((X.𝓕.𝔅.necks X.hB).disk (i, b)).hol.2.1, OpenPartialHomeomorph.left_inv _ ((X.𝓕.𝔅.necks X.hB).disk (i, b)).hol.1])
  obtain ⟨q, h3, h4⟩ := exists_polar_image _ h1 h2
  have h5 := (hz (pairOf X i) b').2 q (h4.trans (by change _ = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (pairOf X i, b'))) _; rw [hb']; rfl))
  rw [← hatPar_eq_pairGl] at h5
  linarith [h5 (EndSystem.ten_lt (hatPar_mem (mem_hatDom hp)) h0)]

/-- A map and its derivative depend only on the values of the map. -/
private theorem val_congr {S S' : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [TopologicalSpace S'] [ChartedSpace E2 S'] {F : Type*} (W : S' → E2 → F) {f g : S → S'} (h : f = g) (z : S) (w : E2) :
    W (f z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f z w) = W (g z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g z w) := by
  subst h; rfl

/-- Equal glued surfaces have equal projections. -/
theorem pr_eq_of_chartMap {p : X.Sp 0} {hp : p ∈ X.O} {S' : MapOn X} (hS : S' = chartMap hp) {z z' : X.Srf.S} (h : MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z = MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z') : ChartData.pr p z = ChartData.pr p z' := by
  subst hS; exact h

/-- The values of the map of the glued surface at the points of the chart. -/
theorem emC_of_chartMap {p : X.Sp 0} {hp : p ∈ X.O} {S' : MapOn X} (hS : S' = chartMap hp) {z : X.Srf.S} (hz : z ∉ (endSystem δ X.hB).pts) (hzm : z ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) :
    emC X.L (S'.2.2.2 (MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z)) = (glW X p z).2 := by
  subst hS; exact emC_glued hp hz hzm

/-- The punctures of the glued surface. -/
theorem pts_of_chartMap {p : X.Sp 0} {hp : p ∈ X.O} {S' : MapOn X} (hS : S' = chartMap hp) {z : X.Srf.S} (h : MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z ∈ S'.2.1.pts) : ChartData.pr p z ∈ ((glued p hp).ends δ).pts := by
  subst hS; exact h

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {T : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr X.B}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {ι : Type} [Fintype ι]

set_option maxHeartbeats 3200000 in
/-- **The forms of the glued stabilization at all points of the pieces with `s < R/2 + 1`.** The form `B(p) (c x)` of the chart is the form `c' x` of the glued surface, read by the projection. -/
theorem IsRead.form_mid (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF e T 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1}
    {b₀ : (NodedSurface.sigma X.Y).S → NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} {c₀ : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)}
    {κ : Type} {𝒢 : GluedMaps (agrees_cen X) κ} {ho al N β hβ T₁ T₂ h₁ h₂ nr}
    {𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀}
    {r₀ : ℝ} {y : ι → (NodedSurface.sigma X.Y).S} {v : (KSrc X 𝒜 h) 1} {t : κ} {𝒮'}
    (hr : IsRead Fch (𝒢.toGlued (T := T) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N β hβ T₁ T₂ h₁ h₂ nr) b₀ 𝒮 r₀ y v t 𝒮')
    (hal : (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y) (hR : ∀ i, r₀ + 1 < 𝒢.R e t i)
    (hp : Fch.par ((KSrc X 𝒜 h).toBase 1 v) ∈ X.O) (hS : 𝒢.mapOn t = chartMap hp) (hx : ∀ j, pairGl (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1 j = pairGl (𝒢.x t) j) (x : A₀) :
    ∀ z ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1), z ∉ (endSystem δ X.hB).pts → ∀ w,
      (crdL X.N (evF 0 z (Fc.B (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (frI 𝒜 h (𝒮.c x))) (chP X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) z w))).1 =
        (mapBundle 𝒜 (𝒢.smooth t)).ev le_rfl 0 (𝒢.pr t z) (𝒮'.c x) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) (agrees_cen X) z w) := fun z hz hzp w => by
  have hsy : ((al t).τ.symm : _ → _) = 𝒢.pr t := funext hal.2
  have hnp : 𝒢.pr t z ∉ (𝒢.W' t).pts := fun h1 => hzp ((((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO _) (mem_hatDom hp) (D.good _ hp).free (isBuilding hp)).pts z (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) hz)).1 (pts_of_chartMap hS h1)))
  by_cases ht : z ∈ (al t).τ.target
  · refine (congrArg Prod.fst (hr.form x z hzp ht w)).symm.trans ?_
    refine (congrArg (𝒜.aP _) (val_congr (fun a b => (mapBundle 𝒜 (𝒢.smooth t)).ev le_rfl 0 a (𝒮'.c x) b) hsy z w)).trans ?_
    rw [← emC_of_chartMap hS hzp hz]
    exact ((mapBundle 𝒜 (𝒢.smooth t)).ev_mem_forms (𝒮'.c x)).1.proj hnp _
  · obtain ⟨b, i, h1⟩ := ((N t).target z).1 ht
    have h2 := hr.chart_neck x b i z (ccap_sub_cap (by linarith [hR i]) h1) hzp
    have h3 : (mapBundle 𝒜 (𝒢.smooth t)).ev le_rfl 0 (𝒢.pr t z) (𝒮'.c x) = 0 := by
      by_cases hs : 𝒢.pr t z ∈ (al t).τ.source
      · exfalso
        have k1 := (al t).τ.map_source hs
        have k2 : 𝒢.pr t ((al t).τ (𝒢.pr t z)) = 𝒢.pr t z := by rw [← hal.2]; exact (al t).τ.left_inv hs
        generalize (al t).τ (𝒢.pr t z) = z' at k1 k2
        have k3 : z' ∈ outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) := hal.1 ▸ k1
        have hRe : ∀ j, 𝒢.R e t (e.symm j) = glLength (pairGl (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1 j) / 2 := fun j => by
          rw [hx j, GluedMaps.R, e.apply_symm_apply]
        have key : ∀ j b' (q : ℝ × ℝ), z' = pairPol X j b' q → 0 ≤ q.1 → q.1 ≤ glLength (pairGl (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1 j) / 2 - 1 := fun j b' q e1 h0 => by
          by_contra hc
          have k4 := pairPol_mem_cap (T := T) (e := e) (r := glLength (pairGl (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1 j) / 2 - 1) (!b') (e.symm j) h0 (not_le.1 hc)
          rw [e.apply_symm_apply, Bool.not_not, ← e1, ← hRe j] at k4
          exact k3 _ _ ⟨k4.1, k4.2.le⟩
        have hd : z' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (Fch.par ((KSrc X 𝒜 h).toBase 1 v)).1) := by
          refine mem_dom_of_outer hp fun j b' => ⟨fun e1 => ?_, fun q e1 h10 => ?_⟩
          · refine k3 (!b') (e.symm j) ?_
            have k5 : (nbF e T (!b') (e.symm j)).x = pairPt (j, b') := by
              cases b'
              · exact ((T _).at₁).trans (by rw [e.apply_symm_apply])
              · exact ((T _).at₂).trans (by rw [e.apply_symm_apply])
            rw [e1, ← k5]; exact center_mem_ccap _
          · by_contra hc
            linarith [key j b' q e1 (by linarith [not_lt.1 hc])]
        obtain ⟨j, b', q, e1, h4, h5⟩ := exists_partner D hp hz hd (pr_eq_of_chartMap hS k2.symm) fun e1 => ht (e1 ▸ k1)
        exact absurd (key j b' q e1 (by linarith)) (not_le.2 h4)
      · obtain ⟨i', h4⟩ := (N t).cover _ hs
        exact hr.neck x i' _ h4
    rw [h2, h3]; rfl

/-! ## 3. The forms at the point `y` -/

section Point

attribute [local instance] ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
  {y₀ w₀ : a.S.A.Obj} {T : ChartTriv a w₀} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hy : y₀ ∈ T.V) (hys : y₀ ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y₀).1 ∈ Fch.N)
  {v : (KSrc T.i.X 𝒜 h) 1} (hv : projK (C.inv (T.pt y₀).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)

include hv in
/-- The projection of the reading at `y` is the projection to the fibre of the chart at the point of `y`. -/
theorem dq_face (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : (ChartTriv.faceData Fch hV hy hys hyN).param.dq η = Fch.𝓜.gam (Fch.r (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)) η := by
  rw [← ChartTriv.faceData_z Fch hV hy hys hyN hv]; rfl

include hyN hv in
/-- The point of the chart with the coordinate `v` is the point of `y`. -/
theorem par_face : Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v) = (T.pt y₀).1 := by
  obtain ⟨h1, h2⟩ := Fch.g_inv _ ⟨(T.pt y₀).2, hyN⟩
  rw [FaceChart.par, ← hv, Fch.r.apply_eq_self_of_mem_retract h1, h2]

variable {F₀ : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr T.i.X.B}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {ι : Type} [Fintype ι]
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (S : CentreSetup a 𝔉 bp hys) {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y₀).1 (T.pt y₀).2)}

set_option maxHeartbeats 3200000 in
include hv in
/-- **The forms of the glued stabilization at the point `y`.** Let `𝒮'` be the stabilization `𝒮` of the centre, read in the chart at the point over `y`, and let `𝔤` be the isomorphism of the forms on the glued surface with those at `y`, defined by its values (`MapOn.IsoTo.exists_embed`). Then `𝔤 (c' x) = g (Γ (c x))₁` and `(Γ (c x))₂ = 0`, where `Γ` is the total gluing map of the filler and `g = S.brkG β` is the isomorphism of the reading at `y`. -/
theorem IsRead.embed_form (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF e F₀ 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (F₀ (e i)).S.1}
    {b₀ : (NodedSurface.sigma T.i.X.Y).S → NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) →ₗ[ℝ] ℝ × (Fin T.i.X.N → ℝ)} {c₀ : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)}
    {κ : Type} {𝒢 : GluedMaps (agrees_cen T.i.X) κ} {ho al N β' hβ T₁ T₂ h₁ h₂ nr}
    {𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (F₀ (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀}
    {r₀ : ℝ} {z₀ : ι → (NodedSurface.sigma T.i.X.Y).S} {t : κ} {𝒮'}
    (hr : IsRead Fch (𝒢.toGlued (T := F₀) (e := e) (hM := hM) (lam := lam) (c₀ := c₀) hB le_rfl ho al N β' hβ T₁ T₂ h₁ h₂ nr) b₀ 𝒮 r₀ z₀ v t 𝒮')
    (hal : (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e F₀) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y) (hR : ∀ i, r₀ + 1 < 𝒢.R e t i)
    (hS : 𝒢.mapOn t = chartMap (T.pt y₀).2) (hx : ∀ j, pairGl (T.pt y₀).1.1 j = pairGl (𝒢.x t) j)
    {L : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData L) (hq : d.q = (ChartTriv.faceData Fch hV hy hys hyN).param.dq)
    (hΦ : S.IsIdOf hy Φ₀) {e' : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf}
    (hl : ∀ (x : S.T.i.X.Srf.S) (z : T.i.X.Srf.S), e'.φ (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y₀).1 z)
    {g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).S → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
    (hg : ∀ z ∉ (𝒢.mapOn t).2.1.pts, ∀ s v, g z (s, tanMap E (emC T.i.X.L) ((𝒢.mapOn t).2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) ((𝒢.mapOn t).2.2.2 z) v))
    {𝔤 : ((mapBundle 𝒜 (𝒢.smooth t)).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} (h𝔤 : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (e'.φ z) (𝔤 ξ) (e'.D z w) = g z ((mapBundle 𝒜 (𝒢.smooth t)).ev le_rfl 0 z ξ w)) (x : A₀) :
    S.brkG ((ChartTriv.faceData Fch hV hy hys hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hy hys hyN).param.codEq d hq)) (d.totG (frI 𝒜 h (𝒮.c x))).1 = 𝔤 (𝒮'.c x) ∧ (d.totG (frI 𝒜 h (𝒮.c x))).2 = 0 := by
  have hpar := par_face Fch hyN hv
  obtain ⟨h1, h2⟩ := d.totG_of_fix (y := frI 𝒜 h (𝒮.c x)) ((congrArg (fun L : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 => L (frI 𝒜 h (𝒮.c x))) hq).trans ((dq_face Fch hV hy hys hyN hv _).trans (hr.matched x)))
  refine ⟨(S.eq_brkG _ hΦ hS hl (𝒢.smooth t) hg h𝔤 fun z hz hzp w => ?_).symm, h2⟩
  rw [ChartTriv.brkForm_face Fch hV hy hys hyN d hq, h1]
  have h3 := hr.form_mid Fch hB hal hR (by rw [hpar]; exact (T.pt y₀).2) (by simpa only [hpar] using hS) (by rw [hpar]; exact hx) x z (by rw [hpar]; exact hz) hzp w
  rw [hpar] at h3
  exact h3

end Point

end SFT.Orientation
