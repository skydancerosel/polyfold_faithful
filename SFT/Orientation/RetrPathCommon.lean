import SFT.Orientation.NeckRetrPath

/-!
# One path and one family of parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 13.5, 15.1–15.5, 18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6.

Statements about the buildings near the centre of a chart are proved for `t → 0` along a path, for `w → 0` along a family of gluing parameters `w = (r, a)`, or for all points of the chart near the centre. All of them are used at one building `P(w, v₀)`. Here the path `γ` of `FaceChart.exists_retrPath` is compared with a family `w : κ → (r, a)`
which contains all small positive parameters, as in `exists_glued_chart`.

* **`FaceChart.exists_cenCoord`**: one function `y` of the parameters `(r, a)`, with `P(w, v₀) = F(r(kcen + y(w)))` for small `w ≥ 0`. It has values in the level `2` and tends to `0` there.
* **`FaceChart.exists_commonPath`**: the path `γ`, and for each `t > 0` the index `τ(t)` of its building in the family. For `t → 0` the index `τ(t)` tends to `0` in the family, the point of the chart tends to the centre, and the coordinates of `γ(t)` are `y(w(τ(t)))`. So whatever holds finally in the family, or near the centre, holds
for the points `γ(t)` with small `t > 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)
open SFT.RetractBundle (trRetr)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

section Coord

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

variable (X) in
/-- The points `(r, a, v₀)` in the level `m`. -/
theorem exists_cenP_level (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (m : ℕ) : ∃ c : GlPar X → X.Sp m, Continuous c ∧ ∀ w, X.Sp.toBase m (c w) = cenP X w := by
  obtain ⟨η, hη⟩ := (((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).mem_smooth_iff.1 (rest_smooth hB)) m
  let _ := X.hB.fintypeFree
  have h1 : (ZSp δ X.hB X.N).toBase m (ZSp.par X.v₀, η) = X.v₀ := by
    refine (ScBanach.prod_toBase _ _ m _).trans (Prod.ext ?_ hη)
    exact ScBanach.const_toBase _ m _
  exact ⟨fun w => ((w.1, w.2, (ZSp.par X.v₀, η)), 0), (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk continuous_const,
    fun w => by rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, h1, ScBanach.const_toBase, ScBanach.const_toBase, ScBanach.const_toBase]; rfl⟩

/-- **The coordinates of the points `P(w, v₀)`.** There is a function `y` of the gluing parameters `w = (r, a)` with values in the level `2` which tends to `0` for `w → 0`, `r ≥ 0`, such that `P(w, v₀)` has the coordinates `kcen + y(w)` for small `w` with `r ≥ 0`. If all parameters are positive, `y(w)` is in the set `rayPts U`. -/
theorem FaceChart.exists_cenCoord (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (h0 : 0 ∈ U) :
    ∃ y : GlPar X → (KSrc X 𝒜 h) 2, Tendsto y (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 0) ∧ Tendsto (fun w => X.retr.toFun (cenP X w)) (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 X.center) ∧
      ∀ᶠ w in 𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0, cenP X w ∈ X.retr.U ∧ X.retr.toFun (cenP X w) ∈ X.O ∩ Fch.N ∧ projK (C.inv (X.retr.toFun (cenP X w))) = kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 2 (y w) ∧
        (KSrc X 𝒜 h).toBase 2 (y w) ∈ (KSrc X 𝒜 h).smooth ∧ kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 2 (y w) ∈ Fch.r.retract ∧ Fch.par ((KSrc X 𝒜 h).toBase 2 (y w)) = X.retr.toFun (cenP X w) ∧ (w.Pos → (KSrc X 𝒜 h).incl 1 (y w) ∈ rayPts U) := by
  obtain ⟨c, hc, hcb⟩ := exists_cenP_level X hB 2
  obtain ⟨k, hk⟩ := (KSrc X 𝒜 h).mem_smooth_iff.1 (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) 2
  have hr0 := X.retr.isScSmooth.isSc1.isSc0
  have hi0 := Fch.smooth_inv.isSc1.isSc0
  let ρ : GlPar X → X.Sp 2 := fun w => levelMap (E := X.Sp) (F := X.Sp) X.retr.toFun 2 (c w)
  let y : GlPar X → (KSrc X 𝒜 h) 2 := fun w => levelMap (E := X.Sp) (F := KSrc X 𝒜 h) (fun p => projK (C.inv p)) 2 (ρ w) - k
  have ev : ∀ᶠ w in 𝓝[{w : GlPar X | ∀ m, 0 ≤ w.1 m}] 0, cenP X w ∈ X.retr.U := by
    filter_upwards [(eventually_cenP X).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw' using hw hw'
  have hρ : ∀ {w}, cenP X w ∈ X.retr.U → X.Sp.toBase 2 (ρ w) = X.retr.toFun (cenP X w) := fun {w} hw => by
    have := hr0.toBase_levelMap (m := 2) (x := c w) (by rw [ScBanach.mem_lvlSet, hcb]; exact hw)
    rwa [hcb] at this
  have hc0 : cenP X 0 = X.center := rfl
  have hU0 : cenP X 0 ∈ X.retr.U := by rw [hc0]; exact X.retr.retract_subset X.center_mem
  have hr : X.retr.toFun (cenP X 0) = X.center := by rw [hc0]; exact X.retr.apply_eq_self_of_mem_retract X.center_mem
  have hy : ∀ {w}, cenP X w ∈ X.retr.U → X.retr.toFun (cenP X w) ∈ Fch.N → (KSrc X 𝒜 h).toBase 2 (y w) = projK (C.inv (X.retr.toFun (cenP X w))) - kcen X 𝒜 h := fun {w} hw hN => by
    have := hi0.toBase_levelMap (m := 2) (x := ρ w) (by rw [ScBanach.mem_lvlSet, hρ hw]; exact hN)
    rw [hρ hw] at this
    rw [map_sub, hk, this]
  have tρ : Tendsto ρ (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 (ρ 0)) := by
    refine (hr0.continuousOn 2 (c 0) (by rw [ScBanach.mem_lvlSet, hcb]; exact hU0)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [ev] with w hw
    rw [ScBanach.mem_lvlSet, hcb]; exact hw
  have tg : Tendsto (fun w => X.retr.toFun (cenP X w)) (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 X.center) := by
    have := ((X.Sp.toBase 2).continuous.tendsto _).comp tρ
    rw [hρ hU0, hr] at this
    exact this.congr' (ev.mono fun w hw => hρ hw)
  have evN : ∀ᶠ w in 𝓝[{w : GlPar X | ∀ m, 0 ≤ w.1 m}] 0, X.retr.toFun (cenP X w) ∈ Fch.N := tg.eventually (Fch.isOpen_N.mem_nhds Fch.center_mem)
  have hy0 : y 0 = 0 := (KSrc X 𝒜 h).toBase_injective 2 (by
    rw [hy hU0 (by rw [hr]; exact Fch.center_mem), hr, C.inv_cen, map_zero]
    exact sub_self _)
  have ty : Tendsto y (𝓝[{w | ∀ m, 0 ≤ w.1 m}] 0) (𝓝 0) := by
    rw [← hy0]
    refine Tendsto.sub_const ((hi0.continuousOn 2 (ρ 0) (by rw [ScBanach.mem_lvlSet, hρ hU0, hr]; exact Fch.center_mem)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tρ, ?_⟩)) k
    filter_upwards [ev, evN] with w hw hN
    rw [ScBanach.mem_lvlSet, hρ hw]; exact hN
  obtain ⟨G, hG, e⟩ := hU.relOpen
  have evG : ∀ᶠ w in 𝓝[{w : GlPar X | ∀ m, 0 ≤ w.1 m}] 0, (KSrc X 𝒜 h).toBase 2 (y w) ∈ G := by
    have := ((KSrc X 𝒜 h).toBase 2).continuous.tendsto 0 |>.comp ty
    rw [map_zero] at this
    exact this.eventually (hG.mem_nhds (e ▸ h0 : (0 : (KSrc X 𝒜 h) 0) ∈ G ∩ kquad X 𝒜 h).1)
  refine ⟨y, ty, tg, ?_⟩
  filter_upwards [ev, evN, evG, self_mem_nhdsWithin] with w hw hN hwG hw0
  have hp : X.retr.toFun (cenP X w) ∈ X.O ∩ Fch.N := ⟨(SFT.Orientation.cen_mem X hw).1, hN⟩
  have e1 : projK (C.inv (X.retr.toFun (cenP X w))) = kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 2 (y w) := by rw [hy hw hN, add_sub_cancel]
  have e2 := Fch.g_inv _ hp
  rw [e1] at e2
  have e3 : (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (y w)) = (KSrc X 𝒜 h).toBase 2 (y w) := rfl
  refine ⟨hw, hp, e1, ?_, e2.1, ?_, fun hP => mem_rayPts_of_retr Fch hP hp (e1.trans (congrArg _ e3.symm)) ?_⟩
  · rw [hy hw hN]
    exact Submodule.sub_mem _ (Fch.smooth_inv.mem_smooth hN (smooth_cen X hB hw)) kcen_mem_smooth
  · change C.fwd (inclK (Fch.r (kcen X 𝒜 h + _))) = _
    rw [Fch.r.apply_eq_self_of_mem_retract e2.1, e2.2]
  · rw [e3, e]
    refine ⟨hwG, fun m => ?_⟩
    have h1 : (X.retr.toFun (cenP X w)).1.1 = w.1 := by rw [retr_cen]; rfl
    rw [hy hw hN]
    change 0 ≤ (X.retr.toFun (cenP X w)).1.1 m - 0
    rw [h1, sub_zero]; exact hw0 m

end Coord

/-! ## 2. The path and the family -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
  {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)}

/-- **One path and one family.** Let `w : κ → (r, a)` be a family of parameters which contains all small positive ones, `y` the coordinates of `FaceChart.exists_cenCoord`. There is a path `γ` as in `ChartTriv.exists_floorPath_smooth`, with the coordinates `v`, and an index `τ(t)` for each `t` such that for `t > 0` the building of `γ(t)` is the one at `P(w(τ(t)), v₀)`;
`w(τ(t))` is positive and `v(t) = y(w(τ(t)))`. For `t → 0`, `t > 0`, the index `τ(t)` tends to `0` in the family and the point `P(w(τ(t)), v₀)` tends to the centre. -/
theorem FaceChart.exists_commonPath (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hc : (T.pt x).1 = T.i.X.center) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N)
    {κ : Type*} {w : κ → GlPar T.i.X} (hw : ∀ᶠ u in 𝓝 (0 : GlPar T.i.X), u.Pos → u ∈ range w)
    {y : GlPar T.i.X → (KSrc T.i.X 𝒜 h) 2} (hy : ∀ᶠ u in 𝓝[{u | ∀ m, 0 ≤ u.1 m}] (0 : GlPar T.i.X), projK (C.inv (T.i.X.retr.toFun (cenP T.i.X u))) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 2 (y u)) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1) (τ : ℝ → κ),
      ((rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ ∧ (∀ q, γ q ∈ T.V) ∧ (∀ q, (T.pt (γ q)).1 ∈ Fch.N) ∧ (∀ q, γ q ∈ a.S.A.X.PObj.smoothSet) ∧
        (∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ (fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ v (pt1 0) = 0 ∧ (∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts (trU Fch.r)) ∧
        γ (pt1 0) = x ∧ (∀ q, γ q ∈ N) ∧ ∀ t : ℝ, 0 < t → γ (pt1 t) ∈ floorSet a) ∧
      (∀ t : ℝ, 0 < t → (w (τ t)).Pos ∧ (T.pt (γ (pt1 t))).1 = T.i.X.retr.toFun (cenP T.i.X (w (τ t))) ∧ (KSrc T.i.X 𝒜 h).incl 1 (y (w (τ t))) = v (pt1 t)) ∧
      Tendsto τ (𝓝[>] 0) (comap w (𝓝 0)) ∧ Tendsto (fun t => w (τ t)) (𝓝[>] 0) (𝓝[{u | ∀ m, 0 ≤ u.1 m}] 0) ∧ Tendsto (fun t => (T.pt (γ (pt1 t))).1) (𝓝[>] 0) (𝓝 T.i.X.center) := by
  have hy' := eventually_nhdsWithin_iff.1 hy
  obtain ⟨γ, v, s, s1, s2, s3, s4, s5, s6, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := Fch.exists_retrPath hB hV hc (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
    (by change kcen T.i.X 𝒜 h + 0 ∈ Fch.r.U; rw [add_zero]; exact Fch.r.retract_subset Fch.cen_mem) hN hx (hw.and hy')
  have hκ : ∀ t : ℝ, 0 < t → ∃ i, w i = rayW T.i.X (s (pt1 t)) := fun t ht => (s5 (pt1 t)).1.1 (rayW_pos (s4 t ht))
  have hτ : ∃ τ : ℝ → κ, ∀ t : ℝ, 0 < t → w (τ t) = rayW T.i.X (s (pt1 t)) := by
    refine ⟨fun t => if ht : 0 < t then (hκ t ht).choose else (hκ 1 one_pos).choose, fun t ht => ?_⟩
    simp only [dif_pos ht]
    exact (hκ t ht).choose_spec
  obtain ⟨τ, hτ⟩ := hτ
  have tw : Tendsto (fun t => w (τ t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun t : ℝ => rayW T.i.X (s (pt1 t)) := continuous_rayW.comp (s1.continuous.comp (continuous_pi fun _ => continuous_id))
    have h2 := h1.tendsto 0
    rw [s2, rayW_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hτ t ht).symm)
  have tw' : Tendsto (fun t => w (τ t)) (𝓝[>] 0) (𝓝[{u | ∀ m, 0 ≤ u.1 m}] 0) := tendsto_nhdsWithin_iff.2 ⟨tw, by filter_upwards [self_mem_nhdsWithin] with t ht m; rw [hτ t ht]; exact s3 _⟩
  have hU0 : cenP T.i.X 0 ∈ T.i.X.retr.U := T.i.X.retr.retract_subset T.i.X.center_mem
  refine ⟨γ, v, τ, ⟨g1, fun q => (g3 q).1.2, fun q => (g3 q).2, fun q => mem_smoothSet_of_isScSmoothMap g1 q, g9, g5, g7, g8, g2, fun q => (g3 q).1.1, g4⟩, fun t ht => ?_, tendsto_comap_iff.2 tw, tw', ?_⟩
  · have h1 := (s5 (pt1 t)).1.2 fun m => s3 _
    rw [hτ t ht]
    refine ⟨rayW_pos (s4 t ht), s6 _, (KSrc T.i.X 𝒜 h).toBase_injective 1 ?_⟩
    have h2 := g9 (pt1 t)
    rw [s6, h1] at h2
    exact add_left_cancel h2
  · have h1 : ContinuousOn T.i.X.retr.toFun T.i.X.retr.U := T.i.X.retr.isScSmooth.isSc1.isSc0.continuousOn_base
    have h2 : Tendsto (fun t => cenP T.i.X (w (τ t))) (𝓝[>] 0) (𝓝[T.i.X.retr.U] (cenP T.i.X 0)) := tendsto_nhdsWithin_iff.2 ⟨((continuous_cenP T.i.X).tendsto 0).comp tw, by filter_upwards [self_mem_nhdsWithin] with t ht; rw [hτ t ht]; exact (s5 _).2⟩
    have h3 := (h1 _ hU0).tendsto.comp h2
    have h4 : T.i.X.retr.toFun (cenP T.i.X 0) = T.i.X.center := T.i.X.retr.apply_eq_self_of_mem_retract T.i.X.center_mem
    rw [h4] at h3
    exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; rw [s6, ← hτ t ht]; rfl)

end SFT
