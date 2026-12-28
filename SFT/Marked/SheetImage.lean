import SFT.Marked.ProductSheet
import Polyfold.Chapter9.SubmanifoldTangentImage
import Polyfold.Chapter9.MultiChartIntegration
import Polyfold.Chapter9.PointIntegration
import Polyfold.Chapter9.GraphChartExists

/-!
# Images of submanifolds under sc-smooth maps as sheets in a Banach space

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.4 and 9.5 (integrals over the sheets of a branched ep-subgroupoid);
Fish–Hofer, arXiv 1808.07147, for the maps which cut a building into its floors.

Let `N` be an `n`-dimensional submanifold of an M-polyfold and `F` a map into a Banach space `G`, which near the points of `N` is of the form
`ψ ∘ f` with an sc-smooth map `f` and a chart `ψ`, or a pair of such maps. The map `F` need not be a diffeomorphism.

* `StrictAlong P N F T y`: along `N` the map `F` is strictly differentiable at `y`, and `T` is its tangent map.
  **`strictAlong_of_isScSmoothOn`**: this holds for `F = ψ ∘ f` and `T = Tψ ∘ Tf`; `strictAlong_chart`: for a chart; `StrictAlong.prodMk`: for pairs.
* **`exists_antilipschitz`**: if `T` is injective on `T_yN`, then `F` is injective on `N` near `y`, with a Lipschitz inverse. This is the
  statement that the image is an embedded sheet.
* `imageSheet`: the image `F(N)` as a `Sheet`, with the parameters of a graph chart of `N`; `carrier_imageSheet`, `frame_imageSheet`,
  **`posFrames_imageSheet`**: the positive frames of `F(N)` are the images of those of `N`.
* `ContAlong P N T y`: the tangent map is continuous along `N` at `y`; hence injectivity on `T_yN` is needed only at the one point `y`
  (**`exists_isSheetMap`**).
* **`integ_imageSheet`**: the integral over the image in the parameters of the graph chart of `N`.
-/

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold
open scoped NNReal

noncomputable section

universe u

namespace SFT

/-! ## 1. Strict differentiability along an sc⁺-retract -/

section Strict

variable {E : ScBanach} {C : Set (E 0)} {R : ScRetraction E C}

/-- The mean value inequality for an sc¹-map on level `1`. -/
theorem exists_strict_levelOne {F : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {f : E 0 → F 0} (hf : IsSc1 U f) {z : E 1}
    (hz : z ∈ E.lvlSet U 1) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ E.lvlSet U 1, ∀ y' ∈ E.lvlSet U 1, ‖y - z‖ < δ → ‖y' - z‖ < δ →
      ‖f (E.toBase 1 y) - f (E.toBase 1 y') - scDeriv U f z (E.toBase 1 (y - y'))‖ ≤ ε * ‖y - y'‖ := by
  have hD := hf.isSc1With_scDeriv
  obtain ⟨O, K, hO, hK, hUOK⟩ := hU.relOpenConvex 1
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO z (hUOK ▸ hz).1
  have hder0 : ∀ w ∈ E.lvlSet U 1, HasFDerivWithinAt (f ∘ E.toBase 1) ((scDeriv U f w).comp (E.toBase 1)) (E.lvlSet U 1) w := fun w hw => by
    refine ((hD.hasFDerivWithinAt_level hU (m := 0) hw).congr_fderiv ?_).congr' (fun v _ => ?_) hw
    · ext v; rw [levelDeriv_zero]; rfl
    · change f (E.toBase 1 v) = levelMap f 0 (E.incl 0 v); rw [levelMap_zero]; rfl
  have hc : ContinuousOn (fun y => (scDeriv U f y).comp (E.toBase 1)) (E.lvlSet U 1) := by
    refine (hD.continuousOn_levelDeriv_clm 0).congr fun y _ => ?_
    ext v
    change scDeriv U f y (E.toBase 1 v) = levelDeriv (scDeriv U f) 0 y (E.incl 0 v)
    rw [levelDeriv_zero]; rfl
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousWithinAt_iff.1 (hc z hz) ε hε
  refine ⟨min ρ δ₁, lt_min hρ hδ₁, fun y hy y' hy' hyz hy'z => ?_⟩
  set s := Metric.ball z (min ρ δ₁) ∩ E.lvlSet U 1 with hsdef
  have hsK : s = Metric.ball z (min ρ δ₁) ∩ K := by
    rw [hsdef, hUOK]; ext w
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hρO (Metric.ball_subset_ball (min_le_left _ _) h.1), h.2⟩⟩
  have hs : Convex ℝ s := by rw [hsK]; exact (convex_ball z _).inter hK
  have hmem : ∀ w ∈ E.lvlSet U 1, ‖w - z‖ < min ρ δ₁ → w ∈ s := fun w hw hwz => ⟨by rwa [Metric.mem_ball, dist_eq_norm], hw⟩
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := (scDeriv U f z).comp (E.toBase 1)) (fun w hw => (hder0 w hw.2).mono inter_subset_right)
    (fun w hw => by
      have := hδ₁c hw.2 (lt_of_lt_of_le (Metric.mem_ball.1 hw.1) (min_le_right _ _))
      rw [dist_eq_norm] at this; exact this.le) (hmem y' hy' hy'z) (hmem y hy hyz)
  simpa using h

/-- **An sc¹-map is strictly differentiable along an sc⁺-retract**, in the norm of the level `0`. -/
theorem exists_strict_on_retract (hR : R.IsScPlus) {F : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {f : E 0 → F 0} (hf : IsSc1 U f) {z : E 1}
    (hz : E.toBase 1 z ∈ R.retract) (hzU : E.toBase 1 z ∈ U) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ R.retract ∩ U, ∀ b ∈ R.retract ∩ U,
      ‖a - E.toBase 1 z‖ < δ → ‖b - E.toBase 1 z‖ < δ → ‖f a - f b - scDeriv U f z (a - b)‖ ≤ ε * ‖a - b‖ := by
  set L := R.plusDeriv z
  have hη : 0 < ε / (2 * ‖L‖ + 1) := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_strict_levelOne hU hf hzU hη
  obtain ⟨δ₂, hδ₂, h2⟩ := R.exists_strict_plusLift hR (R.retract_subset hz) (ε := 1 / 2) (by norm_num)
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousWithinAt_iff.1 (R.continuousOn_plusLift hR _ (R.retract_subset hz)) (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  rw [R.plusLift_toBase_of_mem_retract hz] at h3
  have ht : ∀ a ∈ R.retract, E.toBase 1 (R.plusLift a) = a := fun a ha => R.toBase_plusLift_of_mem_retract hR ha
  refine ⟨δ, hδ, fun a ha b hb haz hbz => ?_⟩
  have ha' := h3 (R.retract_subset ha.1) (by rwa [dist_eq_norm])
  have hb' := h3 (R.retract_subset hb.1) (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at ha' hb'
  have h4 := h1 (R.plusLift a) (by change E.toBase 1 _ ∈ U; rw [ht a ha.1]; exact ha.2) (R.plusLift b) (by change E.toBase 1 _ ∈ U; rw [ht b hb.1]; exact hb.2)
    (ha'.trans_le (min_le_left _ _)) (hb'.trans_le (min_le_left _ _))
  have h5 := h2 (R.plusLift a) (by change E.toBase 1 _ ∈ R.U; rw [ht a ha.1]; exact R.retract_subset ha.1) (R.plusLift b)
    (by change E.toBase 1 _ ∈ R.U; rw [ht b hb.1]; exact R.retract_subset hb.1) (ha'.trans_le (min_le_right _ _)) (hb'.trans_le (min_le_right _ _))
  rw [map_sub, ht a ha.1, ht b hb.1] at h4 h5
  have h6 : ‖R.plusLift a - R.plusLift b‖ ≤ 2 * ‖L‖ * ‖a - b‖ := by
    have h7 := norm_sub_norm_le (R.plusLift a - R.plusLift b) (L (a - b))
    have h8 := L.le_opNorm (a - b)
    linarith
  refine h4.trans ?_
  calc ε / (2 * ‖L‖ + 1) * ‖R.plusLift a - R.plusLift b‖ ≤ ε / (2 * ‖L‖ + 1) * (2 * ‖L‖ * ‖a - b‖) := by gcongr
    _ = ε * ‖a - b‖ * (2 * ‖L‖ / (2 * ‖L‖ + 1)) := by ring
    _ ≤ ε * ‖a - b‖ * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = ε * ‖a - b‖ := mul_one _

end Strict

/-! ## 2. Strict differentiability along a submanifold -/

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {N : Set X} {n : ℕ}

variable (P) in
/-- **`F` is strictly differentiable along `N` at `y` with the tangent map `T`**, read in each chart around `y`. -/
def StrictAlong (N : Set X) (F : X → G) (T : P.TangentSpace → G) (y : X) : Prop :=
  ∀ (φ : MChart X) (hφ : P.IsChart φ), y ∈ φ.source → ∃ D : φ.model.E 0 →L[ℝ] G, (∀ α, P.levelVal 1 (P.tangentProj α) = y → T α = D (chartVec hφ α)) ∧
    ∀ ε > 0, ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ a ∈ N ∩ V, ∀ b ∈ N ∩ V, ‖F a - F b - D (φ a - φ b)‖ ≤ ε * ‖φ a - φ b‖

theorem StrictAlong.mono {F : X → G} {T : P.TangentSpace → G} {y : X} (h : StrictAlong P N F T y) {N' : Set X} (hN : N' ⊆ N) : StrictAlong P N' F T y :=
  fun φ hφ hy => by
    obtain ⟨D, h1, h2⟩ := h φ hφ hy
    refine ⟨D, h1, fun ε hε => ?_⟩
    obtain ⟨V, h3, h4, h5⟩ := h2 ε hε
    exact ⟨V, h3, h4, fun a ha b hb => h5 a ⟨hN ha.1, ha.2⟩ b ⟨hN hb.1, hb.2⟩⟩

/-- A pair of maps. -/
theorem StrictAlong.prodMk {F : X → G} {F' : X → G'} {T : P.TangentSpace → G} {T' : P.TangentSpace → G'} {y : X} (h : StrictAlong P N F T y)
    (h' : StrictAlong P N F' T' y) : StrictAlong P N (fun a => (F a, F' a)) (fun α => (T α, T' α)) y := fun φ hφ hy => by
  obtain ⟨D, h1, h2⟩ := h φ hφ hy
  obtain ⟨D', h1', h2'⟩ := h' φ hφ hy
  refine ⟨D.prod D', fun α hα => Prod.ext (h1 α hα) (h1' α hα), fun ε hε => ?_⟩
  obtain ⟨V, h3, h4, h5⟩ := h2 ε hε
  obtain ⟨V', h3', h4', h5'⟩ := h2' ε hε
  exact ⟨V ∩ V', h3.inter h3', ⟨h4, h4'⟩, fun a ha b hb => max_le (h5 a ⟨ha.1, ha.2.1⟩ b ⟨hb.1, hb.2.1⟩) (h5' a ⟨ha.1, ha.2.2⟩ b ⟨hb.1, hb.2.2⟩)⟩

/-- The tangent map of an sc-smooth map, read in charts. -/
theorem chartVec_tangentMapOn_read {f : X → Y} {U : Set X} (hf : P.IsScSmoothOn Q f U) {φ : MChart X} (hφ : P.IsChart φ) {ψ : MChart Y} (hψ : Q.IsChart ψ)
    {R : ScRetraction φ.model.E φ.model.C} (hR : R.retract = φ '' TangentPre.fdomOn U φ f ψ) {α : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) ∈ TangentPre.fdomOn U φ f ψ) :
    chartVec hψ (tangentMapOn hf α) = scDeriv R.U ((ψ ∘ f ∘ φ.symm) ∘ R) (levelLift φ 1 (P.levelVal 1 (P.tangentProj α))) (chartVec hφ α) := by
  have hVo : IsOpen (TangentPre.fdomOn U φ f ψ) := TangentPre.isOpen_fdomOn hf φ ψ
  have hVφ : TangentPre.fdomOn U φ f ψ ⊆ φ.source := TangentPre.fdomOn_subset _ _ _ _
  have hαφ : α ∈ tangentChartSet φ := hVφ hα
  have hfst := tangentChartMap_fst hφ hαφ
  have hov : tangentChartMap hφ α ∈ retractTangent φ.model.E φ.model.C (φ '' TangentPre.fdomOn U φ f ψ) := by
    refine (TangentPre.mem_retractTangent_image_iff hVφ hVo ?_).2 (tangentChartMap_mem hφ hαφ)
    rw [hfst, P.toBase_levelLift hφ (hVφ hα) (P.tangentProj α).2]; exact ⟨_, hα, rfl⟩
  change (tangentChartMap hψ (tangentMapOn hf α)).2 = scDeriv _ _ _ (tangentChartMap hφ α).2
  rw [tangentChartMap_tangentMapOn hf hφ hψ hα, retractTangentMap_apply (hf.smooth φ ψ hφ hψ _ hVo (fun _ h => h.1) (fun _ h => h.2)) R hR hov, hfst]

/-- **An sc-smooth map, read in a chart of the target, is strictly differentiable along a submanifold.** -/
theorem strictAlong_of_isScSmoothOn (hN : P.IsSmoothSubmanifold N) {f : X → Y} {U : Set X} (hf : P.IsScSmoothOn Q f U) {y : X} (hy : y ∈ N) (hyU : y ∈ U)
    {ψ : MChart Y} (hψ : Q.IsChart ψ) (hfy : f y ∈ ψ.source) : StrictAlong P N (ψ ∘ f) (fun α => chartVec hψ (tangentMapOn hf α)) y := by
  intro φ hφ hyφ
  set V := TangentPre.fdomOn U φ f ψ with hV
  have hVo : IsOpen V := TangentPre.isOpen_fdomOn hf φ ψ
  have hVφ : V ⊆ φ.source := TangentPre.fdomOn_subset _ _ _ _
  have hyV : y ∈ V := ⟨⟨hyU, hyφ⟩, hfy⟩
  have hsm : IsScSmoothRetractMap φ.model.E φ.model.C (φ '' V) ψ.model.E ψ.model.C ψ.model.O (ψ ∘ f ∘ φ.symm) :=
    hf.smooth φ ψ hφ hψ _ hVo (fun _ h => h.1) (fun _ h => h.2)
  obtain ⟨R, hR⟩ := φ.isScRetract_image hVφ hVo
  set d := hN.data hy
  have hyd : y ∈ d.V := hN.mem_data_V hy
  obtain ⟨t, ht, htp⟩ := exists_plusRetraction hφ d hy hyd
  obtain ⟨hz, hyt, -⟩ := chartTangent_eq_range hφ d ht hy hyd hyφ
  have hRV : ∀ a ∈ V, φ a ∈ R.retract := fun a ha => hR ▸ mem_image_of_mem φ ha
  have hread : ∀ a ∈ V, ((ψ ∘ f ∘ φ.symm) ∘ R) (φ a) = ψ (f a) := fun a ha => by
    change ψ (f (φ.symm (R (φ a)))) = _
    rw [R.apply_eq_self_of_mem_retract (hRV a ha), φ.symm_apply_apply (hVφ ha)]
  refine ⟨scDeriv R.U ((ψ ∘ f ∘ φ.symm) ∘ R) (levelLift φ 1 y), fun α hα => ?_, fun ε hε => ?_⟩
  · subst hα; exact chartVec_tangentMapOn_read hf hφ hψ hR hyV
  · obtain ⟨δ, hδ, h1⟩ := exists_strict_on_retract htp R.isScDomain (hsm.comp_isScSmooth R hR).isSc1 (z := levelLift φ 1 y) (by rw [hz]; exact hyt)
      (by rw [hz]; exact R.retract_subset (hRV y hyV)) hε
    rw [hz] at h1
    refine ⟨(φ.source ∩ φ ⁻¹' Metric.ball (φ y) δ) ∩ (V ∩ d.toSubData.shrink φ), ?_, ?_, ?_⟩
    · exact (φ.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source Metric.isOpen_ball).inter (hVo.inter (d.toSubData.isOpen_shrink φ))
    · exact ⟨⟨hyφ, Metric.mem_ball_self hδ⟩, hyV, d.toSubData.mem_shrink φ hy hyd hyφ⟩
    · intro a ha b hb
      have h2 : ∀ a ∈ N ∩ ((φ.source ∩ φ ⁻¹' Metric.ball (φ y) δ) ∩ (V ∩ d.toSubData.shrink φ)), φ a ∈ t.retract ∩ R.U ∧ ‖φ a - φ y‖ < δ := fun a ha =>
        ⟨⟨by rw [ht]; exact ⟨a, ⟨ha.2.2.2, ha.1⟩, rfl⟩, R.retract_subset (hRV a ha.2.2.1)⟩, by simpa [dist_eq_norm] using ha.2.1.2⟩
      have h3 := h1 _ (h2 a ha).1 _ (h2 b hb).1 (h2 a ha).2 (h2 b hb).2
      rwa [hread a ha.2.2.1, hread b hb.2.2.1] at h3

/-- A chart is strictly differentiable along a submanifold. -/
theorem strictAlong_chart (hN : P.IsSmoothSubmanifold N) {y : X} (hy : y ∈ N) {ψ : MChart X} (hψ : P.IsChart ψ) (hyψ : y ∈ ψ.source) :
    StrictAlong P N ψ (chartVec hψ) y := by
  intro φ hφ hyφ
  have hid : P.IsScSmoothOn P id univ := isScSmoothMap_id
  obtain ⟨D, h1, h2⟩ := strictAlong_of_isScSmoothOn hN hid hy (mem_univ y) hψ hyψ φ hφ hyφ
  exact ⟨D, fun α hα => (congrArg (chartVec hψ) (tangentMapOn_id hid (show α ∈ P.tangentPreimage univ from mem_univ _))).symm.trans (h1 α hα), h2⟩

variable (P) in
/-- **The tangent map `T` is continuous along `N` at `y`**: on vector fields along `N` which are continuous in a chart. -/
def ContAlong (N : Set X) (T : P.TangentSpace → G) (y : X) : Prop :=
  ∀ (φ : MChart X) (hφ : P.IsChart φ), y ∈ φ.source → ∀ e : X → P.TangentSpace, (∀ᶠ a in 𝓝[N] y, P.levelVal 1 (P.tangentProj (e a)) = a) →
    ContinuousWithinAt (fun a => chartVec hφ (e a)) N y → ContinuousWithinAt (fun a => T (e a)) N y

omit [NormedSpace ℝ G] in
theorem ContAlong.inter_isOpen {T : P.TangentSpace → G} {y : X} (h : ContAlong P N T y) {V : Set X} (hV : IsOpen V) (hyV : y ∈ V) : ContAlong P (N ∩ V) T y := by
  have hn : 𝓝[N ∩ V] y = 𝓝[N] y := nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV))
  unfold ContAlong ContinuousWithinAt
  rw [hn]; exact h

omit [NormedSpace ℝ G] [NormedSpace ℝ G'] in
theorem ContAlong.prodMk {T : P.TangentSpace → G} {T' : P.TangentSpace → G'} {y : X} (h : ContAlong P N T y) (h' : ContAlong P N T' y) :
    ContAlong P N (fun α => (T α, T' α)) y := fun φ hφ hy e he hc => (h φ hφ hy e he hc).prodMk (h' φ hφ hy e he hc)

theorem contAlong_of_isScSmoothOn (hN : P.IsSmoothSubmanifold N) {f : X → Y} {U : Set X} (hf : P.IsScSmoothOn Q f U) {y : X} (hy : y ∈ N) (hyU : y ∈ U)
    {ψ : MChart Y} (hψ : Q.IsChart ψ) (hfy : f y ∈ ψ.source) : ContAlong P N (fun α => chartVec hψ (tangentMapOn hf α)) y := by
  intro φ hφ hyφ e he hc
  have hVo : IsOpen (TangentPre.fdomOn U φ f ψ) := TangentPre.isOpen_fdomOn hf φ ψ
  have hVφ : TangentPre.fdomOn U φ f ψ ⊆ φ.source := TangentPre.fdomOn_subset _ _ _ _
  have hyV : y ∈ TangentPre.fdomOn U φ f ψ := ⟨⟨hyU, hyφ⟩, hfy⟩
  obtain ⟨R, hR⟩ := φ.isScRetract_image hVφ hVo
  have hsc := ((hf.smooth φ ψ hφ hψ _ hVo (fun _ h => h.1) (fun _ h => h.2)).comp_isScSmooth R hR).isSc1.isSc1With_scDeriv
  set d := hN.data hy
  have hyd : y ∈ d.V := hN.mem_data_V hy
  have hyS := d.toSubData.mem_shrink φ hy hyd hyφ
  obtain ⟨t, ht, htp⟩ := exists_plusRetraction hφ d hy hyd
  have hmem : ∀ a ∈ N, a ∈ d.toSubData.shrink φ → levelLift φ 1 a = t.plusLift (φ a) ∧ φ a ∈ t.retract := fun a ha haS =>
    ⟨levelLift_eq_plusLift hφ d ht ha (d.toSubData.shrink_subset_V φ haS) (d.toSubData.shrink_subset_source φ haS), by rw [ht]; exact ⟨a, ⟨haS, ha⟩, rfl⟩⟩
  have hnear : ∀ᶠ a in 𝓝[N] y, a ∈ N ∧ a ∈ TangentPre.fdomOn U φ f ψ ∧ a ∈ d.toSubData.shrink φ ∧ P.levelVal 1 (P.tangentProj (e a)) = a := by
    filter_upwards [he, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hVo.inter (d.toSubData.isOpen_shrink φ)).mem_nhds ⟨hyV, hyS⟩)] with a h0 h1 h2 using ⟨h1, h2.1, h2.2, h0⟩
  have hlift : Tendsto (levelLift φ 1) (𝓝[N] y) (𝓝 (levelLift φ 1 y)) := by
    have h1 := ScRetraction.continuousOn_plusLift htp _ (t.retract_subset (hmem y hy hyS).2)
    rw [ContinuousWithinAt, ← (hmem y hy hyS).1] at h1
    have h2 : Tendsto φ (𝓝[N] y) (𝓝[t.U] (φ y)) := tendsto_nhdsWithin_iff.2 ⟨((φ.continuousOn_toFun y hyφ).continuousAt (φ.isOpen_source.mem_nhds hyφ)).continuousWithinAt,
      hnear.mono fun a ha => t.retract_subset (hmem a ha.1 ha.2.2.1).2⟩
    exact (h1.comp h2).congr' (hnear.mono fun a ha => (hmem a ha.1 ha.2.2.1).1.symm)
  have hU1 : ∀ a ∈ TangentPre.fdomOn U φ f ψ, a ∈ P.levelSet 1 → levelLift φ 1 a ∈ φ.model.E.lvlSet R.U 1 := fun a ha h1 => by
    rw [ScBanach.mem_lvlSet, P.toBase_levelLift hφ (hVφ ha) h1]; exact R.retract_subset (hR ▸ mem_image_of_mem φ ha)
  have hey : P.levelVal 1 (P.tangentProj (e y)) = y := he.self_of_nhdsWithin hy
  have hN1 : ∀ a, P.levelVal 1 (P.tangentProj (e a)) = a → a ∈ P.levelSet 1 := fun a ha => ha ▸ (P.tangentProj (e a)).2
  have hD : ContinuousOn (fun p : φ.model.E 1 × φ.model.E 0 => scDeriv R.U ((ψ ∘ f ∘ φ.symm) ∘ R) p.1 p.2) (φ.model.E.lvlSet R.U 1 ×ˢ univ) :=
    (hsc.continuousOn_levelDeriv 0).congr fun p _ => by change _ = levelDeriv _ 0 p.1 p.2; rw [levelDeriv_zero]
  have h3 : Tendsto (fun a => (levelLift φ 1 a, chartVec hφ (e a))) (𝓝[N] y) (𝓝[φ.model.E.lvlSet R.U 1 ×ˢ univ] (levelLift φ 1 y, chartVec hφ (e y))) :=
    tendsto_nhdsWithin_iff.2 ⟨hlift.prodMk_nhds hc, hnear.mono fun a ha => ⟨hU1 a ha.2.1 (hN1 a ha.2.2.2), mem_univ _⟩⟩
  have hread : ∀ a, P.levelVal 1 (P.tangentProj (e a)) = a → a ∈ TangentPre.fdomOn U φ f ψ → scDeriv R.U ((ψ ∘ f ∘ φ.symm) ∘ R) (levelLift φ 1 a) (chartVec hφ (e a)) = chartVec hψ (tangentMapOn hf (e a)) :=
    fun a ha haV => by rw [chartVec_tangentMapOn_read hf hφ hψ hR (α := e a) (by rw [ha]; exact haV), ha]
  have h4 := (hD _ ⟨hU1 y hyV (hN1 y hey), mem_univ _⟩).tendsto.comp h3
  change Tendsto _ _ (𝓝 (chartVec hψ (tangentMapOn hf (e y))))
  rw [← hread y hey hyV]
  exact h4.congr' (hnear.mono fun a ha => hread a ha.2.2.2 ha.2.1)

theorem contAlong_chart (hN : P.IsSmoothSubmanifold N) {y : X} (hy : y ∈ N) {ψ : MChart X} (hψ : P.IsChart ψ) (hyψ : y ∈ ψ.source) : ContAlong P N (chartVec hψ) y :=
  fun φ hφ hyφ e he hc => (contAlong_of_isScSmoothOn hN (isScSmoothMap_id : P.IsScSmoothOn P id univ) hy (mem_univ y) hψ hyψ φ hφ hyφ e he hc).congr
    (fun a _ => (congrArg (chartVec hψ) (tangentMapOn_id _ (show e a ∈ P.tangentPreimage univ from mem_univ _))).symm)
    (congrArg (chartVec hψ) (tangentMapOn_id _ (show e y ∈ P.tangentPreimage univ from mem_univ _))).symm

/-- **Chords of a submanifold are approximated by its tangent space.** -/
theorem exists_chord (hN : P.IsSmoothSubmanifold N) {y : X} (hy : y ∈ N) {φ : MChart X} (hφ : P.IsChart φ) (hyφ : y ∈ φ.source) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ a ∈ N ∩ V, ∀ b ∈ N ∩ V, ∃ w ∈ P.chartTangent hφ N y, ‖φ a - φ b - w‖ ≤ ε * ‖φ a - φ b‖ := by
  set d := hN.data hy
  have hyd : y ∈ d.V := hN.mem_data_V hy
  obtain ⟨t, ht, htp⟩ := exists_plusRetraction hφ d hy hyd
  obtain ⟨hz, hyt, hT⟩ := chartTangent_eq_range hφ d ht hy hyd hyφ
  obtain ⟨δ, hδ, h1⟩ := t.exists_approx htp (z := levelLift φ 1 y) (by rw [hz]; exact hyt) hε
  rw [hz] at h1
  refine ⟨(φ.source ∩ φ ⁻¹' Metric.ball (φ y) δ) ∩ d.toSubData.shrink φ, ?_, ?_, fun a ha b hb => ⟨scDeriv t.U t (levelLift φ 1 y) (φ a - φ b), ?_, ?_⟩⟩
  · exact (φ.continuousOn_toFun.isOpen_inter_preimage φ.isOpen_source Metric.isOpen_ball).inter (d.toSubData.isOpen_shrink φ)
  · exact ⟨⟨hyφ, Metric.mem_ball_self hδ⟩, d.toSubData.mem_shrink φ hy hyd hyφ⟩
  · rw [hT]; exact mem_range_self _
  · refine h1 _ (by rw [ht]; exact ⟨a, ⟨ha.2.2, ha.1⟩, rfl⟩) _ (by rw [ht]; exact ⟨b, ⟨hb.2.2, hb.1⟩, rfl⟩) ?_ ?_
    · simpa [dist_eq_norm] using ha.2.1.2
    · simpa [dist_eq_norm] using hb.2.1.2

/-! ## 3. The image is embedded -/

/-- **A map with injective tangent map is injective on `N` near `y`, with a Lipschitz inverse.** -/
theorem exists_antilipschitz (c : P.GraphChart n N) (hN : P.IsSmoothSubmanifold N) {y : X} (hy : y ∈ N) {F : X → G} {T : P.TangentSpace → G} (hF : StrictAlong P N F T y)
    (hinj : InjOn T (P.submanifoldTangent N y)) : ∃ V, IsOpen V ∧ y ∈ V ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ N ∩ V, ∀ b ∈ N ∩ V, ‖c.φ a - c.φ b‖ ≤ K * ‖F a - F b‖ := by
  obtain ⟨D, hD, hs⟩ := hF c.φ c.isChart (c.subset_source hy)
  have hDL : Function.Injective (D.comp (c.L y)) := by
    intro v w hvw
    have h1 : ∀ v, ∃ α ∈ P.submanifoldTangent N y, chartVec c.isChart α = c.L y v ∧ T α = D (c.L y v) := fun v => by
      have h2 : c.L y v ∈ P.chartTangent c.isChart N y := c.range_L y hy ▸ mem_range_self v
      obtain ⟨α, hα, hv⟩ := h2
      exact ⟨α, hα, hv, by rw [hD α hα.1]; exact congrArg D hv⟩
    obtain ⟨α, hα, h2, h3⟩ := h1 v
    obtain ⟨β, hβ, h4, h5⟩ := h1 w
    have h6 : α = β := hinj hα hβ (h3.trans (hvw.trans h5.symm))
    exact c.L_injective hy (h2.symm.trans (h6 ▸ h4))
  obtain ⟨k, -, hk⟩ := LinearMap.exists_antilipschitzWith (D.comp (c.L y) : Par n →ₗ[ℝ] G) (LinearMap.ker_eq_bot.2 hDL)
  have hk' : ∀ v, ‖v‖ ≤ k * ‖D (c.L y v)‖ := fun v => by simpa [dist_eq_norm] using hk.le_mul_dist v 0
  set M := ‖c.L y‖ * k
  have hM : 0 ≤ M := by positivity
  set ε := 1 / (2 * (M * (1 + ‖D‖) + 1))
  have hε : 0 < ε := by positivity
  have hε' : ε * (M * (1 + ‖D‖) + 1) = 1 / 2 := by simp only [ε]; field_simp
  obtain ⟨V, hV, hyV, h1⟩ := hs ε hε
  obtain ⟨V', hV', hyV', h2⟩ := exists_chord hN hy c.isChart (c.subset_source hy) hε
  refine ⟨V ∩ V', hV.inter hV', ⟨hyV, hyV'⟩, 2 * M, by positivity, fun a ha b hb => ?_⟩
  have h3 := h1 a ⟨ha.1, ha.2.1⟩ b ⟨hb.1, hb.2.1⟩
  obtain ⟨w, hw, h4⟩ := h2 a ⟨ha.1, ha.2.2⟩ b ⟨hb.1, hb.2.2⟩
  rw [← c.range_L y hy] at hw
  obtain ⟨v, rfl⟩ := hw
  set x := c.φ a - c.φ b
  have h5 : ‖c.L y v‖ ≤ M * ‖D (c.L y v)‖ := ((c.L y).le_opNorm v).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hk' v) (norm_nonneg _))
  have h6 : ‖D (c.L y v)‖ ≤ ‖F a - F b‖ + ε * ‖x‖ + ‖D‖ * (ε * ‖x‖) := by
    have h7 : D (c.L y v) = (F a - F b) - (F a - F b - D x) - D (x - c.L y v) := by rw [map_sub D x (c.L y v)]; abel
    rw [h7]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by gcongr)) ((D.le_opNorm _).trans (by gcongr)))
  have h8 : ‖x‖ ≤ ‖c.L y v‖ + ε * ‖x‖ := by
    have h9 := norm_sub_norm_le x (c.L y v)
    linarith
  have h9 : ‖x‖ ≤ M * ‖F a - F b‖ + ε * (M * (1 + ‖D‖) + 1) * ‖x‖ := by
    have h10 := h5.trans (mul_le_mul_of_nonneg_left h6 hM)
    nlinarith
  rw [hε'] at h9
  linarith

/-- An injective linear map on `ℝⁿ` has a continuous left inverse. -/
theorem exists_clm_leftInverse (D : Par n →L[ℝ] G) (hD : Function.Injective D) : ∃ p : G →L[ℝ] Par n, p.comp D = ContinuousLinearMap.id ℝ (Par n) := by
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.range (D : Par n →ₗ[ℝ] G))
  let e := LinearEquiv.ofInjective (D : Par n →ₗ[ℝ] G) hD
  refine ⟨(LinearMap.toContinuousLinearMap (e.symm : _ →ₗ[ℝ] Par n)).comp π, ContinuousLinearMap.ext fun v => ?_⟩
  change e.symm (π (D v)) = v
  rw [show π (D v) = e v from hπ (e v), e.symm_apply_apply]

/-- The inverse of an injective map with a Lipschitz inverse is differentiable where the derivative is injective. -/
theorem differentiableWithinAt_inv {φ : Par n → G} {s : Set (Par n)} {u : Par n} (hu : u ∈ s) {D : Par n →L[ℝ] G} (hD : HasFDerivWithinAt φ D s u) (hDi : Function.Injective D)
    {inv : G → Par n} (hinv : ∀ v ∈ s, inv (φ v) = v) {K : ℝ} (hK : 0 ≤ K) (h : ∀ v ∈ s, ‖v - u‖ ≤ K * ‖φ v - φ u‖) : DifferentiableWithinAt ℝ inv (φ '' s) (φ u) := by
  obtain ⟨p, hp⟩ := exists_clm_leftInverse D hDi
  refine ⟨p, ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hD
  have hη : 0 < ε / ((‖p‖ + 1) * (K + 1)) := by positivity
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hD hη)
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ / (K + 1), by positivity, ?_⟩
  rintro _ ⟨hx, v, hv, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hx
  have h2 := h v hv
  have h3 : ‖v - u‖ < δ := by nlinarith [norm_nonneg (φ v - φ u)]
  have h4 : ‖φ v - φ u - D (v - u)‖ ≤ ε / ((‖p‖ + 1) * (K + 1)) * ‖v - u‖ := h1 ⟨by rwa [Metric.mem_ball, dist_eq_norm], hv⟩
  change ‖inv (φ v) - inv (φ u) - p (φ v - φ u)‖ ≤ ε * ‖φ v - φ u‖
  rw [hinv v hv, hinv u hu]
  have h5 : v - u - p (φ v - φ u) = -p (φ v - φ u - D (v - u)) := by
    have h6 : p (D (v - u)) = v - u := congrArg (fun L : Par n →L[ℝ] Par n => L (v - u)) hp
    rw [map_sub p (φ v - φ u) (D (v - u)), h6]; abel
  rw [h5, norm_neg]
  calc ‖p (φ v - φ u - D (v - u))‖ ≤ ‖p‖ * (ε / ((‖p‖ + 1) * (K + 1)) * (K * ‖φ v - φ u‖)) := (p.le_opNorm _).trans (by gcongr; exact h4.trans (by gcongr))
    _ = ε * ‖φ v - φ u‖ * ((‖p‖ / (‖p‖ + 1)) * (K / (K + 1))) := by field_simp
    _ ≤ ε * ‖φ v - φ u‖ * (1 * 1) := by
        gcongr
        · rw [div_le_one (by positivity)]; linarith
        · rw [div_le_one (by positivity)]; linarith
    _ = ε * ‖φ v - φ u‖ := by ring

/-! ## 4. The image as a sheet -/

variable {F : X → G} {T : P.TangentSpace → G}

/-- **The conditions for the image sheet**: `N` has dimension `n` and lies in one graph chart, `F` is strictly differentiable along `N` with the
tangent map `T`, which is injective on the tangent spaces of `N`, and `F` has a Lipschitz inverse on `N`. By `exists_isSheetMap` the last condition
holds near each point. -/
structure IsSheetMap (c : P.GraphChart n N) (F : X → G) (T : P.TangentSpace → G) : Prop where
  dim : P.IsSubmanifoldOfDim N n
  strict : ∀ a ∈ N, StrictAlong P N F T a
  inj : ∀ a ∈ N, InjOn T (P.submanifoldTangent N a)
  anti : ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ N, ∀ b ∈ N, ‖c.φ a - c.φ b‖ ≤ K * ‖F a - F b‖

/-- The conditions hold for the smaller piece `N ∩ W`. -/
theorem IsSheetMap.restrict {c : P.GraphChart n N} (h : IsSheetMap c F T) {W : Set X} (hW : IsOpen W) : IsSheetMap (c.restrict hW) F T where
  dim := h.dim.inter_isOpen hW
  strict a ha := (h.strict a ha.1).mono inter_subset_left
  inj a ha := by rw [submanifoldTangent_inter_isOpen hW ha.2]; exact h.inj a ha.1
  anti := by
    obtain ⟨K, hK, h1⟩ := h.anti
    exact ⟨K, hK, fun a ha b hb => h1 a ha.1 b hb.1⟩

/-- **If `T` is injective on `T_yN`, it is injective on `T_aN` for all `a ∈ N` near `y`.** -/
theorem eventually_injOn_submanifoldTangent (c : P.GraphChart n N) {y : X} (hy : y ∈ N) (hF : ∀ a ∈ N, StrictAlong P N F T a) (hT : ContAlong P N T y) (hinj : InjOn T (P.submanifoldTangent N y)) :
    ∀ᶠ a in 𝓝[N] y, InjOn T (P.submanifoldTangent N a) := by
  classical
  have h0 : ∀ a ∈ N, ∀ i, P.levelVal 1 (P.tangentProj (c.tvec a i)) = a := fun a ha i => levelVal_tangentProj_of_mem (c.tvec_mem ha i)
  have hv : ∀ a ∈ N, ∀ α ∈ P.submanifoldTangent N a, ∃ v : Par n, chartVec c.isChart α = c.L a v ∧ T α = ∑ i, v i • T (c.tvec a i) := by
    intro a ha α hα
    have h1 : chartVec c.isChart α ∈ range (c.L a) := by rw [c.range_L a ha]; exact ⟨α, hα, rfl⟩
    obtain ⟨v, hv⟩ := h1
    obtain ⟨D, hD, -⟩ := hF a ha c.φ c.isChart (c.subset_source ha)
    refine ⟨v, hv.symm, ?_⟩
    rw [hD α hα.1, ← hv, c.L_apply ha, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hD _ (h0 a ha i)]
  have hli : LinearIndependent ℝ fun i => T (c.tvec y i) := by
    obtain ⟨D, hD, -⟩ := hF y hy c.φ c.isChart (c.subset_source hy)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let v : Par n := WithLp.toLp 2 g
    have h1 : ∀ w : Par n, ∃ α ∈ P.submanifoldTangent N y, chartVec c.isChart α = c.L y w := fun w => by
      have h2 : c.L y w ∈ P.chartTangent c.isChart N y := c.range_L y hy ▸ mem_range_self w
      exact h2
    obtain ⟨α, hα, h2⟩ := h1 v
    obtain ⟨β, hβ, h3⟩ := h1 0
    have h4 : T α = T β := by
      rw [hD α hα.1, hD β hβ.1, h2, h3, map_zero, map_zero, c.L_apply hy, map_sum, ← hg]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hD _ (h0 y hy i)]
    have h5 : v = 0 := c.L_injective hy (by rw [← h2, ← h3, hinj hα hβ h4])
    exact fun i => congrArg (fun w : Par n => w i) h5
  have hc : Tendsto (fun a i => T (c.tvec a i)) (𝓝[N] y) (𝓝 fun i => T (c.tvec y i)) := tendsto_pi_nhds.2 fun i => by
    refine hT c.φ c.isChart (c.subset_source hy) (fun a => c.tvec a i) (eventually_nhdsWithin_of_forall fun a ha => h0 a ha i) ?_
    have h2 : ContinuousWithinAt (fun a => c.L a (GraphChart.bvec i)) N y := (c.continuousOn_L y hy).clm_apply continuousWithinAt_const
    exact h2.congr (fun a ha => c.chartVec_tvec ha i) (c.chartVec_tvec hy i)
  filter_upwards [hc hli.eventually, self_mem_nhdsWithin] with a ha haN α hα β hβ hab
  obtain ⟨v, hv1, hv2⟩ := hv a haN α hα
  obtain ⟨w, hw1, hw2⟩ := hv a haN β hβ
  have h1 : ∀ i, v i - w i = 0 := Fintype.linearIndependent_iff.1 ha _ (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hv2, ← hw2, hab, sub_self])
  have h2 : v = w := by ext i; exact sub_eq_zero.1 (h1 i)
  exact chartVec_injOn c.isChart (c.subset_source haN) hα.1 hβ.1 (by rw [hv1, hw1, h2])

/-- **Near each point a map which is strictly differentiable along `N`, with injective tangent map, gives an image sheet.** -/
theorem exists_isSheetMap (hN : P.IsSubmanifoldOfDim N n) {y : X} (hy : y ∈ N) {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) (hF : ∀ a ∈ N ∩ U, StrictAlong P N F T a)
    (hT : ContAlong P N T y) (hinj : InjOn T (P.submanifoldTangent N y)) : ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∃ c : P.GraphChart n (N ∩ V), IsSheetMap c F T := by
  obtain ⟨V₀, hV₀, hyV₀, ⟨c₀⟩⟩ := exists_graphChart hN hy
  have hV := hV₀.inter hU
  have he₀ : N ∩ (V₀ ∩ U) = N ∩ V₀ ∩ U := (inter_assoc _ _ _).symm
  obtain ⟨c⟩ : Nonempty (P.GraphChart n (N ∩ (V₀ ∩ U))) := he₀ ▸ ⟨c₀.restrict hU⟩
  have hyV : y ∈ V₀ ∩ U := ⟨hyV₀, hyU⟩
  have hNV := hN.inter_isOpen hV
  have hF' : ∀ a ∈ N ∩ (V₀ ∩ U), StrictAlong P (N ∩ (V₀ ∩ U)) F T a := fun a ha => (hF a ⟨ha.1, ha.2.2⟩).mono inter_subset_left
  have hi : InjOn T (P.submanifoldTangent (N ∩ (V₀ ∩ U)) y) := by rwa [submanifoldTangent_inter_isOpen hV hyV]
  obtain ⟨W, hW, hyW, K, hK, h1⟩ := exists_antilipschitz c hNV.1 ⟨hy, hyV⟩ (hF' y ⟨hy, hyV⟩) hi
  obtain ⟨W', hW', hyW', h2⟩ := mem_nhdsWithin.1 (eventually_injOn_submanifoldTangent c ⟨hy, hyV⟩ hF' (hT.inter_isOpen hV hyV) hi)
  have hWW := hW.inter hW'
  have he : N ∩ (V₀ ∩ U ∩ (W ∩ W')) = N ∩ (V₀ ∩ U) ∩ (W ∩ W') := (inter_assoc _ _ _).symm
  refine ⟨V₀ ∩ U ∩ (W ∩ W'), hV.inter hWW, ⟨hyV, hyW, hyW'⟩, fun z hz => hz.1.2, ?_⟩
  rw [he]
  refine ⟨c.restrict hWW, hNV.inter_isOpen hWW, fun a ha => (hF' a ha.1).mono inter_subset_left, fun a ha => ?_, K, hK, fun a ha b hb =>
    h1 a ⟨ha.1, ha.2.1⟩ b ⟨hb.1, hb.2.1⟩⟩
  rw [submanifoldTangent_inter_isOpen hWW ha.2]
  exact h2 ⟨ha.2.2, ha.1⟩

namespace IsSheetMap

variable {c : P.GraphChart n N} (h : IsSheetMap c F T)
include h

theorem injOn : InjOn F N := fun a ha b hb hab => by
  obtain ⟨K, -, h1⟩ := h.anti
  have h2 := h1 a ha b hb
  rw [hab, sub_self, norm_zero, mul_zero] at h2
  have h3 : c.φ a = c.φ b := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [← c.φ.symm_apply_apply (c.subset_source ha), h3, c.φ.symm_apply_apply (c.subset_source hb)]

/-- The derivative of `F` in the chart of `c`. -/
def D (a : X) (ha : a ∈ N) : c.φ.model.E 0 →L[ℝ] G := (h.strict a ha c.φ c.isChart (c.subset_source ha)).choose

theorem T_eq {a : X} (ha : a ∈ N) (α : P.TangentSpace) (hα : P.levelVal 1 (P.tangentProj α) = a) : T α = h.D a ha (chartVec c.isChart α) :=
  (h.strict a ha c.φ c.isChart (c.subset_source ha)).choose_spec.1 α hα

theorem hasFDerivWithinAt {a : X} (ha : a ∈ N) : HasFDerivWithinAt (fun u => F (c.q u)) ((h.D a ha).comp (c.L a)) c.dom (c.coord a) := by
  have h1 := c.hasFDerivWithinAt a ha
  have h2 : (fun u => F (c.q u) - F (c.q (c.coord a)) - h.D a ha (c.φ (c.q u) - c.φ (c.q (c.coord a)))) =o[𝓝[c.dom] (c.coord a)] fun u => u - c.coord a := by
    refine Asymptotics.IsLittleO.trans_isBigO (g := fun u => c.φ (c.q u) - c.φ (c.q (c.coord a))) ?_ h1.isBigO_sub
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨V, hV, haV, h3⟩ := (h.strict a ha c.φ c.isChart (c.subset_source ha)).choose_spec.2 ε hε
    have h4 := c.continuousOn_q _ (c.coord_mem_dom ha)
    rw [ContinuousWithinAt, c.q_coord' ha] at h4
    filter_upwards [h4 (hV.mem_nhds haV), self_mem_nhdsWithin] with u hu hud
    rw [c.q_coord' ha]
    exact h3 _ ⟨c.q_mem hud, hu⟩ _ ⟨ha, haV⟩
  rw [hasFDerivWithinAt_iff_isLittleO]
  have h5 := (h.D a ha).isBigO_comp (fun u => c.φ (c.q u) - c.φ (c.q (c.coord a)) - c.L a (u - c.coord a)) (𝓝[c.dom] (c.coord a)) |>.trans_isLittleO h1.isLittleO
  refine (h2.add h5).congr_left fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem injective_deriv {a : X} (ha : a ∈ N) : Function.Injective ((h.D a ha).comp (c.L a)) := by
  intro v w hvw
  have h1 : ∀ v, ∃ α ∈ P.submanifoldTangent N a, chartVec c.isChart α = c.L a v ∧ T α = h.D a ha (c.L a v) := fun v => by
    have h2 : c.L a v ∈ P.chartTangent c.isChart N a := c.range_L a ha ▸ mem_range_self v
    obtain ⟨α, hα, hv⟩ := h2
    exact ⟨α, hα, hv, by rw [h.T_eq ha α hα.1]; exact congrArg (h.D a ha) hv⟩
  obtain ⟨α, hα, h2, h3⟩ := h1 v
  obtain ⟨β, hβ, h4, h5⟩ := h1 w
  have h6 : α = β := h.inj a ha hα hβ (h3.trans (hvw.trans h5.symm))
  exact c.L_injective ha (h2.symm.trans (h6 ▸ h4))

open Classical in
theorem inv_eq {u : Par n} (hu : u ∈ c.dom) : (if hy : F (c.q u) ∈ F '' N then c.coord hy.choose else 0) = u := by
  have h1 : F (c.q u) ∈ F '' N := mem_image_of_mem F (c.q_mem hu)
  rw [dif_pos h1, h.injOn h1.choose_spec.1 (c.q_mem hu) h1.choose_spec.2, c.coord_q hu]

open Classical in
/-- **The image `F(N)` as a sheet** in `G`, with the parameters of the graph chart `c` of `N` and the orientation given by the oriented tangent spaces `g`. -/
def imageSheet (g : X → OrTangent P) : Sheet G n where
  dom := c.dom
  φ u := F (c.q u)
  dφ u := if hu : c.q u ∈ N then (h.D _ hu).comp (c.L (c.q u)) else 0
  inv y := if hy : y ∈ F '' N then c.coord hy.choose else 0
  sgn u := c.frameSgn g (c.q u)
  measurableSet_dom := c.measurableSet_dom
  hasFDerivWithinAt := by
    rintro _ ⟨a, ha, rfl⟩
    have h1 : c.q (c.coord a) ∈ N := by rwa [c.q_coord' ha]
    rw [dif_pos h1]
    have h2 := h.hasFDerivWithinAt h1
    rwa [c.coord_q (c.coord_mem_dom ha)] at h2
  inv_φ u hu := h.inv_eq hu
  differentiable_inv := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨K, hK, h1⟩ := h.anti
    refine differentiableWithinAt_inv (c.coord_mem_dom ha) (h.hasFDerivWithinAt ha) (h.injective_deriv ha) (fun u hu => ?_) (K := ‖c.p‖ * K) (by positivity) fun u hu => ?_
    · exact h.inv_eq hu
    · have h2 : u - c.coord a = c.p (c.φ (c.q u) - c.φ a) := by rw [map_sub]; exact congrArg (· - c.coord a) (c.coord_q hu).symm
      rw [h2, c.q_coord' ha, mul_assoc]
      exact (c.p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h1 _ (c.q_mem hu) _ ha) (norm_nonneg _))
  sgn_eq u _ := by unfold GraphChart.frameSgn; split_ifs <;> simp

variable (g : X → OrTangent P)

theorem φ_imageSheet {a : X} (ha : a ∈ N) : (h.imageSheet g).φ (c.coord a) = F a := congrArg F (c.q_coord' ha)

theorem sgn_imageSheet {a : X} (ha : a ∈ N) : (h.imageSheet g).sgn (c.coord a) = c.frameSgn g a := congrArg (c.frameSgn g) (c.q_coord' ha)

theorem dφ_imageSheet {a : X} (ha : a ∈ N) : (h.imageSheet g).dφ (c.coord a) = (h.D a ha).comp (c.L a) := by
  have h1 : ∀ b (hb : b ∈ N), b = a → (h.D b hb).comp (c.L b) = (h.D a ha).comp (c.L a) := by rintro b hb rfl; rfl
  have h2 : c.q (c.coord a) ∈ N := by rwa [c.q_coord' ha]
  exact (dif_pos h2).trans (h1 _ h2 (c.q_coord' ha))

theorem carrier_imageSheet : (h.imageSheet g).carrier = F '' N := by
  change (fun u => F (c.q u)) '' (c.coord '' N) = _
  rw [image_image]
  exact image_congr fun a ha => congrArg F (c.q_coord' ha)

/-- The frame of the image sheet is the image of the frame of the graph chart. -/
theorem frame_imageSheet {a : X} (ha : a ∈ N) : (h.imageSheet g).frame (c.coord a) = fun i => T (c.tvec a i) := by
  funext i
  rw [h.T_eq ha _ (levelVal_tangentProj_of_mem (c.tvec_mem ha i)), c.chartVec_tvec ha i]
  unfold Sheet.frame
  rw [h.dφ_imageSheet g ha]
  have h1 : parBasis n i = GraphChart.bvec i := by ext j; simp [parBasis, GraphChart.bvec, PiLp.single_apply]
  rw [h1]; rfl

theorem par_imageSheet {A : Set X} : (h.imageSheet g).par (F '' (A ∩ N)) = c.coord '' (A ∩ N) := by
  ext u
  constructor
  · rintro ⟨hu, b, hb, hbu⟩
    have h1 : b = c.q u := h.injOn hb.2 (c.q_mem hu) hbu
    exact ⟨b, hb, by rw [h1, c.coord_q hu]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨c.coord_mem_dom ha.2, a, ha, (h.φ_imageSheet g ha.2).symm⟩

/-- **The positive frames of the image sheet are the images of the positive frames of `N`**, in all dimensions `n ≥ 0`. -/
theorem posFrames_imageSheet (o : P.SubmanifoldOrientation N n) {a : X} (ha : a ∈ N) :
    (h.imageSheet o.tangent).posFrames (F a) = (fun v i => T (v i)) '' o.frames a := by
  classical
  have haφ := c.subset_source ha
  have hb : ∀ i, parBasis n i = GraphChart.bvec i := fun i => by ext j; simp [parBasis, GraphChart.bvec, PiLp.single_apply]
  -- the comparison for a frame with chart vectors `L_a (A eᵢ)`
  have key : ∀ (A : Par n →L[ℝ] Par n) (β : Fin n → P.TangentSpace), (∀ i, β i ∈ P.submanifoldTangent N a) → (∀ i, chartVec c.isChart (β i) = c.L a (A (parBasis n i))) →
      LinearIndependent ℝ (fun i => chartVec c.isChart (β i)) → (β ∈ o.frames a ↔ 0 < c.frameSgn o.tangent a * A.det) := by
    intro A β hβ hv hli
    have h1 := IsOrientedAt.frames_iff_frames_iff_det_pos h.dim ha (o.isOrientedAt a ha) c.isChart haφ (c.tvec_mem ha) hβ (c.linearIndependent_chartVec_tvec ha) hli
      (Matrix.of fun i j => A (GraphChart.bvec j) i) fun j => by rw [hv j, c.L_apply ha, hb j]; rfl
    rw [GraphChart.det_matrix_bvec] at h1
    have h2 : A.det ≠ 0 := by
      intro h0
      have h3 : LinearIndependent ℝ fun i => A (parBasis n i) := by
        refine LinearIndependent.of_comp (c.L a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] c.φ.model.E 0) ?_
        have h3 : (fun i => chartVec c.isChart (β i)) = fun i => c.L a (A (parBasis n i)) := funext hv
        rw [h3] at hli; exact hli
      have h4 := (Module.Basis.isUnit_det (parBasis n) (Basis.mk h3 (h3.span_eq_top_of_card_eq_finrank' (by simp)).ge)).ne_zero
      rw [Basis.coe_mk] at h4
      refine h4 ?_
      have h5 := (parBasis n).det_comp (A : Par n →ₗ[ℝ] Par n) (parBasis n)
      rw [(parBasis n).det_self, mul_one] at h5
      exact h5.trans h0
    rw [c.frameSgn_tangent]
    by_cases h3 : c.tvec a ∈ o.frames a
    · rw [if_pos h3, one_mul, ← h1]; exact ⟨fun h => iff_of_true (by assumption) (by assumption), fun h => by tauto⟩
    · rw [if_neg h3, neg_one_mul, neg_pos]
      constructor
      · intro h4; exact lt_of_le_of_ne (not_lt.1 fun h5 => h3 (by have := h1.2 h5; tauto)) h2
      · intro h4; by_contra h5; exact absurd (h1.1 (by tauto)) (not_lt.2 h4.le)
  ext w
  constructor
  · rintro ⟨u, hu, hua, A, hA, rfl⟩
    obtain ⟨b, hb', rfl⟩ := (show u ∈ c.coord '' N from hu)
    obtain rfl : b = a := h.injOn hb' ha ((h.φ_imageSheet _ hb').symm.trans hua)
    rw [h.sgn_imageSheet _ ha] at hA
    have h1 : ∀ i, ∃ α ∈ P.submanifoldTangent N b, chartVec c.isChart α = c.L b (A (parBasis n i)) := fun i => by
      have h2 : c.L b (A (parBasis n i)) ∈ P.chartTangent c.isChart N b := c.range_L b ha ▸ mem_range_self _
      exact h2
    choose β hβ hv using h1
    have hd : A.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hA; exact lt_irrefl _ hA
    have hli : LinearIndependent ℝ (fun i => chartVec c.isChart (β i)) := by
      have h2 : Function.Injective ((c.L b).comp A) := (c.L_injective ha).comp (A.toContinuousLinearEquivOfDetNeZero hd).injective
      have h3 := (parBasis n).linearIndependent.map' (((c.L b).comp A : Par n →L[ℝ] c.φ.model.E 0) : Par n →ₗ[ℝ] c.φ.model.E 0) (LinearMap.ker_eq_bot.2 h2)
      exact (funext hv : (fun i => chartVec c.isChart (β i)) = _) ▸ h3
    refine ⟨β, (key A β hβ hv hli).2 hA, ?_⟩
    funext i
    change T (β i) = (h.imageSheet o.tangent).dφ (c.coord b) (A (parBasis n i))
    rw [h.dφ_imageSheet _ ha, h.T_eq ha _ (hβ i).1, hv i]; rfl
  · rintro ⟨β, hβ, rfl⟩
    have hβT : ∀ i, β i ∈ P.submanifoldTangent N a := (o.isOrientedAt a ha).mem_carrier hβ
    let A : Par n →L[ℝ] Par n := LinearMap.toContinuousLinearMap ((parBasis n).constr ℝ fun i => c.p (chartVec c.isChart (β i)))
    have hAv : ∀ i, A (parBasis n i) = c.p (chartVec c.isChart (β i)) := fun i => (parBasis n).constr_basis ℝ _ i
    have hv : ∀ i, chartVec c.isChart (β i) = c.L a (A (parBasis n i)) := fun i => by
      rw [hAv]; exact (c.L_p_of_mem ha (show chartVec c.isChart (β i) ∈ _ from ⟨β i, hβT i, rfl⟩)).symm
    have hli : LinearIndependent ℝ (fun i => chartVec c.isChart (β i)) := by
      obtain ⟨M, hM, -, -, ω, hω⟩ := (o.isOrientedAt a ha).isChartOrientation c.isChart haφ
      have h1 : β ∈ chartFrames c.isChart (P.submanifoldTangent N a) M ω := hω ▸ hβ
      obtain ⟨-, b, hb1, -⟩ := h1
      have h2 := b.linearIndependent.map' M.subtype M.ker_subtype
      exact (funext hb1 : (fun i => ((b i : M) : c.φ.model.E 0)) = _) ▸ h2
    refine ⟨c.coord a, c.coord_mem_dom ha, h.φ_imageSheet _ ha, A, ?_, ?_⟩
    · rw [h.sgn_imageSheet _ ha]; exact (key A β hβT hv hli).1 hβ
    · funext i
      change T (β i) = _
      rw [h.dφ_imageSheet _ ha, h.T_eq ha _ (hβT i).1, hv i]; rfl

/-- **The integral over the image sheet**, read in the parameters of the graph chart of `N`. -/
theorem integ_imageSheet (η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ) (A : Set X) :
    (h.imageSheet g).integ η (F '' (A ∩ N)) = ∫ u in c.coord '' (A ∩ N), c.frameSgn g (c.q u) * η (F (c.q u)) fun i => T (c.tvec (c.q u) i) := by
  unfold Sheet.integ
  rw [h.par_imageSheet]
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (image_mono inter_subset_right : c.coord '' (A ∩ N) ⊆ c.dom) ?_)
  refine (ae_restrict_iff' c.measurableSet_dom).2 (.of_forall fun u hu => ?_)
  obtain ⟨a, ha, rfl⟩ := hu
  change (h.imageSheet g).sgn (c.coord a) * η ((h.imageSheet g).φ (c.coord a)) ((h.imageSheet g).frame (c.coord a)) = _
  rw [h.sgn_imageSheet g ha, h.φ_imageSheet g ha, h.frame_imageSheet g ha]
  change _ = c.frameSgn g (c.q (c.coord a)) * η (F (c.q (c.coord a))) fun i => T (c.tvec (c.q (c.coord a)) i)
  rw [c.q_coord' ha]

end IsSheetMap

end SFT
