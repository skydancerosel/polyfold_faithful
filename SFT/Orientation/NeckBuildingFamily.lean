import SFT.Orientation.NeckBuildingSurf
import SFT.Building.SmoothPointLevels
import SFT.Building.FilledFredholmPlus
import SFT.Building.IndexGlueC1
import SFT.Orientation.NeckFill
import SFT.Orientation.NeckFitDeck
import SFT.Orientation.FillShift
import SFT.Perturbation.ProductPositionPiece
import SFT.Perturbation.SameShapeClass
import SFT.Building.IndexGlueNear
import SFT.Orientation.BuildingIface

/-!
# The glued maps of a chart as a family with necks

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.4 and §4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `v₀` be the sections of the centre of a chart. For small `r > 0` and `a > 0` the point `P(r, a, v₀)`, with the structure `j` of the centre, is a point of the chart, and its building is given by the retraction of the glued map of `(r, a, v₀)`.

* `cenX`, `cenP`: the points `(r, a, v₀)`; `retr_cen`: their images under the retraction of the chart.
* `MapOn`: a surface glued from the pieces of the centre with ends and a map.
* **`exists_gluedMaps`**: these buildings form a family `GluedMaps`, and the lengths of all necks tend to `∞` for `(r, a) → 0`.
* **`exists_fitted`**: there are frames at all pairs which are fitted to the loops and to the twists.
* **`exists_necks_chart`**: so for small `(r, a)` the glued surfaces are surfaces with necks, and the coefficients on the necks are small. `exists_necks_ellipsoid`: an example with an interface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue
open GWMemoir.Neck (glLength glTwist IsCutoff expProfile)

noncomputable section

namespace SFT.Orientation

open EndSystem EndBundle EndSystem.EndBundle.Frame BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} (X : ChartData δ)

/-- The gluing parameters `(r, a)`. -/
abbrev GlPar : Type := (Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)

/-- All parameters are positive; the parameters at the nodes are real. -/
def GlPar.Pos {X : ChartData δ} (w : GlPar X) : Prop := (∀ m, 0 < w.1 m) ∧ ∀ e, 0 < (w.2 e).re ∧ (w.2 e).im = 0

/-- The point `(r, a, v₀)`. -/
def cenX (w : GlPar X) : (GSp δ X.hB X.N) 0 := (w.1, w.2, X.v₀)

/-- The point `((r, a, v₀), 0)`. -/
def cenP (w : GlPar X) : X.Sp 0 := (cenX X w, 0)

/-- **The retraction of the chart at `(r, a, v₀)`** is `P(r, a, v₀)`. -/
theorem retr_cen (w : GlPar X) : X.retr.toFun (cenP X w) = (tgt X.hβ X.𝓕.𝔅 X.R X.hB (cenX X w), 0) := by
  change X.𝓕.mRet X.hβ X.R X.hB X.K (X.𝓕.sRet (L := X.L) X.hB X.A X.lam (cenP X w)) = _
  have h0 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A (cenP X w).1.2.2 = X.lam := rfl
  rw [X.𝓕.sRet_eq X.lam h0]
  refine Prod.ext ?_ rfl
  change kapG X.L X.hB X.K (tgt X.hβ X.𝓕.𝔅 X.R X.hB (cenX X w)) = _
  rw [(kap_tgt (hβ := X.hβ) X.anchorsOff (x := cenX X w) X.center_dom).2]
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl X.center_kap))

theorem continuous_cenP : Continuous (cenP X) := (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk continuous_const

/-- For small parameters `≥ 0` the point `(r, a, v₀)` lies in the domain of the retraction. -/
theorem eventually_cenP : ∀ᶠ w : GlPar X in 𝓝 0, (∀ m, 0 ≤ w.1 m) → cenP X w ∈ X.retr.U := by
  obtain ⟨O, hO, h⟩ := X.retr.relOpen.relOpen
  have h0 : cenP X 0 ∈ X.retr.U := X.retr.retract_subset X.center_mem
  have h1 : cenP X 0 ∈ O := by rw [h] at h0; exact h0.1
  filter_upwards [(continuous_cenP X).continuousAt.preimage_mem_nhds (hO.mem_nhds h1)] with w hw hw'
  rw [h]; exact ⟨hw, hw'⟩

variable {X}

/-- The structure of the pieces at the points `P(r, a, v₀)` is that of the centre. -/
theorem str_cen {p : X.Sp 0} (hp : p ∈ X.O) (h0 : p.2 = 0) : (fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO p c).1.2) = fun c => (X.Y c).j := funext fun c => by
  have h3 : (X.𝓕.parO p c).1.2 = 0 := (congrArg Prod.snd (optO_val _ ((goodAt hp).param c))).trans (congrFun h0 c)
  rw [h3]; exact (X.𝓕.S.G c).𝔡.j_zero

variable (X) in
theorem agrees_cen : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j := by
  have := X.𝓕.agrees_parO X.center
  have h2 := str_cen X.center_mem rfl
  intro c
  have h3 := this c
  rwa [show (X.𝓕.S.G c).𝔡.j (X.𝓕.parO X.center c).1.2 = (X.Y c).j from congrFun h2 c] at h3

/-! ## 2. The surface of a point of the chart -/

variable (X) in
/-- Parameters and structures for a glued surface. -/
abbrev GlueData : Type := {p : MultiPar X.Y × (∀ c, AlmostComplexStructure E2 (X.Y c).S) // ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (p.2 c)}

variable (X) in
/-- **A surface glued from the pieces of the centre, with weights and a map.** -/
abbrev MapOn : Type := Σ p : GlueData X, EndSystem (MultiDisks.glued X.𝓕.𝔅.𝒟 p.1.1 p.2) × ((MultiDisks.glued X.𝓕.𝔅.𝒟 p.1.1 p.2).S → ℝ) × ((MultiDisks.glued X.𝓕.𝔅.𝒟 p.1.1 p.2).S → Q)

/-- The surface of the building of a point of the chart. -/
def chartMap {p : X.Sp 0} (hp : p ∈ X.O) : MapOn X := ⟨⟨(gluePar p.1, _), X.𝓕.agrees_parO p⟩, (glued p hp).ends δ, (glued p hp).data.a, (glued p hp).data.u⟩

/-- The surface of a member of a family. -/
def GluedMaps.mapOn {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} {κ : Type} (𝒢 : GluedMaps hk κ) (t : κ) : MapOn X := ⟨⟨(gluePar (𝒢.x t), _), hk⟩, 𝒢.W' t, 𝒢.a' t, 𝒢.u' t⟩

/-- The properties of the members of `GluedMaps`, for any structure on the pieces. -/
structure MapOn.Good (S : MapOn X) (x : (GSp δ X.hB X.N) 0) : Prop where
  pts : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 S.1.1.1, MultiDisks.proj X.𝓕.𝔅.𝒟 S.1.1.1 S.1.2 y ∈ S.2.1.pts ↔ y ∈ (endSystem δ X.hB).pts
  w : ∀ m, ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 S.1.1.1, S.2.1.w m (MultiDisks.proj X.𝓕.𝔅.𝒟 S.1.1.1 S.1.2 y) = (endSystem δ X.hB).w m y
  Γ : S.2.1.Γ = S.2.1.pts
  D : S.2.1.D = ∅
  smooth : S.2.1.IsSmoothCylMap J.Jtilde S.2.2.1 S.2.2.2
  map_a : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 S.1.1.1, y ∉ X.B.punct → S.2.2.1 (MultiDisks.proj X.𝓕.𝔅.𝒟 S.1.1.1 S.1.2 y) = (glueAt X.β X.𝓕.𝔅 X.L (agrees_cen X) x y).1
  map_u : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 S.1.1.1, y ∉ X.B.punct → X.L.emb (S.2.2.2 (MultiDisks.proj X.𝓕.𝔅.𝒟 S.1.1.1 S.1.2 y)) = X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L (agrees_cen X) x y).2

/-- If all pairs are glued, all nodal points have parameters `≠ 0`. -/
theorem at_ne_zero {x : (GSp δ X.hB X.N) 0} (hx : x ∈ glueDom X.hB) (h0 : ∀ j, pairGl x j ≠ 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ (NodedSurface.sigma X.Y).nodalPts) : (gluePar x).at' z ≠ 0 := by
  obtain ⟨z', hz'⟩ : ∃ z', s(z, z') ∈ (NodedSurface.sigma X.Y).nodes := by
    obtain ⟨c, y, rfl⟩ : ∃ (c : X.I) (y : nodalPts (X.Y c)), z = ⟨c, y.1⟩ := ⟨z.1, ⟨z.2, mem_nodalPts_sigma.1 hz⟩, rfl⟩
    exact ⟨⟨c, (partner y).1⟩, mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩⟩
  obtain ⟨j, b, h1, h2⟩ := exists_pair (hB := X.hB) hz'
  rw [gluePar_at_nodes hx hz', ← h1, ← h2, glPar_pair, Ne, gluingConst_eq_zero_iff]
  exact h0 j

/-- **The building at `P(x)`**, all pairs glued, with the structure of the centre. -/
theorem good_chartMap {p : X.Sp 0} (hp : p ∈ X.O) {x : (GSp δ X.hB X.N) 0} (hx : x ∈ tgtVal X.hβ X.𝓕.𝔅 X.R X.hB) (hpx : p.1 = tgt X.hβ X.𝓕.𝔅 X.R X.hB x) (h0 : ∀ j, pairGl x j ≠ 0) (hl : ∀ m, (glued p hp).IsLevel δ m) : (chartMap hp).Good x := by
  have ea : gluePar p.1 = gluePar x := by rw [hpx]; exact gluePar_tgt x
  have hxd : x ∈ glueDom X.hB := mem_glueDom_of_tauDom hx.1
  have hn : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).nodalPts = ∅ := eq_empty_of_forall_notMem fun ζ hζ => by
    obtain ⟨z, hz, h1, -⟩ := nodal_glued.1 hζ
    exact at_ne_zero hxd h0 hz (by rwa [ea] at h1)
  have hD : ((glued p hp).ends δ).D = ∅ := eq_empty_of_forall_notMem fun e he => by
    induction e with | _ z z' =>
    have : z ∈ (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).nodalPts := ⟨_, he.1, Sym2.mem_mk_left z z'⟩
    rw [hn] at this; exact this
  have hΓ : ((glued p hp).ends δ).Γ = ((glued p hp).ends δ).pts := by
    refine Subset.antisymm subset_union_left fun z hz => hz.elim id fun ⟨e, he, _⟩ => ?_
    rw [hD] at he; exact he.elim
  have hdn : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), y ∉ (NodedSurface.sigma X.Y).nodalPts := fun y hy hyn => by
    have hc := X.𝓕.𝔅.isHolChart (B := X.B) (z := y) (Or.inr hyn)
    refine (mem_dom_iff_chart (hB := X.hB)).1 hy y hyn (by rw [ea]; exact at_ne_zero hxd h0 hyn) 0 (by rw [norm_zero]; exact norm_nonneg _) ?_
    rw [← hc.1.2.1, (X.𝓕.𝔅.chart y).left_inv hc.1.1]
  have hval : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), y ∉ X.B.punct → glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 y = ((glueAt X.β X.𝓕.𝔅 X.L (agrees_cen X) x y).1, X.R.toFun (glueAt X.β X.𝓕.𝔅 X.L (agrees_cen X) x y).2) := fun y hy hyp => by
    have hy' : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x) := ea ▸ hy
    refine (congrArg (fun z => glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) z y) hpx).trans ((glueAt_tgt _ hx hy' hyp).trans ?_)
    rw [glueAt_congr_structure X.hβ (X.𝓕.agrees_parO p) (agrees_cen X) x hy']
  refine ⟨fun y hy => ?_, fun m y hy => ?_, hΓ, hD, Building.isSmoothCylMap hl, fun y hy hyp => ?_, fun y hy hyp => ?_⟩
  · change _ ∈ ((glued p hp).ends δ).pts ↔ _
    rw [← hΓ]
    refine (glueBuilding_mem_punct (mem_glueDom hp) hy).trans ⟨Or.inl, fun h => h.elim id fun ⟨e, he, hye⟩ => absurd ⟨e, he.1, hye⟩ (hdn y hy)⟩
  · exact congrArg (δ.δ m).δ (glueBuilding_orbit hy)
  · exact (congrArg Prod.fst (hval y hy hyp) :)
  · have h1 := hval y hy hyp
    have h2 : (glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 y).2 ∈ range X.L.emb := by
      rw [hpx]; exact glueAt_tgt_mem _ hx (ea ▸ hy) hyp
    exact (emb_glueQ (X.𝓕.agrees_parO p) h2).trans (congrArg Prod.snd h1)

/-! ## 3. The family -/

/-- A part of a family, or the family with other parameters. -/
def GluedMaps.sub {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} {κ κ' : Type} (𝒢 : GluedMaps hk κ) (φ : κ' → κ) : GluedMaps hk κ' :=
  ⟨fun t => 𝒢.x (φ t), fun _ => 𝒢.dom _, fun _ => 𝒢.centre _, fun _ => 𝒢.real _, fun _ => 𝒢.ne _, fun t => 𝒢.W' (φ t), fun _ => 𝒢.ends _, fun t => 𝒢.a' (φ t), fun t => 𝒢.u' (φ t), fun _ => 𝒢.smooth _, fun _ => 𝒢.map_a _, fun _ => 𝒢.map_u _⟩

variable (X) in
/-- The point `P(r, a, v₀)` of the chart. -/
theorem cen_mem {w : GlPar X} (hw : cenP X w ∈ X.retr.U) : X.retr.toFun (cenP X w) ∈ X.O ∧ cenX X w ∈ tgtVal X.hβ X.𝓕.𝔅 X.R X.hB := by
  refine ⟨⟨_, hw, rfl⟩, ?_⟩
  have h0 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A (cenP X w).1.2.2 = X.lam := rfl
  have h1 : X.𝓕.sRet (L := X.L) X.hB X.A X.lam (cenP X w) ∈ X.𝓕.mDom X.hβ X.R X.hB X.K X.U := hw
  rw [X.𝓕.sRet_eq X.lam h0] at h1
  exact h1.1.1.1.1

/-- All pairs are glued at positive parameters. -/
theorem pairGl_cen_ne {w : GlPar X} (hx : cenX X w ∈ glueDom X.hB) (hw : w.Pos) (j : Pr X.B) : pairGl (cenX X w) j ≠ 0 := by
  rcases j with z | e
  · exact (pairGl_iface_ne hx).2 (hw.1 _).ne'
  · intro h
    have h1 : w.2 e = 0 := h
    exact (hw.2 e).1.ne' (by rw [h1]; rfl)

variable (X) in
/-- The points `P(r, a, v₀)` are smooth, if the centre is. -/
theorem smooth_cen (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {w : GlPar X} (hw : cenP X w ∈ X.retr.U) : X.retr.toFun (cenP X w) ∈ X.Sp.smooth := by
  refine X.retr.isScSmooth.mem_smooth hw (X.Sp.mem_smooth_iff.2 fun m => ?_)
  obtain ⟨η, hη⟩ := (((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).mem_smooth_iff.1 (rest_smooth hB)) m
  let _ := X.hB.fintypeFree
  have h1 : (ZSp δ X.hB X.N).toBase m (ZSp.par X.v₀, η) = X.v₀ := by
    refine (ScBanach.prod_toBase _ _ m _).trans (Prod.ext ?_ hη)
    exact ScBanach.const_toBase _ m _
  exact ⟨((w.1, w.2, (ZSp.par X.v₀, η)), 0), by rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, h1, ScBanach.const_toBase, ScBanach.const_toBase, ScBanach.const_toBase]; rfl⟩

/-- **The lengths of the necks** tend to `∞` for `(r, a) → 0`. -/
theorem tendsto_length {ι : Type*} {l : Filter ι} {w : ι → GlPar X} (hw : Tendsto w l (𝓝 0)) (hp : ∀ i, (w i).Pos) (hx : ∀ i, cenX X (w i) ∈ glueDom X.hB) (j : Pr X.B) : Tendsto (fun i => glLength (pairGl (cenX X (w i)) j) / 2) l atTop := by
  refine Tendsto.atTop_div_const two_pos ?_
  have h1 := Prod.tendsto_iff _ _ |>.1 hw
  rcases j with z | e
  · have hT := perOf_pos (B := X.B) z.1.1
    have h2 : Tendsto (fun i => (w i).1 (ifaceIdx X.hB z)) l (𝓝 0) := (tendsto_pi_nhds.1 h1.1) _
    have h3 : Tendsto (fun i => expProfile ((w i).1 (ifaceIdx X.hB z))) l atTop := (tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero) : Tendsto expProfile (𝓝[>] 0) atTop).comp
      (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun i => (hp i).1 (ifaceIdx X.hB z)⟩)
    have h4 := (tendsto_atTop_add_const_right _ (((ZSp.par X.v₀).1 z).2.1 - ((ZSp.par X.v₀).1 z).1) h3).atTop_div_const hT
    refine h4.congr fun i => ?_
    have h6 := ((mem_glueDom_iff.1 (hx i)).2.2 z).resolve_left ((hp i).1 (ifaceIdx X.hB z)).ne'
    have h7 : (0 : ℝ) < Real.exp 4 - Real.exp 1 := sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))
    have h5 := mul_glLength_orbitGluing hT ((hp i).1 (ifaceIdx X.hB z)) (mem_rhoDomain_of_nonneg hT ((hp i).1 (ifaceIdx X.hB z)) ((mul_pos hT h7).trans h6).le) (ifPar X.hB z (cenX X (w i)).2.2).2.2.2
    rw [div_eq_iff hT.ne', mul_comm]
    exact h5.symm
  · exact tendsto_glLength_of (Eventually.of_forall fun i => pairGl_cen_ne (hx i) (hp i) (.inr e)) ((tendsto_pi_nhds.1 h1.2) e)

variable (X) in
/-- **The glued buildings of a chart form a family with necks.** For all small positive `(r, a)` the point `P(r, a, v₀)` lies in the chart; the member of the family is the surface of its building, with its weights and its map, and the lengths of all necks tend to `∞` for `(r, a) → 0`. -/
theorem exists_gluedMaps [CompactSpace Q] (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) : ∃ (U : Set (GlPar X)) (_ : U ∈ 𝓝 (0 : GlPar X)) (𝒢 : GluedMaps (agrees_cen X) {w // w ∈ U ∧ w.Pos}),
    (∀ w, 𝒢.x w = cenX X w.1) ∧ (∀ w, ∃ hp : X.retr.toFun (cenP X w.1) ∈ X.O, 𝒢.mapOn w = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) ∧
      (∀ j, Tendsto (fun w => glLength (pairGl (𝒢.x w) j) / 2) (comap Subtype.val (𝓝 0)) atTop) ∧ (comap (Subtype.val : {w // w ∈ U ∧ w.Pos} → GlPar X) (𝓝 0)).NeBot := by
  set U : Set (GlPar X) := {w | (∀ m, 0 ≤ w.1 m) → cenP X w ∈ X.retr.U}
  have hU : U ∈ 𝓝 (0 : GlPar X) := eventually_cenP X
  have hr : ∀ w : {w // w ∈ U ∧ w.Pos}, cenP X w.1 ∈ X.retr.U := fun w => w.2.1 fun m => (w.2.2.1 m).le
  have hd : ∀ w : {w // w ∈ U ∧ w.Pos}, cenX X w.1 ∈ glueDom X.hB := fun w => mem_glueDom_of_tauDom (cen_mem X (hr w)).2.1
  have key : ∀ w : {w // w ∈ U ∧ w.Pos}, ∃ S, (⟨⟨(gluePar (cenX X w.1), fun c => (X.Y c).j), agrees_cen X⟩, S⟩ : MapOn X) = chartMap (cen_mem X (hr w)).1 := fun w => by
    have e : (chartMap (cen_mem X (hr w)).1).1 = ⟨(gluePar (cenX X w.1), fun c => (X.Y c).j), agrees_cen X⟩ := Subtype.ext (Prod.ext (by
      change gluePar (X.retr.toFun (cenP X w.1)).1 = _
      rw [retr_cen]; exact gluePar_tgt _) (str_cen (cen_mem X (hr w)).1 (by rw [retr_cen])))
    generalize chartMap (cen_mem X (hr w)).1 = M at e ⊢
    obtain ⟨q, S⟩ := M
    subst e
    exact ⟨S, rfl⟩
  choose S hS using key
  have hlv : ∀ (w : {w // w ∈ U ∧ w.Pos}) (m : ℕ), (glued _ (cen_mem X (hr w)).1).IsLevel δ m := fun w m => isLevel_glued _ (LinearMap.mem_range.1 ((Submodule.mem_iInf _).1 (smooth_cen X hB (hr w)) m))
  have hg : ∀ w : {w // w ∈ U ∧ w.Pos}, MapOn.Good (⟨⟨(gluePar (cenX X w.1), fun c => (X.Y c).j), agrees_cen X⟩, S w⟩ : MapOn X) (cenX X w.1) := fun w => by
    rw [hS]
    exact good_chartMap _ (cen_mem X (hr w)).2 (by rw [retr_cen]) (pairGl_cen_ne (hd w) w.2.2) (hlv w)
  refine ⟨U, hU, ⟨fun w => cenX X w.1, hd, fun _ => rfl, fun w e => ⟨(w.2.2.2 e).1.le, (w.2.2.2 e).2⟩, fun w => pairGl_cen_ne (hd w) w.2.2, fun w => (S w).1, fun w => ⟨?_, ?_, ?_, ?_⟩, fun w => (S w).2.1, fun w => (S w).2.2, fun w => (hg w).smooth, fun w => (hg w).map_a, fun w => (hg w).map_u⟩,
    fun _ => rfl, fun w => ⟨(cen_mem X (hr w)).1, hS w, hlv w⟩, fun j => tendsto_length tendsto_comap (fun w => w.2.2) hd j, ?_⟩
  · intro y hy
    exact ((hg w).pts y hy).trans (iff_of_eq (congrArg (y ∈ ·) (EndSystem.free_pts _).symm))
  · exact fun m y hy _ => (hg w).w m y hy
  · intro y hy
    change _ ∈ (S w).1.Γ ↔ y ∈ (endSystem δ X.hB).pts
    rw [(hg w).Γ]; exact (hg w).pts y hy
  · intro y _ z _
    rw [(hg w).D]; exact Iff.rfl
  · refine Filter.comap_neBot fun t ht => ?_
    have hc : Tendsto (fun ε : ℝ => ((fun _ => ε, fun _ => (ε : ℂ)) : GlPar X)) (𝓝[>] 0) (𝓝 0) := by
      refine ((Continuous.tendsto' ?_ 0 _ ?_).mono_left nhdsWithin_le_nhds)
      · exact (continuous_pi fun _ => continuous_id).prodMk (continuous_pi fun _ => Complex.continuous_ofReal)
      · exact Prod.ext rfl (funext fun _ => Complex.ofReal_zero)
    obtain ⟨ε, h1, h2⟩ := ((hc.eventually (inter_mem hU ht)).and self_mem_nhdsWithin).exists
    exact ⟨⟨_, h1.1, fun _ => h2, fun _ => ⟨by simpa using h2, Complex.ofReal_im _⟩⟩, h1.2⟩

/-! ## 4. Fitted frames, and the necks of a chart -/

section Fit

variable (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

variable (X) in
/-- **A choice of coordinates at the interface pairs**: a trivialization `ψ` along the loop of the chart, and a number `j` for the marker, for each pair. -/
structure Marking where
  ψ : IfacePair X.B → SpecialCoord J (stdCS (n - 1))
  loop : ∀ z, (ψ z).loop = X.L.γ z.1.1
  j : IfacePair X.B → ℤ

theorem Marking.isFor (μ : Marking X) {z : IfacePair X.B} {P : orbits H} (hP : X.B.orbit z.1.1 = some P) : (μ.ψ z).IsFor P.1 :=
  let ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP; ⟨γ, hγ, (μ.loop z).trans hγ'⟩

/-- They exist for every choice of the markers. -/
theorem exists_marking (j : IfacePair X.B → ℤ) : ∃ μ : Marking X, μ.j = j := by
  have key : ∀ z : IfacePair X.B, ∃ ψ : SpecialCoord J (stdCS (n - 1)), ψ.loop = X.L.γ z.1.1 := fun z => by
    obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
    obtain ⟨ψ, hψ⟩ := lemma_18_13_std (J := J) P.2 γ hγ
    exact ⟨ψ, hψ.trans hγ'.symm⟩
  choose ψ hψ using key
  exact ⟨⟨ψ, hψ, j⟩, rfl⟩

variable {𝒜 h} in
/-- **The frames with the coordinates `μ`**: at the pair `z` over the orbit `P` with the covering number `k` the rotations are `-(m + j)/k` and `(m + j)/k + ϑ`, and the loop and the limits are those of the trivialization `ψ` along `t ↦ γ(kt)`. -/
def IsMarked (μ : Marking X) (T : ∀ j, PairFrameAt 𝒜 h j) : Prop := ∀ z, ∀ (P : orbits H) (hP : X.B.orbit z.1.1 = some P),
  (T (.inl z)).ϑ₁ = -((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k) ∧ (T (.inl z)).ϑ₂ = (((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2 ∧
    (T (.inl z)).S = sumSmLoop (orbS P.2 (μ.isFor hP)) ∧ (T (.inl z)).G = (fun t => oG 𝒜 P.1 (μ.ψ z) (P.1.k * t)) ∧ (T (.inl z)).L = fun t => oL 𝒜 P.1 (μ.ψ z) (P.1.k * t)

/-- **Frames at all pairs which are fitted to the loops and to the twists**, for each choice `μ` of the coordinates at the interface pairs. -/
theorem exists_fitted (μ : Marking X) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) : ∃ T : ∀ j, PairFrameAt 𝒜 h j, (∀ j, IsFitted 𝒜 h (T j)) ∧ IsMarked μ T ∧ ∀ x : (GSp δ X.hB X.N) 0, x ∈ glueDom X.hB → x.2.2 = X.v₀ → (∀ e, 0 ≤ (x.2.1 e).re ∧ (x.2.1 e).im = 0) → (∀ j, pairGl x j ≠ 0) →
    ∀ j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl x j) + n := by
  have key : ∀ j, ∃ T : PairFrameAt 𝒜 h j, IsFitted 𝒜 h T ∧ (∀ z (e : j = .inl z), ∀ (P : orbits H) (hP : X.B.orbit z.1.1 = some P), T.ϑ₁ = -((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k) ∧ T.ϑ₂ = (((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2 ∧
      T.S = sumSmLoop (orbS P.2 (μ.isFor hP)) ∧ T.G = (fun t => oG 𝒜 P.1 (μ.ψ z) (P.1.k * t)) ∧ T.L = fun t => oL 𝒜 P.1 (μ.ψ z) (P.1.k * t)) ∧ ∀ x : (GSp δ X.hB X.N) 0, x ∈ glueDom X.hB → x.2.2 = X.v₀ → (∀ e, 0 ≤ (x.2.1 e).re ∧ (x.2.1 e).im = 0) → pairGl x j ≠ 0 → ∃ n : ℤ, T.ϑ₁ + T.ϑ₂ = glTwist (pairGl x j) + n := by
    rintro (z | e)
    · obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
      obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
      have hψ : (μ.ψ z).loop = γ.1 := (μ.loop z).trans hγ'
      have hF : (μ.ψ z).IsFor P.1 := μ.isFor hP
      obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := exists_pairFrame_fit_deck_asy 𝒜 h (μ.j z) hB z hP hγ' hψ hF
      obtain ⟨𝒪, ⟨h1, ex, eP, eψ⟩, -⟩ := exists_orbitData_fit_deck (μ.j z) hB z hP hγ' hψ
      have c := (𝒪.end_ ⟨z.1.1, (iface_punct z).1⟩).end_
      rw [h1, ex, eP, ← 𝒪.hψ, eψ] at c
      simp only [one_mul] at c
      refine ⟨T, ⟨⟨_, _, _, by rw [t1]; exact c, ?_⟩, fun k m => t6.1.1 k m, fun k m => t6.2.1 k m⟩, fun z' e' P' hP' => ?_, fun x hx hv _ h0 => ?_⟩
      · rw [t3, t4, t5]; exact loopFrame_orb 𝒜 P.2 hF
      · obtain rfl := Sum.inl.inj e'
        obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
        exact ⟨t1, t2, t3, t4, t5⟩
      · obtain ⟨m, hm⟩ := glTwist_iface hx z h0
        refine ⟨-m, ?_⟩
        rw [hm, t1, t2, hv]; push_cast; ring
    · obtain ⟨g, l, Fr⟩ := exists_constFrame 𝒜 (X.B.u (nodeL e))
      obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := exists_pairFrame_fit_node_asy 𝒜 h hB e Fr
      have c : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeL e) (rotChart 0 (X.𝓕.𝔅.chart (nodeL e))) 0 (X.B.a (nodeL e)) fun _ => X.B.u (nodeL e) :=
        BuildingData.IsBuilding.nodeEndAt_chart hB X.hB.finite_punct (isNode_nodeL e) (nodeL_notMem e) (isHolChart_rotChart (chart_hol _) 0)
      refine ⟨T, ⟨⟨_, _, _, by rw [t1]; exact c, by rw [t3, t4, t5]; exact Fr⟩, fun k m => t6.1.1 k m, fun k m => t6.2.1 k m⟩, fun z' e' => absurd e' Sum.inr_ne_inl, fun x _ _ h2 _ => ⟨0, ?_⟩⟩
      have h3 : Complex.arg (x.2.1 e) = 0 := Complex.arg_eq_zero_iff.2 (h2 e)
      change _ = -Complex.arg (x.2.1 e) / (2 * Real.pi) + _
      rw [t1, t2, h3]; simp
  choose T hT hj hT' using key
  exact ⟨T, hT, fun z P hP => hj _ z rfl P hP, fun x h1 h2 h3 h4 j => hT' j x h1 h2 h3 (h4 j)⟩

variable (X) in
/-- **The glued buildings near the centre of a chart are surfaces with necks**, one neck for each pair, and the coefficients on the necks tend to those of the orbit cylinders faster than the weights of each level, with all derivatives. -/
theorem exists_necks_chart (μ : Marking X) [CompactSpace Q] [Nonempty (NodedSurface.sigma X.Y).S] (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {M : ℕ} (e : Fin M ≃ Pr X.B) :
    ∃ (T : ∀ j, PairFrameAt 𝒜 h j) (_ : ∀ j, IsFitted 𝒜 h (T j)) (_ : IsMarked μ T) (κ : Type) (w : κ → GlPar X) (𝒢 : GluedMaps (agrees_cen X) κ), Injective w ∧ (∀ᶠ v in 𝓝 (0 : GlPar X), v.Pos → v ∈ range w) ∧ (comap w (𝓝 0)).NeBot ∧ (∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t) ∧ ∃ hp : X.retr.toFun (cenP X (w t)) ∈ X.O, 𝒢.mapOn t = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) ∧
      (∀ i, Tendsto (fun t => 𝒢.R e t i) (comap w (𝓝 0)) atTop) ∧ ∃ (al : ∀ t, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t)),
        (∀ t i (q : ℝ × ℝ), |q.1| < 6 → (N t).pt i q = 𝒢.pr t (nkPt (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) true i q)) ∧ (∀ t, (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y) ∧
        ∀ m k, SmallNecks (comap w (𝓝 0)) N (fun i => (T (e i)).S) (fun i => (endSystem δ X.hB).w m (pairPt (e i, false))) k := by
  obtain ⟨T, hT, hj, tw⟩ := exists_fitted 𝒜 h μ hB
  obtain ⟨U, hU, 𝒢, g1, g2, g3, g4⟩ := exists_gluedMaps X hB
  obtain ⟨s, hs, al, N, h1, h2, h3⟩ := exists_neckSurf_building 𝒢 e T hB hT (fun t => tw _ (𝒢.dom t) (𝒢.centre t) (𝒢.real t) (𝒢.ne t)) (fun i => g3 (e i))
  have hc : comap (fun t : s => t.1.1) (𝓝 (0 : GlPar X)) = comap Subtype.val (comap Subtype.val (𝓝 (0 : GlPar X))) := comap_comap.symm
  refine ⟨T, hT, hj, s, fun t => t.1.1, 𝒢.sub fun t : s => t.1, Subtype.val_injective.comp Subtype.val_injective, ?_, ?_, fun t => ⟨t.1.2.2, g1 _, g2 _⟩, fun i => ?_, al, N, h1, h2, fun m k => ?_⟩
  · obtain ⟨V, hV, hVs⟩ := hs
    filter_upwards [hU, hV] with v h4 h5 h6
    exact ⟨⟨⟨v, h4, h6⟩, hVs h5⟩, rfl⟩
  · rw [hc]; exact comap_coe_neBot_of_le_principal (le_principal_iff.2 hs)
  · rw [hc]; exact (g3 (e i)).comp tendsto_comap
  · rw [hc]; exact h3 m k

/-- The kernels at the pairs are complete. -/
instance completeSpace_ker (T : ∀ j, PairFrameAt 𝒜 h j) (j) : CompleteSpace (kerLoops (sumCS (stdCS (n - 1))) (T j).S.1) := FiniteDimensional.complete ℝ _

end Fit

/-- **An example**: over the ellipsoid `S³` with an irrational parameter there is a chart at a building of height two with an interface pair, of all classes. So `exists_necks_chart` can be applied; there are fitted frames, and a family of glued maps with a nonempty set of parameters. -/
theorem exists_necks_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (d : WeightSequence (ellCJ hb)) (X : ChartData d) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem d X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u), X.B.top = 1 ∧ Nonempty (IfacePair X.B) ∧ Nonempty (NodedSurface.sigma X.Y).S ∧
    (∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ) ∧ (∃ T : ∀ j, PairFrameAt 𝒜 h j, ∀ j, IsFitted 𝒜 h (T j)) ∧ ∃ κ : Type, Nonempty κ ∧ Nonempty (GluedMaps (agrees_cen X) κ) := by
  obtain ⟨d, α, h1, hl, ⟨p⟩⟩ := exists_iface_ellipsoid hb hirr
  obtain ⟨X, -, ⟨f⟩, h2⟩ := Building.exists_chartData d α GWMemoir.Neck.isCutoff_stdCutoff
  have hB : ∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ := fun m => f.symm.isLevel_near (hl m)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient (ellCJ hb) (SFT.Filler.isProperEmbedding_emC X.L)
  obtain ⟨U, hU, 𝒢, -, -, -, g4⟩ := exists_gluedMaps X hB
  have hp := (f.symm.isIface_iff p.1.1 p.1.2).2 p.2.1
  have h : (endSystem d X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u := IsBuilding.isSmoothCylMap hB X.hB.finite_punct
  obtain ⟨μ, -⟩ := exists_marking (X := X) 0
  obtain ⟨T, hT, -⟩ := exists_fitted 𝒜 h μ hB
  exact ⟨d, X, 𝒜, h, h2.trans h1, ⟨⟨(_, _), hp⟩⟩, ⟨f.symm.φ.φ p.1.1⟩, hB, ⟨T, hT⟩, _, Filter.nonempty_of_neBot (comap (Subtype.val : {w // w ∈ U ∧ w.Pos} → GlPar X) (𝓝 0)), ⟨𝒢⟩⟩

end SFT.Orientation
