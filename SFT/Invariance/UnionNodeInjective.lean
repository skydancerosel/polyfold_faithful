import SFT.Orientation.UnionCoord
import SFT.Orientation.UnionVarInjective
import SFT.Orientation.VariationsFaceSigma

/-!
# A variation is determined by its restrictions to two parts, for buildings with nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3.

Let `F` be a system of compatible charts at a building with one floor and at parts of it (`UnionSetup`). The building and the parts can have nodes.

* `ChartData.derMap_injective`: a tangent vector of the space of maps is `0` if the derivatives of the values at all points off the punctures are `0`.
* `PreChart.Part.uOf_retr_res_of_zero`: the map of the part is the restriction of the map of the building, with a shift, if the gluing parameters at the nodes are `0`.
* `PreChart.Part.exists_dvarb_of_zero`: the derivative of the restriction to a part, in the directions with constant gluing parameters.
* **`UnionSetup.dg_eq_zero_of_restr`**: if two parts cover the building and have a common point, then a variation whose vectors at both parts are `0` has the vector `0` at the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)
open SFT.Perturbation (uOf)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The derivatives of the values -/

namespace ChartData

variable {X : ChartData δ}

/-- **The derivatives of the values determine the tangent vector.** At the punctures the limits give the constants, and then the values are those of the remaining part. -/
theorem derMap_injective [HasProperEmbedding E Q] {v₀ v : (ZSp δ X.hB X.N) 0} (h : ∀ y ∉ X.B.punct, derMap X.𝓕.𝔅 X.L v₀ y v = 0) : v = 0 := by
  have h1 : ∀ e, endConst (ZSp.par v) e = 0 := fun e => by
    have h2 := (tendsto_nhds_unique (X.tendsto_derMap_free v₀ v e) (tendsto_const_nhds.congr fun k => (h _ (X.endPts_notMem e k)).symm))
    have h3 : e.sgn * perOf X.B e.pt ≠ 0 := by
      exact mul_ne_zero (fun h5 => one_ne_zero (e.sgn_mul_self.symm.trans (by rw [h5, zero_mul]))) (perOf_pos _).ne'
    have h4 : (endConst (ZSp.par v) e).1 = 0 := congrArg Prod.fst h2
    refine Prod.ext h4 ?_
    exact (mul_eq_zero.1 ((smul_eq_zero.1 (congrArg Prod.snd h2)).resolve_right (X.reebN_ne_zero _))).resolve_right h3
  have h2 : ZSp.par v = 0 := (endConstEquiv fun z => X.hB.covOf_eq z).injective (funext fun e => (h1 e).trans (congrFun (map_zero (endConstEquiv fun z => X.hB.covOf_eq z)) e).symm)
  have h3 : ZSp.rest v = 0 := EndSystem.ev_injective (hℓ := Nat.le_succ 2) fun y => by
    rw [map_zero]
    by_cases hy : y ∈ X.B.punct
    · exact (EndSystem.ev_mem _).2.1 _ hy
    · have h4 := h y hy
      change (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest v) + (fderiv ℝ (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m y) (ZSp.par v₀)) (ZSp.par v) = 0 at h4
      rwa [h2, map_zero, add_zero] at h4
  exact Prod.ext h2 h3

variable (X) in
/-- The projection of the variations to those with constant gluing parameters at the nodes. -/
def dropA : ScOperator X.Var X.Var where
  lvl m := ((0 : (FloorNode X.B → ℂ) →L[ℝ] (FloorNode X.B → ℂ)).prodMap (ContinuousLinearMap.id ℝ ((ZSp δ X.hB X.N) m))).prodMap (ContinuousLinearMap.id ℝ X.𝓕.DefPar)
  incl_comm _ _ := rfl

variable (X) in
theorem dropA_apply (u : X.Var 0) : X.dropA 0 u = ((0, u.1.2), u.2) := rfl

variable (X) in
theorem var_dropA (u : X.Var 0) : (X.var (X.dropA 0 u)).1.2.1 = 0 := (add_zero _ : (0 : FloorNode X.B → ℂ) + 0 = 0)

end ChartData

/-! ## 2. One part -/

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

/-- **The map of the part**, if the gluing parameters at the nodes are `0`: the restriction of the map of the building, with a shift. -/
theorem uOf_retr_res_of_zero {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) (ha : p.1.2.1 = 0) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) {y : (NodedSurface.sigma Y').S} (hy : y ∉ C.punct) :
    uOf (X := 𝔮.D'.chart S') ((𝔮.D'.chart S').retr (𝔮.res p)) y = tShift ((𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res p) 0) (uOf (X := D.chart S) p (e y)) := by
  have hT := 𝔮.top
  have i1 : IsEmpty (IfacePair C) := isEmpty_ifacePair hC hT
  have i2 : IsEmpty (Fin C.top) := by rw [hT]; infer_instance
  have hx : p.1 ∈ glueDom hB := ChartData.mem_glueDom hp
  have hxd : (𝔮.res p).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hx
  have ha' : (𝔮.res p).1.2.1 = 0 := funext fun z => congrFun ha _
  have hoff : ∀ x : (GSp δ hC N) 0, x.2.1 = 0 → ∀ y, OffGlued 𝔮.D'.𝓕.𝔅 x y := fun x hx y j hj => by
    rcases j with z | z
    · exact i1.elim z
    · exact (hj (congrFun hx z)).elim
  have hdom : ∀ y, y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := fun y => ChartData.mem_dom_of_offGlued (X := 𝔮.D'.chart S') hxd (hoff _ ha' y)
  have hg : gluePar ((𝔮.D'.chart S').toLevel (𝔮.res p)).1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top rfl
  have hq := ChartData.mem_glueDom ((𝔮.D'.chart S').retr.apply_mem_retract hU)
  have e1 := (ChartData.glueAt_retr (X := 𝔮.D'.chart S') hU (𝔮.sat_toLevel_res hp) 𝔮.D'.agrees_zero (fun w hw hw' => by
    have h1 := 𝔮.glueAt_toLevel_res (S' := S') p (hdom w) hw'
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h1).mpr (𝔮.glueAt_res_mem hp hr (hdom w) hw')) (hg.symm ▸ hdom y) hy).trans (𝔮.glueAt_toLevel_res p (hdom y) hy)
  have e2 := ChartData.glueAt_eq_mapOf (X := 𝔮.D'.chart S') hq (fun m => (i2.false m).elim) 𝔮.D'.agrees_zero (hoff ((𝔮.D'.chart S').retr (𝔮.res p)).1 ha' y) hy
  have e3 := ChartData.glueAt_eq_mapOf (X := 𝔮.D'.chart S') hxd (fun m => (i2.false m).elim) 𝔮.D'.agrees_zero (hoff _ ha' y) hy
  exact e2.symm.trans (e1.trans (congrArg (tShift _) (e3.trans (𝔮.mapOf_res p hy))))

/-- The map of the part of a variation with constant gluing parameters. -/
theorem exists_uOf_varb_of_zero {u : (D.chart S).Var 0} (hu : u ∈ (D.chart S).varDom) (hu' : u ∈ 𝔮.varbDom S S') (ha : ((D.chart S).var u).1.2.1 = 0) :
    ∃ c : ℝ, ∀ y ∉ C.punct, uOf (X := 𝔮.D'.chart S') (𝔮.varb S S' u) y = uOf (X := D.chart S) ((D.chart S).var u) (e y) + (c, 0) :=
  ⟨_, fun _ hy => (𝔮.uOf_retr_res_of_zero S S' ((D.chart S).var_mem hu) ((D.chart S).var_r u) ha hu'.2 hy).trans (Prod.ext rfl (add_zero _).symm)⟩

/-- **The derivative of the restriction of the variations to a part**, for a direction `w` with constant gluing parameters: `(Dg' w)~ (y) = (Dg w)~ (e y) + (c, 0)` with one number `c` for all points `y`. -/
theorem exists_dvarb_of_zero {U : Set ((D.chart S).Var 0)} (hUo : IsOpen U) (h0 : (0 : (D.chart S).Var 0) ∈ U) (hU : U ⊆ (D.chart S).varDom) (hU' : U ⊆ 𝔮.varbDom S S') (hg : IsScSmooth (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var)
    (hg' : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S')) (w : (D.chart S).Var 0) (hw₀ : (D.chart S).dropA 0 w = w) :
    ∃ c : ℝ, ∀ y ∉ C.punct, derMap (𝔮.D'.chart S').𝓕.𝔅 (𝔮.D'.chart S').L (𝔮.D'.chart S').v₀ y (scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w).1.2.2 = derMap (D.chart S).𝓕.𝔅 (D.chart S).L (D.chart S).v₀ (e y) (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0 w).1.2.2 + (c, 0) := by
  let Pr := (D.chart S).dropA 0
  let A : (D.chart S).Var 0 →L[ℝ] (D.chart S).Sp 0 := scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0
  let Ab : (D.chart S).Var 0 →L[ℝ] (𝔮.D'.chart S').Sp 0 := scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0
  let p : (NodedSurface.sigma Y').S → (D.chart S).Var 0 → ℝ × RN N := fun y w => FaceSetup.velM (𝔮.D'.chart S') y (Ab w)
  let q : (NodedSurface.sigma Y').S → (D.chart S).Var 0 → ℝ × RN N := fun y w => FaceSetup.velM (D.chart S) (e y) (A w)
  have hp : ∀ y, Continuous (p y) := fun y => (FaceSetup.velM (𝔮.D'.chart S') y).continuous.comp Ab.continuous
  have hq : ∀ y, Continuous (q y) := fun y => (FaceSetup.velM (D.chart S) (e y)).continuous.comp A.continuous
  have hds : Dense ((D.chart S).Var.smooth : Set ((D.chart S).Var 0)) := (D.chart S).Var.dense_smooth 0
  have hPs : ∀ w ∈ (D.chart S).Var.smooth, Pr w ∈ (D.chart S).Var.smooth := fun w hw => ((D.chart S).dropA.isScSmooth (isScDomain_univ _)).mem_smooth (mem_univ _) hw
  -- the directions of level `∞`
  have hl : ∀ w ∈ (D.chart S).Var.smooth, HasDerivAt (fun t : ℝ => (D.chart S).var (t • w)) (A w) 0 := fun w hw => hasDerivAt_sc_line hUo h0 hg hw
  have hlb : ∀ w ∈ (D.chart S).Var.smooth, HasDerivAt (fun t : ℝ => 𝔮.varb S S' (t • w)) (Ab w) 0 := fun w hw => hasDerivAt_sc_line hUo h0 hg' hw
  have hUt : ∀ w : (D.chart S).Var 0, ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ U := fun w => by
    have h1 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
      simpa using h2.tendsto 0
    exact h1.eventually (hUo.mem_nhds h0)
  have hb0 : 𝔮.varb S S' 0 = (𝔮.D'.chart S').center := 𝔮.varb_zero S S'
  have ha : ∀ (w : (D.chart S).Var 0) (t : ℝ), ((D.chart S).var (t • Pr w)).1.2.1 = 0 := fun w t => (congrArg (fun u => ((D.chart S).var u).1.2.1) (map_smul Pr t w).symm).trans ((D.chart S).var_dropA (t • w))
  -- the difference of the maps along a line
  let gB : (D.chart S).Var 0 → (NodedSurface.sigma Y').S → ℝ → ℝ × RN N := fun w y t => uOf (X := 𝔮.D'.chart S') (𝔮.varb S S' (t • w)) y
  let gX : (D.chart S).Var 0 → (NodedSurface.sigma Y').S → ℝ → ℝ × RN N := fun w y t => uOf (X := D.chart S) ((D.chart S).var (t • w)) (e y)
  let g : (D.chart S).Var 0 → (NodedSurface.sigma Y').S → ℝ → ℝ × RN N := fun w y t => gB w y t - gX w y t
  have hgd : ∀ w ∈ (D.chart S).Var.smooth, ∀ y ∉ C.punct, HasDerivAt (g w y) (p y w - q y w) 0 := fun w hw y hy => by
    have h1 : HasDerivAt (gB w y) (p y w) 0 := Perturbation.Change.hasDerivAt_uOf (X := 𝔮.D'.chart S') (by rw [zero_smul]; exact hb0) (hlb w hw) hy
    have h2 : HasDerivAt (gX w y) (q y w) 0 := Perturbation.Change.hasDerivAt_uOf (X := D.chart S) (by rw [zero_smul]; exact (D.chart S).var_zero) (hl w hw) (y := e y) fun h => hy ((𝔮.hR.punct y).1 h)
    exact h1.sub h2
  have hgc : ∀ w y y', y ∉ C.punct → y' ∉ C.punct → ∀ᶠ t in 𝓝 (0 : ℝ), g (Pr w) y t = g (Pr w) y' t ∧ (g (Pr w) y t).2 = 0 := fun w y y' hy hy' => by
    filter_upwards [hUt (Pr w)] with t ht
    obtain ⟨c, hc⟩ := 𝔮.exists_uOf_varb_of_zero S S' (hU ht) (hU' ht) (ha w t)
    have h1 : ∀ y ∉ C.punct, g (Pr w) y t = (c, 0) := fun y hy => sub_eq_iff_eq_add'.2 (hc y hy)
    rw [h1 y hy, h1 y' hy']; exact ⟨rfl, rfl⟩
  have key : ∀ y y', y ∉ C.punct → y' ∉ C.punct → ∀ w, p y (Pr w) - q y (Pr w) = p y' (Pr w) - q y' (Pr w) ∧ (p y (Pr w) - q y (Pr w)).2 = 0 := fun y y' hy hy' w => by
    refine hds.induction (P := fun w => p y (Pr w) - q y (Pr w) = p y' (Pr w) - q y' (Pr w) ∧ (p y (Pr w) - q y (Pr w)).2 = 0) (fun w hw => ⟨?_, ?_⟩)
      ((isClosed_eq (((hp y).comp Pr.continuous).sub ((hq y).comp Pr.continuous)) (((hp y').comp Pr.continuous).sub ((hq y').comp Pr.continuous))).inter (isClosed_eq (continuous_snd.comp (((hp y).comp Pr.continuous).sub ((hq y).comp Pr.continuous))) continuous_const)) w
    · exact (hgd _ (hPs w hw) y hy).unique ((hgd _ (hPs w hw) y' hy').congr_of_eventuallyEq ((hgc w y y' hy hy').mono fun _ h => h.1))
    · have h1 := (ContinuousLinearMap.snd ℝ ℝ (RN N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hgd _ (hPs w hw) y hy)
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : RN N)).congr_of_eventuallyEq ((hgc w y y' hy hy').mono fun _ h => h.2))
  by_cases hn : ∃ y₀, y₀ ∉ C.punct
  · obtain ⟨y₀, hy₀⟩ := hn
    refine ⟨(p y₀ w - q y₀ w).1, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := key y₀ y hy₀ hy w
    have h3 : p y (Pr w) - q y (Pr w) = ((p y₀ (Pr w) - q y₀ (Pr w)).1, 0) := h1.symm.trans (Prod.ext rfl h2)
    have h4 : Pr w = w := hw₀
    rw [h4] at h3
    exact (sub_eq_iff_eq_add'.1 h3)
  · exact ⟨0, fun y hy => (hn ⟨y, hy⟩).elim⟩

end PreChart.Part

namespace ChartData

variable {X : ChartData δ}

/-- **The derivatives of the values at the anchors have the mean `0`** for the variations, since the level is constant. -/
theorem sum_anchors_var_eq_zero {U : Set (X.Var 0)} (hUo : IsOpen U) (h0 : (0 : X.Var 0) ∈ U) (hU : U ⊆ X.varDom) (hg : IsScSmooth (E := X.Var) (F := X.Sp) U X.var) (i : Fin (X.B.top + 1)) (w : X.Var 0) :
    ∑ x ∈ X.A.Υ i, (derMap X.𝓕.𝔅 X.L X.v₀ x (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2).1 = 0 := by
  have hds : Dense (X.Var.smooth : Set (X.Var 0)) := X.Var.dense_smooth 0
  have hc : Continuous fun w => ∑ x ∈ X.A.Υ i, (derMap X.𝓕.𝔅 X.L X.v₀ x (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2).1 :=
    continuous_finsetSum _ fun x _ => continuous_fst.comp ((FaceSetup.velM X x).continuous.comp (scDeriv (E := X.Var) (F := X.Sp) U X.var 0).continuous)
  refine hds.induction (P := fun w => ∑ x ∈ X.A.Υ i, (derMap X.𝓕.𝔅 X.L X.v₀ x (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2).1 = 0) (fun w hw => ?_) (isClosed_eq hc continuous_const) w
  have h1 : HasDerivAt (fun t : ℝ => X.var (t • w)) (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w) 0 := hasDerivAt_sc_line hUo h0 hg hw
  have h2 : HasDerivAt (fun t : ℝ => ∑ x ∈ X.A.Υ i, (uOf (X := X) (X.var (t • w)) x).1) (∑ x ∈ X.A.Υ i, (derMap X.𝓕.𝔅 X.L X.v₀ x (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2).1) 0 :=
    HasDerivAt.fun_sum fun x hx => (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Perturbation.Change.hasDerivAt_uOf (X := X) (by rw [zero_smul]; exact X.var_zero) h1 (X.A.off i x hx))
  have h3 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    have h4 : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
    simpa using h4.tendsto 0
  have hn : ((X.A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (X.A.nonempty i).card_ne_zero
  refine h2.unique ((hasDerivAt_const (0 : ℝ) ((X.A.Υ i).card * X.lam i)).congr_of_eventuallyEq ((h3.eventually (hUo.mem_nhds h0)).mono fun t ht => ?_))
  have h5 : ((X.A.Υ i).card : ℝ)⁻¹ * ∑ x ∈ X.A.Υ i, (uOf (X := X) (X.var (t • w)) x).1 = X.lam i := congrFun (X.level_eq (X.var_mem (hU ht))) i
  exact (inv_mul_eq_iff_eq_mul₀ hn).1 h5

end ChartData

/-! ## 3. Two parts -/

/-- The derivative of a coordinate which is linear along a map. -/
theorem scDeriv_coord {V G : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : G 0 →L[ℝ] W) (l' : V 0 →L[ℝ] W) (h : ∀ u, l (g u) = l' u) (w : V 0) :
    l (scDeriv (E := V) (F := G) U g 0 w) = l' w := by
  refine (V.dense_smooth 0).induction (P := fun w => l (scDeriv (E := V) (F := G) U g 0 w) = l' w) (fun w hw => ?_) (isClosed_eq (l.continuous.comp (scDeriv (E := V) (F := G) U g 0).continuous) l'.continuous) w
  have h1 := l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_sc_line hU h0 hg hw)
  have h2 : HasDerivAt (fun t : ℝ => l' (t • w)) (l' w) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact l'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => h _))

namespace ChartData

variable (X : ChartData δ)

/-- The gluing parameters at the nodes. -/
def aP : X.Sp 0 →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)

/-- The gluing parameters of a variation. -/
def aV : X.Var 0 →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)

variable {X}

theorem scDeriv_var_a {U : Set (X.Var 0)} (hUo : IsOpen U) (h0 : (0 : X.Var 0) ∈ U) (hg : IsScSmooth (E := X.Var) (F := X.Sp) U X.var) (w : X.Var 0) : (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.1 = w.1.1 :=
  scDeriv_coord hUo h0 hg X.aP X.aV (fun u => zero_add u.1.1) w

theorem scDeriv_var_snd {U : Set (X.Var 0)} (hUo : IsOpen U) (h0 : (0 : X.Var 0) ∈ U) (hg : IsScSmooth (E := X.Var) (F := X.Sp) U X.var) (w : X.Var 0) : (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).2 = w.2 :=
  scDeriv_coord hUo h0 hg (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar) (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar) (fun u => zero_add u.2) w

/-- A variation whose values are constant in the direction `∂_a`, with the parameters `0` at the nodes and of the domain, is `0`: the constant is the level. -/
theorem scDeriv_var_eq_zero_of_const [HasProperEmbedding E Q] {U : Set (X.Var 0)} (hUo : IsOpen U) (h0 : (0 : X.Var 0) ∈ U) (hU : U ⊆ X.varDom) (hg : IsScSmooth (E := X.Var) (F := X.Sp) U X.var) (ht : X.B.top = 0) {w : X.Var 0} (a : w.1.1 = 0) (b : w.2 = 0) {c : ℝ}
    (h : ∀ y ∉ X.B.punct, derMap X.𝓕.𝔅 X.L X.v₀ y (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2 = (c, 0)) : scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w = 0 := by
  have h3 := sum_anchors_var_eq_zero hUo h0 hU hg 0 w
  have h4 : ∑ x ∈ X.A.Υ 0, (derMap X.𝓕.𝔅 X.L X.v₀ x (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2).1 = (X.A.Υ 0).card • c := Finset.sum_eq_card_nsmul fun x hx => congrArg Prod.fst (h x (X.A.off 0 x hx))
  have h5 : c = 0 := (smul_eq_zero.1 (h4.symm.trans h3)).resolve_left (X.A.nonempty 0).card_ne_zero
  have h6 : (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.2.2 = 0 := derMap_injective (v₀ := X.v₀) fun y hy => (h y hy).trans (by rw [h5]; rfl)
  have h7 : (scDeriv (E := X.Var) (F := X.Sp) U X.var 0 w).1.1 = 0 := funext fun m => (Fin.elim0 (Fin.cast ht m))
  exact Prod.ext (Prod.ext h7 (Prod.ext ((scDeriv_var_a hUo h0 hg w).trans a) h6)) ((scDeriv_var_snd hUo h0 hg w).trans b)

end ChartData

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

theorem scDeriv_varb_a {U : Set ((D.chart S).Var 0)} (hUo : IsOpen U) (h0 : (0 : (D.chart S).Var 0) ∈ U) (hg' : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S')) (w : (D.chart S).Var 0) (z : FloorNode C) :
    (scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w).1.2.1 z = w.1.1 (𝔮.agree.resNode z) :=
  scDeriv_coord hUo h0 hg' (ContinuousLinearMap.proj (φ := fun _ : FloorNode C => ℂ) z ∘L (𝔮.D'.chart S').aP) (ContinuousLinearMap.proj (φ := fun _ : FloorNode B => ℂ) (𝔮.agree.resNode z) ∘L (D.chart S).aV) (fun u => zero_add (u.1.1 (𝔮.agree.resNode z))) w

theorem scDeriv_varb_snd {U : Set ((D.chart S).Var 0)} (hUo : IsOpen U) (h0 : (0 : (D.chart S).Var 0) ∈ U) (hg' : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S')) (w : (D.chart S).Var 0) :
    (scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w).2 = 𝔮.lam w.2 :=
  scDeriv_coord hUo h0 hg' (ContinuousLinearMap.snd ℝ _ (𝔮.D'.chart S').𝓕.DefPar) ((𝔮.lam.restrictScalars ℝ) ∘L ContinuousLinearMap.snd ℝ _ (D.chart S).𝓕.DefPar) (fun u => congrArg 𝔮.lam (zero_add u.2)) w

/-- The values of a variation with constant gluing parameters whose derivative at the part is `0`. -/
theorem exists_const_of_restr {U : Set ((D.chart S).Var 0)} (hUo : IsOpen U) (h0 : (0 : (D.chart S).Var 0) ∈ U) (hU : U ⊆ (D.chart S).varDom) (hU' : U ⊆ 𝔮.varbDom S S') (hg : IsScSmooth (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var)
    (hg' : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S')) {w : (D.chart S).Var 0} (hw₀ : (D.chart S).dropA 0 w = w) (h : scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w = 0) :
    ∃ c : ℝ, ∀ y, e y ∉ B.punct → derMap (D.chart S).𝓕.𝔅 (D.chart S).L (D.chart S).v₀ (e y) (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0 w).1.2.2 = (c, 0) := by
  obtain ⟨c, hc⟩ := 𝔮.exists_dvarb_of_zero S S' hUo h0 hU hU' hg hg' w hw₀
  refine ⟨-c, fun y hy => ?_⟩
  have h1 := hc y fun h3 => hy ((𝔮.hR.punct y).2 h3)
  have h2 : (scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) U (𝔮.varb S S') 0 w).1.2.2 = 0 := congrArg (fun q : (𝔮.D'.chart S').Sp 0 => q.1.2.2) h
  have h4 := (congrArg (derMap (𝔮.D'.chart S').𝓕.𝔅 (𝔮.D'.chart S').L (𝔮.D'.chart S').v₀ y) h2).trans (map_zero _)
  have h5 := eq_neg_of_add_eq_zero_left (h1.symm.trans h4)
  exact h5.trans (Prod.ext rfl neg_zero)

end PreChart.Part

namespace UnionSetup

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} {G : F.GermDom U} {ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hF : IsSection a.S.A.P a.F}
  {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet}

/-- A nodal pair with a point in the part `k` belongs to this part. -/
theorem exists_resNode_eq (k : 𝒦) (z : FloorNode F.B) {y : (NodedSurface.sigma F.Y).S} (hy : y ∈ z.1) (hk : y ∈ range (F.e k)) : ∃ z', (F.𝔮 k).agree.resNode z' = z := by
  obtain ⟨z, h1, h2⟩ := z
  obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hy
  obtain ⟨y, rfl⟩ := hk
  have h0 : ∀ z, F.B.floor z = 0 := fun z => Nat.le_zero.1 ((F.hB.floor_le z).trans F.top.le)
  obtain ⟨y', rfl⟩ := (F.𝔮 k).agree.node_mem y y' ⟨h1, by rw [h0, h0]⟩
  refine ⟨⟨s(y, y'), ((F.𝔮 k).agree.nodes y y').1 h1, fun z hz h3 => ?_⟩, Subtype.ext rfl⟩
  exact h2 (F.e k z) (by rcases Sym2.mem_iff.1 hz with rfl | rfl; exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]) (((F.𝔮 k).hR.punct z).2 h3)

/-- The gluing parameters of a variation whose derivatives at two parts of a cover are `0`. -/
theorem aV_eq_zero (G : F.GermDom U) {k k' : 𝒦} (hcov : range (F.e k) ∪ range (F.e k') = univ) {w : F.X.Var 0}
    (h : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w = 0) (h' : scDeriv (E := F.X.Var) (F := (F.Xb k').Sp) U (F.gb k') 0 w = 0) : w.1.1 = 0 := by
  have a1 : ∀ k, scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w = 0 → ∀ z' : FloorNode (F.C k), w.1.1 ((F.𝔮 k).agree.resNode z') = 0 := fun k h z' => by
    have h1 := (F.𝔮 k).scDeriv_varb_a F.S (F.S' k) G.isOpen G.zero_mem (G.smooth_gb k) w z'
    exact h1.symm.trans (congrArg (fun q : (F.Xb k).Sp 0 => q.1.2.1 z') h)
  refine funext fun z => ?_
  obtain ⟨z, h1, h2⟩ := z
  induction z using Sym2.ind with
  | _ y y' =>
    rcases hcov.superset (mem_univ y) with hy | hy
    · obtain ⟨z', hz⟩ := F.exists_resNode_eq k ⟨s(y, y'), h1, h2⟩ (Sym2.mem_mk_left _ _) hy
      exact hz ▸ a1 k h z'
    · obtain ⟨z', hz⟩ := F.exists_resNode_eq k' ⟨s(y, y'), h1, h2⟩ (Sym2.mem_mk_left _ _) hy
      exact hz ▸ a1 k' h' z'

/-- The deformation parameters of a variation whose derivatives at two parts of a cover are `0`. -/
theorem snd_eq_zero (G : F.GermDom U) {k k' : 𝒦} (hcov : range (F.e k) ∪ range (F.e k') = univ) {w : F.X.Var 0}
    (h : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w = 0) (h' : scDeriv (E := F.X.Var) (F := (F.Xb k').Sp) U (F.gb k') 0 w = 0) : w.2 = 0 := by
  have b1 : ∀ k, scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w = 0 → (F.𝔮 k).lam w.2 = 0 := fun k h =>
    ((F.𝔮 k).scDeriv_varb_snd F.S (F.S' k) G.isOpen G.zero_mem (G.smooth_gb k) w).symm.trans (congrArg Prod.snd h)
  refine F.X.𝓕.domainVar.eq_zero_of_val fun z => ?_
  have key : ∀ k, (F.𝔮 k).lam w.2 = 0 → ∀ y, (F.X.𝓕.domainVar.A w.2).val (F.e k y) = 0 := fun k h y => by
    have he : NodedSurface.IsEmb (X := F.X.Srf) (Y := (F.Xb k).Srf) (F.e k) := (F.𝔮 k).agree.emb
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := (F.𝔮 k).domainVar_lam w.2 y (he.tinv y v)
    refine ((congrArg ((F.X.𝓕.domainVar.A w.2).val (F.e k y)) (he.tm_tinv y v)).symm.trans h1.symm).trans ?_
    have h2 : (F.Xb k).𝓕.domainVar.A ((F.𝔮 k).lam w.2) = 0 := by rw [h]; exact map_zero _
    refine (congrArg (fun A => tm (F.Xb k).Srf F.X.Srf (F.e k) y (A.val y (he.tinv y v))) h2).trans ?_
    exact map_zero (tm (F.Xb k).Srf F.X.Srf (F.e k) y)
  rcases hcov.superset (mem_univ z) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact key k (b1 k h) y
  · exact key k' (b1 k' h') y

set_option maxHeartbeats 1600000 in
-- the derivatives are read in the charts of the system
/-- **A variation whose derivatives at two parts are `0` has the derivative `0` at the building**, if the two parts cover the building and have a common point. -/
theorem scDeriv_var_eq_zero (G : F.GermDom U) {k k' : 𝒦} (hcov : range (F.e k) ∪ range (F.e k') = univ) (hne : (range (F.e k) ∩ range (F.e k')).Nonempty) {w : F.X.Var 0}
    (h : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 w = 0) (h' : scDeriv (E := F.X.Var) (F := (F.Xb k').Sp) U (F.gb k') 0 w = 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w = 0 := by
  have a2 := aV_eq_zero G hcov h h'
  have b2 := snd_eq_zero G hcov h h'
  have a3 : F.X.dropA 0 w = w := Prod.ext (Prod.ext a2.symm rfl) rfl
  obtain ⟨c, hc⟩ := (F.𝔮 k).exists_const_of_restr F.S (F.S' k) G.isOpen G.zero_mem G.var (G.varb k) G.smooth_g (G.smooth_gb k) a3 h
  obtain ⟨c', hc'⟩ := (F.𝔮 k').exists_const_of_restr F.S (F.S' k') G.isOpen G.zero_mem G.var (G.varb k') G.smooth_g (G.smooth_gb k') a3 h'
  obtain ⟨p, hp, ⟨y₁, h1⟩, y₂, h2⟩ := F.exists_common_notMem k k' hne
  have hp' : p ∉ F.B.punct := fun h3 => hp ((mem_pts_iff F.X.hB).2 (Or.inl h3))
  have e1 := hc y₁ (h1 ▸ hp')
  have e2 := hc' y₂ (h2 ▸ hp')
  rw [h1] at e1
  rw [h2] at e2
  have e3 := e1.symm.trans e2
  refine F.X.scDeriv_var_eq_zero_of_const G.isOpen G.zero_mem G.var G.smooth_g F.top a2 b2 (c := c) fun y hy => ?_
  rcases hcov.superset (mem_univ y) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact hc y hy
  · exact (hc' y hy).trans e3.symm

variable (hys hyb) in
/-- **Two parts determine the variation**, for buildings with nodes: a variation whose vectors at both parts are `0` has the vector `0` at the building. -/
theorem dg_eq_zero_of_restr {k k' : 𝒦} (hcov : range (F.e k) ∪ range (F.e k') = univ) (hne : (range (F.e k) ∩ range (F.e k')).Nonempty) {w : F.X.Var 0} (hw : (partGerm G ha hF).dgb hyb k w = 0) (hw' : (partGerm G ha hF).dgb hyb k' w = 0) :
    (partGerm G ha hF).dg hys w = 0 :=
  Subtype.ext (scDeriv_var_eq_zero G hcov hne (congrArg Subtype.val hw) (congrArg Subtype.val hw'))

end UnionSetup

end SFT
