import SFT.Invariance.FloorGluing
import SFT.Invariance.FacePathCond
import SFT.Orientation.CentreRelated

/-!
# The variations of the floors at a face are those of the building, restricted to the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3.

Let `F` be a system of compatible charts at a building, `g(w)` the variations in the chart and `g_b(w)` their parts. We assume that the building has no nodes inside the floors.

* `FaceSetup.exists_uOf_gb`: off the punctures the map of `g_b(w)` is the restriction of the map of `g(w)`, up to a shift in the direction of `ℝ`.
* `PreChart.Part.domainVar_lam`: the variation of the structure at `λ v` is the restriction of the one at `v`.
* **`FaceSetup.exists_dgb`**: so is the derivative `Dg_b w`, for all directions `w`, and its variation of the domain is the restriction of the one of `Dg w`.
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

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

/-- **The map of the part**, for a part without nodes: the restriction of the map of the building, with a shift. -/
theorem uOf_retr_res [IsEmpty (FloorNode C)] {p : (D.chart S).Sp 0} (hp : p ∈ (D.chart S).O) (hr : ∀ m, p.1.1 m = 0) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) {y : (NodedSurface.sigma Y').S} (hy : y ∉ C.punct) :
    uOf (X := 𝔮.D'.chart S') ((𝔮.D'.chart S').retr (𝔮.res p)) y = tShift ((𝔮.D'.chart S').lam 0 - (𝔮.D'.chart S').level (𝔮.res p) 0) (uOf (X := D.chart S) p (e y)) := by
  have hT := 𝔮.top
  have i1 : IsEmpty (IfacePair C) := isEmpty_ifacePair hC hT
  have i2 : IsEmpty (Fin C.top) := by rw [hT]; infer_instance
  have hx : p.1 ∈ glueDom hB := ChartData.mem_glueDom hp
  have hxd : (𝔮.res p).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hx
  have hoff : ∀ x : (GSp δ hC N) 0, ∀ y, OffGlued 𝔮.D'.𝓕.𝔅 x y := fun x y j => isEmptyElim j
  have hdom : ∀ y, y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := fun y => ChartData.mem_dom_of_offGlued (X := 𝔮.D'.chart S') hxd (hoff _ y)
  have hg : gluePar ((𝔮.D'.chart S').toLevel (𝔮.res p)).1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top rfl
  have hq := ChartData.mem_glueDom ((𝔮.D'.chart S').retr.apply_mem_retract hU)
  have e1 := (ChartData.glueAt_retr (X := 𝔮.D'.chart S') hU (𝔮.sat_toLevel_res hp) 𝔮.D'.agrees_zero (fun w hw hw' => by
    have h1 := 𝔮.glueAt_toLevel_res (S' := S') p (hdom w) hw'
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h1).mpr (𝔮.glueAt_res_mem hp hr (hdom w) hw')) (hg.symm ▸ hdom y) hy).trans (𝔮.glueAt_toLevel_res p (hdom y) hy)
  have e2 := ChartData.glueAt_eq_mapOf (X := 𝔮.D'.chart S') hq (fun m => (i2.false m).elim) 𝔮.D'.agrees_zero (hoff _ y) hy
  have e3 := ChartData.glueAt_eq_mapOf (X := 𝔮.D'.chart S') hxd (fun m => (i2.false m).elim) 𝔮.D'.agrees_zero (hoff _ y) hy
  exact e2.symm.trans (e1.trans (congrArg (tShift _) (e3.trans (𝔮.mapOf_res p hy))))

/-- **The variation of the structure at `λ v` is the restriction of the one at `v`.** -/
theorem domainVar_lam (v : D.𝓕.DefPar) (y : (NodedSurface.sigma Y').S) (w : E2) :
    tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y ((𝔮.D'.𝓕.domainVar.A (𝔮.lam v)).val y w) = (D.𝓕.domainVar.A v).val (e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y w) := by
  obtain ⟨c', y⟩ := y
  let A : E2 →L[ℝ] E2 := tf (𝔮.emb.f c').f y
  let f' : (𝔮.D'.𝓕.S.G c').𝔡.E → E2 →L[ℝ] E2 := fun v => ((𝔮.D'.𝓕.S.G c').𝔡.j v).J y
  let f : (D.𝓕.S.G (𝔮.emb.κ c')).𝔡.E → E2 →L[ℝ] E2 := fun v => ((D.𝓕.S.G (𝔮.emb.κ c')).𝔡.j v).J ((𝔮.emb.f c').f y)
  have d' : HasFDerivAt f' (fderiv ℝ f' 0) 0 := ((SmoothFamilyAt.contDiffAt ((𝔮.D'.𝓕.S.G c').𝔡.smooth 0 (𝔮.D'.𝓕.S.G c').𝔡.zero_mem) y).differentiableAt (by simp)).hasFDerivAt
  have d : HasFDerivAt f (fderiv ℝ f 0) 0 := ((SmoothFamilyAt.contDiffAt ((D.𝓕.S.G (𝔮.emb.κ c')).𝔡.smooth 0 (D.𝓕.S.G (𝔮.emb.κ c')).𝔡.zero_mem) ((𝔮.emb.f c').f y)).differentiableAt (by simp)).hasFDerivAt
  -- both sides along the line `t v`
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => t • v := continuous_id.smul continuous_const
    simpa using h2.tendsto 0
  have h1 : (fun t : ℝ => A (f' (t • 𝔮.lam v c') w)) =ᶠ[𝓝 0] fun t : ℝ => f (t • v (𝔮.emb.κ c')) (A w) := (ht.eventually 𝔮.defr.dom).mono fun t h => by
    have h2 := 𝔮.defr.hol (t • v) h.1 h.2 c' y w
    have h3 : 𝔮.lam (t • v) c' = t • 𝔮.lam v c' := congrFun (map_smul (𝔮.lam.restrictScalars ℝ) t v) c'
    rw [h3] at h2
    exact h2
  have l1 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V), HasDerivAt (fun t : ℝ => t • v) v 0 := fun v => by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have e1 : HasDerivAt (fun t : ℝ => A (f' (t • 𝔮.lam v c') w)) (A (fderiv ℝ f' 0 (𝔮.lam v c') w)) 0 :=
    (A ∘L ContinuousLinearMap.apply ℝ E2 w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (d'.comp_hasDerivAt_of_eq (0 : ℝ) (l1 _) (zero_smul ℝ _).symm)
  have e2 : HasDerivAt (fun t : ℝ => f (t • v (𝔮.emb.κ c')) (A w)) (fderiv ℝ f 0 (v (𝔮.emb.κ c')) (A w)) 0 :=
    (ContinuousLinearMap.apply ℝ E2 (A w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (d.comp_hasDerivAt_of_eq (0 : ℝ) (l1 _) (zero_smul ℝ _).symm)
  have e3 := e1.unique (e2.congr_of_eventuallyEq h1)
  have s1 := 𝔮.D'.𝓕.domainVar_val (𝔮.lam v) ⟨c', y⟩
  have s2 := D.𝓕.domainVar_val v ⟨𝔮.emb.κ c', (𝔮.emb.f c').f y⟩
  have s3 : (D.𝓕.domainVar.A v).val (e ⟨c', y⟩) = fderiv ℝ f 0 (v (𝔮.emb.κ c')) := (congrArg (fun z => (D.𝓕.domainVar.A v).val z) (𝔮.emb.spec c' y)).trans s2
  refine (𝔮.emb.tm_eq c' y _).trans (((congrArg A (congrArg (fun T : E2 →L[ℝ] E2 => T w) s1)).trans e3).trans ?_)
  exact ((congrArg (fun T : E2 →L[ℝ] E2 => T (A w)) s3).symm).trans (congrArg ((D.𝓕.domainVar.A v).val (e ⟨c', y⟩)) (𝔮.emb.tm_eq c' y w).symm)

end PreChart.Part

namespace FaceSetup

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}
  {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (b : 𝒥) [IsEmpty (FloorNode (F.𝔓.C b))]

include G in
/-- **The map of the part `g_b(u)`** is the restriction of the map of `g(u)`, up to a shift. -/
theorem exists_uOf_gb {u : F.X.Var 0} (hu : u ∈ U) : ∃ c : ℝ, ∀ y ∉ (F.𝔓.C b).punct, uOf (X := F.Xb b) (F.gb b u) y = uOf (X := F.X) (F.X.var u) (F.𝔓.e b y) + (c, 0) :=
  ⟨_, fun _ hy => ((F.𝔮 b).uOf_retr_res F.S (F.S' b) (G.var_mem hu) (F.X.var_r u) (G.varb b hu).2 hy).trans (Prod.ext rfl (add_zero _).symm)⟩

/-- The derivative of the map in a direction `w`, at the point `y`. -/
def velM (X : ChartData δ) (y : (NodedSurface.sigma X.Y).S) : X.Sp 0 →L[ℝ] ℝ × RN X.N :=
  derMap X.𝓕.𝔅 X.L X.v₀ y ∘L ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0) ∘L ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0) ∘L ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar

theorem velM_apply (X : ChartData δ) (y : (NodedSurface.sigma X.Y).S) (w : X.Sp 0) : velM X y w = derMap X.𝓕.𝔅 X.L X.v₀ y w.1.2.2 := rfl

include G in
/-- **The derivative of `g_b` is the one of `g`, restricted to the part**: `(Dg_b w)~ (y) = (Dg w)~ (e y) + (c, 0)` with one number `c` for all points `y`, and the variation of the domain is the restriction `λ` of the one of `Dg w`. -/
theorem exists_dgb (w : F.X.Var 0) : (∃ c : ℝ, ∀ y ∉ (F.𝔓.C b).punct, derMap (F.Xb b).𝓕.𝔅 (F.Xb b).L (F.Xb b).v₀ y (scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w).1.2.2 = derMap F.X.𝓕.𝔅 F.X.L F.X.v₀ (F.𝔓.e b y) (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).1.2.2 + (c, 0)) ∧
    (scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w).2 = (F.𝔮 b).lam (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).2 := by
  let A : F.X.Var 0 →L[ℝ] F.X.Sp 0 := scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0
  let Ab : F.X.Var 0 →L[ℝ] (F.Xb b).Sp 0 := scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0
  let p : (NodedSurface.sigma (F.Xb b).Y).S → F.X.Var 0 → ℝ × RN F.N := fun y w => velM (F.Xb b) y (Ab w)
  let q : (NodedSurface.sigma (F.Xb b).Y).S → F.X.Var 0 → ℝ × RN F.N := fun y w => velM F.X (F.𝔓.e b y) (A w)
  have hp : ∀ y, Continuous (p y) := fun y => (velM (F.Xb b) y).continuous.comp Ab.continuous
  have hq : ∀ y, Continuous (q y) := fun y => (velM F.X (F.𝔓.e b y)).continuous.comp A.continuous
  have hds : Dense (F.X.Var.smooth : Set (F.X.Var 0)) := F.X.Var.dense_smooth 0
  -- the directions of level `∞`
  have hl : ∀ w ∈ F.X.Var.smooth, HasDerivAt (fun t : ℝ => F.X.var (t • w)) (A w) 0 := fun w hw => hasDerivAt_sc_line G.isOpen G.zero_mem G.smooth_g hw
  have hlb : ∀ w ∈ F.X.Var.smooth, HasDerivAt (fun t : ℝ => F.gb b (t • w)) (Ab w) 0 := fun w hw => hasDerivAt_sc_line G.isOpen G.zero_mem (G.smooth_gb b) hw
  have hU : ∀ w : F.X.Var 0, ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ U := fun w => by
    have h1 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
      simpa using h2.tendsto 0
    exact h1.eventually (G.isOpen.mem_nhds G.zero_mem)
  have hb0 : F.gb b 0 = (F.Xb b).center := (F.𝔮 b).varb_zero F.S (F.S' b)
  -- the difference of the maps along a line
  let gB : F.X.Var 0 → (NodedSurface.sigma (F.Xb b).Y).S → ℝ → ℝ × RN F.N := fun w y t => uOf (X := F.Xb b) (F.gb b (t • w)) y
  let gX : F.X.Var 0 → (NodedSurface.sigma (F.Xb b).Y).S → ℝ → ℝ × RN F.N := fun w y t => uOf (X := F.X) (F.X.var (t • w)) (F.𝔓.e b y)
  let g : F.X.Var 0 → (NodedSurface.sigma (F.Xb b).Y).S → ℝ → ℝ × RN F.N := fun w y t => gB w y t - gX w y t
  have hg : ∀ w ∈ F.X.Var.smooth, ∀ y ∉ (F.𝔓.C b).punct, HasDerivAt (g w y) (p y w - q y w) 0 := fun w hw y hy => by
    have h1 : HasDerivAt (gB w y) (p y w) 0 := Perturbation.Change.hasDerivAt_uOf (X := F.Xb b) (by rw [zero_smul]; exact hb0) (hlb w hw) hy
    have h2 : HasDerivAt (gX w y) (q y w) 0 := Perturbation.Change.hasDerivAt_uOf (X := F.X) (by rw [zero_smul]; exact F.X.var_zero) (hl w hw) (y := F.𝔓.e b y) fun h => hy (((F.𝔮 b).hR.punct y).1 h)
    exact h1.sub h2
  have hgc : ∀ w y y', y ∉ (F.𝔓.C b).punct → y' ∉ (F.𝔓.C b).punct → ∀ᶠ t in 𝓝 (0 : ℝ), g w y t = g w y' t ∧ (g w y t).2 = 0 := fun w y y' hy hy' => by
    filter_upwards [hU w] with t ht
    obtain ⟨c, hc⟩ := exists_uOf_gb G b ht
    have h1 : ∀ y ∉ (F.𝔓.C b).punct, g w y t = (c, 0) := fun y hy => sub_eq_iff_eq_add'.2 (hc y hy)
    rw [h1 y hy, h1 y' hy']; exact ⟨rfl, rfl⟩
  have key : ∀ y y', y ∉ (F.𝔓.C b).punct → y' ∉ (F.𝔓.C b).punct → ∀ w, p y w - q y w = p y' w - q y' w ∧ (p y w - q y w).2 = 0 := fun y y' hy hy' w => by
    refine hds.induction (P := fun w => p y w - q y w = p y' w - q y' w ∧ (p y w - q y w).2 = 0) (fun w hw => ⟨?_, ?_⟩) ((isClosed_eq ((hp y).sub (hq y)) ((hp y').sub (hq y'))).inter (isClosed_eq (continuous_snd.comp ((hp y).sub (hq y))) continuous_const)) w
    · exact (hg w hw y hy).unique ((hg w hw y' hy').congr_of_eventuallyEq ((hgc w y y' hy hy').mono fun _ h => h.1))
    · have h1 := (ContinuousLinearMap.snd ℝ ℝ (RN F.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg w hw y hy)
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : RN F.N)).congr_of_eventuallyEq ((hgc w y y' hy hy').mono fun _ h => h.2))
  refine ⟨?_, ?_⟩
  · by_cases hn : ∃ y₀, y₀ ∉ (F.𝔓.C b).punct
    · obtain ⟨y₀, hy₀⟩ := hn
      refine ⟨(p y₀ w - q y₀ w).1, fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := key y₀ y hy₀ hy w
      have h3 : p y w - q y w = ((p y₀ w - q y₀ w).1, 0) := h1.symm.trans (Prod.ext rfl h2)
      exact (sub_eq_iff_eq_add'.1 h3)
    · exact ⟨0, fun y hy => (hn ⟨y, hy⟩).elim⟩
  · have hc1 : Continuous fun w => (Ab w).2 := continuous_snd.comp Ab.continuous
    have hc2 : Continuous fun w => (F.𝔮 b).lam (A w).2 := (F.𝔮 b).lam.continuous.comp (continuous_snd.comp A.continuous)
    refine hds.induction (P := fun w => (Ab w).2 = (F.𝔮 b).lam (A w).2) (fun w hw => ?_) (isClosed_eq hc1 hc2) w
    have h1 := (ContinuousLinearMap.snd ℝ _ (F.Xb b).𝓕.DefPar).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hlb w hw)
    have h2 := (((F.𝔮 b).lam.restrictScalars ℝ) ∘L (ContinuousLinearMap.snd ℝ _ F.X.𝓕.DefPar)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl w hw)
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl))

end FaceSetup

end SFT
