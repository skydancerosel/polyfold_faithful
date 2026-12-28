import SFT.Invariance.SphereChartPair
import SFT.Invariance.RegularValue
import SFT.Invariance.SphereKernel
import SFT.Invariance.ConstSphereOnto
import SFT.Invariance.FrameSign

/-!
# The derivative of the value of the marked sphere at a constant sphere

HWZ, *Polyfold and Fredholm Theory* (2021), 2.2 (tangent maps); Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

* `markMean_glued`: the mean of the values of `Φ` at the marked points of the building of a chart, through a smooth function `F` on `ℝᴺ` with `F ∘ ι = Φ`;
* `scDeriv_comp_clm`: the derivative of `g ∘ T ∘ h` for a continuous linear map `T` and a smooth function `g`;
* **`dMark_of_const`**: if the marked sphere at the centre is constant with the value `q` and the field of a variation is `(a, dι ξ)` on it, then the derivative of the mean value of `Φ` in this direction is `dΦ_q ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open SFT.Fredholm (Ambient tanMap)
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation SFT.Filler

/-- The derivative along a line through `0` in a smooth direction, for an `sc¹`-map. -/
theorem hasDerivAt_sc1_line {V G : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → G 0} (hg : IsSc1 (E := V) (F := G) U g) {w : V 0} (hw : w ∈ V.smooth) :
    HasDerivAt (fun t : ℝ => g (t • w)) (scDeriv (E := V) (F := G) U g 0 w) 0 := by
  obtain ⟨a, ha⟩ := (V.mem_smooth_iff).1 hw 1
  have h1 := hg.isSc1With_scDeriv.hasFDerivWithinAt 0 (show V.toBase 1 0 ∈ U by rw [map_zero]; exact h0)
  have h2 : V.lvlSet U 1 ∈ 𝓝 (0 : V 1) := (hU.preimage (V.toBase 1).continuous).mem_nhds (show V.toBase 1 0 ∈ U by rw [map_zero]; exact h0)
  have h3 := h1.hasFDerivAt h2
  have h4 : HasDerivAt (fun t : ℝ => t • a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  have h5 := h3.comp_hasDerivAt_of_eq (0 : ℝ) h4 (zero_smul ℝ a).symm
  have h6 : (g ∘ V.toBase 1) ∘ (fun t : ℝ => t • a) = fun t : ℝ => g (t • w) := funext fun t => congrArg g ((map_smul _ _ _).trans (congrArg (t • ·) ha))
  rw [h6] at h5
  exact (congrArg (fun z => HasDerivAt (fun t : ℝ => g (t • w)) (scDeriv (E := V) (F := G) U g 0 z) 0) ha).mp h5

/-- **The derivative of `g ∘ T ∘ h`** for a continuous linear map `T` to a normed space and a differentiable function `g`. -/
theorem scDeriv_comp_clm {V F : ScBanach} {W G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {h : V 0 → F 0} (hh : IsScSmooth (E := V) (F := F) U h) (T : F 0 →L[ℝ] W)
    {g : W → G} {g' : W →L[ℝ] G} (hg : HasFDerivAt g g' (T (h 0))) {k : V 0 → G} (hk : IsSc1 (E := V) (F := ScBanach.const G) U k) (hkh : ∀ u ∈ U, k u = g (T (h u))) (u : V 0) :
    scDeriv (E := V) (F := ScBanach.const G) U k 0 u = g' (T (scDeriv (E := V) (F := F) U h 0 u)) := by
  refine congrFun (Continuous.ext_on (V.dense_smooth 0) (ContinuousLinearMap.continuous _) (g'.continuous.comp (T.continuous.comp (ContinuousLinearMap.continuous _))) fun w hw => ?_) u
  have h1 := hasDerivAt_sc1_line hU h0 hk hw
  have h2 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_sc_line hU h0 hh hw)
  have h3 := hg.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  refine h1.unique (h3.congr_of_eventuallyEq ?_)
  have h4 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    have h5 : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
    exact h5.tendsto' 0 0 (zero_smul ℝ w)
  filter_upwards [h4.eventually (hU.mem_nhds h0)] with t ht using hkh _ ht

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The mean value in a chart**, through a function `F` on `ℝᴺ` with `F ∘ ι = Φ`. -/
theorem ChartData.markMean_glued {X : ChartData δ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : Q → V} {F : RN X.N → V} (h1 : ∀ q, F (X.L.emb q) = Φ q) [Fintype X.B.sphereMark] {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) :
    (glued p hp).markMean Φ = (3 : ℝ)⁻¹ • ∑ y : X.B.sphereMark, F (markCLM X y.1 p) := by
  have hfin := X.hB.finite_mark.subset BuildingData.sphereMark_subset
  unfold Building.markMean
  rw [sphereMark_glued hp ha]
  refine congrArg _ ?_
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi : InjOn (pr p) X.B.sphereMark := (MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono fun y hy => hc (Or.inl (Or.inr hy.1))
  refine (finsum_mem_image (f := fun x => Φ ((glued p hp).data.u x)) (g := pr p) hi).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_coe_sort]
  refine Finset.sum_bij (fun y _ => ⟨y.1, hfin.mem_toFinset.1 y.2⟩) (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Subtype.ext (congrArg (fun c : X.B.sphereMark => c.1) h)) (fun b _ => ⟨⟨b.1, hfin.mem_toFinset.2 b.2⟩, Finset.mem_univ _, rfl⟩) fun y _ => ?_
  exact (h1 _).symm.trans (congrArg F (emb_glued_mark hp (hfin.mem_toFinset.1 y.2).1))

/-- **The field on the sphere** determines the values of the vector there. -/
theorem ChartData.IsSphereChart.ev_dVar_eq {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) {u : X.Var 0} {q : Q} {a : ℝ} {ξ : E} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) (hc : X.fldV u y = Ambient.tv (emC X.L) q a ξ) :
    (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest (X.dVar u).1.2.2) = (a, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q ξ : RN X.N)) := by
  have e1 : fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par (X.dVar u).1.2.2) y = 0 := by
    have h2 : (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m y) = fun _ => 0 := funext fun m => hX.levelPart.free.stdMap_eq_zero X.𝓕.𝔅 X.L m hy
    rw [fldP, h2]; simp
  have e2 : (cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest (X.dVar u).1.2.2)) = Ambient.tv (emC X.L) q a ξ := by
    rw [← hc, ChartData.fldV, fldA_eq, e1, add_zero]
  have e3 : (cvT X.N).symm (a, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q ξ : RN X.N)) = Ambient.tv (emC X.L) q a ξ := by
    refine Prod.ext rfl ?_
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (emC X.L) q ((crdN X.N).toContinuousLinearMap ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q : E →L[ℝ] RN X.N)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, RN X.N)) q (crdN X.N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt ((X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun T : E →L[ℝ] Fin X.N → ℝ => T ξ) h6.mfderiv).symm
  exact (cvT X.N).symm.injective (e2.trans e3.symm)

/-- The derivative of the mean of the values of `F`. -/
theorem hasFDerivAt_mean {ι W V : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : W → V} {F' : W →L[ℝ] V} {w : ι → W} (hF : ∀ y, HasFDerivAt F F' (w y)) :
    HasFDerivAt (fun w : ι → W => (3 : ℝ)⁻¹ • ∑ y, F (w y)) ((3 : ℝ)⁻¹ • ∑ y : ι, F' ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) y) w :=
  HasFDerivAt.const_smul (HasFDerivAt.fun_sum fun y _ => HasFDerivAt.comp w (hF y) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) y).hasFDerivAt) _

/-- The mean value at a point near `x` is the mean value on the building of the chart. -/
theorem ChartTriv.markVal_eq_bld {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {R : CRRep δ} (Φ : Q → V) {x : R.S.A.Obj} (T : ChartTriv R x) {z : R.S.A.Obj} (hz : z ∈ T.V) : (markVal R Φ z).down = (T.bld z).markMean Φ :=
  (congrArg (markMeanC (E := E) Φ) (buildingClass_bld T hz).symm).trans (markMeanC_buildingClass (E := E) Φ (T.bld z))

/-- The mean value on the building of a point with the parameter `p`. -/
theorem ChartTriv.markMean_bld {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {R : CRRep δ} (Φ : Q → V) {x : R.S.A.Obj} (T : ChartTriv R x) {z : R.S.A.Obj} {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (hz : T.ψ z = ULift.up ⟨p, hp⟩) :
    (T.bld z).markMean Φ = (glued p hp).markMean Φ :=
  by
  have h1 : ∀ w : T.i.X.Space, w = ULift.up ⟨p, hp⟩ → (glued w.down.1 w.down.2).markMean Φ = (glued p hp).markMean Φ := by
    rintro _ rfl; rfl
  exact h1 _ hz

/-- **The mean value at a point of a chart of a representative.** -/
theorem ChartTriv.markVal_symm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {R : CRRep δ} {Φ : Q → V} {x : R.S.A.Obj} (T : ChartTriv R x) {F : RN T.i.X.N → V} (h1 : ∀ q, F (T.i.X.L.emb q) = Φ q) [Fintype T.i.X.B.sphereMark]
    {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (ha : SameAreas (T.i.X.𝓕.agrees_parO p) H T.i.X.B.u (glued p hp).data.u) (hm : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') : (markVal R Φ (T.chart.φ.symm p)).down = (3 : ℝ)⁻¹ • ∑ y : T.i.X.B.sphereMark, F (markCLM T.i.X y.1 p) := by
  exact ((T.markVal_eq_bld Φ (T.chart_symm_mem hp hm)).trans (T.markMean_bld Φ hp (T.pt_chart_symm hp hm))).trans (ChartData.markMean_glued h1 hp ha)

/-- The mean of three equal values. -/
theorem mean_const {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] (h : Fintype.card ι = 3) {f : ι → V} {v : V} (hf : ∀ y, f y = v) : (3 : ℝ)⁻¹ • ∑ y, f y = v := by
  rw [Finset.sum_congr rfl fun y _ => hf y, Finset.sum_const, Finset.card_univ, h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- The value at the points of a constant sphere at the centre. -/
theorem ChartData.IsSphereChart.markCLM_center {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) {q : Q} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.sph) (hu : X.B.u y = q) : markCLM X y X.center = X.L.emb q := by
  have hyp := hX.levelPart.free.punct y hy
  rw [← hu]
  refine Eq.trans ?_ (congrArg Prod.snd (X.h₀.1 y hyp))
  rw [mapOf_eq, hX.levelPart.free.stdMap_eq_zero X.𝓕.𝔅 X.L _ hy, add_zero]
  rfl

/-- **The derivative of the value of the marked sphere** in the direction of a variation whose field on the constant sphere is `(a, dι ξ)`. -/
theorem dMark_of_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {R : CRRep δ} (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ)
    {i : CRChart δ fun _ => True} {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) (hA : i.X.AreaNear) {x : R.S.A.X.PObj.Level 1} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (ht : i.X.B.top = 0) (hs : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth)
    {q : Q} (hu : ∀ y ∈ i.X.sph, i.X.B.u y = q) (τ : R.S.A.X.PObj.tangentFiber x) (u : i.X.Var 0) (hτ : i.X.dVar u = t.coord τ) {a : ℝ} {ξ : E}
    (hc : ∀ y ∈ i.X.sph, i.X.fldV u y = Ambient.tv (emC i.X.L) q a ξ) : dMark R hΦ τ.1 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q ξ := by
  classical
  have hsm := i.X.isScSmooth_var hs
  have hO := i.X.eventually_var_mem_space hs t.iso.base.isOpen_target (t.center ▸ t.iso.base.mapsTo t.mem)
  have hvc : Tendsto i.X.var (𝓝 0) (𝓝 i.X.center) := by
    have h1 := (hsm.isSc1.isSc0.continuousOn_base.continuousAt (i.X.isOpen_varDom.mem_nhds i.X.zero_mem_varDom)).tendsto
    rwa [i.X.var_zero] at h1
  obtain ⟨U, hUs', hU, h0⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hO (i.X.isOpen_varDom.mem_nhds i.X.zero_mem_varDom)) (hvc.eventually hA))
  have hUs := hUs'.trans inter_subset_left
  have hUd := (relOpen_univ' hU).isScDomain
  have hvU : IsScSmooth (E := i.X.Var) (F := i.X.Sp) U i.X.var := hsm.of_subset hUd fun _ h => (hUs h).2
  have hd : scDeriv (E := i.X.Var) (F := i.X.Sp) U i.X.var 0 = i.X.dVar := scDeriv_shrink hU (fun _ h => (hUs h).2) h0 hsm.isSc1
  obtain ⟨F, hF1, h1⟩ := exists_contDiff_extension (IsProperEmbedding.of_compactSpace i.X.L.smooth i.X.L.embedding.injective i.X.L.immersion) hΦ
  let _ := (i.X.hB.finite_mark.subset BuildingData.sphereMark_subset).fintype
  have h2 := imageVec_eq_scDeriv (hf := isScSmoothMap_markVal (R := R) hΦ) (hU := hU) (h0 := h0) t.toTriv.chart.isChart (g := i.X.var) hvU (fun e he => (t.toTriv.mem_chart_O (p := i.X.var e)).2 (hUs he).1) t.mem_source (i.X.var_zero.trans t.chart_center.symm) (α := τ.1) (congrArg _ τ.2) (w := u) ((hτ.symm.trans (congrArg (fun T => T u) hd.symm)))
  have hcen : ∀ y : i.X.B.sphereMark, markCLM i.X y.1 (i.X.var 0) = i.X.L.emb q := fun y => by
    have hys := mark_subset_sphereSet (α := bld i.X.hB) y.2
    rw [i.X.var_zero]; exact hX.markCLM_center hys (hu y.1 hys)
  have hFd : HasFDerivAt F (fderiv ℝ F (i.X.L.emb q)) (i.X.L.emb q) := (hF1.differentiable (by simp) _).hasFDerivAt
  let T : i.X.Sp 0 →L[ℝ] (i.X.B.sphereMark → RN i.X.N) := ContinuousLinearMap.pi fun y : i.X.B.sphereMark => markCLM i.X y.1
  have hg := hasFDerivAt_mean (ι := i.X.B.sphereMark) (F := F) (F' := fderiv ℝ F (i.X.L.emb q)) (w := T (i.X.var 0)) fun y => (hcen y).symm ▸ hFd
  have h3 := scDeriv_comp_clm hU h0 hvU T hg h2.1 (fun e he => t.toTriv.markVal_symm h1 (hUs he).1.choose ((hUs' he).2 _) (hUs he).1.choose_spec) u
  refine (h2.2.trans h3).trans ?_
  have h4 : ∀ y : i.X.B.sphereMark, markCLM i.X y.1 (i.X.dVar u) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q ξ : RN i.X.N) := fun y =>
    congrArg Prod.snd (hX.ev_dVar_eq (mark_subset_sphereSet (α := bld i.X.hB) y.2) (hc y.1 (mark_subset_sphereSet (α := bld i.X.hB) y.2)))
  have h5 : fderiv ℝ F (i.X.L.emb q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q ξ) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q ξ := by
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (F ∘ i.X.L.emb) q ((fderiv ℝ F (i.X.L.emb q)) ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q : E →L[ℝ] RN i.X.N)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, RN i.X.N)) q hFd.hasMFDerivAt ((i.X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show F ∘ i.X.L.emb = Φ from funext h1] at h6
    exact (congrArg (fun T : E →L[ℝ] V => T ξ) h6.mfderiv).symm
  have h7 : Fintype.card i.X.B.sphereMark = 3 := by rw [← Nat.card_eq_fintype_card]; exact hX.marked.marks
  rw [hd]
  have h8 : ∀ y : i.X.B.sphereMark, fderiv ℝ F (i.X.L.emb q) (T (i.X.dVar u) y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q ξ := fun y => (congrArg _ (h4 y)).trans h5
  have h9 : ((3 : ℝ)⁻¹ • ∑ y : i.X.B.sphereMark, fderiv ℝ F (i.X.L.emb q) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : i.X.B.sphereMark => RN i.X.N) y) (T (i.X.dVar u)) = (3 : ℝ)⁻¹ • ∑ y : i.X.B.sphereMark, fderiv ℝ F (i.X.L.emb q) (T (i.X.dVar u) y) := by
    rw [smul_apply, sum_apply]; rfl
  exact h9.trans (mean_const h7 h8)

end SFT
