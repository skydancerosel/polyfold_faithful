import SFT.Perturbation.ProductPositionCylVarValue

/-!
# The derivative of the section along the variations on a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3.

* `Change.hasDerivAt_sec`: the derivative of the values of the section `K.s` along the curve `crv w` of a smooth field `w`, at the points of the trivial cylinder `U`, is the form `e` of `J̃`-antilinear type which in the ambient coordinates is half of the linearized operator.
* **`Change.evF_scDeriv_famV`**: the same for the derivative of `K.s ∘ X.var` in the direction `D famV(0) w`.
* `linV`: the linearized operator in the ambient coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

/-! ## 1. Curves -/

/-- The derivative of `L(t) f(t)`, if `f(0) = 0` and `L` is continuous at `0`. -/
theorem hasDerivAt_clm_of_zero {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {L : ℝ → F →L[ℝ] G} {f : ℝ → F} {f' : F} (hL : ContinuousAt L 0) (hf : HasDerivAt f f' 0) (h0 : f 0 = 0) :
    HasDerivAt (fun t => L t (f t)) (L 0 f') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun t => L t (t⁻¹ • (f (0 + t) - f 0))) (𝓝[≠] 0) (𝓝 (L 0 f')) := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := G)).continuous.tendsto (L 0, f')).comp ((hL.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hf)
  refine h1.congr fun t => ?_
  beta_reduce
  rw [zero_add, h0, map_zero, sub_zero, sub_zero, map_smul]

/-- **The derivative of an sc-smooth map along a line**, in a direction of level `1`. -/
theorem hasDerivAt_sc_line {V G : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) {w : V 0} (hw : w ∈ V.smooth) :
    HasDerivAt (fun t : ℝ => g (t • w)) (scDeriv (E := V) (F := G) U g 0 w) 0 := by
  obtain ⟨a, ha⟩ := (V.mem_smooth_iff).1 hw 1
  have h1 := hg.isSc1.isSc1With_scDeriv.hasFDerivWithinAt 0 (show V.toBase 1 0 ∈ U by rw [map_zero]; exact h0)
  have h2 : V.lvlSet U 1 ∈ 𝓝 (0 : V 1) := (hU.preimage (V.toBase 1).continuous).mem_nhds (show V.toBase 1 0 ∈ U by rw [map_zero]; exact h0)
  have h3 := h1.hasFDerivAt h2
  have h4 : HasDerivAt (fun t : ℝ => t • a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  have h5 := h3.comp_hasDerivAt_of_eq (0 : ℝ) h4 (zero_smul ℝ a).symm
  have h6 : (g ∘ V.toBase 1) ∘ (fun t : ℝ => t • a) = fun t : ℝ => g (t • w) := funext fun t => congrArg g ((map_smul _ _ _).trans (congrArg (t • ·) ha))
  rw [h6] at h5
  exact (congrArg (fun z => HasDerivAt (fun t : ℝ => g (t • w)) (scDeriv (E := V) (F := G) U g 0 z) 0) ha).mp h5

/-- The derivative of a composition along a line. -/
theorem hasDerivAt_sc_comp {V W G : ScBanach} {D : Set (V 0)} (hD : IsOpen D) (h0 : (0 : V 0) ∈ D) {f : V 0 → W 0} (hf : IsScSmooth (E := V) (F := W) D f) (hf0 : f 0 = 0) {U : Set (W 0)} (hU : IsOpen U) (hU0 : (0 : W 0) ∈ U)
    {g : W 0 → G 0} (hg : IsScSmooth (E := W) (F := G) U g) {w : V 0} (hw : w ∈ V.smooth) :
    HasDerivAt (fun t : ℝ => g (f (t • w))) (scDeriv (E := W) (F := G) U g 0 (scDeriv (E := V) (F := W) D f 0 w)) 0 := by
  have hc : ContinuousOn f D := hf.isSc1.isSc0.continuousOn_base
  have hD' : IsOpen (D ∩ f ⁻¹' U) := hc.isOpen_inter_preimage hD hU
  have h00 : (0 : V 0) ∈ D ∩ f ⁻¹' U := ⟨h0, by change f 0 ∈ U; rw [hf0]; exact hU0⟩
  have hDr := relOpen_univ' (V := V) hD'
  have h2 := hf.of_subset hDr.isScDomain inter_subset_left
  have h3 : IsScSmooth (E := V) (F := G) (D ∩ f ⁻¹' U) (g ∘ f) := IsScSmooth.comp hDr.isScDomain (relOpen_univ' (V := W) hU).isScDomain hg h2 fun w hw => hw.2
  have h4 := hasDerivAt_sc_line hD' h00 h3 hw
  have hz : (0 : V 1) ∈ V.lvlSet (D ∩ f ⁻¹' U) 1 := by
    change V.toBase 1 0 ∈ D ∩ f ⁻¹' U
    rw [map_zero]; exact h00
  have h5 := scDeriv_comp_apply' hDr (relOpen_univ' (V := W) hU) h2.isSc1 hg.isSc1 (fun w hw => hw.2) hz w
  have h6 : levelMap (E := V) (F := W) f 1 0 = 0 := by
    refine W.toBase_injective 1 ((h2.isSc1.isSc0.toBase_levelMap (x := 0) hz).trans ?_)
    rw [map_zero, map_zero, hf0]
  rw [h6] at h5
  have h7 : scDeriv (E := V) (F := W) (D ∩ f ⁻¹' U) f 0 w = scDeriv (E := V) (F := W) D f 0 w := (hasDerivAt_sc_line hD' h00 h2 hw).unique (hasDerivAt_sc_line hD h0 hf hw)
  rw [← h5, h7] at h4
  exact h4

/-- A map `s` for which `s ∘ r` is sc-smooth, along a map with values in the image of the retraction `r`. -/
theorem isScSmooth_comp_retraction {V W G : ScBanach} {D : Set (V 0)} (hD : IsOpen D) {f : V 0 → W 0} (hf : IsScSmooth (E := V) (F := W) D f) {A : Set (W 0)} (r : ScRetraction W A) {s : W 0 → G 0} (hs : IsScSmooth (E := W) (F := G) r.U fun p => s (r p))
    (h : ∀ u ∈ D, f u ∈ r.retract) : IsScSmooth (E := V) (F := G) D (fun u => s (f u)) := by
  have h0 := (relOpen_univ' (V := V) hD).isScDomain
  refine (IsScSmooth.comp h0 r.isScDomain hs hf fun u hu => r.retract_subset (h u hu)).congr h0 fun u hu => ?_
  exact congrArg s (r.apply_eq_self_of_mem_retract (h u hu))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 2. The section -/

namespace ChartData

open SFT.Filler

variable {X : ChartData δ}

/-- If nothing is glued, all points are in the core. -/
theorem mem_mid_of_zero (v : (ZSp δ X.hB X.N) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (((0 : Fin X.B.top → ℝ), (0 : FloorNode X.B → ℂ), v) : (GSp δ X.hB X.N) 0)) :=
  IsLow.mid (p := ((0, 0, v), 0)) hy fun i _ _ _ h0 => absurd (BuildingFamily.glPar_zero v i.1) h0

/-- The values of the section, in the ambient coordinates. -/
theorem crdL_evF (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2) :
    crdL X.N (evF 0 y (K.s p) (chP X p y v)) = upC 𝒜.aP 𝒜.aK (glW X p y).2 ((1 / 2 : ℝ) • (X.Srf.d (glW X p) y v + 𝒜.aK (glW X p y).2 (X.Srf.d (glW X p) y (jP X p y v)))) := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := K.proper.contMDiff.mdifferentiable (by simp)
  have hqw : emC X.L ((glued p hp).data.u (ChartData.pr p y)) = wC X p y := congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO p) (wAt_mem hp y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hp) hym)))
  rw [evF_sec K hp hym v, crdL_embC hφ 𝒜, glW_snd, ← tv_crSection K hp hy hym v, cvT_symm_hatV hφ, ← hqw]
  rfl

end ChartData

namespace Perturbation.Change

attribute [local instance] marksFintype

open SFT.Filler ChartData

variable {X : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem)} (C : Change X X X.center_mem Φ₀) {x₀ : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡)

theorem crv_zero (w : (ZSp δ X.hB X.N) 0) : C.crv ht hnat w 0 = X.center := by
  rw [crv, zero_smul, famP_zero, C.f_center, ← center_add_cutV, cutV_center, map_zero, add_zero]

theorem eventually_crv (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (w : (ZSp δ X.hB X.N) 0) : ∀ᶠ t : ℝ in 𝓝 0, X.var (C.famV ht hnat (t • w)) = C.crv ht hnat w t ∧ C.crv ht hnat w t ∈ X.O :=
  ((tendsto_smul_zero w).eventually (C.eventually_famV ht hnat h)).mono fun _ h => h.2

/-- The curve is continuous at `0`. -/
theorem tendsto_crv (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (w : (ZSp δ X.hB X.N) 0) : Tendsto (C.crv ht hnat w) (𝓝 0) (𝓝 X.center) := by
  have h1 := (((X.isScSmooth_var h).isSc1.isSc0.continuousOn_base.continuousAt (X.isOpen_varDom.mem_nhds X.zero_mem_varDom)).tendsto)
  rw [X.var_zero] at h1
  have h2 : Tendsto (C.famV ht hnat) (𝓝 0) (𝓝 0) := by
    have := ((C.isScSmooth_famV ht hnat h).isSc1.isSc0.continuousOn_base.continuousAt ((C.isOpen_famDom h).mem_nhds C.zero_mem_famDom)).tendsto
    rwa [C.famV_zero] at this
  exact ((h1.comp h2).comp (tendsto_smul_zero w)).congr' ((C.eventually_crv ht hnat h w).mono fun _ h => h.1)

/-- **The derivative of the values of the section** along `crv w`. -/
theorem hasDerivAt_sec (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (w : (ZSp δ X.hB X.N) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    {S' : E2 →L[ℝ] Cx (RN X.N)} (hS : HasDerivAt (fun t => evF 0 y (K.s (C.crv ht hnat w t))) S' 0) (hS0 : evF 0 y (K.s X.center) = 0) (v : E2)
    (hz : X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (jP X X.center y v)) = 0) {a' : ℝ × (Fin X.N → ℝ)}
    (ha : HasDerivAt (fun t : ℝ => X.Srf.d (glW X (C.crv ht hnat w t)) y v + 𝒜.aK (glW X (C.crv ht hnat w t) y).2 (X.Srf.d (glW X (C.crv ht hnat w t)) y (jP X (C.crv ht hnat w t) y v))) a' 0) :
    crdL X.N (S' (chP X X.center y v)) = upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • a') := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hc := C.tendsto_crv ht hnat h w
  have hO := (C.eventually_crv ht hnat h w).mono fun _ h => h.2
  have h00 := C.crv_zero ht hnat w
  -- the left side
  have hχ : ContinuousAt (fun t => chP X (C.crv ht hnat w t) y) 0 := by
    have h1 : ContinuousAt (fun t => shiftJ X.Srf.j (X.strJ (C.crv ht hnat w t).2) y) 0 := by
      have h2 : ContinuousAt (fun v : X.VS => (X.strJ v).J y) X.center.2 := (SmoothFamilyAt.contDiffAt (eventually_strJ K.toFormData X.center_mem).self_of_nhds.1 y).continuousAt
      have h3 : Tendsto (fun t => (C.crv ht hnat w t).2) (𝓝 0) (𝓝 X.center.2) := (continuous_snd.tendsto X.center).comp hc
      have h4 : Tendsto (fun t => (X.strJ (C.crv ht hnat w t).2).J y) (𝓝 0) (𝓝 ((X.strJ X.center.2).J y)) := h2.tendsto.comp h3
      have h5 : ContinuousAt (fun t => (X.strJ (C.crv ht hnat w t).2).J y) 0 := by rw [ContinuousAt, h00]; exact h4
      exact (continuousAt_const.sub ((continuousAt_const (y := X.Srf.j.J y)).clm_comp h5)).const_smul (1 / 2 : ℝ)
    refine h1.congr ?_
    filter_upwards [hO] with t h2
    exact congrArg (fun k => shiftJ X.Srf.j k y) (withK_str h2).symm
  have h1 : HasDerivAt (fun t => evF 0 y (K.s (C.crv ht hnat w t)) (chP X (C.crv ht hnat w t) y v)) (S' (chP X (C.crv ht hnat w 0) y v)) 0 :=
    hasDerivAt_clm_of_zero (L := fun t => ContinuousLinearMap.apply ℝ (Cx (RN X.N)) (chP X (C.crv ht hnat w t) y v)) (f := fun t => evF 0 y (K.s (C.crv ht hnat w t)))
      ((ContinuousLinearMap.continuous _).continuousAt.comp (hχ.clm_apply continuousAt_const)) hS (by rw [h00]; exact hS0)
  have h2 := (crdL X.N).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  -- the right side
  have hw : ContinuousAt (fun t => (glW X (C.crv ht hnat w t) y).2) 0 := by
    have h3 := continuousAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) (z := y) hyp X.v₀
    have h4 : Tendsto (fun t => ((C.crv ht hnat w t).1.2.2, y)) (𝓝 0) (𝓝 (X.v₀, y)) :=
      ((((continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto X.center).comp hc)).prodMk_nhds tendsto_const_nhds
    have h5 : ContinuousAt (fun t => mapOf δ X.𝓕.𝔅 X.L X.hB (C.crv ht hnat w t).1.2.2 y) 0 := by
      have h6 := h3.tendsto.comp h4
      rw [ContinuousAt, h00]; exact h6
    have h7 : (fun t => (glW X (C.crv ht hnat w t) y).2) = fun t => ((cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (C.crv ht hnat w t).1.2.2 y)).2 := funext fun t => congrArg Prod.snd (glW_cutP ht hnat _ hyp)
    rw [h7]
    exact (continuous_snd.comp (cvT X.N).symm.continuous).continuousAt.comp h5
  have hL : ContinuousAt (fun t => upC 𝒜.aP 𝒜.aK (glW X (C.crv ht hnat w t) y).2) 0 := by
    have h3 : Continuous fun q => upC 𝒜.aP 𝒜.aK q := by
      have h5 := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) ℝ).continuous.comp (𝒜.contDiff_aP.continuous.prodMk 𝒜.contDiff_aK.continuous.neg)
      exact h5
    exact h3.continuousAt.comp hw
  have hval : ∀ᶠ t in 𝓝 (0 : ℝ), crdL X.N (evF 0 y (K.s (C.crv ht hnat w t)) (chP X (C.crv ht hnat w t) y v)) = upC 𝒜.aP 𝒜.aK (glW X (C.crv ht hnat w t) y).2
      ((1 / 2 : ℝ) • (X.Srf.d (glW X (C.crv ht hnat w t)) y v + 𝒜.aK (glW X (C.crv ht hnat w t) y).2 (X.Srf.d (glW X (C.crv ht hnat w t)) y (jP X (C.crv ht hnat w t) y v)))) := by
    filter_upwards [hO] with t h3 using crdL_evF K 𝒜 h3 hy (mem_mid_of_zero _ hy) v
  have h3 : HasDerivAt (fun t => upC 𝒜.aP 𝒜.aK (glW X (C.crv ht hnat w t) y).2 ((1 / 2 : ℝ) • (X.Srf.d (glW X (C.crv ht hnat w t)) y v + 𝒜.aK (glW X (C.crv ht hnat w t) y).2 (X.Srf.d (glW X (C.crv ht hnat w t)) y (jP X (C.crv ht hnat w t) y v)))))
      (upC 𝒜.aP 𝒜.aK (glW X (C.crv ht hnat w 0) y).2 ((1 / 2 : ℝ) • a')) 0 :=
    hasDerivAt_clm_of_zero (L := fun t => upC 𝒜.aP 𝒜.aK (glW X (C.crv ht hnat w t) y).2) hL (ha.const_smul (1 / 2 : ℝ)) (by rw [h00, hz, smul_zero])
  have h4 := h2.unique (h3.congr_of_eventuallyEq hval)
  rw [h00] at h4
  exact h4

/-- The section along the variations is sc-smooth. -/
theorem isScSmooth_sec (K : X.CRData) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) :=
  isScSmooth_comp_retraction X.isOpen_varDom (X.isScSmooth_var h) X.retr K.smooth fun u hu => X.var_mem hu

/-- **The derivative of a map along the variations** `famV (t w)`. -/
theorem hasDerivAt_famV (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {w : (ZSp δ X.hB X.N) 0} (hw : w ∈ (ZSp δ X.hB X.N).smooth) {G : ScBanach} {U : Set (X.Var 0)} (hU : IsOpen U) (hU0 : 0 ∈ U) {g : X.Var 0 → G 0} (hg : IsScSmooth (E := X.Var) (F := G) U g) :
    HasDerivAt (fun t : ℝ => g (C.famV ht hnat (t • w))) (scDeriv (E := X.Var) (F := G) U g 0 (scDeriv (E := ZSp δ X.hB X.N) (F := X.Var) C.famDom (C.famV ht hnat) 0 w)) 0 :=
  hasDerivAt_sc_comp (C.isOpen_famDom h) C.zero_mem_famDom (C.isScSmooth_famV ht hnat h) (C.famV_zero ht hnat) hU hU0 hg hw

/-- At the centre the coordinates of the fibres are the identity. -/
theorem chP_center (y : X.Srf.S) (v : E2) : chP X X.center y v = v := by
  have h1 : shiftJ X.Srf.j (MultiDisks.withK (X.str X.center)).j y = shiftJ X.Srf.j (X.strJ 0) y := congrArg (fun k => shiftJ X.Srf.j k y) (withK_str X.center_mem)
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).trans (chV_zero y v)

theorem jP_center (y : X.Srf.S) : jP X X.center y = X.Srf.j.J y :=
  (congrArg (fun k => k.J y) (withK_str X.center_mem)).trans (strJ_zero y)

/-- The section vanishes at the centre where the centre solves the equation. -/
theorem evF_center (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (h0 : ∀ v, X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (X.Srf.j.J y v)) = 0) :
    evF 0 y (K.s X.center) = 0 := ContinuousLinearMap.ext fun v => (crdL X.N).injective (by
  have h1 := crdL_evF K 𝒜 X.center_mem hy (mem_mid_of_zero X.v₀ hy) v
  rw [chP_center, jP_center, h0, smul_zero, map_zero] at h1
  exact h1.trans (map_zero _).symm)

/-- The linearized operator in the ambient coordinates, for the field `ξ` along the centre. -/
def linV (𝒜 : Ambient J (emC X.L)) (ξ : X.Srf.S → ℝ × (Fin X.N → ℝ)) (y : X.Srf.S) (v : E2) : ℝ × (Fin X.N → ℝ) :=
  X.Srf.d ξ y v + (fderiv ℝ 𝒜.aK (glW X X.center y).2 (ξ y).2 (X.Srf.d (glW X X.center) y (X.Srf.j.J y v)) + 𝒜.aK (glW X X.center y).2 (X.Srf.d ξ y (X.Srf.j.J y v)))

/-- **The derivative of the section along the variation `D famV(0) w`**, on `U`. -/
theorem evF_scDeriv_famV (hΦ : ∀ z, Φ₀.φ.φ z = z) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {w : (ZSp δ X.hB X.N) 0} (hw : w ∈ (ZSp δ X.hB X.N).smooth) {y : (NodedSurface.sigma X.Y).S} (hyU : y ∈ connectedComponent x₀)
    (hy : y ∉ (endSystem δ X.hB).pts) (h0 : ∀ᶠ x in 𝓝 y, ∀ v, X.Srf.d (glW X X.center) x v + 𝒜.aK (glW X X.center x).2 (X.Srf.d (glW X X.center) x (X.Srf.j.J x v)) = 0)
    {ξ : X.Srf.S → ℝ × (Fin X.N → ℝ)} (hξ : ∀ᶠ x in 𝓝 y, HasDerivAt (fun t : ℝ => (cvT X.N).symm (uOf (X.famP (t • w)) x)) (ξ x) 0) (hξd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ξ y) (v : E2) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (scDeriv (E := ZSp δ X.hB X.N) (F := X.Var) C.famDom (C.famV ht hnat) 0 w)) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • linV 𝒜 ξ y v) := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h1 := C.hasDerivAt_famV ht hnat h hw X.isOpen_varDom X.zero_mem_varDom (isScSmooth_sec K h)
  have h2 := (evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun t => evF 0 y (K.s (C.crv ht hnat w t))) ((C.eventually_crv ht hnat h w).mono fun t h => congrArg (fun p => evF 0 y (K.s p)) h.1.symm)
  have h4 := C.hasDerivAt_sec ht hnat K 𝒜 h w hy h3 (evF_center K 𝒜 hy h0.self_of_nhds) v (by rw [jP_center]; exact h0.self_of_nhds v) (C.hasDerivAt_value ht hnat hΦ 𝒜 h hw hyU hyp h0 hξ hξd v)
  rw [chP_center] at h4
  exact h4

end Perturbation.Change

end SFT
