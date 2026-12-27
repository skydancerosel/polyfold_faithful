import SFT.Hamiltonian.ConstVarTangent
import SFT.Building.BuildingTheorem

/-!
# The derivative of the section in a chart without nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3.

If the domain at the centre of a chart has no nodes, nothing is glued, and the formulas for the derivative of the section along the variations of the centre hold at all points of the surface where the centre is `J̃`-holomorphic, and not only on the trivial cylinders:
* **`ChartData.evF_scDeriv_free`**: the derivative of the section along a variation is given by the linearized operator, applied to the field of the variation, and by the derivative of the complex structure of the domain;
* **`ChartData.aP_fld_free`**: the field of a variation is tangent to `ℝ × Q`.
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

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- Without nodes there are no discs which are glued. -/
theorem offGlued_free (hX : (NodedSurface.sigma X.Y).nodes = ∅) (x : (GSp δ X.hB X.N) 0) (y : X.Srf.S) : OffGlued X.𝓕.𝔅 x y := fun j => absurd (hX ▸ pairPt_nodes j) (notMem_empty _)

theorem mem_mid_of_nodes (hX : (NodedSurface.sigma X.Y).nodes = ∅) (a) (y : X.Srf.S) : y ∈ (X.𝓕.𝔅.necks X.hB).mid a := fun i => absurd i.2 (eq_empty_iff_forall_notMem.1 hX _)

/-- Without nodes the glued map is the map. -/
theorem glW_free (hX : (NodedSurface.sigma X.Y).nodes = ∅) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : glW X p y = (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y) :=
  congrArg (cvT X.N).symm (ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr (X.𝓕.agrees_parO p) (offGlued_free hX p.1 y) hy)

/-- The derivative of the values of the section along a smooth variation. -/
theorem evF_scDeriv_free_smooth [CompactSpace Q] (hX : (NodedSurface.sigma X.Y).nodes = ∅) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) {y : X.Srf.S} (h0 : (bld X.hB).crSection δ y = 0) (hy : y ∉ (endSystem δ X.hB).pts) (v : E2)
    {u : X.Var 0} (hu : u ∈ X.Var.smooth) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) := by
  let _ := X.hB.fintypeFree
  have h := center_smooth_of_isLevel hl
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h00 := glW_holo 𝒜 hl hy h0
  have hJ : HasFDerivAt (fun η : X.VS => (X.strJ η).J y) (fderiv ℝ (fun η : X.VS => (X.strJ η).J y) 0) 0 :=
    ((SmoothFamilyAt.contDiffAt (eventually_strJ K.toFormData X.center_mem).self_of_nhds.1 y).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Td, hTd⟩ := exists_dFld X.𝓕.𝔅 X.L X.v₀ hy
  let P1 : X.Sp 0 →L[ℝ] (ZSp δ X.hB X.N) 0 := ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _
  let P2 : X.Sp 0 →L[ℝ] X.𝓕.DefPar := ContinuousLinearMap.snd ℝ _ _
  have hc := hasDerivAt_sc_line X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) hu
  set w := scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u
  have c0 : X.var ((0 : ℝ) • u) = X.center := by rw [zero_smul, X.var_zero]
  have hct : Tendsto (fun t : ℝ => X.var (t • u)) (𝓝 0) (𝓝 X.center) := by have := hc.continuousAt.tendsto; rwa [c0] at this
  have hO : ∀ᶠ t : ℝ in 𝓝 0, X.var (t • u) ∈ X.O := ((tendsto_line u).eventually (show ∀ᶠ u in 𝓝 (0 : X.Var 0), u ∈ X.varDom from X.isOpen_varDom.mem_nhds X.zero_mem_varDom)).mono fun t ht => X.var_mem ht
  have hS := (evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_sc_line X.isOpen_varDom X.zero_mem_varDom (K.isScSmooth_var h) hu)
  -- the ingredients
  have hc1 : HasDerivAt (fun t : ℝ => (X.var (t • u)).1.2.2) w.1.2.2 0 := P1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hc2 : HasDerivAt (fun t : ℝ => (X.var (t • u)).2) w.2 0 := P2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have e1 : (X.var ((0 : ℝ) • u)).1.2.2 = X.v₀ := by rw [c0]; rfl
  have e2 : (X.var ((0 : ℝ) • u)).2 = 0 := by rw [c0]; rfl
  let D : ℝ → E2 →L[ℝ] ℝ × (Fin X.N → ℝ) := fun t => X.Srf.d (fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (t • u)).1.2.2 x)) y
  have k0 : ∀ v, HasDerivAt (fun t : ℝ => D t v) (Td w.1.2.2 v) 0 := fun v => by
    obtain ⟨S1, hS1, hS1'⟩ := hasFDerivAt_d_mapOf X.𝓕.𝔅 X.L X.v₀ hy v
    have := hS1.comp_hasDerivAt_of_eq (0 : ℝ) hc1 e1.symm
    rwa [hS1', ← hTd] at this
  have k1 : HasDerivAt D (Td w.1.2.2) 0 := hasDerivAt_clm_of_apply k0
  have k2 : HasDerivAt (fun t : ℝ => ((cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (t • u)).1.2.2 y)).2) (fldA X.𝓕.𝔅 X.L X.v₀ w.1.2.2 y).2 0 := by
    have a1 := (hasFDerivAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) X.v₀ hyp).comp_hasDerivAt_of_eq (0 : ℝ) hc1 e1.symm
    exact (ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ) ∘L (cvT X.N).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) a1
  have k3 : HasDerivAt (fun t : ℝ => (X.strJ (X.var (t • u)).2).J y v) ((fderiv ℝ (fun η : X.VS => (X.strJ η).J y) 0 : X.VS →L[ℝ] E2 →L[ℝ] E2) w.2 v) 0 := by
    have a1 := hJ.comp_hasDerivAt_of_eq (0 : ℝ) hc2 e2.symm
    have a2 := a1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    rw [map_zero, add_zero] at a2
    exact a2
  have hgn : ∀ᶠ x in 𝓝 y, x ∉ X.B.punct := X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hyp
  have hgl : ∀ᶠ t : ℝ in 𝓝 0, glW X (X.var (t • u)) =ᶠ[𝓝 y] fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (t • u)).1.2.2 x) := hO.mono fun t ht' => hgn.mono fun x hx => glW_free hX ht' (X.var_r _) hx
  have hD0 : D 0 = X.Srf.d (glW X X.center) y := by
    have h2 : (fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var ((0 : ℝ) • u)).1.2.2 x)) =ᶠ[𝓝 y] glW X X.center := hgl.self_of_nhds.symm.trans (Eventually.of_forall fun x => by rw [c0])
    exact h2.mfderiv_eq
  have hm0 : ((cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var ((0 : ℝ) • u)).1.2.2 y)).2 = (glW X X.center y).2 := by rw [e1, glW_center hyp]
  have b3 : (X.strJ (X.var ((0 : ℝ) • u)).2).J y v = X.Srf.j.J y v := by rw [e2, strJ_zero]
  have k5 := hasDerivAt_cr_terms k1 hD0 k2 hm0 (𝒜.contDiff_aK.differentiable (by simp) _) k3 b3 v
  have hz : X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (jP X X.center y v)) = 0 := by rw [jP_center]; exact h00 v
  have k6 := hasDerivAt_sec_curve K 𝒜 c0 hct hO hy (hO.mono fun t h1 => mem_mid_of_nodes hX _ y) (hgl.mono fun t h1 => h1.self_of_nhds) hS (evF_center K 𝒜 hy h00) v hz
    (k5.congr_of_eventuallyEq (by
      filter_upwards [hO, hgl] with t h1 h2
      have b1 : X.Srf.d (glW X (X.var (t • u))) y = D t := h2.mfderiv_eq
      have b2 : jP X (X.var (t • u)) y = (X.strJ (X.var (t • u)).2).J y := congrArg (fun k => k.J y) (withK_str h1)
      rw [b1, b2, h2.self_of_nhds]))
  rw [chP_center] at k6
  rw [linV_eq 𝒜 (hTd _) v]
  exact k6

/-- **The derivative of the section along a variation.** -/
theorem evF_scDeriv_free [CompactSpace Q] (hX : (NodedSurface.sigma X.Y).nodes = ∅) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) {y : X.Srf.S} (h0 : (bld X.hB).crSection δ y = 0) (hy : y ∉ (endSystem δ X.hB).pts) (v : E2)
    (u : X.Var 0) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) := by
  have hD : Continuous fun u => scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u := ContinuousLinearMap.continuous _
  have h1 : Continuous fun u => crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) :=
    (crdL X.N).continuous.comp (((evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).continuous.comp (ContinuousLinearMap.continuous _)).clm_apply continuous_const)
  have h2 : Continuous fun u => upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) :=
    (ContinuousLinearMap.continuous _).comp ((((continuous_linV_fldA 𝒜 hy v).comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hD)))).add ((X.defR 𝒜 y v).continuous.comp (continuous_snd.comp hD))).const_smul (1 / 2 : ℝ))
  exact congrFun (Continuous.ext_on (X.Var.dense_smooth 0) h1 h2 fun u hu => evF_scDeriv_free_smooth hX K 𝒜 hl h0 hy v hu) u

/-- The map at all points has values in `ℝ × Q`. -/
theorem mapOf_free_mem_range (hX : (NodedSurface.sigma X.Y).nodes = ∅) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : X.Srf.S} (hy : y ∉ X.B.punct) : (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).2 ∈ range X.L.emb := by
  have h1 := offGlued_free hX p.1 y
  have h2 := glueAt_mem_range hp (X.𝓕.agrees_parO p) (ChartData.mem_dom_of_offGlued (mem_glueDom hp) h1) hy
  rwa [ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr (X.𝓕.agrees_parO p) h1 hy] at h2

/-- **The fields of the variations are tangent to `ℝ × Q`**. -/
theorem aP_fld_free [CompactSpace Q] (hX : (NodedSurface.sigma X.Y).nodes = ∅) (𝒜 : Ambient J (emC X.L)) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {y : X.Srf.S} (hy : y ∉ X.B.punct) (u : X.Var 0) : 𝒜.aP (emC X.L (X.B.u y)) (X.fldV u y) = X.fldV u y := by
  have h1 := hasFDerivAt_mapOf_zP hy
  have e0 : (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 y).2 = X.L.emb (X.B.u y) := by rw [X.var_zero]; exact congrArg Prod.snd (X.h₀.1 y hy)
  have h2 : HasFDerivAt (fun p : X.Sp 0 => (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).2) (ContinuousLinearMap.snd ℝ ℝ (RN X.N) ∘L derMap X.𝓕.𝔅 X.L X.v₀ y ∘L X.zP) (X.var 0) := HasFDerivAt.comp (X.var 0) hasFDerivAt_snd h1
  have hR : HasFDerivAt X.R.toFun (fderiv ℝ X.R.toFun (X.L.emb (X.B.u y))) (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 y).2 := by rw [e0]; exact (X.R.smooth.differentiable (by simp) _).hasFDerivAt
  have h3 := HasFDerivAt.comp (g := X.R.toFun) (X.var 0) hR h2
  have h4 := clm_scDeriv_eq X.isOpen_varDom X.zero_mem_varDom X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) (X.isScSmooth_var h) h3 h2 (eventually_var_mem_O.mono fun u hu => X.R.apply_of_mem (mapOf_free_mem_range hX hu (X.var_r u) hy)) u
  obtain ⟨η, hη⟩ := X.R.exists_tangent (X.B.u y) h4
  have h5 : X.fldV u y = Ambient.tv (emC X.L) (X.B.u y) (X.fldV u y).1 η := by
    refine Prod.ext rfl ?_
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (emC X.L) (X.B.u y) ((crdN X.N).toContinuousLinearMap ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (X.B.u y) : E →L[ℝ] RN X.N)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, RN X.N)) (X.B.u y) (crdN X.N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt ((X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (crdN X.N) hη).trans (congrArg (fun T : E →L[ℝ] Fin X.N → ℝ => T η) h6.mfderiv).symm
  rw [h5]
  exact 𝒜.aP_tv _ _

end ChartData

end SFT
