import SFT.Invariance.ConstSphereKernel

/-!
# The kernel of the linearization on a component with a constant map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 12, §18.3.

Let `C` be a connected component of the domain at the centre of a chart, without punctures and nodal points, on which the map is constant. No disc at a puncture or a nodal point meets `C`, so on `C` the glued map is the map, and the linearization of the section on `C` is the operator of the constant map.

* **`ChartData.evF_scDeriv_on`**: the derivative of the values of the section at the points of `C` along a variation.
* **`ChartData.exists_const_of_scDeriv_eq_zero`**: if the derivative of the section along a variation is `0` on `C`, then the field of the variation is constant on `C` and tangent to `ℝ × Q`; if the anchor points of the floor lie on `C`, then the `ℝ`-component is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap SumV sumCS)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- **An open and closed set of the domain at the centre without punctures and nodal points.** -/
structure IsFreeSet (X : ChartData δ) (C : Set X.Srf.S) : Prop where
  clopen : IsClopen C
  punct : ∀ x ∈ C, x ∉ X.B.punct
  nodal : ∀ x ∈ C, x ∉ (NodedSurface.sigma X.Y).nodalPts

variable {C : Set X.Srf.S} (hC : X.IsFreeSet C)
include hC

namespace IsFreeSet

theorem notMem_pts {y : X.Srf.S} (hy : y ∈ C) : y ∉ (endSystem δ X.hB).pts := fun h => ((mem_pts_iff X.hB).1 h).elim (hC.punct y hy) (hC.nodal y hy)

/-- The discs do not meet `C`. -/
theorem disjoint_disc {z : X.Srf.S} (hz : z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) : Disjoint ((X.𝓕.𝔅.chart z).symm '' closedBall 0 1) C := by
  have h1 := X.𝓕.𝔅.isHolChart hz
  have h2 : IsPreconnected ((X.𝓕.𝔅.chart z).symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((X.𝓕.𝔅.chart z).continuousOn_symm.mono h1.2)
  exact disjoint_left.2 fun x hx hxC => hz.elim (hC.punct z (h2.subset_isClopen hC.clopen ⟨x, hx, hxC⟩ (X.𝓕.𝔅.mem_disc hz))) (hC.nodal z (h2.subset_isClopen hC.clopen ⟨x, hx, hxC⟩ (X.𝓕.𝔅.mem_disc hz)))

/-- The points of `C` do not lie in the discs which are glued. -/
theorem offGlued (x : (GSp δ X.hB X.N) 0) {y : X.Srf.S} (hy : y ∈ C) : OffGlued X.𝓕.𝔅 x y := fun j _ b h =>
  disjoint_left.1 (hC.disjoint_disc (Or.inr ⟨_, pairPt_nodes' j b, Sym2.mem_mk_left _ _⟩)) h hy

theorem mem_mid {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∈ C) : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1) := fun i hi b hb =>
  disjoint_left.1 (hC.disjoint_disc (Or.inr (nodePt_nodal X.hB (i, b)))) (image_mono (closedBall_subset_closedBall (Necks.exp_le_one (Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom hp)) i hi))) hb) hy

/-- On `C` the glued map is the map. -/
theorem glW_eq {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : X.Srf.S} (hy : y ∈ C) : glW X p y = (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y) :=
  congrArg (cvT X.N).symm (ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr (X.𝓕.agrees_parO p) (hC.offGlued p.1 hy) (hC.punct y hy))

end IsFreeSet

/-- The derivative of the values of the section along a smooth variation. -/
theorem evF_scDeriv_on_smooth [CompactSpace Q] (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) {y : X.Srf.S} (h0 : (bld X.hB).crSection δ y = 0) (hyC : y ∈ C) (v : E2)
    {u : X.Var 0} (hu : u ∈ X.Var.smooth) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) := by
  let _ := X.hB.fintypeFree
  have hy : y ∉ (endSystem δ X.hB).pts := hC.notMem_pts hyC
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
  have hgn : ∀ᶠ x in 𝓝 y, x ∈ C := hC.clopen.isOpen.mem_nhds hyC
  have hgl : ∀ᶠ t : ℝ in 𝓝 0, glW X (X.var (t • u)) =ᶠ[𝓝 y] fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (t • u)).1.2.2 x) := hO.mono fun t ht' => hgn.mono fun x hx => hC.glW_eq ht' (X.var_r _) hx
  have hD0 : D 0 = X.Srf.d (glW X X.center) y := by
    have h2 : (fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var ((0 : ℝ) • u)).1.2.2 x)) =ᶠ[𝓝 y] glW X X.center := hgl.self_of_nhds.symm.trans (Eventually.of_forall fun x => by rw [c0])
    exact h2.mfderiv_eq
  have hm0 : ((cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var ((0 : ℝ) • u)).1.2.2 y)).2 = (glW X X.center y).2 := by rw [e1, glW_center hyp]
  have b3 : (X.strJ (X.var ((0 : ℝ) • u)).2).J y v = X.Srf.j.J y v := by rw [e2, strJ_zero]
  have k5 := hasDerivAt_cr_terms k1 hD0 k2 hm0 (𝒜.contDiff_aK.differentiable (by simp) _) k3 b3 v
  have hz : X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (jP X X.center y v)) = 0 := by rw [jP_center]; exact h00 v
  have k6 := hasDerivAt_sec_curve K 𝒜 c0 hct hO hy (hO.mono fun t h1 => hC.mem_mid h1 hyC) (hgl.mono fun t h1 => h1.self_of_nhds) hS (evF_center K 𝒜 hy h00) v hz
    (k5.congr_of_eventuallyEq (by
      filter_upwards [hO, hgl] with t h1 h2
      have b1 : X.Srf.d (glW X (X.var (t • u))) y = D t := h2.mfderiv_eq
      have b2 : jP X (X.var (t • u)) y = (X.strJ (X.var (t • u)).2).J y := congrArg (fun k => k.J y) (withK_str h1)
      rw [b1, b2, h2.self_of_nhds]))
  rw [chP_center] at k6
  rw [linV_eq 𝒜 (hTd _) v]
  exact k6

/-- **The derivative of the section along a variation.** -/
theorem evF_scDeriv_on [CompactSpace Q] (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) {y : X.Srf.S} (h0 : (bld X.hB).crSection δ y = 0) (hyC : y ∈ C) (v : E2)
    (u : X.Var 0) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) := by
  have hy : y ∉ (endSystem δ X.hB).pts := hC.notMem_pts hyC
  have hD : Continuous fun u => scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u := ContinuousLinearMap.continuous _
  have h1 : Continuous fun u => crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) :=
    (crdL X.N).continuous.comp (((evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).continuous.comp (ContinuousLinearMap.continuous _)).clm_apply continuous_const)
  have h2 : Continuous fun u => upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) :=
    (ContinuousLinearMap.continuous _).comp ((((continuous_linV_fldA 𝒜 hy v).comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hD)))).add ((X.defR 𝒜 y v).continuous.comp (continuous_snd.comp hD))).const_smul (1 / 2 : ℝ))
  exact congrFun (Continuous.ext_on (X.Var.dense_smooth 0) h1 h2 fun u hu => evF_scDeriv_on_smooth hC K 𝒜 hl h0 hyC v hu) u

/-- The map at all points has values in `ℝ × Q`. -/
theorem mapOf_mem_range {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : X.Srf.S} (hy : y ∈ C) : (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).2 ∈ range X.L.emb := by
  have h1 := hC.offGlued p.1 hy
  have h2 := glueAt_mem_range hp (X.𝓕.agrees_parO p) (ChartData.mem_dom_of_offGlued (mem_glueDom hp) h1) (hC.punct y hy)
  rwa [ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr (X.𝓕.agrees_parO p) h1 (hC.punct y hy)] at h2

/-- **The fields of the variations are tangent to `ℝ × Q`**. -/
theorem aP_fld_on [CompactSpace Q] (𝒜 : Ambient J (emC X.L)) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {y : X.Srf.S} (hyC : y ∈ C) (u : X.Var 0) : 𝒜.aP (emC X.L (X.B.u y)) (X.fldV u y) = X.fldV u y := by
  have hy := hC.punct y hyC
  have h1 := hasFDerivAt_mapOf_zP hy
  have e0 : (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 y).2 = X.L.emb (X.B.u y) := by rw [X.var_zero]; exact congrArg Prod.snd (X.h₀.1 y hy)
  have h2 : HasFDerivAt (fun p : X.Sp 0 => (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).2) (ContinuousLinearMap.snd ℝ ℝ (RN X.N) ∘L derMap X.𝓕.𝔅 X.L X.v₀ y ∘L X.zP) (X.var 0) := HasFDerivAt.comp (X.var 0) hasFDerivAt_snd h1
  have hR : HasFDerivAt X.R.toFun (fderiv ℝ X.R.toFun (X.L.emb (X.B.u y))) (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 y).2 := by rw [e0]; exact (X.R.smooth.differentiable (by simp) _).hasFDerivAt
  have h3 := HasFDerivAt.comp (g := X.R.toFun) (X.var 0) hR h2
  have h4 := clm_scDeriv_eq X.isOpen_varDom X.zero_mem_varDom X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) (X.isScSmooth_var h) h3 h2 (eventually_var_mem_O.mono fun u hu => X.R.apply_of_mem (mapOf_mem_range hC hu (X.var_r u) hyC)) u
  obtain ⟨η, hη⟩ := X.R.exists_tangent (X.B.u y) h4
  have h5 : X.fldV u y = Ambient.tv (emC X.L) (X.B.u y) (X.fldV u y).1 η := by
    refine Prod.ext rfl ?_
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (emC X.L) (X.B.u y) ((crdN X.N).toContinuousLinearMap ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (X.B.u y) : E →L[ℝ] RN X.N)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, RN X.N)) (X.B.u y) (crdN X.N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt ((X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (crdN X.N) hη).trans (congrArg (fun T : E →L[ℝ] Fin X.N → ℝ => T η) h6.mfderiv).symm
  rw [h5]
  exact 𝒜.aP_tv _ _

/-- **The field of a variation along which the derivative of the section is `0` on `C` is constant on `C`**, and it is tangent to `ℝ × Q`; if there is a floor whose anchor points lie on `C`, then it is tangent to `Q`. Here `C` is connected and the map at the centre is constant on `C`. -/
theorem exists_const_of_scDeriv_eq_zero [CompactSpace Q] (hconn : IsConnected C) {r : ℝ} {q₀ : Q} (hca : ∀ y ∈ C, X.B.a y = r) (hcu : ∀ y ∈ C, X.B.u y = q₀) (hl : ∀ m, (bld X.hB).IsLevel δ m) (hcr : ∀ y ∈ C, (bld X.hB).crSection δ y = 0)
    (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {u : X.Var 0} (hu : ∀ y ∈ C, ∀ v, evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v = 0) :
    ∃ c : ℝ × (Fin X.N → ℝ), 𝒜.aP (emC X.L q₀) c = c ∧ (∀ y ∈ C, X.fldV u y = c) ∧ ∀ i, (∀ x ∈ X.A.Υ i, x ∈ C) → c.1 = 0 := by
  have hnp : ∀ y ∈ C, y ∉ X.B.punct := hC.punct
  set ξ := X.fldV u with hξ
  have hP : ∀ y ∈ C, 𝒜.aP (emC X.L q₀) (ξ y) = ξ y := fun y hy => by
    have := aP_fld_on hC 𝒜 (center_smooth_of_isLevel hl) hy u
    rwa [hcu y hy] at this
  have hdiff : ∀ y ∈ C, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ξ y := fun y hy => mdifferentiableAt_fldA _ (hC.notMem_pts hy)
  have hgl : ∀ y ∈ C, glW X X.center y = (r, emC X.L q₀) := fun y hy => by
    rw [glW_center_eq (hC.punct y hy)]
    exact congrArg₂ (fun a u => (a, emC X.L u)) (hca y hy) (hcu y hy)
  have hev : ∀ y ∈ C, ∀ᶠ x in 𝓝 y, x ∈ C := fun y hy => hC.clopen.isOpen.mem_nhds hy
  have hd0 : ∀ y ∈ C, X.Srf.d (glW X X.center) y = 0 := fun y hy => by
    have h1 : glW X X.center =ᶠ[𝓝 y] fun _ => (r, emC X.L q₀) := (hev y hy).mono hgl
    exact h1.mfderiv_eq.trans mfderiv_const
  -- the differential of a tangent field is tangent
  have hdP : ∀ y ∈ C, ∀ v, 𝒜.aP (emC X.L q₀) (X.Srf.d ξ y v) = X.Srf.d ξ y v := fun y hy v => by
    have h1 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) y (𝒜.aP (emC X.L q₀)).hasFDerivAt.hasMFDerivAt (hdiff y hy).hasMFDerivAt
    have h2 : (𝒜.aP (emC X.L q₀) : ℝ × (Fin X.N → ℝ) → ℝ × (Fin X.N → ℝ)) ∘ ξ =ᶠ[𝓝 y] ξ := (hev y hy).mono hP
    exact (congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T v) (h2.symm.mfderiv_eq.trans h1.mfderiv)).symm
  -- the equation
  have hCR : ∀ y ∈ C, ∀ v, X.Srf.d ξ y v + 𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)) = 0 := fun y hy v => by
    have h1 := evF_scDeriv_on hC K 𝒜 hl (y := y) (hcr y hy) hy v u
    rw [hu y hy v] at h1
    have h2 : upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 ξ y v + X.defR 𝒜 y v (X.dVar u).2)) = 0 := h1.symm.trans (map_zero (crdL X.N))
    have h3 : X.defR 𝒜 y v = 0 := by
      rw [defR, hd0 y hy]; exact ContinuousLinearMap.ext fun _ => map_zero (𝒜.aK (glW X X.center y).2)
    have h4 : linV (X := X) 𝒜 ξ y v = X.Srf.d ξ y v + 𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)) := by
      rw [linV, hd0 y hy, hgl y hy]
      simp
    rw [h3, h4, hgl y hy] at h2
    have h5 := congrArg Prod.fst h2
    have h6 : 𝒜.aP (emC X.L q₀) ((1 / 2 : ℝ) • (X.Srf.d ξ y v + 𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)))) = 0 := by
      have h7 : (0 : X.𝓕.DefPar →L[ℝ] ℝ × (Fin X.N → ℝ)) (X.dVar u).2 = 0 := rfl
      rw [h7, add_zero] at h5
      exact h5
    rw [map_smul, map_add, hdP y hy, Ambient.aP_aK] at h6
    exact (smul_eq_zero.1 h6).resolve_left (by norm_num)
  -- the coordinates
  obtain ⟨g, l, F⟩ := Orientation.exists_constFrame 𝒜 q₀
  have hlg : ∀ v, l (g v) = v := F.inv 0
  have hgl' : ∀ v, g (l v) = 𝒜.aP (emC X.L q₀) v := F.proj 0
  have hKg : ∀ v, 𝒜.aK (emC X.L q₀) (g v) = g ((sumCS (stdCS (n - 1))).J v) := fun v => by
    have h1 : 𝒜.aP (emC X.L q₀) (g v) = g v := by rw [← hgl', hlg]
    rw [← F.complex 0 v]
    change 𝒜.A (emC X.L q₀) (𝒜.aP (emC X.L q₀) (g v)) = _
    rw [h1]
  have hdim : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 * finrank ℂ (CxE n) := by
    have h2 : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 + 2 * (n - 1) :=
      ((WithLp.linearEquiv 2 ℝ (ℂ × GWMemoir.StdE (n - 1))).finrank_eq).trans (by rw [finrank_prod, Complex.finrank_real_complex, GWMemoir.finrank_stdE])
    have h3 := H.one_le
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e, he⟩ := Global.exists_cx_equiv (CxE n) ((sumCS (stdCS (n - 1))).J : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] _) (sumCS (stdCS (n - 1))).sq hdim
  let m : ℝ × (Fin X.N → ℝ) →L[ℝ] CxE n := (e : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n) ∘L l
  have hmK : ∀ w, 𝒜.aP (emC X.L q₀) w = w → m (𝒜.aK (emC X.L q₀) w) = Complex.I • m w := fun w hw => by
    have h1 : w = g (l w) := by rw [hgl', hw]
    change e (l _) = Complex.I • e (l w)
    conv_lhs => rw [h1, hKg, hlg]
    exact he _
  have hm : ∀ y ∈ C, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE n) (fun x => m (ξ x)) y (m ∘L X.Srf.d ξ y) := fun y hy =>
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) y m.hasFDerivAt.hasMFDerivAt (hdiff y hy).hasMFDerivAt
  have hinc : ∀ y, X.Srf.incl hC.clopen y ∈ C := X.Srf.incl_mem hC.clopen
  have hm' : ∀ y, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE n) (fun x => m (ξ (X.Srf.incl hC.clopen x))) y ((m ∘L X.Srf.d ξ (X.Srf.incl hC.clopen y)) ∘L ContinuousLinearMap.id ℝ E2) := fun y =>
    HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (g := fun x => m (ξ x)) y (hm _ (hinc y)) (hasMFDerivAt_pval y)
  have hS : ConnectedSpace (X.Srf.clopen hC.clopen).S := Subtype.connectedSpace hconn
  have hconst := (X.Srf.clopen hC.clopen).eq_const_of_holo (f := fun x => m (ξ (X.Srf.incl hC.clopen x))) (fun y => (hm' y).mdifferentiableAt) fun y v => by
    rw [show (X.Srf.clopen hC.clopen).d (fun x => m (ξ (X.Srf.incl hC.clopen x))) y = (m ∘L X.Srf.d ξ (X.Srf.incl hC.clopen y)) ∘L ContinuousLinearMap.id ℝ E2 from (hm' y).mfderiv]
    change m (X.Srf.d ξ (X.Srf.incl hC.clopen y) ((X.Srf.clopen hC.clopen).j.J y v)) = Complex.I • m (X.Srf.d ξ (X.Srf.incl hC.clopen y) v)
    have h0 : (X.Srf.clopen hC.clopen).j.J y v = X.Srf.j.J (X.Srf.incl hC.clopen y) v := by
      have h1 := (X.Srf.isEmb_incl hC.clopen).holo y v
      have h2 : ∀ w, tm (X.Srf.clopen hC.clopen) X.Srf (X.Srf.incl hC.clopen) y w = w := fun w => congrArg (fun T : E2 →L[ℝ] E2 => T w) (hasMFDerivAt_pval y).mfderiv
      rwa [h2, h2] at h1
    rw [h0]
    have h1 : X.Srf.d ξ (X.Srf.incl hC.clopen y) v = -𝒜.aK (emC X.L q₀) (X.Srf.d ξ (X.Srf.incl hC.clopen y) (X.Srf.j.J (X.Srf.incl hC.clopen y) v)) := eq_neg_of_add_eq_zero_left (hCR _ (hinc y) v)
    rw [h1, map_neg, hmK _ (hdP _ (hinc y) _), smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have hinj : ∀ y ∈ C, ∀ y' ∈ C, ξ y = ξ y' := fun y hy y' hy' => by
    have h1 : l (ξ y) = l (ξ y') := e.injective (hconst ⟨y, hy⟩ ⟨y', hy'⟩)
    rw [← hP y hy, ← hP y' hy', ← hgl', ← hgl', h1]
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  refine ⟨ξ x₀, hP x₀ hx₀, fun y hy => hinj y hy x₀ hx₀, fun i hi => ?_⟩
  have h1 := sum_fld_anchor (center_smooth_of_isLevel hl) i u
  rw [Finset.sum_congr rfl fun x hx => congrArg Prod.fst (hinj x (hi x hx) x₀ hx₀), Finset.sum_const, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X.A.nonempty i)))

end ChartData

end SFT
