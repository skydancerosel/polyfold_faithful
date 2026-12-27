import SFT.Perturbation.ProductPositionCylVarField
import SFT.Perturbation.ProductPositionPiece

/-!
# The derivative of the section along the variations of a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3.

`X` is a chart at a building with all levels which is holomorphic on its trivial cylinders, `U` one of them, and `D famV(0) w` the variation given by a field `w` in the space of maps.

* `retA`: the differential of the projection onto `ℝ × Q` along the building, in ambient coordinates; it fixes the tangent fields.
* **`Change.evF_scDeriv_all`**: the derivative of the section along `D famV(0) w` on `U`, for every `w` of level `0`: the smooth fields are dense.
* **`Change.evF_scDeriv_off`**: it is `0` on the other trivial cylinders. **`Change.scDeriv_varb_famV`**: the parts without trivial cylinders do not change.
* **`Change.evF_scDeriv_of_form`**: for the field of a form `ε` the derivative on `U` is `ε`.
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

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The product rule on a surface. -/
theorem d_clm_apply {S : NodedSurface} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : S.S → V →L[ℝ] V} {h : S.S → V} {y : S.S} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) g y) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) h y) (v : E2) :
    S.d (fun x => g x (h x)) y v = g y (S.d h y v) + S.d g y v (h y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, (V →L[ℝ] V) × V) (fun x => (g x, h x)) y := hg.prodMk_space hh
  set d := S.d (fun x => (g x, h x)) y with hd
  have h1' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, (V →L[ℝ] V) × V) (fun x => (g x, h x)) y d := h1.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) g y (ContinuousLinearMap.fst ℝ (V →L[ℝ] V) V ∘L d) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, (V →L[ℝ] V) × V)) (g := Prod.fst) y (ContinuousLinearMap.fst ℝ (V →L[ℝ] V) V).hasFDerivAt.hasMFDerivAt h1'
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, V) h y (ContinuousLinearMap.snd ℝ (V →L[ℝ] V) V ∘L d) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, (V →L[ℝ] V) × V)) (g := Prod.snd) y (ContinuousLinearMap.snd ℝ (V →L[ℝ] V) V).hasFDerivAt.hasMFDerivAt h1'
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => g x (h x)) y ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).deriv (g y, h y) ∘L d) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, (V →L[ℝ] V) × V)) (g := fun p : (V →L[ℝ] V) × V => p.1 p.2) y ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).hasFDerivAt (g y, h y)).hasMFDerivAt h1'
  have e1 : S.d g y v = (d v).1 := congrArg (fun L : E2 →L[ℝ] V →L[ℝ] V => L v) h2.mfderiv
  have e2 : S.d h y v = (d v).2 := congrArg (fun L : E2 →L[ℝ] V => L v) h3.mfderiv
  rw [e1, e2]
  exact congrArg (fun L : E2 →L[ℝ] V => L v) h4.mfderiv

namespace ChartData

variable (X : ChartData δ)

/-- **The differential of `id × R`** along the centre, in ambient coordinates. -/
def retA (y : X.Srf.S) : ℝ × (Fin X.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  (cvT X.N).symm.toContinuousLinearMap ∘L ((ContinuousLinearMap.fst ℝ ℝ (RN X.N)).prod (fderiv ℝ X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N))) ∘L (cvT X.N).toContinuousLinearMap

variable {X}

/-- The derivative of the maps of `famP (t w)`. -/
theorem hasDerivAt_uOf_famP (w : (ZSp δ X.hB X.N) 0) {x : X.Srf.S} (hx : x ∉ X.B.punct) :
    HasDerivAt (fun t : ℝ => (cvT X.N).symm (Perturbation.uOf (X.famP (t • w)) x)) (X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) 0 := by
  let _ := X.hB.fintypeFree
  have h1 := hasFDerivAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) X.v₀ hx
  have h2 : HasDerivAt (fun t : ℝ => X.v₀ + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add X.v₀
  have h3 : HasDerivAt (fun t : ℝ => mapOf δ X.𝓕.𝔅 X.L X.hB (X.v₀ + t • w) x) (derMap X.𝓕.𝔅 X.L X.v₀ x w) 0 := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero])
  have h4 : HasFDerivAt (fun z : ℝ × RN X.N => (cvT X.N).symm (z.1, X.R.toFun z.2)) ((cvT X.N).symm.toContinuousLinearMap ∘L ((ContinuousLinearMap.fst ℝ ℝ (RN X.N)).prod (fderiv ℝ X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x).2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N))))
      (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x) := by
    have a1 : HasFDerivAt X.R.toFun (fderiv ℝ X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x).2) (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x).2 := (X.R.smooth.differentiable (by simp) _).hasFDerivAt
    exact (cvT X.N).symm.toContinuousLinearMap.hasFDerivAt.comp _ (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := X.R.toFun) _ a1 hasFDerivAt_snd))
  have h5 := h4.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by rw [zero_smul, add_zero])
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · exact congrArg (cvT X.N).symm (uOf_famP _ hx)
  · exact congrArg (fun z : ℝ × RN X.N => (cvT X.N).symm (z.1, fderiv ℝ X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x).2 z.2)) ((cvT X.N).apply_symm_apply (derMap X.𝓕.𝔅 X.L X.v₀ x w)).symm

/-- `retA` is smooth. -/
theorem smooth_retA (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ)) ∞ X.retA y := by
  have hy' : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun h1 => hy ((mem_pts_iff X.hB).2 h1)
  have h1 := contMDiffAt_mapOf_line h (w := 0) (Submodule.zero_mem _) hy' 0
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN X.N) ∞ (fun x : X.Srf.S => mapOf δ X.𝓕.𝔅 X.L X.hB (X.v₀ + (0 : ℝ) • (0 : (ZSp δ X.hB X.N) 0)) x) y :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (f := fun x : X.Srf.S => ((0 : ℝ), x)) y h1 (contMDiffAt_const.prodMk contMDiffAt_id)
  rw [smul_zero, add_zero] at h2
  let g : ℝ × RN X.N → ℝ × (Fin X.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ) := fun z => (cvT X.N).symm.toContinuousLinearMap ∘L ((ContinuousLinearMap.fst ℝ ℝ (RN X.N)).prod (fderiv ℝ X.R.toFun z.2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N))) ∘L (cvT X.N).toContinuousLinearMap
  have h3 : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ fun z : ℝ × RN X.N => (cvT X.N).symm.toContinuousLinearMap ∘L ((ContinuousLinearMap.fst ℝ ℝ (RN X.N)).prod (fderiv ℝ X.R.toFun z.2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N))) ∘L (cvT X.N).toContinuousLinearMap
    have a1 : ContDiff ℝ ∞ fun z : ℝ × RN X.N => fderiv ℝ X.R.toFun z.2 := (X.R.smooth.fderiv_right (m := ∞) (by simp)).comp contDiff_snd
    have a2 : ContDiff ℝ ∞ fun z : ℝ × RN X.N => fderiv ℝ X.R.toFun z.2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N) := a1.clm_comp contDiff_const
    have a3 : ContDiff ℝ ∞ fun z : ℝ × RN X.N => (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).prod (fderiv ℝ X.R.toFun z.2 ∘L ContinuousLinearMap.snd ℝ ℝ (RN X.N)) := by
      have a4 := (contDiff_const (c := ContinuousLinearMap.inl ℝ ℝ (RN X.N) ∘L ContinuousLinearMap.fst ℝ ℝ (RN X.N))).add ((contDiff_const (c := ContinuousLinearMap.inr ℝ ℝ (RN X.N))).clm_comp a2)
      refine (congrArg (ContDiff ℝ ∞) (funext fun z => ContinuousLinearMap.ext fun x => ?_)).mp a4
      exact (Prod.ext (add_zero _) (zero_add _) : ((x.1, 0) : ℝ × RN X.N) + (0, fderiv ℝ X.R.toFun z.2 x.2) = (x.1, fderiv ℝ X.R.toFun z.2 x.2))
    exact contDiff_const.clm_comp (a3.clm_comp contDiff_const)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN X.N)) (g := g) y h3.contMDiff.contMDiffAt h2

/-- `retA` fixes the tangent vectors. -/
theorem retA_tangent (𝒜 : Ambient J (emC X.L)) {y : X.Srf.S} (hy : y ∉ X.B.punct) {ξ : ℝ × (Fin X.N → ℝ)} (hξ : 𝒜.aP (emC X.L (X.B.u y)) ξ = ξ) : X.retA y ξ = ξ := by
  obtain ⟨b, η, rfl⟩ := 𝒜.exists_tv_of hξ
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (X.B.u y) ((crdN X.N).symm.toContinuousLinearMap ∘L tanMap E (emC X.L) (X.B.u y)) := by
    have h2 := HasMFDerivAt.comp (I' := 𝓘(ℝ, Fin X.N → ℝ)) (X.B.u y) (crdN X.N).symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt (𝒜.hasMFDerivAt_emb (X.B.u y))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ((crdN X.N).symm_apply_apply _).symm)
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (X.B.u y) (fderiv ℝ X.R.toFun (X.L.emb (X.B.u y)) ∘L ((crdN X.N).symm.toContinuousLinearMap ∘L tanMap E (emC X.L) (X.B.u y))) :=
    (HasMFDerivAt.comp (I' := 𝓘(ℝ, RN X.N)) (X.B.u y) (X.R.smooth.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt h1).congr_of_eventuallyEq (Eventually.of_forall fun q => (X.R.apply_emb q).symm)
  have h3 : fderiv ℝ X.R.toFun (X.L.emb (X.B.u y)) ((crdN X.N).symm (tanMap E (emC X.L) (X.B.u y) η)) = (crdN X.N).symm (tanMap E (emC X.L) (X.B.u y) η) :=
    congrArg (fun T : E →L[ℝ] RN X.N => T η) (h2.mfderiv.symm.trans h1.mfderiv)
  have h4 : (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 = X.L.emb (X.B.u y) := congrArg Prod.snd (X.h₀.1 y hy)
  change (cvT X.N).symm (b, fderiv ℝ X.R.toFun (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 ((crdN X.N).symm (tanMap E (emC X.L) (X.B.u y) η))) = _
  rw [h4, h3]
  exact (cvT X.N).symm_apply_apply (b, tanMap E (emC X.L) (X.B.u y) η)

/-- The field with values in the tangent spaces is differentiable. -/
theorem mdiff_retA_fldA (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y :=
  ((smooth_retA h hy).mdifferentiableAt (by simp)).clm_apply (mdiff_fldA X.𝓕.𝔅 X.L X.v₀ w hy)

/-- The linearization in ambient coordinates depends continuously on the field. -/
theorem continuous_linV (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (𝒜 : Ambient J (emC X.L)) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    Continuous fun w : (ZSp δ X.hB X.N) 0 => Perturbation.Change.linV (X := X) 𝒜 (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y v := by
  obtain ⟨T, hT⟩ := exists_dFld X.𝓕.𝔅 X.L X.v₀ hy
  have h1 : Continuous fun w : (ZSp δ X.hB X.N) 0 => fldA X.𝓕.𝔅 X.L X.v₀ w y := (cvT X.N).symm.continuous.comp (derMap X.𝓕.𝔅 X.L X.v₀ y).continuous
  have h2 : ∀ v, Continuous fun w : (ZSp δ X.hB X.N) 0 => X.Srf.d (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y v := fun v => by
    have e : (fun w : (ZSp δ X.hB X.N) 0 => X.Srf.d (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y v) = fun w => X.retA y (T w v) + X.Srf.d X.retA y v (fldA X.𝓕.𝔅 X.L X.v₀ w y) := funext fun w => by
      rw [hT]; exact d_clm_apply ((smooth_retA h hy).mdifferentiableAt (by simp)) (mdiff_fldA X.𝓕.𝔅 X.L X.v₀ w hy) v
    rw [e]
    exact ((X.retA y).continuous.comp (T.continuous.clm_apply continuous_const)).add ((X.Srf.d X.retA y v).continuous.comp h1)
  have h3 : Continuous fun w : (ZSp δ X.hB X.N) 0 => (X.retA y (fldA X.𝓕.𝔅 X.L X.v₀ w y)).2 := continuous_snd.comp ((X.retA y).continuous.comp h1)
  exact (h2 v).add ((((fderiv ℝ 𝒜.aK (glW X X.center y).2).continuous.comp h3).clm_apply continuous_const).add ((𝒜.aK (glW X X.center y).2).continuous.comp (h2 _)))

/-- The centre in ambient coordinates. -/
theorem glW_center_eq {y : X.Srf.S} (hy : y ∉ X.B.punct) : glW X X.center y = ambMap (emC X.L) X.B.a X.B.u y := by
  rw [glW_center hy, X.h₀.1 y hy]; rfl

theorem glW_center_near {y : X.Srf.S} (hy : y ∉ X.B.punct) : glW X X.center =ᶠ[𝓝 y] ambMap (emC X.L) X.B.a X.B.u := by
  filter_upwards [X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hy] with z hz using glW_center_eq hz

theorem d_glW_center {y : X.Srf.S} (hy : y ∉ X.B.punct) : X.Srf.d (glW X X.center) y = X.Srf.d (ambMap (emC X.L) X.B.a X.B.u) y := (glW_center_near hy).mfderiv_eq

/-- The centre is holomorphic at a point, in ambient coordinates. -/
theorem glW_holo [CompactSpace Q] (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (h0 : (bld X.hB).crSection δ y = 0) (v : E2) :
    X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (X.Srf.j.J y v)) = 0 := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  rw [d_glW_center hyp, glW_center_eq hyp]
  exact ambMap_holo 𝒜 (Building.isSmoothCylMap hl) hy h0 v

end ChartData

/-! ## 2. The derivative along `D famV(0) w` -/

namespace Perturbation.Change

attribute [local instance] marksFintype

open ChartData

variable {X : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem)} (C : Change X X X.center_mem Φ₀) {x₀ : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡)

/-- The variation given by a field `w`. -/
def varF : (ZSp δ X.hB X.N) 0 →L[ℝ] X.Var 0 := scDeriv (E := ZSp δ X.hB X.N) (F := X.Var) C.famDom (C.famV ht hnat) 0

/-- **The derivative of the section along the variation given by `w`**, at the points of `U`. -/
theorem evF_scDeriv_all [CompactSpace Q] (hΦ : ∀ z, Φ₀.φ.φ z = z) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) (h0 : ∀ z, X.B.IsTrivialCyl z → (bld X.hB).crSection δ z = 0) (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hyU : y ∈ connectedComponent x₀)
    (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (C.varF ht hnat w)) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • linV (X := X) 𝒜 (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y v) := by
  have h := center_smooth_of_isLevel hl
  have hn : ∀ᶠ x in 𝓝 y, x ∈ connectedComponent x₀ ∧ x ∉ (endSystem δ X.hB).pts := (show ∀ᶠ x in 𝓝 y, x ∈ connectedComponent x₀ from (isOpen_connectedComponent (x := x₀)).mem_nhds hyU).and (EndSystem.eventually_notMem hy)
  have h1 : Continuous fun w : (ZSp δ X.hB X.N) 0 => crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (C.varF ht hnat w)) v) :=
    (crdL X.N).continuous.comp (((evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).continuous.comp ((ContinuousLinearMap.continuous _).comp (C.varF ht hnat).continuous)).clm_apply continuous_const)
  have h2 : Continuous fun w : (ZSp δ X.hB X.N) 0 => upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • linV (X := X) 𝒜 (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y v) :=
    (ContinuousLinearMap.continuous _).comp ((continuous_linV h 𝒜 hy v).const_smul (1 / 2 : ℝ))
  refine congrFun (Continuous.ext_on ((ZSp δ X.hB X.N).dense_smooth 0) h1 h2 fun w hw => ?_) w
  refine C.evF_scDeriv_famV ht hnat hΦ K 𝒜 h hw hyU hy (hn.mono fun x hx => glW_holo 𝒜 hl hx.2 (h0 x (ht.of_mem hx.1))) (hn.mono fun x hx => hasDerivAt_uOf_famP w fun h1 => hx.2 ((mem_pts_iff X.hB).2 (Or.inl h1))) (mdiff_retA_fldA h w hy) v

/-- **For the field of a form `ε` the derivative of the section is `ε`** on `U`. -/
theorem evF_scDeriv_of_form [CompactSpace Q] (hΦ : ∀ z, Φ₀.φ.φ z = z) (K : X.CRData) (hl : ∀ m, (bld X.hB).IsLevel δ m) (h0 : ∀ z, X.B.IsTrivialCyl z → (bld X.hB).crSection δ z = 0) (ε : (bld X.hB).mu δ 0) :
    ∃ w : (ZSp δ X.hB X.N) 0, ∀ y ∈ connectedComponent x₀, y ∉ (endSystem δ X.hB).pts → ∀ v,
      evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (C.varF ht hnat w)) v = embC X.L.emb J.Jtilde (X.B.u y) (ε.1 y v) := by
  obtain ⟨𝒜⟩ := Fredholm.exists_ambient J (isProperEmbedding_emC (E := E) X.L)
  obtain ⟨w, hw⟩ := exists_fld_of_form X.h₀ 𝒜 hl h0 ht ε
  refine ⟨w, fun y hyU hy v => (crdL X.N).injective ?_⟩
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hn : ∀ᶠ x in 𝓝 y, x ∈ connectedComponent x₀ ∧ x ∉ (endSystem δ X.hB).pts := (show ∀ᶠ x in 𝓝 y, x ∈ connectedComponent x₀ from (isOpen_connectedComponent (x := x₀)).mem_nhds hyU).and (EndSystem.eventually_notMem hy)
  have h1 : (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) =ᶠ[𝓝 y] fldA X.𝓕.𝔅 X.L X.v₀ w := hn.mono fun x hx => retA_tangent 𝒜 (fun h1 => hx.2 ((mem_pts_iff X.hB).2 (Or.inl h1))) (hw x hx.1 hx.2).1
  have h2 : linV (X := X) 𝒜 (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y v = linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w) y v := by
    have e : X.Srf.d (fun x => X.retA x (fldA X.𝓕.𝔅 X.L X.v₀ w x)) y = X.Srf.d (fldA X.𝓕.𝔅 X.L X.v₀ w) y := h1.mfderiv_eq
    have e' : X.retA y (fldA X.𝓕.𝔅 X.L X.v₀ w y) = fldA X.𝓕.𝔅 X.L X.v₀ w y := h1.self_of_nhds
    rw [linV, linV, e]
    beta_reduce
    rw [e']
  have h3 := (hw y hyU hy).2 v
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := K.proper.contMDiff.mdifferentiable (by simp)
  have h4 : 𝒜.aP (glW X X.center y).2 ((1 / 2 : ℝ) • linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w) y v) = hatV E (emC X.L) (X.B.u y) (ε.1 y v) := by
    rw [linV, d_glW_center hyp, glW_center_eq hyp]; exact h3
  have h5 : (glW X X.center y).2 = emC X.L (X.B.u y) := by rw [glW_center_eq hyp]; rfl
  rw [C.evF_scDeriv_all ht hnat hΦ K 𝒜 hl h0 w hyU hy v, h2, crdL_embC hφ 𝒜, upC_apply, h4]
  rw [h5] at h4 ⊢
  have h6 : 𝒜.aK (emC X.L (X.B.u y)) ((1 / 2 : ℝ) • linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w) y v) = 𝒜.aK (emC X.L (X.B.u y)) (hatV E (emC X.L) (X.B.u y) (ε.1 y v)) := by rw [← 𝒜.aK_aP, h4]
  have h7 : 𝒜.aP (emC X.L (X.B.u y)) (hatV E (emC X.L) (X.B.u y) (ε.1 y v)) = hatV E (emC X.L) (X.B.u y) (ε.1 y v) := by rw [← h4, 𝒜.aP_aP]
  have h8 : Ambient.tv (emC X.L) (X.B.u y) (ε.1 y v).1 (ε.1 y v).2 = hatV E (emC X.L) (X.B.u y) (ε.1 y v) := (hatV_eq_tv _ _).symm
  change _ = upC 𝒜.aP 𝒜.aK (emC X.L (X.B.u y)) (Ambient.tv (emC X.L) (X.B.u y) (ε.1 y v).1 (ε.1 y v).2)
  rw [h8, upC_apply, h7]
  exact Prod.ext rfl (congrArg Neg.neg h6)

/-- **The derivative of the section along the variation is `0` on the other trivial cylinders.** -/
theorem evF_scDeriv_off [CompactSpace Q] (K : X.CRData) (hl : ∀ m, (bld X.hB).IsLevel δ m) (h0 : ∀ z, X.B.IsTrivialCyl z → (bld X.hB).crSection δ z = 0) (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hyU : y ∉ connectedComponent x₀) (hyt : X.B.IsTrivialCyl y)
    (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (C.varF ht hnat w)) v = 0 := by
  obtain ⟨𝒜⟩ := Fredholm.exists_ambient J (isProperEmbedding_emC (E := E) X.L)
  have h := center_smooth_of_isLevel hl
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h00 := glW_holo 𝒜 hl hy (h0 y hyt)
  have h1 : Continuous fun w : (ZSp δ X.hB X.N) 0 => evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (C.varF ht hnat w)) v :=
    ((evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).continuous.comp ((ContinuousLinearMap.continuous _).comp (C.varF ht hnat).continuous)).clm_apply continuous_const
  refine congrFun (Continuous.ext_on ((ZSp δ X.hB X.N).dense_smooth 0) h1 (continuous_const (y := (0 : Cx (RN X.N)))) fun w hw => ?_) w
  have h2 := C.hasDerivAt_famV ht hnat h hw X.isOpen_varDom X.zero_mem_varDom (isScSmooth_sec K h)
  have h3 := (evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 := h3.congr_of_eventuallyEq (f₁ := fun t => evF 0 y (K.s (C.crv ht hnat w t))) ((C.eventually_crv ht hnat h w).mono fun t h => congrArg (fun p => evF 0 y (K.s p)) h.1.symm)
  have hoff : ∀ᶠ x in 𝓝 y, x ∉ connectedComponent x₀ ∧ x ∉ X.B.punct := (show ∀ᶠ x in 𝓝 y, x ∉ connectedComponent x₀ from isClosed_connectedComponent.isOpen_compl.mem_nhds hyU).and (X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hyp)
  have hgl : ∀ t, glW X (C.crv ht hnat w t) =ᶠ[𝓝 y] glW X X.center := fun t => hoff.mono fun x hx => by
    rw [glW_center hx.2]
    exact (glW_cutP ht hnat _ hx.2).trans (congrArg (cvT X.N).symm ((uOf_cutP ht hnat _ x).2 hx.1))
  have hj : ∀ᶠ t in 𝓝 (0 : ℝ), jP X (C.crv ht hnat w t) y = X.Srf.j.J y := by
    have a1 := eventually_cutDef_J (q := fun c => (hnat c).choose) (fun c => (hnat c).choose_spec) x₀
    have a2 := (continuous_snd.tendsto X.center).eventually a1
    have a3 := (tendsto_smul_zero w).eventually ((tendsto_famP h).eventually (eventually_nhdsWithin_iff.1 (C.tendsto_f_left.eventually a2)))
    have a4 := (tendsto_smul_zero w).eventually eventually_famP
    filter_upwards [a3, a4, C.eventually_crv ht hnat h w] with t b1 b2 b3
    rw [jP, withK_str b3.2]
    exact ((b1 b2.1 y).2 hyU).trans (strJ_zero y)
  have ha : HasDerivAt (fun t : ℝ => X.Srf.d (glW X (C.crv ht hnat w t)) y v + 𝒜.aK (glW X (C.crv ht hnat w t) y).2 (X.Srf.d (glW X (C.crv ht hnat w t)) y (jP X (C.crv ht hnat w t) y v))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ × (Fin X.N → ℝ))).congr_of_eventuallyEq (hj.mono fun t b1 => ?_)
    have b2 : X.Srf.d (glW X (C.crv ht hnat w t)) y = X.Srf.d (glW X X.center) y := (hgl t).mfderiv_eq
    beta_reduce
    rw [b1, b2, (hgl t).self_of_nhds]
    exact h00 v
  have h5 := C.hasDerivAt_sec ht hnat K 𝒜 h w hy h4 (evF_center K 𝒜 hy h00) v (by rw [jP_center]; exact h00 v) ha
  rw [chP_center, smul_zero, map_zero] at h5
  exact (crdL X.N).injective (h5.trans (map_zero _).symm)

end Perturbation.Change

/-! ## 3. The parts without trivial cylinders -/

section Parts

open Perturbation.Change

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ)
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {hC : C'.IsBuilding 3 (δ.δ 0).δ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC ε) (S' : 𝔮.D'.Dom hβ)

/-- **The parts without trivial cylinders do not change** along the variation given by `w`. -/
theorem scDeriv_varb_varF {Φ₀ : Building.Iso ((D.chart S).glued (D.chart S).center (D.chart S).center_mem) ((D.chart S).glued (D.chart S).center (D.chart S).center_mem)} (C : Perturbation.Change (D.chart S) (D.chart S) (D.chart S).center_mem Φ₀)
    {x₀ : (NodedSurface.sigma Y).S} (ht : B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural ((D.chart S).𝓕.S.G c).𝔡) (h : (D.chart S).v₀ ∈ (ZSp δ (D.chart S).hB (D.chart S).N).smooth) (w : (ZSp δ (D.chart S).hB (D.chart S).N) 0) :
    scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (𝔮.varb S S') 0 (C.varF ht hnat w) = 0 := by
  refine congrFun (Continuous.ext_on ((ZSp δ (D.chart S).hB (D.chart S).N).dense_smooth 0) ((ContinuousLinearMap.continuous _).comp (C.varF ht hnat).continuous) (continuous_const (y := (0 : (𝔮.D'.chart S').Sp 0))) fun w hw => ?_) w
  have h2 := C.hasDerivAt_famV ht hnat h hw (𝔮.isOpen_varbDom S S' h) (𝔮.zero_mem_varbDom S S') (𝔮.isScSmooth_varb S S' h)
  refine h2.unique ((hasDerivAt_const (0 : ℝ) ((𝔮.D'.chart S').center)).congr_of_eventuallyEq ?_)
  filter_upwards [(Perturbation.Change.tendsto_smul_zero w).eventually (C.eventually_famV ht hnat h)] with t h3
  exact 𝔮.varb_cutV S S' ht h3.2.1

end Parts

end SFT
