import SFT.Hamiltonian.ConstVarTools
import SFT.Perturbation.ProductPositionRestrDeriv

/-!
# The derivative of the section on the trivial cylinders, along all variations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3.

* `hasFDerivAt_d_mapOf`: the derivative of the differential of the map in the element of the space of maps;
* `hasDerivAt_sec_curve`: the derivative of the values of the section along a curve of points of the chart;
* **`evF_scDeriv_var`**: at the points of the trivial cylinders the derivative of the section along a variation `u` is given by the linearized operator, applied to the field of `D var(0) u`, and the derivative of the complex structure in the direction of the deformation parameter of `D var(0) u`.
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

/-! ## 1. The differential of the map -/

section MapOf

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0)

/-- **The derivative of `d_y` of the map** in the direction of `w` is the differential of the field of `w`. -/
theorem hasFDerivAt_d_mapOf {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) (v : E2) :
    ∃ T : (ZSp δ hB N) 0 →L[ℝ] ℝ × (Fin N → ℝ), HasFDerivAt (fun ζ : (ZSp δ hB N) 0 => (NodedSurface.sigma Y).d (fun x => (cvT N).symm (mapOf δ 𝔅 L hB ζ x)) y v) T v₀ ∧ ∀ w, T w = (NodedSurface.sigma Y).d (fldA 𝔅 L v₀ w) y v := by
  let _ := hB.fintypeFree
  have hyp : y ∉ B.punct := fun h1 => hy ((mem_pts_iff hB).2 (Or.inl h1))
  obtain ⟨D, hD⟩ := EndSystem.EndBundle.exists_dOp (W := endSystem δ hB) (F := ℝ × RN N) (ℓ := 3) le_rfl hy
  let F : NPar B × (NodedSurface.sigma Y).S → ℝ × (Fin N → ℝ) := fun q => (cvT N).symm (stdMap 𝔅 L q.1 q.2)
  have hF : ∀ m, ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × (Fin N → ℝ)) ∞ F (m, y) := fun m =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN N)) (m, y) (cvT N).symm.contDiff.contMDiff.contMDiffAt (contMDiffAt_stdMap hB (q := (m, y)) hyp)
  have hFd : ∀ m, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (fun x => F (m, x)) y := fun m =>
    (ContMDiffAt.comp (g := F) (f := fun x : (NodedSurface.sigma Y).S => (m, x)) y (hF m) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  obtain ⟨T, hT, hT'⟩ := hasFDerivAt_d_param (hF (ZSp.par v₀)) v
  let D' : (ZSp δ hB N) 0 →L[ℝ] ℝ × (Fin N → ℝ) := (cvT N).symm.toContinuousLinearMap ∘L (ContinuousLinearMap.apply ℝ (ℝ × RN N) v) ∘L D ∘L restZ hB N
  have hev : ∀ ζ : (ZSp δ hB N) 0, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) (fun z => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest ζ)) y := fun ζ => mdiff_of_maps le_rfl (EndSystem.ev_mem _) hy
  have h2 : ∀ ζ : (ZSp δ hB N) 0, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (fun z => (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest ζ))) y
      ((cvT N).symm.toContinuousLinearMap ∘L (NodedSurface.sigma Y).d (fun z => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest ζ)) y) := fun ζ =>
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × RN N)) y (cvT N).symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt (hev ζ).hasMFDerivAt
  have hD' : ∀ ζ : (ZSp δ hB N) 0, D' ζ = (NodedSurface.sigma Y).d (fun z => (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest ζ))) y v := fun ζ => by
    have h3 := congrArg (fun S : E2 →L[ℝ] ℝ × (Fin N → ℝ) => S v) (h2 ζ).mfderiv
    exact (congrArg (fun S : E2 →L[ℝ] ℝ × RN N => (cvT N).symm (S v)) (hD (restZ hB N ζ))).trans h3.symm
  have h1 : (fun ζ : (ZSp δ hB N) 0 => (NodedSurface.sigma Y).d (fun x => (cvT N).symm (mapOf δ 𝔅 L hB ζ x)) y v) = fun ζ => D' ζ + (NodedSurface.sigma Y).d (fun x => F (parZ hB N ζ, x)) y v := funext fun ζ => by
    have e1 : (fun x => (cvT N).symm (mapOf δ 𝔅 L hB ζ x)) = (fun z => (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest ζ))) + fun x => F (parZ hB N ζ, x) := funext fun x => by
      change _ = (cvT N).symm _ + (cvT N).symm _
      rw [← map_add]
      exact congrArg _ (mapOf_eq ..)
    rw [e1, hD']
    exact congrArg (fun S : E2 →L[ℝ] ℝ × (Fin N → ℝ) => S v) ((h2 ζ).mdifferentiableAt.hasMFDerivAt.add (hFd _).hasMFDerivAt).mfderiv
  refine ⟨D' + T ∘L parZ hB N, ?_, fun w => ?_⟩
  · rw [h1]
    exact D'.hasFDerivAt.add (HasFDerivAt.comp (g := fun m => (NodedSurface.sigma Y).d (fun x => F (m, x)) y v) v₀ hT (parZ hB N).hasFDerivAt)
  · have e1 : fldA 𝔅 L v₀ w = (fun z => (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w))) + fldP 𝔅 L v₀ (ZSp.par w) := funext fun x => fldA_eq 𝔅 L v₀ w x
    have e2 : ∀ᶠ x in 𝓝 y, fderiv ℝ (fun a => F (a, x)) (ZSp.par v₀) (ZSp.par w) = fldP 𝔅 L v₀ (ZSp.par w) x := by
      filter_upwards [hB.finite_punct.isClosed.isOpen_compl.mem_nhds hyp] with x hx
      have h3 : HasFDerivAt (fun m : NPar B => stdMap 𝔅 L m x) (fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m x) (ZSp.par v₀)) (ZSp.par v₀) :=
        ((ParField.contDiff_stdMap (𝔅 := 𝔅) (L := L) hx hB).differentiable (by simp) _).hasFDerivAt
      exact congrArg (fun S : NPar B →L[ℝ] ℝ × (Fin N → ℝ) => S (ZSp.par w)) ((cvT N).symm.toContinuousLinearMap.hasFDerivAt.comp (ZSp.par v₀) h3).fderiv
    rw [e1]
    refine Eq.trans ?_ (congrArg (fun S : E2 →L[ℝ] ℝ × (Fin N → ℝ) => S v) ((h2 w).add ((smooth_fldP 𝔅 L v₀ (ZSp.par w) hyp).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv).symm
    refine congrArg₂ (· + ·) ((hD' w).trans (congrArg (fun S : E2 →L[ℝ] ℝ × (Fin N → ℝ) => S v) (h2 w).mfderiv)) ((hT' _).trans ?_)
    exact congrArg (fun S : E2 →L[ℝ] ℝ × (Fin N → ℝ) => S v) (Filter.EventuallyEq.mfderiv_eq e2)

end MapOf

/-- The derivative of a family of linear maps on a space of finite dimension, from the derivatives of its values. -/
theorem hasDerivAt_clm_of_apply {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] {D : ℝ → A →L[ℝ] V} {D' : A →L[ℝ] V} {t : ℝ} (h : ∀ v, HasDerivAt (fun t => D t v) (D' v) t) : HasDerivAt D D' t := by
  let b := Module.finBasis ℝ A
  let l : Fin (Module.finrank ℝ A) → A →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have e : ∀ T : A →L[ℝ] V, T = ∑ i, (ContinuousLinearMap.smulRightL ℝ A V (l i)) (T (b i)) := fun T => by
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_smul T _ _
  rw [e D', show D = fun t => ∑ i, (ContinuousLinearMap.smulRightL ℝ A V (l i)) (D t (b i)) from funext fun t => e (D t)]
  exact HasDerivAt.fun_sum fun i _ => (ContinuousLinearMap.smulRightL ℝ A V (l i)).hasFDerivAt.comp_hasDerivAt t (h (b i))

/-- The derivative of `D_t v + K(m_t) (D_t j_t)`. -/
theorem hasDerivAt_cr_terms {A V W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {D : ℝ → A →L[ℝ] V} {D' d : A →L[ℝ] V} (hD : HasDerivAt D D' 0) (hd : D 0 = d) {m : ℝ → W} {m' q : W} (hm : HasDerivAt m m' 0) (hq : m 0 = q)
    {K : W → V →L[ℝ] V} (hK : DifferentiableAt ℝ K q) {j : ℝ → A} {j' i : A} (hj : HasDerivAt j j' 0) (hi : j 0 = i) (v : A) :
    HasDerivAt (fun t => D t v + K (m t) (D t (j t))) (D' v + (fderiv ℝ K q m' (d i) + K q (D' i)) + K q (d j')) 0 := by
  subst hd hq hi
  have h1 := hD.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have h2 := (hK.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm).clm_apply (hD.clm_apply hj)
  refine (h1.add h2).congr_deriv ?_
  simp only [Function.comp_apply, map_zero, add_zero, map_add]
  abel

namespace ChartData

variable {X : ChartData δ}

/-- **The derivative of the values of the section** along a curve `c` of points of the chart. -/
theorem hasDerivAt_sec_curve (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {c : ℝ → X.Sp 0} (h00 : c 0 = X.center) (hc : Tendsto c (𝓝 0) (𝓝 X.center)) (hO : ∀ᶠ t in 𝓝 0, c t ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hm : ∀ᶠ t in 𝓝 0, y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar (c t).1)) (hg : ∀ᶠ t in 𝓝 0, glW X (c t) y = (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (c t).1.2.2 y))
    {S' : E2 →L[ℝ] Cx (RN X.N)} (hS : HasDerivAt (fun t => evF 0 y (K.s (c t))) S' 0) (hS0 : evF 0 y (K.s X.center) = 0) (v : E2)
    (hz : X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (jP X X.center y v)) = 0) {a' : ℝ × (Fin X.N → ℝ)}
    (ha : HasDerivAt (fun t : ℝ => X.Srf.d (glW X (c t)) y v + 𝒜.aK (glW X (c t) y).2 (X.Srf.d (glW X (c t)) y (jP X (c t) y v))) a' 0) :
    crdL X.N (S' (chP X X.center y v)) = upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • a') := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  -- the left side
  have hχ : ContinuousAt (fun t => chP X (c t) y) 0 := by
    have h1 : ContinuousAt (fun t => shiftJ X.Srf.j (X.strJ (c t).2) y) 0 := by
      have h2 : ContinuousAt (fun v : X.VS => (X.strJ v).J y) X.center.2 := (SmoothFamilyAt.contDiffAt (eventually_strJ K.toFormData X.center_mem).self_of_nhds.1 y).continuousAt
      have h3 : Tendsto (fun t => (c t).2) (𝓝 0) (𝓝 X.center.2) := (continuous_snd.tendsto X.center).comp hc
      have h4 : Tendsto (fun t => (X.strJ (c t).2).J y) (𝓝 0) (𝓝 ((X.strJ X.center.2).J y)) := h2.tendsto.comp h3
      have h5 : ContinuousAt (fun t => (X.strJ (c t).2).J y) 0 := by rw [ContinuousAt, h00]; exact h4
      exact (continuousAt_const.sub ((continuousAt_const (y := X.Srf.j.J y)).clm_comp h5)).const_smul (1 / 2 : ℝ)
    refine h1.congr ?_
    filter_upwards [hO] with t h2
    exact congrArg (fun k => shiftJ X.Srf.j k y) (withK_str h2).symm
  have h1 : HasDerivAt (fun t => evF 0 y (K.s (c t)) (chP X (c t) y v)) (S' (chP X (c 0) y v)) 0 :=
    hasDerivAt_clm_of_zero (L := fun t => ContinuousLinearMap.apply ℝ (Cx (RN X.N)) (chP X (c t) y v)) (f := fun t => evF 0 y (K.s (c t)))
      ((ContinuousLinearMap.continuous _).continuousAt.comp (hχ.clm_apply continuousAt_const)) hS (by rw [h00]; exact hS0)
  have h2 := (crdL X.N).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  -- the right side
  have hw : ContinuousAt (fun t => (glW X (c t) y).2) 0 := by
    have h3 := continuousAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) (z := y) hyp X.v₀
    have h4 : Tendsto (fun t => ((c t).1.2.2, y)) (𝓝 0) (𝓝 (X.v₀, y)) :=
      ((((continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto X.center).comp hc)).prodMk_nhds tendsto_const_nhds
    have h5 : ContinuousAt (fun t => mapOf δ X.𝓕.𝔅 X.L X.hB (c t).1.2.2 y) 0 := by
      have h6 := h3.tendsto.comp h4
      rw [ContinuousAt, h00]; exact h6
    exact ((continuous_snd.comp (cvT X.N).symm.continuous).continuousAt.comp h5).congr (hg.mono fun t ht => congrArg Prod.snd ht.symm)
  have hL : ContinuousAt (fun t => upC 𝒜.aP 𝒜.aK (glW X (c t) y).2) 0 := by
    have h3 : Continuous fun q => upC 𝒜.aP 𝒜.aK q := by
      have h5 := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) ℝ).continuous.comp (𝒜.contDiff_aP.continuous.prodMk 𝒜.contDiff_aK.continuous.neg)
      exact h5
    exact h3.continuousAt.comp hw
  have hval : ∀ᶠ t in 𝓝 (0 : ℝ), crdL X.N (evF 0 y (K.s (c t)) (chP X (c t) y v)) = upC 𝒜.aP 𝒜.aK (glW X (c t) y).2
      ((1 / 2 : ℝ) • (X.Srf.d (glW X (c t)) y v + 𝒜.aK (glW X (c t) y).2 (X.Srf.d (glW X (c t)) y (jP X (c t) y v)))) := by
    filter_upwards [hO, hm] with t h3 h4 using crdL_evF K 𝒜 h3 hy h4 v
  have h3 : HasDerivAt (fun t => upC 𝒜.aP 𝒜.aK (glW X (c t) y).2 ((1 / 2 : ℝ) • (X.Srf.d (glW X (c t)) y v + 𝒜.aK (glW X (c t) y).2 (X.Srf.d (glW X (c t)) y (jP X (c t) y v)))))
      (upC 𝒜.aP 𝒜.aK (glW X (c 0) y).2 ((1 / 2 : ℝ) • a')) 0 :=
    hasDerivAt_clm_of_zero (L := fun t => upC 𝒜.aP 𝒜.aK (glW X (c t) y).2) hL (ha.const_smul (1 / 2 : ℝ)) (by rw [h00, hz, smul_zero])
  have h4 := h2.unique (h3.congr_of_eventuallyEq hval)
  rw [h00] at h4
  exact h4

/-- For `r = 0` the points of the trivial cylinders do not lie on a disc which is glued. -/
theorem offGlued_of_trivialCyl {x : (GSp δ X.hB X.N) 0} (hx : x ∈ glueDom X.hB) (hr : ∀ m, x.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (hy : X.B.IsTrivialCyl y) : OffGlued X.𝓕.𝔅 x y :=
  offGlued_cyl hy hx hr mem_connectedComponent

/-- For `r = 0` the glued map on the trivial cylinders is the map. -/
theorem glW_cyl {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ X.B.punct) : glW X p y = (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y) :=
  congrArg (cvT X.N).symm (ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr (X.𝓕.agrees_parO p) (offGlued_of_trivialCyl (mem_glueDom hp) hr ht) hy)

/-- The contribution of the deformation of the complex structure of the domain. -/
def defR (𝒜 : Ambient J (emC X.L)) (y : X.Srf.S) (v : E2) : X.𝓕.DefPar →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  𝒜.aK (glW X X.center y).2 ∘L X.Srf.d (glW X X.center) y ∘L ContinuousLinearMap.apply ℝ E2 v ∘L (fderiv ℝ (fun η : X.VS => (X.strJ η).J y) 0 : X.VS →L[ℝ] E2 →L[ℝ] E2)

theorem linV_eq (𝒜 : Ambient J (emC X.L)) {ξ : X.Srf.S → ℝ × (Fin X.N → ℝ)} {y : X.Srf.S} {T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : T = X.Srf.d ξ y) (v : E2) :
    linV (X := X) 𝒜 ξ y v = T v + (fderiv ℝ 𝒜.aK (glW X X.center y).2 (ξ y).2 (X.Srf.d (glW X X.center) y (X.Srf.j.J y v)) + 𝒜.aK (glW X X.center y).2 (T (X.Srf.j.J y v))) := by
  subst hT; rfl

/-- The linearized operator depends continuously on the field. -/
theorem continuous_linV_fldA (𝒜 : Ambient J (emC X.L)) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) : Continuous fun w : (ZSp δ X.hB X.N) 0 => linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w) y v := by
  obtain ⟨T, hT⟩ := exists_dFld X.𝓕.𝔅 X.L X.v₀ hy
  have h1 : Continuous fun w : (ZSp δ X.hB X.N) 0 => fldA X.𝓕.𝔅 X.L X.v₀ w y := (cvT X.N).symm.continuous.comp (derMap X.𝓕.𝔅 X.L X.v₀ y).continuous
  rw [show (fun w : (ZSp δ X.hB X.N) 0 => linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w) y v) = _ from funext fun w => linV_eq 𝒜 (hT w) v]
  exact (T.continuous.clm_apply continuous_const).add ((((fderiv ℝ 𝒜.aK (glW X X.center y).2).continuous.comp (continuous_snd.comp h1)).clm_apply continuous_const).add ((𝒜.aK (glW X X.center y).2).continuous.comp (T.continuous.clm_apply continuous_const)))

/-- The derivative of the values of the section along a smooth variation. -/
theorem evF_scDeriv_var_smooth [CompactSpace Q] (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) (h0 : ∀ z, X.B.IsTrivialCyl z → (bld X.hB).crSection δ z = 0) {y : X.Srf.S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ (endSystem δ X.hB).pts) (v : E2)
    {u : X.Var 0} (hu : u ∈ X.Var.smooth) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) := by
  let _ := X.hB.fintypeFree
  have h := center_smooth_of_isLevel hl
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h00 := glW_holo 𝒜 hl hy (h0 y ht)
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
  have hgn : ∀ᶠ x in 𝓝 y, X.B.IsTrivialCyl x ∧ x ∉ X.B.punct :=
    (show ∀ᶠ x in 𝓝 y, X.B.IsTrivialCyl x from (BuildingData.isClopen_trivialCyl (B := X.B)).isOpen.mem_nhds ht).and (X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hyp)
  have hgl : ∀ᶠ t : ℝ in 𝓝 0, glW X (X.var (t • u)) =ᶠ[𝓝 y] fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var (t • u)).1.2.2 x) := hO.mono fun t ht' => hgn.mono fun x hx => glW_cyl ht' (X.var_r _) hx.1 hx.2
  have hD0 : D 0 = X.Srf.d (glW X X.center) y := by
    have h2 : (fun x => (cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var ((0 : ℝ) • u)).1.2.2 x)) =ᶠ[𝓝 y] glW X X.center := hgl.self_of_nhds.symm.trans (Eventually.of_forall fun x => by rw [c0])
    exact h2.mfderiv_eq
  have hm0 : ((cvT X.N).symm (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var ((0 : ℝ) • u)).1.2.2 y)).2 = (glW X X.center y).2 := by rw [e1, glW_center hyp]
  have b3 : (X.strJ (X.var ((0 : ℝ) • u)).2).J y v = X.Srf.j.J y v := by rw [e2, strJ_zero]
  have k5 := hasDerivAt_cr_terms k1 hD0 k2 hm0 (𝒜.contDiff_aK.differentiable (by simp) _) k3 b3 v
  have hz : X.Srf.d (glW X X.center) y v + 𝒜.aK (glW X X.center y).2 (X.Srf.d (glW X X.center) y (jP X X.center y v)) = 0 := by rw [jP_center]; exact h00 v
  have k6 := hasDerivAt_sec_curve K 𝒜 c0 hct hO hy (hO.mono fun t h1 => cyl_mem_mid h1 (X.var_r _) ht) (hgl.mono fun t h1 => h1.self_of_nhds) hS (evF_center K 𝒜 hy h00) v hz
    (k5.congr_of_eventuallyEq (by
      filter_upwards [hO, hgl] with t h1 h2
      have b1 : X.Srf.d (glW X (X.var (t • u))) y = D t := h2.mfderiv_eq
      have b2 : jP X (X.var (t • u)) y = (X.strJ (X.var (t • u)).2).J y := congrArg (fun k => k.J y) (withK_str h1)
      rw [b1, b2, h2.self_of_nhds]))
  rw [chP_center] at k6
  rw [linV_eq 𝒜 (hTd _) v]
  exact k6

/-- **The derivative of the section along a variation, at the points of the trivial cylinders.** -/
theorem evF_scDeriv_var [CompactSpace Q] (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) (h0 : ∀ z, X.B.IsTrivialCyl z → (bld X.hB).crSection δ z = 0) {y : X.Srf.S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ (endSystem δ X.hB).pts) (v : E2)
    (u : X.Var 0) :
    crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) =
      upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) := by
  have hD : Continuous fun u => scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u := ContinuousLinearMap.continuous _
  have h1 : Continuous fun u => crdL X.N (evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) v) :=
    (crdL X.N).continuous.comp (((evF (hB := X.hB) (N := X.N) (δ := δ) 0 y).continuous.comp (ContinuousLinearMap.continuous _)).clm_apply continuous_const)
  have h2 : Continuous fun u => upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).1.2.2) y v + X.defR 𝒜 y v (scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0 u).2)) :=
    (ContinuousLinearMap.continuous _).comp ((((continuous_linV_fldA 𝒜 hy v).comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hD)))).add ((X.defR 𝒜 y v).continuous.comp (continuous_snd.comp hD))).const_smul (1 / 2 : ℝ))
  exact congrFun (Continuous.ext_on (X.Var.dense_smooth 0) h1 h2 fun u hu => evF_scDeriv_var_smooth K 𝒜 hl h0 ht hy v hu) u

end ChartData

end SFT
