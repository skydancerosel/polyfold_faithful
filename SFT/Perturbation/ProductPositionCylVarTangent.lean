import SFT.Perturbation.ProductPositionCylVarSection
import SFT.Filler.SectionTangent
import SFT.Building.BuildingLinearized

/-!
# Fields along a building and the linearized operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9, §18.3.

* `fldA 𝔅 L v₀ w`: the field along the building at `v₀` given by an element `w` of the space of maps (`derMap`), in ambient coordinates. `mdiff_fldA`: it is differentiable off the punctures and the nodal points.
* **`exists_dFld`**: its differential at a point depends continuously on `w`.
* **`linA_eq_cr`**: where the building is holomorphic, the tangent part of `½ (dξ + (D𝐉 ξ) dũ j + 𝐉 dξ j)` is the operator `cr (mapTerm)` of `MapBundle`, for tangent fields `ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndSystem.EndBundle SFT.Filler

/-! ## 1. The derivative in a parameter -/

/-- The derivative of a smooth function of a parameter and a point, in the parameter, is smooth in the point. -/
theorem contMDiffAt_fderiv_param {Y : NodedSurface} {M V : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M × Y.S → V} {m₀ : M} {y : Y.S} (hF : ContMDiffAt (𝓘(ℝ, M).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ F (m₀, y)) (m : M) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (fun y => fderiv ℝ (fun a => F (a, y)) m₀ m) y := by
  obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
  have hl : φ.symm (φ y) = y := φ.left_inv hφ.1
  have hsym : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (φ y) := hφ.smooth_symm _ (φ.map_source hφ.1)
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × M => F (p.2, φ.symm p.1)) (φ y, m₀) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × M) (𝓘(ℝ, M).prod 𝓘(ℝ, E2)) ∞ (fun p : ℂ × M => (p.2, φ.symm p.1)) (φ y, m₀) :=
      (contDiff_snd.contMDiff.contMDiffAt).prodMk (ContMDiffAt.comp (g := φ.symm) (φ y, m₀) hsym contDiff_fst.contMDiff.contMDiffAt)
    refine ContMDiffAt.comp (g := F) (f := fun p : ℂ × M => (p.2, φ.symm p.1)) (φ y, m₀) ?_ h1
    change ContMDiffAt _ _ _ F (m₀, φ.symm (φ y)); rwa [hl]
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => fderiv ℝ (fun a => F (a, φ.symm z)) m₀) (φ y) :=
    ContDiffAt.fderiv (f := fun (z : ℂ) (a : M) => F (a, φ.symm z)) (g := fun _ => m₀) h1 contDiffAt_const (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => fderiv ℝ (fun a => F (a, φ.symm z)) m₀ m) (φ y) := h2.clm_apply contDiffAt_const
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) y h3.contMDiffAt (hφ.smooth y hφ.1)).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
  change _ = fderiv ℝ (fun a => F (a, φ.symm (φ z))) m₀ m
  rw [φ.left_inv hz]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-! ## 2. The field -/

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0)

/-- **The field along the building** given by an element of the space of maps, in ambient coordinates. -/
def fldA (w : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : ℝ × (Fin N → ℝ) := (cvT N).symm (derMap 𝔅 L v₀ y w)

/-- The part of the parameters. -/
def fldP (m : NPar B) (y : (NodedSurface.sigma Y).S) : ℝ × (Fin N → ℝ) := (cvT N).symm (fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀) m)

theorem fldA_eq (w : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : fldA 𝔅 L v₀ w y = (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest w)) + fldP 𝔅 L v₀ (ZSp.par w) y :=
  map_add (cvT N).symm _ _

theorem smooth_fldP (m : NPar B) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) ∞ (fldP 𝔅 L v₀ m) y := by
  let _ := hB.fintypeFree
  have h1 := contMDiffAt_fderiv_param (F := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (m₀ := ZSp.par v₀) (y := y) (contMDiffAt_stdMap hB hy) m
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN N)) y (cvT N).symm.contDiff.contMDiff.contMDiffAt h1

theorem mdiff_fldA (w : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (fldA 𝔅 L v₀ w) y := by
  have hyp : y ∉ B.punct := fun h1 => hy ((mem_pts_iff hB).2 (Or.inl h1))
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) (fun z => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w)) y := mdiff_of_maps le_rfl (EndSystem.ev_mem _) hy
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (fun z => (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w))) y :=
    MDifferentiableAt.comp (I' := 𝓘(ℝ, ℝ × RN N)) y (cvT N).symm.differentiableAt.mdifferentiableAt h1
  have h3 := h2.add ((smooth_fldP 𝔅 L v₀ (ZSp.par w) hyp).mdifferentiableAt (by simp))
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun z => fldA_eq 𝔅 L v₀ w z)

/-- **The differential of the field at a point** is continuous in `w`. -/
theorem exists_dFld {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) : ∃ T : (ZSp δ hB N) 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ), ∀ w, T w = (NodedSurface.sigma Y).d (fldA 𝔅 L v₀ w) y := by
  let _ := hB.fintypeFree
  have hyp : y ∉ B.punct := fun h1 => hy ((mem_pts_iff hB).2 (Or.inl h1))
  obtain ⟨D, hD⟩ := EndSystem.EndBundle.exists_dOp (W := endSystem δ hB) (F := ℝ × RN N) (ℓ := 3) le_rfl hy
  have hd : ∀ m, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (fldP 𝔅 L v₀ m) y := fun m => (smooth_fldP 𝔅 L v₀ m hyp).mdifferentiableAt (by simp)
  let P : NPar B →ₗ[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ) :=
    { toFun := fun m => (NodedSurface.sigma Y).d (fldP 𝔅 L v₀ m) y
      map_add' := fun m m' => by
        have h1 : fldP 𝔅 L v₀ (m + m') = fldP 𝔅 L v₀ m + fldP 𝔅 L v₀ m' := funext fun z => by
          simp only [fldP, map_add, Pi.add_apply]
        rw [h1]; exact ((hd m).hasMFDerivAt.add (hd m').hasMFDerivAt).mfderiv
      map_smul' := fun c m => by
        have h1 : fldP 𝔅 L v₀ (c • m) = c • fldP 𝔅 L v₀ m := funext fun z => by
          simp only [fldP, map_smul, Pi.smul_apply]
        rw [h1]; exact const_smul_mfderiv (hd m) c }
  refine ⟨(ContinuousLinearMap.compL ℝ E2 (ℝ × RN N) (ℝ × (Fin N → ℝ)) (cvT N).symm.toContinuousLinearMap ∘L D) ∘L restZ hB N + LinearMap.toContinuousLinearMap P ∘L parZ hB N, fun w => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) (fun z => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w)) y := mdiff_of_maps le_rfl (EndSystem.ev_mem _) hy
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) (fun z => (cvT N).symm ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w))) y
      ((cvT N).symm.toContinuousLinearMap ∘L (NodedSurface.sigma Y).d (fun z => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w)) y) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × RN N)) y (cvT N).symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt h1.hasMFDerivAt
  have h3 := (h2.add (hd (ZSp.par w)).hasMFDerivAt).mfderiv
  have h4 : (cvT N).symm.toContinuousLinearMap ∘L (NodedSurface.sigma Y).d (fun z => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 z (ZSp.rest w)) y + (NodedSurface.sigma Y).d (fldP 𝔅 L v₀ (ZSp.par w)) y = (NodedSurface.sigma Y).d (fldA 𝔅 L v₀ w) y :=
    h3.symm.trans (congrArg (fun f : (NodedSurface.sigma Y).S → ℝ × (Fin N → ℝ) => (NodedSurface.sigma Y).d f y) (funext fun z => (fldA_eq 𝔅 L v₀ w z).symm))
  rw [← h4, ← hD]
  rfl

/-! ## 3. The linearized operator -/

/-- **The tangent part of the linearization in ambient coordinates** is the operator of `MapBundle`. -/
theorem linA_eq_cr {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {y : X.S} (hy : y ∉ W.pts) {ξ : X.S → ℝ × (ι → ℝ)} (hP : 𝒜.aP (Φ (u y)) (ξ y) = ξ y)
    (v : E2) (h0 : X.d (ambMap Φ a u) y v + 𝒜.aK (Φ (u y)) (X.d (ambMap Φ a u) y (X.j.J y v)) = 0) :
    𝒜.aP (Φ (u y)) ((1 / 2 : ℝ) • (X.d ξ y v + (fderiv ℝ 𝒜.aK (Φ (u y)) (ξ y).2 (X.d (ambMap Φ a u) y (X.j.J y v)) + 𝒜.aK (Φ (u y)) (X.d ξ y (X.j.J y v))))) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) ξ y v := by
  have hT : ∀ v, 𝒜.aP (Φ (u y)) (X.d (ambMap Φ a u) y v) = X.d (ambMap Φ a u) y v := aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp))
  have h1 : X.d (ambMap Φ a u) y v + 𝒜.A (Φ (u y)) (X.d (ambMap Φ a u) y (X.j.J y v)) = 0 := by rwa [𝒜.aK_of (hT _)] at h0
  rw [cr_off _ _ hy, _root_.add_apply, mapTerm_apply, 𝒜.zB_eq (hT _) (hT _) h1 hP, dbar_apply _ _ hy, mapBundle_P, mapBundle_K, 𝒜.zA_apply]
  have e1 : fderiv ℝ 𝒜.aK (Φ (u y)) (ξ y).2 (X.d (ambMap Φ a u) y (X.j.J y v)) = 𝒜.dA (Φ (u y)) (ξ y) (X.d (ambMap Φ a u) y (X.j.J y v)) + 𝒜.A (Φ (u y)) (𝒜.dP (Φ (u y)) (X.d (ambMap Φ a u) y (X.j.J y v)) (ξ y)) := by
    have e2 := ((𝒜.hasFDerivAt_A (Φ (u y))).clm_comp (𝒜.hasFDerivAt_aP (Φ (u y)))).fderiv
    rw [show 𝒜.aK = fun v => (𝒜.A v).comp (𝒜.aP v) from rfl, e2, ← 𝒜.fderiv_aP_symm hP (hT _), 𝒜.dA_apply, 𝒜.dP_apply]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    rw [hT, add_comm]
  rw [e1, map_smul, map_add, map_add, map_add, map_add, 𝒜.aP_aK]
  module

/-- The differential of the map in ambient coordinates. -/
theorem d_ambMap_eq {X : NodedSurface} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {y : X.S} (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (v : E2) :
    X.d (ambMap Φ a u) y v = Ambient.tv (E := E) Φ (u y) (X.tmap (E := E) a u y v).1 (X.tmap (E := E) a u y v).2 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) (fun y => Φ (u y)) y (tanMap E Φ (u y) ∘L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E)) := (𝒜.hasMFDerivAt_emb (u y)).comp y hu.hasMFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (ambMap Φ a u) y := ha.prodMk_space h1.mdifferentiableAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) ∘L X.d (ambMap Φ a u) y) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (ι → ℝ))) (g := Prod.fst) y (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.hasMFDerivAt h2.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) (fun y => Φ (u y)) y (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ) ∘L X.d (ambMap Φ a u) y) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (ι → ℝ))) (g := Prod.snd) y (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.hasMFDerivAt h2.hasMFDerivAt
  exact Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L v) (h3.mfderiv.symm.trans ha.hasMFDerivAt.mfderiv)) (congrArg (fun L : E2 →L[ℝ] ι → ℝ => L v) (h4.mfderiv.symm.trans h1.mfderiv))

/-- **A point where `½(Tũ + J̃ Tũ j)` vanishes**, in ambient coordinates. -/
theorem ambMap_holo {N : ℕ} {L : BaseLoops B N} (𝒜 : Ambient J (emC L)) (hsm : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) (h0 : (bld hB).crSection δ y = 0) (v : E2) :
    (NodedSurface.sigma Y).d (ambMap (emC L) B.a B.u) y v + 𝒜.aK (emC L (B.u y)) ((NodedSurface.sigma Y).d (ambMap (emC L) B.a B.u) y ((NodedSurface.sigma Y).j.J y v)) = 0 := by
  have ha := (hsm.smooth y hy).1.mdifferentiableAt (by simp)
  have hu := (hsm.smooth y hy).2.mdifferentiableAt (by simp)
  have h1 : y ∉ B.punct := fun h => hy ((mem_pts_iff hB).2 (Or.inl h))
  have h2 : y ∉ (NodedSurface.sigma Y).nodalPts := fun h => hy ((mem_pts_iff hB).2 (Or.inr h))
  have h3 := Building.crSection_apply (d := δ) (α := bld hB) h1 h2 v
  rw [h0] at h3
  have h4 := (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).1 h3.symm
  rw [d_ambMap_eq 𝒜 ha hu, d_ambMap_eq 𝒜 ha hu, 𝒜.aK_of (𝒜.aP_tv _ _), 𝒜.A_tv, ← hatV_eq_tv, ← hatV_eq_tv, ← map_add]
  exact (congrArg _ h4).trans (map_zero _)

end SFT
