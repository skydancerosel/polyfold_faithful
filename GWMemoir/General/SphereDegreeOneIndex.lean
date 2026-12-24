import GWMemoir.General.TransversalCentre
import GWMemoir.General.IndexVectorFields
import GWMemoir.General.GromovWittenTheorem
import GWMemoir.General.JFamilyCompactness
import GWMemoir.P1UnA8

/-!
# The class of the identity of the sphere and its index

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.1, §1.4,
Theorems 1.11 and 1.12, and Theorem 4.6.

Let `u : (S, j) → (T, i)` be a holomorphic map between closed surfaces.  In a holomorphic coordinate `w` of `T` the linearized
Cauchy–Riemann operator is `D_u η = ½ (∂_x η + i ∂_y η)`, without a term of order zero.  Hence the holomorphic structure on `u^*TT` given by
`D_u` is the pull-back of the one of `TT`.  For the identity of `S` it is the tangent bundle of `S`, whose index is three times the index of
the functions; so `c₁([id]) = 2 (1 + #D - g_a)`, and this is `2` for the sphere.

## Main results

* **`dC_crLin`**: `D_u` in a holomorphic coordinate of the target;
* `pullTanSys`, **`pullOperatorSystem`**: the holomorphic bundle of `D_u` is the pull-back of the tangent bundle;
* **`chernNumber_id`**: `c₁([id]) = 2 (1 + #D - g_a)` for a closed surface;
* **`sphereClass`**: the class of the identity of `S²` in `H₂(S²; ℝ)`;
* **`isGromovWittenIndex_sphereClass`**: for this class, genus `0` and three marked points the index is `6`;
* **`p1soSol_of_hasInvariants`**: a holomorphic stable map of genus `0` and of this class is a solution in the sense of `P1soSol`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas _root_.GWMemoir.P1soHolChart

variable {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {u : X.S → Y.S}

/-! ## 1. The holomorphic charts of the target -/

/-- The coordinates `ℂ = ℝ²`. -/
def sphPlaneCoord : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The holomorphic chart `ctr q` with values in `ℝ²`. -/
def ctrPlane (q : Y.S) : OpenPartialHomeomorph Y.S E2 := (ctr q).transHomeomorph sphPlaneCoord.toHomeomorph

lemma ctrPlane_apply (q x : Y.S) : ctrPlane q x = sphPlaneCoord (ctr q x) := rfl

lemma ctrPlane_symm_apply (q : Y.S) (a : E2) : (ctrPlane q).symm a = (ctr q).symm (sphPlaneCoord.symm a) := rfl

lemma ctrPlane_source (q : Y.S) : (ctrPlane q).source = (ctr q).source := rfl

lemma ctrPlane_mem (q : Y.S) : ctrPlane q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E2) ∞ Y.S := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun x hx => ?_) fun a ha => ?_
  · exact (sphPlaneCoord.contDiff.contMDiff.contMDiffAt.comp x ((ctr_hol q).smooth x hx)).contMDiffWithinAt
  · exact (((ctr_hol q).smooth_symm _ ha).comp a sphPlaneCoord.symm.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt

lemma rd_ctrPlane {q x : Y.S} (hx : x ∈ (ctr q).source) (v : E2) :
    rd (ctrPlane q) x v = sphPlaneCoord (dC (ctr q) x v) := by
  have h := mfderiv_comp x (sphPlaneCoord.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) (ctr q x))
    (((ctr_hol q).smooth x hx).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) sphPlaneCoord (ctr q x) = (sphPlaneCoord : ℂ →L[ℝ] E2) := by
    rw [mfderiv_eq_fderiv]; exact sphPlaneCoord.fderiv
  rw [h2] at h
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h

/-- The structure `J` in a holomorphic chart is constant. -/
lemma readJ_ctrPlane {q : Y.S} {a : E2} (ha : a ∈ (ctrPlane q).target) (v : E2) :
    readJ Y.j (ctrPlane q) a v = sphPlaneCoord (Complex.I * sphPlaneCoord.symm v) := by
  have hx : (ctrPlane q).symm a ∈ (ctrPlane q).source := (ctrPlane q).map_target ha
  have h1 := readJ_apply (J := Y.j) hx v
  rw [(ctrPlane q).right_inv ha] at h1
  rw [h1, rd_ctrPlane hx, (ctr_holChart q).holo _ hx]
  have h2 := rd_rdInv (ctrPlane_mem q) hx v
  rw [rd_ctrPlane hx] at h2
  rw [← h2, sphPlaneCoord.symm_apply_apply, h2]

/-! ## 2. The operator in a holomorphic coordinate of the target -/

/-- The chain rule for `w ∘ u ∘ κ⁻¹`. -/
lemma fderiv_ctr_comp (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {y : X.S} (hy : y ∈ κ.source) {q : Y.S} (huy : u y ∈ (ctr q).source) (c : ℂ) :
    fderiv ℝ (fun z => ctr q (u (κ.symm z))) (κ y) c = dC (ctr q) (u y) ((dAt u y : E2 →L[ℝ] E2) (Dsymm κ (κ y) c)) := by
  have h0 := κ.left_inv hy
  have h1 := hκ.mdiff_symm (κ.map_source hy)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (κ.symm (κ y)) := (hu _).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (ctr q) (u (κ.symm (κ y))) := by
    rw [h0]; exact ((ctr_hol q).smooth _ huy).mdifferentiableAt (by simp)
  have h4 := dAt_comp (g := fun x => ctr q (u x)) (f := κ.symm) (h3.comp _ h2) h1
  have h5 := dAt_comp (g := ctr q) (f := u) h3 h2
  rw [dAt_eq_fderiv] at h4
  rw [h4, h5, h0]; rfl

/-- `w ∘ u ∘ κ⁻¹` satisfies the Cauchy–Riemann equation. -/
lemma fderiv_ctr_comp_I (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {y : X.S} (hol : X.dbar Y.j u y = 0) (hy : y ∈ κ.source) {q : Y.S} (huy : u y ∈ (ctr q).source) :
    fderiv ℝ (fun z => ctr q (u (κ.symm z))) (κ y) Complex.I =
      Complex.I * fderiv ℝ (fun z => ctr q (u (κ.symm z))) (κ y) 1 := by
  have h1 := hκ.Dsymm_I (κ.map_source hy) 1
  rw [mul_one, κ.left_inv hy] at h1
  rw [fderiv_ctr_comp hu hκ hy huy, fderiv_ctr_comp hu hκ hy huy, h1, dAt_j_of_dbar_eq_zero hol,
    (ctr_holChart q).holo _ huy]

/-- **`D_u` in a holomorphic coordinate `w` of the target**, for a holomorphic map `u`: `dw(D_u η) = ∂̄(dw(η))`. -/
theorem dC_crLin (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (L : LocalAddition E2 Y.S) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {y : X.S} (hol : X.dbar Y.j u y = 0) (hyn : y ∉ nodalPts X) (hy : y ∈ κ.source) {q : Y.S}
    (huy : u y ∈ (ctr q).source) {η : Section E2 X}
    (hη : DifferentiableAt ℝ (fun z => dC (ctr q) (u (κ.symm z)) (η (κ.symm z))) (κ y)) :
    dC (ctr q) (u y) (crLin Y.j L u η y (Dsymm κ (κ y) 1)) = surfaceDbar κ (fun x => dC (ctr q) (u x) (η x)) y := by
  set ψ := ctrPlane q with hψdef
  have hψ := ctrPlane_mem q
  have huy' : u y ∈ ψ.source := huy
  set f : ℂ → ℂ := fun z => dC (ctr q) (u (κ.symm z)) (η (κ.symm z)) with hf
  set U : ℂ → ℂ := fun z => ctr q (u (κ.symm z)) with hU
  have hsm : SmoothNear (fun z => ctr q (u z)) y := by
    filter_upwards [hu.continuous.continuousAt.eventually ((ctr q).open_source.mem_nhds huy)] with z hz
    exact ((ctr_hol q).smooth _ hz).comp z (hu z)
  have hUd : DifferentiableAt ℝ U (κ y) := hsm.differentiableAt hκ hy
  have e1 : (fun z => secRead u ψ η (κ.symm z)) =ᶠ[𝓝 (κ y)] fun z => sphPlaneCoord (f z) := by
    filter_upwards [(tendsto_symm hy).eventually (hu.continuous.continuousAt.eventually
      ((ctr q).open_source.mem_nhds huy))] with z hz
    exact rd_ctrPlane hz _
  have d1 : ∀ c, fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) c = sphPlaneCoord (fderiv ℝ f (κ y) c) := fun c => by
    rw [e1.fderiv_eq]
    have := (sphPlaneCoord : ℂ →L[ℝ] E2).hasFDerivAt.comp (κ y) hη.hasFDerivAt
    exact congrArg (fun T : ℂ →L[ℝ] E2 => T c) this.fderiv
  have d2 : ∀ c, fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) c = sphPlaneCoord (fderiv ℝ U (κ y) c) := fun c => by
    have := (sphPlaneCoord : ℂ →L[ℝ] E2).hasFDerivAt.comp (κ y) hUd.hasFDerivAt
    exact congrArg (fun T : ℂ →L[ℝ] E2 => T c) this.fderiv
  have hd : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) :=
    ((sphPlaneCoord : ℂ →L[ℝ] E2).differentiableAt.comp (κ y) hη).congr_of_eventuallyEq e1
  have ha : ψ (u y) ∈ ψ.target := ψ.map_source huy'
  have h1 := (hasDerivAt_crCurve (J := Y.j) (L := L) hu hκ hψ hy huy' hd).2
  have h2 : fderiv ℝ (readJ Y.j ψ) (ψ (u y)) = 0 := by
    have h3 : readJ Y.j ψ =ᶠ[𝓝 (ψ (u y))] fun _ => readJ Y.j ψ (ψ (u y)) := by
      filter_upwards [ψ.open_target.mem_nhds ha] with a ha'
      ext1 v
      rw [readJ_ctrPlane ha', readJ_ctrPlane ha]
    rw [h3.fderiv_eq, fderiv_fun_const]; rfl
  have hpq : fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) 1 +
      readJ Y.j ψ (ψ (u y)) (fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ y) Complex.I) = 0 := by
    rw [d2, d2, readJ_ctrPlane ha, sphPlaneCoord.symm_apply_apply, fderiv_ctr_comp_I hu hκ hol hy huy, ← map_add,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, map_zero]
  rw [crZeroth_of_holomorphic (J := Y.j) (L := L) hψ ha hpq, h2, d1, d1, readJ_ctrPlane ha,
    sphPlaneCoord.symm_apply_apply] at h1
  have h4 : rd ψ (u y) (crLin Y.j L u η y (Dsymm κ (κ y) 1)) = sphPlaneCoord (surfaceDbar κ (fun x => dC (ctr q) (u x) (η x)) y) := by
    simp only [crLin, if_neg hyn]
    rw [h1, surfaceDbar, dbarW_eq, map_smul, map_add]
    simp
    rfl
  rw [rd_ctrPlane huy] at h4
  exact sphPlaneCoord.injective h4

/-! ## 3. The pull-back of the tangent bundle -/

/-- **Holomorphic functions and holomorphic maps**: `f ∘ u` is holomorphic near `z` if `f` is holomorphic near `u(z)`. -/
lemma HolAtW.comp_map (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hol : ∀ x, X.dbar Y.j u x = 0) {f : Y.S → ℂ} {z : X.S}
    (hf : HolAtW f (u z)) : HolAtW (fun x => f (u x)) z := by
  have h1 : HolAtW (fun x => ctr (u z) (u x)) z := by
    have hs : ∀ᶠ x in 𝓝 z, u x ∈ (ctr (u z)).source :=
      hu.continuous.continuousAt.eventually ((ctr (u z)).open_source.mem_nhds (mem_ctr _))
    refine holAtW_of_dbar_zero' (ctr_hol z) (mem_ctr z) ?_ ?_
    · filter_upwards [hs] with x hx using ((ctr_hol (u z)).smooth _ hx).comp x (hu x)
    · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hs, eventually_mem_ctr z] with x hx hx'
      rw [surfaceDbar, dbarW_eq, fderiv_ctr_comp_I hu (ctr_hol z) (hol x) hx' hx, smul_eq_mul, ← mul_assoc, Complex.I_mul_I,
        neg_one_mul, add_neg_cancel, smul_zero]
  have h2 : AnalyticAt ℂ (fun w => f ((ctr (u z)).symm w)) (ctr (u z) (u ((ctr z).symm 0))) := by
    rw [ctr_symm_zero, ctr_self]; exact hf
  refine (AnalyticAt.fun_comp (g := fun w => f ((ctr (u z)).symm w)) (f := fun w => ctr (u z) (u ((ctr z).symm w))) (x := (0 : ℂ))
    h2 h1).congr ?_
  have h3 := tendsto_symm (mem_ctr z)
  rw [ctr_self] at h3
  filter_upwards [h3.eventually (hu.continuous.continuousAt.eventually ((ctr (u z)).open_source.mem_nhds (mem_ctr _)))]
    with w hw
  rw [(ctr (u z)).left_inv hw]

/-- **The pull-back `u^*TT` of the tangent bundle** by a holomorphic map: the value at `z` is the coefficient of `∂/∂w`,
`w = ctr (u z)`. -/
def pullTanSys (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hol : ∀ x, X.dbar Y.j u x = 0) : FrameSystem X ℂ where
  T := ∅
  g y z := (coDeriv (ctr (u y)) (u z))⁻¹ • (1 : ℂ →L[ℂ] ℂ)
  unit y := by
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u y))] with z hz _
    exact isUnit_scalar.2 (inv_ne_zero (coDeriv_ne_zero (ctr_hol _) hz))
  hol y := by
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u y))] with z hz _
    have h0 : (coDeriv (ctr (u z)) (u z))⁻¹ * coDeriv (ctr (u y)) (u z) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (coDeriv_ne_zero (ctr_hol _) (mem_ctr _))) (coDeriv_ne_zero (ctr_hol _) hz)
    refine ((HolAtW.inv (HolAtW.comp_map hu hol (holAtW_coDeriv_ratio hz)) h0).smul
      (HolAtW.const (1 : ℂ →L[ℂ] ℂ))).congr ?_
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u z))] with x hx
    have h1 := coDeriv_ne_zero (ctr_hol _) hx
    rw [inverse_smul_scalar (inv_ne_zero h1) _ isUnit_one, Ring.inverse_one, smul_mul_smul_comm, one_mul, inv_inv, mul_inv,
      inv_inv]

lemma pullTanSys_g (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hol : ∀ x, X.dbar Y.j u x = 0) (y z : X.S) (v : ℂ) :
    (pullTanSys hu hol).g y z v = (coDeriv (ctr (u y)) (u z))⁻¹ * v := rfl

/-- The coordinates of `T_q T` given by `ctr q`. -/
def tanCoord (q : Y.S) : ℂ ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse (dCsymm (ctr q) q) (dC (ctr q) q)
    (fun w => (ctr_holChart q).dC_dCsymm (mem_ctr q) w) (fun v => (ctr_holChart q).dCsymm_dC (mem_ctr q) v)

lemma dC_tanCoord {q x : Y.S} (hx : x ∈ (ctr q).source) (w : ℂ) : dC (ctr q) x (tanCoord x w) = coDeriv (ctr q) x * w := by
  rw [dC_chart hx]
  exact congrArg _ ((ctr_holChart x).dC_dCsymm (mem_ctr x) w)

lemma tanCoord_frame {q x : Y.S} (hx : x ∈ (ctr q).source) (w : ℂ) :
    tanCoord x ((coDeriv (ctr q) x)⁻¹ * w) = dCsymm (ctr q) x w := by
  refine (ctr_holChart q).dC_injective hx ?_
  rw [dC_tanCoord hx, (ctr_holChart q).dC_dCsymm hx, mul_inv_cancel_left₀ (coDeriv_ne_zero (ctr_hol q) hx)]

/-- **The holomorphic bundle of `D_u`** for a holomorphic map `u : S → T` is `u^*TT`. -/
def pullOperatorSystem (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hol : ∀ x, X.dbar Y.j u x = 0) (L : LocalAddition E2 Y.S) :
    OperatorSystem ℂ (linearizedCR Y.j L hu) where
  𝔤 := pullTanSys hu hol
  T_eq := rfl
  φ z := tanCoord (u z)
  φ_I z w := by
    refine (ctr_holChart (u z)).dC_injective (mem_ctr _) ?_
    refine Eq.trans ?_ ((ctr_holChart (u z)).holo _ (mem_ctr _) _).symm
    rw [dC_tanCoord (mem_ctr _), dC_tanCoord (mem_ctr _), smul_eq_mul, mul_left_comm]
  P y z := (rd (chartAt E2 (u y)) (u z)).comp (dCsymm (ctr (u y)) (u z))
  smooth y := by
    have h1 := (smoothNear_chg hu (ctrPlane_mem (u y)) (chartAt_mem (u y)) (mem_ctr (u y)) (mem_chart_source E2 (u y))).clm_comp
      (SmoothNear.const (sphPlaneCoord : ℂ →L[ℝ] E2))
    refine h1.congr_near ?_
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u y)),
      eventually_source hu.continuous (mem_chart_source E2 (u y))] with z h2 h3
    ext1 v
    refine Eq.symm ((rd_trans (ctrPlane_mem (u y)) (chartAt_mem (u y)) h2 h3 _).trans ?_)
    rw [rd_ctrPlane h2]
    exact congrArg (fun a => chg (ctrPlane (u y)) (chartAt E2 (u y)) (ctrPlane (u y) (u z)) (sphPlaneCoord a))
      ((ctr_holChart (u y)).dC_dCsymm h2 v)
  inv y := by
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u y)),
      eventually_source hu.continuous (mem_chart_source E2 (u y))] with z h2 h3
    refine ⟨ContinuousLinearEquiv.equivOfInverse ((rd (chartAt E2 (u y)) (u z)).comp (dCsymm (ctr (u y)) (u z)))
      ((dC (ctr (u y)) (u z)).comp (rdInv (chartAt E2 (u y)) (u z))) (fun w => ?_) (fun v => ?_), rfl⟩
    · change dC _ _ (rdInv _ _ (rd _ _ (dCsymm _ _ w))) = w
      rw [rdInv_rd (chartAt_mem (u y)) h3, (ctr_holChart (u y)).dC_dCsymm h2]
    · change rd _ _ (dCsymm _ _ (dC _ _ (rdInv _ _ v))) = v
      rw [(ctr_holChart (u y)).dCsymm_dC h2, rd_rdInv (chartAt_mem (u y)) h3]
  read y := by
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u y))] with z h2 v
    exact congrArg _ (tanCoord_frame h2 v)
  eqn y := by
    filter_upwards [hu.continuous.continuousAt.eventually (eventually_mem_ctr (u y)),
      eventually_source hu.continuous (mem_chart_source E2 (u y)), eventually_mem_ctr y] with z h2 h3 h4 hzn f η hf hη
    have h5 : (fun x => dC (ctr (u y)) (u x) (η x)) =ᶠ[𝓝 z] f := by
      filter_upwards [hη, hu.continuous.continuousAt.eventually ((ctr (u y)).open_source.mem_nhds h2),
        eventually_source hu.continuous h3] with x k1 k2 k3
      have k4 : (η x : E2) = dCsymm (ctr (u y)) (u x) (f x) := rd_injective (chartAt_mem (u y)) k3 k1
      rw [k4, (ctr_holChart (u y)).dC_dCsymm k2]
    have h6 := (tendsto_symm h4).eventually h5
    have h7 := dC_crLin hu L (ctr_hol y) (hol z) hzn h4 h2 (η := η) (hf.congr_of_eventuallyEq h6)
    rw [show surfaceDbar (ctr y) (fun x => dC (ctr (u y)) (u x) (η x)) z = surfaceDbar (ctr y) f z from dbarW_congr h6] at h7
    change rd _ _ (crLin Y.j L u η z (Dsymm (ctr y) (ctr y z) 1)) = rd _ _ (dCsymm _ _ _)
    rw [← h7, (ctr_holChart (u y)).dCsymm_dC h2]

/-! ## 4. The Chern number of the identity -/

/-- The identity of a surface is holomorphic. -/
lemma dbar_id (X : NodalSurface m) (x : X.S) : X.dbar X.j (id : X.S → X.S) x = 0 := by
  have h : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : X.S → X.S) x : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := mfderiv_id
  have h2 : X.dbar X.j (id : X.S → X.S) x = (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E2 +
      (X.j.J x).comp ((ContinuousLinearMap.id ℝ E2).comp (X.j.J x))) := by rw [← h]; rfl
  rw [h2, ContinuousLinearMap.id_comp, X.j.sq, add_neg_cancel, smul_zero]

/-- **`c₁([id]) = 2 (1 + #D - g_a)`** for the identity of a closed surface `S` with the nodal pairs `D`; so `c₁ = 2 - 2g` for a connected
surface of genus `g`. -/
theorem chernNumber_id (X : NodalSurface m) :
    chernNumber X.j (punctAdm_id (X := X)).homologyClass = 2 * (1 + X.nodes.ncard - X.arithGenus) := by
  obtain ⟨g, -⟩ := exists_metric_isFlatOver (E := E2) (Q := X.S) ∅ (fun q => chartAt E2 q) (by simp) (by simp) (by simp) 1
  obtain ⟨L, -⟩ := exists_localAddition (E := E2) (Q := X.S) ∅ (fun q => chartAt E2 q) (by simp) (by simp) (by simp) g 1 1
  let O := pullOperatorSystem (u := (id : X.S → X.S)) contMDiff_id (dbar_id X) L
  have h1 : O.𝔤 = tanSys X := rfl
  obtain ⟨h2, h3⟩ := index_tangent (finite_funSys X)
  obtain ⟨T', M, R, d, F, h4⟩ := index_frameSystem O.𝔤 (h1 ▸ h2)
  rw [O.chernNumber_eq (punctAdm_id (X := X)) F]
  rw [h1, h3, index_funSys, finrank_self] at h4
  have h5 : (∑ σ ∈ T', d σ : ℤ) = 2 * (1 + X.nodes.ncard - X.arithGenus) := by push_cast at h4; linarith
  exact_mod_cast h5

/-! ## 5. The class of the sphere -/

/-- **The class `[id] ∈ H₂(S²; ℝ)`** of the identity of the sphere, as a functional on `H²(S²; ℝ)`: `[id](θ) = ∫_{S²} θ`. -/
def sphereClass : Module.Dual ℝ (DeRhamH2 E2 S2) := (punctAdm_id (X := sphere3)).homologyClass

/-- `[id](θ) = ∫_{S²} θ`. -/
theorem sphereClass_apply (θ : closedTwoForms E2 S2) :
    sphereClass (deRhamClass θ) = sphere3.surfaceIntegral (pullTwo sphere3 θ.1 (id : S2 → S2)) :=
  (punctAdm_id (X := sphere3)).homologyClass_apply θ

/-- `ω([id])` is the area of `S²`. -/
theorem sphereClass_symplectic : sphereClass (deRhamClass omS2.toClosed) = p1soA := by
  refine ((punctAdm_id (X := sphere3)).homologyClass_symplectic omS2).trans ?_
  exact p1hs_class_id

/-- `c₁([id]) = 2` for the sphere. -/
theorem chernNumber_sphereClass : chernNumber jStd sphereClass = 2 := by
  have h := chernNumber_id sphere3
  rw [arithGenus_sphere3, show sphere3.nodes.ncard = 0 from ncard_empty _] at h
  refine Eq.trans h ?_
  norm_num

/-- **The index is `6`** for the class `[id]`, genus `0` and three marked points: `2 c₁ + (2 - 6) + 6 = 6`. -/
theorem isGromovWittenIndex_sphereClass : IsGromovWittenIndex omS2 3 0 sphereClass 6 := by
  refine (isGromovWittenIndex_iff isCompatible_jStd 6).2 ?_
  rw [IsExpectedIndex, chernNumber_sphereClass, finrank_euclideanSpace_fin]
  norm_num

/-- **A holomorphic stable map of genus `0` and of the class `[id]`** is a solution in the sense of `P1soSol`, for the nodal domains too. -/
theorem p1soSol_of_hasInvariants {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) {α : StableMap omS2 3 3 δ}
    (hu : α.IsHolomorphic jStd) (hα : HasInvariants h0 h1 0 sphereClass α) : P1soSol α := by
  refine ⟨hu, hα.1, ?_⟩
  have h := StableMap.homologyClass_symplectic le_rfl h0 h1.le α
  rw [hα.2, sphereClass_symplectic] at h
  exact h.symm

end GWMemoir.General
