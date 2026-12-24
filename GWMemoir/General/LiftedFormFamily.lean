import GWMemoir.General.LiftedFormTransport
import GWMemoir.General.TransitionPoints

/-!
# The forms of the lifted family depend sc-smoothly on the parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, formula (3.9) and the proof of
Proposition 3.39.  Let `q(z) = (a, v, η)(z)` be a sc-smooth family of parameters of a good uniformizing family and
`ξ(z)` a family of `(0,1)`-forms along `u`.

* `smoothTangent_shiftJ`, `smoothTangent_shiftInv`: the maps `δ(v)` and their inverses depend smoothly on
  `(v, y)`;
* **`GoodData.surfFormAt_lift_of_glue`**, **`GoodData.surfFormAt_glue_of_lift`**: near a point of `S°` which is
  not nodal the forms `Ξ(q(z), ξ(z))` are sc-smooth if and only if the forms `⊕̂_{a(z)} ξ(z)` are;
* **`GoodData.surfFormAt_liftForm`**: they are if the forms `ξ(z)` are sc-smooth near every point which is not
  nodal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

private instance finrankE2 : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

/-! ## 1. The maps `δ(v)` -/

section Shift

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ : P} {y₀ : M}

/-- The reading of a field of endomorphisms in the coordinate at `y₀`. -/
def planeField (y₀ : M) (R : M → E2 →L[ℝ] E2) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (dTo (A := E2) y₀ (ofPlane (A := E2) y₀ z)).comp
    ((R (ofPlane (A := E2) y₀ z)).comp (dOf (A := E2) y₀ z))

lemma eventually_planeField_eq (y₀ : M) : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀), ∀ R : M → E2 →L[ℝ] E2,
    planeField y₀ R z = ((planeC E2 : E2 →L[ℝ] ℂ)).comp
      ((readField R y₀ ((planeC E2).symm z)).comp ((planeC E2).symm : ℂ →L[ℝ] E2)) := by
  have h1 : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀), (planeC E2).symm z ∈ (extChartAt 𝓘(ℝ, E2) y₀).target := by
    refine (planeC E2).symm.continuous.continuousAt.eventually ((isOpen_extChartAt_target y₀).mem_nhds ?_)
    rw [toPlane, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target y₀
  filter_upwards [h1] with z hz R
  have hs : ofPlane (A := E2) y₀ z ∈ (chartAt E2 y₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact (extChartAt 𝓘(ℝ, E2) y₀).map_target hz
  have e1 : dTo (A := E2) y₀ (ofPlane (A := E2) y₀ z) = ((planeC E2 : E2 →L[ℝ] ℂ)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) y₀) (ofPlane (A := E2) y₀ z)) := by
    have a1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) y₀) (ofPlane (A := E2) y₀ z) :=
      (contMDiffAt_extChartAt' (n := ∞) hs).mdifferentiableAt (by simp)
    have a2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (planeC E2) (extChartAt 𝓘(ℝ, E2) y₀ (ofPlane (A := E2) y₀ z)) :=
      (planeC E2).differentiableAt.mdifferentiableAt
    have a3 := mfderiv_comp (ofPlane (A := E2) y₀ z) a2 a1
    rw [mfderiv_eq_fderiv, (planeC E2).fderiv] at a3
    exact a3
  have e2 : dOf (A := E2) y₀ z = (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) y₀).symm
      ((planeC E2).symm z)).comp ((planeC E2).symm : ℂ →L[ℝ] E2) := by
    have a1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (planeC E2).symm z :=
      (planeC E2).symm.differentiableAt.mdifferentiableAt
    have a2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) y₀).symm ((planeC E2).symm z) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) y₀).contMDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hz)).mdifferentiableAt (by simp)
    have a3 := mfderiv_comp z a2 a1
    rw [mfderiv_eq_fderiv (f := (planeC E2).symm), (planeC E2).symm.fderiv] at a3
    exact a3
  rw [planeField, e1, e2]
  rfl

/-- **A smooth family of fields of endomorphisms** is a smooth family of linear maps between the tangent
spaces. -/
theorem contDiffAt_planeField {B : W → M → E2 →L[ℝ] E2} {τ : P → W} (hτ : ContDiff ℝ ∞ τ)
    (hB : ∀ᶠ v in 𝓝 (τ p₀), SmoothFamilyAt B v) : ∀ᶠ w in 𝓝 (p₀, toPlane (A := E2) y₀ y₀),
      ContDiffAt ℝ ∞ (fun w : P × ℂ => planeField y₀ (B (τ w.1)) w.2) w := by
  have t1 : Tendsto (fun w : P × ℂ => τ w.1) (𝓝 (p₀, toPlane (A := E2) y₀ y₀)) (𝓝 (τ p₀)) :=
    (hτ.continuous.comp continuous_fst).continuousAt
  have t2 : Tendsto (fun w : P × ℂ => w.2) (𝓝 (p₀, toPlane (A := E2) y₀ y₀)) (𝓝 (toPlane (A := E2) y₀ y₀)) :=
    continuousAt_snd
  have h1 : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀), (planeC E2).symm z ∈ (extChartAt 𝓘(ℝ, E2) y₀).target := by
    refine (planeC E2).symm.continuous.continuousAt.eventually ((isOpen_extChartAt_target y₀).mem_nhds ?_)
    rw [toPlane, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target y₀
  filter_upwards [t1.eventually hB, t2.eventually h1, t2.eventually
    (eventually_planeField_eq (M := M) y₀).eventually_nhds] with w g1 g2 g3
  have a1 : ContDiffAt ℝ ∞ (fun w : P × ℂ => readField (B (τ w.1)) y₀ ((planeC E2).symm w.2)) w :=
    ContDiffAt.comp (g := fun z : W × E2 => readField (B z.1) y₀ z.2)
      (f := fun w : P × ℂ => (τ w.1, (planeC E2).symm w.2)) w (g1.contDiffAt_readField g2)
      ((hτ.contDiffAt.comp w contDiffAt_fst).prodMk ((planeC E2).symm.contDiff.contDiffAt.comp w contDiffAt_snd))
  refine ((contDiffAt_const (c := (planeC E2 : E2 →L[ℝ] ℂ))).clm_comp
    (a1.clm_comp (contDiffAt_const (c := ((planeC E2).symm : ℂ →L[ℝ] E2))))).congr_of_eventuallyEq ?_
  have t3 : Tendsto (fun w : P × ℂ => w.2) (𝓝 w) (𝓝 w.2) := continuousAt_snd
  filter_upwards [t3.eventually g3] with w' hw'
  exact hw' _

variable {j : AlmostComplexStructure E2 M} {κ : W → AlmostComplexStructure E2 M} {τ : P → W}

lemma eventually_planeField_shiftJ (y₀ : M) : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀),
    ∀ κ : AlmostComplexStructure E2 M, planeField y₀ (shiftJ j κ) z =
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℂ - (planeField y₀ j.J z).comp (planeField y₀ κ.J z)) := by
  filter_upwards [eventually_dTo_dOf (A := E2) y₀, (tendsto_ofPlane (A := E2) y₀).eventually
    (eventually_dOf_dTo (A := E2) y₀), eventually_toPlane_ofPlane (A := E2) y₀] with z h1 h2 h3 κ
  rw [h3] at h2
  ext c
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L c) h1
  have e2 := congrArg (fun L : E2 →L[ℝ] E2 => L (κ.J (ofPlane (A := E2) y₀ z) (dOf (A := E2) y₀ z c))) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
  simp only [planeField, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  rw [e2, shiftJ_apply, map_smul, map_sub, e1]

/-- The maps `δ(v)`, read in the coordinate at `y₀`, are smooth in `(v, y)`. -/
theorem contDiffAt_planeField_shiftJ (hτ : ContDiff ℝ ∞ τ) (hκ : ∀ᶠ v in 𝓝 (τ p₀), SmoothJ κ v) :
    ∀ᶠ w in 𝓝 (p₀, toPlane (A := E2) y₀ y₀),
      ContDiffAt ℝ ∞ (fun w : P × ℂ => planeField y₀ (shiftJ j (κ (τ w.1))) w.2) w := by
  have t2 : Tendsto (fun w : P × ℂ => w.2) (𝓝 (p₀, toPlane (A := E2) y₀ y₀)) (𝓝 (toPlane (A := E2) y₀ y₀)) :=
    continuousAt_snd
  filter_upwards [contDiffAt_planeField (y₀ := y₀) hτ hκ, contDiffAt_planeField (y₀ := y₀)
    (B := fun _ : W => j.J) (τ := τ) hτ (Eventually.of_forall fun v => smoothFamilyAt_const (smoothField_J j) v),
    t2.eventually (eventually_planeField_shiftJ (j := j) y₀).eventually_nhds] with w h1 h2 h3
  refine ((contDiffAt_const (c := (1 / 2 : ℝ))).smul ((contDiffAt_const (c := ContinuousLinearMap.id ℝ ℂ)).sub
    (h2.clm_comp h1))).congr_of_eventuallyEq ?_
  have t3 : Tendsto (fun w : P × ℂ => w.2) (𝓝 w) (𝓝 w.2) := continuousAt_snd
  filter_upwards [t3.eventually h3] with w' hw'
  exact hw' _

/-- **The maps `δ(v)` depend smoothly on `(v, y)`.** -/
theorem smoothTangent_shiftJ (hτ : ContDiff ℝ ∞ τ) (hκ : ∀ᶠ v in 𝓝 (τ p₀), SmoothJ κ v) :
    SmoothTangent (A := E2) (A₁ := E2) (fun y : P × M => y.2) (fun y => shiftJ j (κ (τ y.1)) y.2) p₀ y₀ :=
  contDiffAt_planeField_shiftJ hτ hκ

/-- The inverse of `δ(v)`. -/
def shiftInv (j κ : AlmostComplexStructure E2 M) (y : M) : E2 →L[ℝ] E2 := Ring.inverse (shiftJ j κ y)

lemma isUnit_of_injective_E2 {T : E2 →L[ℝ] E2} (h : Function.Injective T) : IsUnit T := by
  have hb : Function.Bijective T := ⟨h, LinearMap.injective_iff_surjective.1 (show Function.Injective T.toLinearMap from h)⟩
  exact ⟨ContinuousLinearEquiv.toUnit (LinearEquiv.ofBijective T.toLinearMap hb).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

lemma shiftJ_comp_shiftInv {j κ : AlmostComplexStructure E2 M} {y : M}
    (h : Function.Injective (shiftJ j κ y)) :
    (shiftJ j κ y).comp (shiftInv j κ y) = ContinuousLinearMap.id ℝ E2 :=
  Ring.mul_inverse_cancel _ (isUnit_of_injective_E2 h)

lemma shiftInv_comp_shiftJ {j κ : AlmostComplexStructure E2 M} {y : M}
    (h : Function.Injective (shiftJ j κ y)) :
    (shiftInv j κ y).comp (shiftJ j κ y) = ContinuousLinearMap.id ℝ E2 :=
  Ring.inverse_mul_cancel _ (isUnit_of_injective_E2 h)

/-- **The inverse maps `δ(v)⁻¹` depend smoothly on `(v, y)`.** -/
theorem smoothTangent_shiftInv (hτ : ContDiff ℝ ∞ τ) (hκ : ∀ᶠ v in 𝓝 (τ p₀), SmoothJ κ v)
    (hi : ∀ᶠ v in 𝓝 (τ p₀), ∀ y, Function.Injective (shiftJ j (κ v) y)) :
    SmoothTangent (A := E2) (A₁ := E2) (fun y : P × M => y.2) (fun y => shiftInv j (κ (τ y.1)) y.2) p₀ y₀ := by
  have t1 : Tendsto (fun w : P × ℂ => τ w.1) (𝓝 (p₀, toPlane (A := E2) y₀ y₀)) (𝓝 (τ p₀)) :=
    (hτ.continuous.comp continuous_fst).continuousAt
  have t2 : Tendsto (fun w : P × ℂ => w.2) (𝓝 (p₀, toPlane (A := E2) y₀ y₀)) (𝓝 (toPlane (A := E2) y₀ y₀)) :=
    continuousAt_snd
  -- the reading of the inverse is the inverse of the reading
  have key : ∀ᶠ w in 𝓝 (p₀, toPlane (A := E2) y₀ y₀), IsUnit (planeField y₀ (shiftJ j (κ (τ w.1))) w.2) ∧
      planeField y₀ (shiftInv j (κ (τ w.1))) w.2 = Ring.inverse (planeField y₀ (shiftJ j (κ (τ w.1))) w.2) := by
    filter_upwards [t2.eventually (eventually_dTo_dOf (A := E2) y₀), t2.eventually
      ((tendsto_ofPlane (A := E2) y₀).eventually (eventually_dOf_dTo (A := E2) y₀)),
      t2.eventually (eventually_toPlane_ofPlane (A := E2) y₀), t1.eventually hi] with w h1 h2 h3 h4
    rw [h3] at h2
    have h2' := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) h2
    have h1' := fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1' h2'
    have mul : ∀ R R' : M → E2 →L[ℝ] E2, (R (ofPlane (A := E2) y₀ w.2)).comp (R' (ofPlane (A := E2) y₀ w.2)) =
        ContinuousLinearMap.id ℝ E2 → planeField y₀ R w.2 * planeField y₀ R' w.2 = 1 := fun R R' h => by
      ext c
      change planeField y₀ R w.2 (planeField y₀ R' w.2 c) = c
      have h' := congrArg (fun L : E2 →L[ℝ] E2 => L (dOf (A := E2) y₀ w.2 c)) h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h'
      simp only [planeField, ContinuousLinearMap.comp_apply]
      rw [h2', h', h1']
    have m1 := mul (shiftJ j (κ (τ w.1))) (shiftInv j (κ (τ w.1))) (shiftJ_comp_shiftInv (h4 _))
    have m2 := mul (shiftInv j (κ (τ w.1))) (shiftJ j (κ (τ w.1))) (shiftInv_comp_shiftJ (h4 _))
    refine ⟨⟨⟨_, _, m1, m2⟩, rfl⟩, ?_⟩
    exact (Ring.inverse_unit ⟨_, _, m1, m2⟩).symm
  filter_upwards [contDiffAt_planeField_shiftJ (j := j) (y₀ := y₀) hτ hκ, key.eventually_nhds] with w h1 h2
  obtain ⟨⟨U, hU⟩, -⟩ := h2.self_of_nhds
  have h3 := contDiffAt_ringInverse ℝ (n := ∞) U
  rw [hU] at h3
  exact (ContDiffAt.comp (g := Ring.inverse) w h3 h1).congr_of_eventuallyEq (h2.mono fun w' hw' => hw'.2)

end Shift

/-! ## 2. The forms of the lifted family -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {J : AlmostComplexStructure E Q} {X : ScBanach} {N : Set (X 0)} (hN : IsOpen N) {x₀ : X 0} (hx₀ : x₀ ∈ N)
  {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1)

variable (D) in
/-- The projection `(a, v, η) ↦ (a, v)`. -/
def surfParOp : ScOperator D.ParSp (ScBanach.const D.family.Param) where
  lvl n := (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)).prod
    ((ContinuousLinearMap.fst ℝ D.family.𝔡.E (D.Eu n)).comp
      (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)))
  incl_comm _ _ := rfl

include hN hq in
/-- The parameters `(a, v)` of a sc-smooth family are sc-smooth. -/
lemma isScSmooth_surfPar : IsScSmooth (F := ScBanach.const D.family.Param) N fun z => D.surfPar (q z).1 :=
  IsScSmooth.comp (isScDomain_open hN) (isScDomain_univ _) (D.surfParOp.isScSmooth (isScDomain_univ _)) hq
    (mapsTo_univ _ _)

/-- The plumbing parameters as a function of `(a, v)`. -/
def plumbOf (D : GoodData α) (w : D.family.Param) : α.dom.nodes → ℂ := fun e => gluingConst (w.1 e)

lemma contDiff_plumbOf : ContDiff ℝ ∞ D.plumbOf :=
  contDiff_pi.2 fun e => contDiff_gluingConst.comp ((contDiff_apply ℝ ℂ e).comp contDiff_fst)

lemma plumbOf_eq (q : D.params o hβ) : (gl q).toPlumbing.1 = D.plumbOf (D.surfPar q.1) := rfl

/-- **The form `⊕̂_a ξ`** along the map `⊕_a u`, for `q = (a, v, η)`. -/
def gluedOf (q : D.params o hβ) (w : D.Fu J 0) : D.𝒟.Glued (gl q).toPlumbing → E2 →L[ℝ] E :=
  SmallDiskStructure.glueForm (ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) J
    (contMDiff_gluedMap_of D.isGluingData hβ D.centre.smooth)) (D.formOf J w)

variable {k : ℕ} {δ' : ℕ → ℝ} {h0' : 0 ≤ δ' 0} {hmono' : StrictMono δ'} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
  {p₀ : α.dom.S} (hp : p₀ ∈ D.𝒟.dom (gl (q x₀)).toPlumbing) (hn : p₀ ∉ nodalPts α.dom)

include hN hx₀ hq hp hn

/-- The glued maps `⊕_a u` near a point of `S°`. -/
theorem surfScAt_gluedMap : SurfScAt (A := E2) (E := E) δ D.centre.pos.le D.centre.mono
    (fun z p => D.𝒟.gluedMap (gl (q z)).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl (q z)).toPlumbing p)) x₀ p₀ := by
  have hθ := isScSmooth_surfPar hN hq
  refine (SmallDiskStructure.surfScAt_preGlue (F := fun _ => α.u) (c := fun z => (gl (q z)).toPlumbing) hN hx₀ hθ
    contDiff_plumbOf (fun z _ => plumbOf_eq (q z)) (longNecks_toPlumbing _) hβ
    (fun _ _ => D.isGluingData.glueCharts) (fun y _ => surfScAt_const (Φ := fun w : D.family.Param × α.dom.S =>
      α.u w.2) hN hx₀ hθ (Eventually.of_forall fun w =>
        ContMDiffAt.comp w D.centre.smooth.contMDiffAt contMDiffAt_snd)) hp hn).congr ?_
  filter_upwards [eventually_mem_dom_family (c := fun z => (gl (q z)).toPlumbing) hN hx₀ hθ contDiff_plumbOf
    (fun z _ => plumbOf_eq (q z)) hp hn] with w h1
  exact (gluedMap_proj hβ D.isGluingData.glueCharts h1).symm

/-- The glued sections `⊕_a η` near a point of `S°`. -/
theorem exists_surfScAt_glued : ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q,
    D.𝒟.gluedMap (gl (q x₀)).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl (q x₀)).toPlumbing p₀) ∈ ψ.source ∧
    SurfScAt (A := E2) (E := E) δ D.centre.pos.le D.centre.mono (fun z p =>
      rd ψ (D.𝒟.gluedMap (gl (q z)).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl (q z)).toPlumbing p))
        (D.𝒟.glueSection D.A β (gl (q z)) (D.secOf (q z).1) (D.𝒟.proj (gl (q z)).toPlumbing p))) x₀ p₀ := by
  have hsec : IsScSmooth N fun z => D.incE (q z).1.2.2 :=
    IsScSmooth.comp (g := fun p : D.ParSp 0 => D.incE p.2.2) (f := fun z => (q z).1) (isScDomain_open hN)
      (isScDomain_open D.isOpen_parOpen) isScSmooth_section hq fun z _ => params_subset (q z)
  exact exists_surfScAt_glueSection D.isGluingData hβ D.centre.smooth hN hx₀ (isScSmooth_surfPar hN hq)
    contDiff_plumbOf (fun z _ => plumbOf_eq (q z)) (fun z _ => D.isContSection_sec _)
    (fun z _ => D.isMatching_sec _) (fun y hy => HolAtlas.exists_surfScAt_secRead D.centre hN hsec hx₀ hy) hp hn

/-- The points near `p₀` stay in the domains. -/
lemma eventually_mem_glueDom : ∀ᶠ w : X 0 × α.dom.S in 𝓝 (x₀, p₀), w.2 ∈ D.𝒟.dom (gl (q w.1)).toPlumbing :=
  eventually_mem_dom_family (c := fun z => (gl (q z)).toPlumbing) hN hx₀ (isScSmooth_surfPar hN hq)
    contDiff_plumbOf (fun z _ => plumbOf_eq (q z)) hp hn

omit hN hx₀ hq hp hn in
/-- **Formula (3.9) on `S°`**: `Ξ(q, ξ) = Γ ∘ ⊕̂_a(ξ) ∘ δ(v)`. -/
theorem pullForm_liftForm (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ)
    (w : D.Fu J 0) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) :
    D.𝒟.pullForm (gl q).toPlumbing (liftForm hT q w) p =
      (transportMap J D.L ⟨D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl q).toPlumbing p),
        D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) (D.𝒟.proj (gl q).toPlumbing p)⟩).comp
      ((D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p).comp (shiftJ α.dom.j (str q) p)) := by
  have h1 := pullForm_shiftForm (hκ := agreesOn_str q) (gluedOf q w) hp
  ext v
  exact congrArg (fun T : E2 →L[ℝ] E => transportMap J D.L ⟨_, _⟩ (T v)) h1

include hk2 hk3

/-- **`Γ` and `δ` are smooth families of isomorphisms**: near a point of `S°` which is not nodal the forms
`Ξ(q(z), ξ(z))` along the maps of `α_{q(z)}` are sc-smooth if the forms `⊕̂_{a(z)} ξ(z)` are. -/
theorem surfFormAt_lift_of_glue (hT : SmallDiskStructure.TorusConstituents α.dom) (hU : D.IsShort J)
    {w : X 0 → D.Fu J 0}
    (hF : SurfFormAt k δ' h0' hmono' (fun z p => D.𝒟.gluedMap (gl (q z)).toPlumbing β D.A.neckQ α.u
      (D.𝒟.proj (gl (q z)).toPlumbing p)) (fun z p => D.𝒟.pullForm (gl (q z)).toPlumbing (gluedOf (q z) (w z)) p)
      x₀ p₀) :
    SurfFormAt k δ' h0' hmono' (fun z p => (fam hT (q z)).u (D.𝒟.proj (gl (q z)).toPlumbing p))
      (fun z p => D.𝒟.pullForm (gl (q z)).toPlumbing (liftForm hT (q z) (w z)) p) x₀ p₀ := by
  have hθ := isScSmooth_surfPar hN hq
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_surfScAt_glued hN hx₀ hq hp hn
  have hR : SmoothTangent (A := E2) (A₁ := E2) (fun y : D.family.Param × α.dom.S => y.2)
      (fun y => shiftJ α.dom.j (D.family.𝔡.j y.1.2) y.2) (D.surfPar (q x₀).1) p₀ :=
    smoothTangent_shiftJ (κ := D.family.𝔡.j) (τ := fun w : D.family.Param => w.2) contDiff_snd
      (Filter.eventually_of_mem (D.family.𝔡.isOpen_V.mem_nhds (D.family.v_mem (base (q x₀)))) fun v hv => D.family.𝔡.smooth v hv)
  have k1 := hF.comp hk2 hk3 hN hx₀ hθ (G := fun y : D.family.Param × α.dom.S => y.2)
    (Eventually.of_forall fun _ => contMDiffAt_snd) rfl (by
      change Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : α.dom.S → α.dom.S) p₀)
      rw [mfderiv_id]; exact fun v w h => h) hR
  have k2 := SurfFormAt.transport J D.L hk2 hk3 (surfScAt_gluedMap hN hx₀ hq hp hn) hψ h1 h2 hN hx₀
    (glueSection_mem_transportUnits hU (q x₀) _).1 k1
  refine k2.congr ?_
  filter_upwards [eventually_mem_glueDom hN hx₀ hq hp hn] with v hv
  exact ⟨(fam_u_eq hT (q v.1) _).symm, (pullForm_liftForm hT (q v.1) (w v.1) hv).symm⟩

/-- **The converse**: the forms `⊕̂_{a(z)} ξ(z)` are sc-smooth near `p₀` if the forms `Ξ(q(z), ξ(z))` are. -/
theorem surfFormAt_glue_of_lift (hT : SmallDiskStructure.TorusConstituents α.dom) (hU : D.IsShort J)
    {w : X 0 → D.Fu J 0}
    (hF : SurfFormAt k δ' h0' hmono' (fun z p => (fam hT (q z)).u (D.𝒟.proj (gl (q z)).toPlumbing p))
      (fun z p => D.𝒟.pullForm (gl (q z)).toPlumbing (liftForm hT (q z) (w z)) p) x₀ p₀) :
    SurfFormAt k δ' h0' hmono' (fun z p => D.𝒟.gluedMap (gl (q z)).toPlumbing β D.A.neckQ α.u
      (D.𝒟.proj (gl (q z)).toPlumbing p)) (fun z p => D.𝒟.pullForm (gl (q z)).toPlumbing (gluedOf (q z) (w z)) p)
      x₀ p₀ := by
  have hθ := isScSmooth_surfPar hN hq
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_surfScAt_glued hN hx₀ hq hp hn
  have hR : SmoothTangent (A := E2) (A₁ := E2) (fun y : D.family.Param × α.dom.S => y.2)
      (fun y => shiftInv α.dom.j (D.family.𝔡.j y.1.2) y.2) (D.surfPar (q x₀).1) p₀ :=
    smoothTangent_shiftInv (κ := D.family.𝔡.j) (τ := fun w : D.family.Param => w.2) contDiff_snd
      (Filter.eventually_of_mem (D.family.𝔡.isOpen_V.mem_nhds (D.family.v_mem (base (q x₀)))) fun v hv => D.family.𝔡.smooth v hv)
      (Filter.eventually_of_mem (D.family.𝔡.isOpen_V.mem_nhds (D.family.v_mem (base (q x₀)))) fun v hv =>
        shiftJ_injective_of_orient (D.orient v hv))
  have k1 := (SurfFormAt.transport_inverse J D.L hk2 hk3 (surfScAt_gluedMap hN hx₀ hq hp hn) hψ h1 h2 hN hx₀
    (Ξ := fun z p => D.𝒟.pullForm (gl (q z)).toPlumbing (liftForm hT (q z) (w z)) p)
    (glueSection_mem_transportUnits hU (q x₀) _) (hF.congr (Eventually.of_forall fun v =>
      ⟨fam_u_eq hT (q v.1) _, rfl⟩)))
  have k2 := k1.comp hk2 hk3 hN hx₀ hθ (G := fun y : D.family.Param × α.dom.S => y.2)
    (Eventually.of_forall fun _ => contMDiffAt_snd) rfl (by
      change Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : α.dom.S → α.dom.S) p₀)
      rw [mfderiv_id]; exact fun v w h => h) hR
  refine k2.congr ?_
  filter_upwards [eventually_mem_glueDom hN hx₀ hq hp hn] with v hv
  refine ⟨rfl, ?_⟩
  have e1 := transportInv_comp (glueSection_mem_transportUnits hU (q v.1) (D.𝒟.proj (gl (q v.1)).toPlumbing v.2))
  have e2 := shiftJ_comp_shiftInv (j := α.dom.j) (κ := str (q v.1)) (y := v.2)
    (shiftJ_injective_of_orient (D.orient _ (D.family.v_mem (base (q v.1)))) v.2)
  rw [pullForm_liftForm hT (q v.1) (w v.1) hv]
  ext c
  have e2' := congrArg (fun T : E2 →L[ℝ] E2 => T c) e2
  have e1' := congrArg (fun T : E →L[ℝ] E =>
    T (D.𝒟.pullForm (gl (q v.1)).toPlumbing (gluedOf (q v.1) (w v.1)) v.2 c)) e1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1' e2' ⊢
  exact (congrArg (fun c => transportInv J D.L _ (transportMap J D.L _
    (D.𝒟.pullForm (gl (q v.1)).toPlumbing (gluedOf (q v.1) (w v.1)) v.2 c))) e2').trans e1'

/-- **The forms `Ξ(q(z), ξ(z))` depend sc-smoothly on `z`** near every point of `S°` which is not nodal, if the
forms `ξ(z)` do near every point of `S` which is not nodal. -/
theorem surfFormAt_liftForm (hT : SmallDiskStructure.TorusConstituents α.dom) (hU : D.IsShort J)
    {w : X 0 → D.Fu J 0}
    (hw : ∀ y ∉ nodalPts α.dom, SurfFormAt k δ' h0' hmono' (fun _ => α.u) (fun z => D.formOf J (w z)) x₀ y) :
    SurfFormAt k δ' h0' hmono' (fun z p => (fam hT (q z)).u (D.𝒟.proj (gl (q z)).toPlumbing p))
      (fun z p => D.𝒟.pullForm (gl (q z)).toPlumbing (liftForm hT (q z) (w z)) p) x₀ p₀ :=
  surfFormAt_lift_of_glue hN hx₀ hq hk2 hk3 hp hn hT hU
    (surfFormAt_glueForm hk2 hk3 D.isGluingData hβ J D.centre.smooth D.centre.sep hN hx₀
      (isScSmooth_surfPar hN hq) contDiff_plumbOf (fun z _ => plumbOf_eq (q z)) (fun z _ => D.isForm_formOf J (w z))
      hw hp hn)

end GoodData

end GWMemoir.General
