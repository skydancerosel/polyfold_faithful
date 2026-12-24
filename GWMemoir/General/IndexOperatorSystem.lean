import GWMemoir.General.IndexOperatorFrames

/-!
# The holomorphic bundle of an operator of Cauchy–Riemann type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11).
`D` is an operator of Cauchy–Riemann type along `(u, J)` which commutes with `J`.  Its local
holomorphic frames make `u^*TQ` a holomorphic bundle over the closed surface `S`, a `FrameSystem`.

* `OperatorSystem W D`: a frame system `𝔤` with fibre `W`, complex linear isomorphisms
  `φ z : W → T_{u(z)}Q`, and the readings `P y z` of the frames in the charts of `Q`.
* **`exists_operatorSystem`**: there is one, if `dim Q = 2 dim_ℂ W`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart
open CROperator (DiffSec mulJ secRead_mulJ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

variable (W) in
/-- **The holomorphic structure on `u^*TQ` given by the operator `D`.** -/
structure OperatorSystem (D : CROperator JJ) where
  /-- The frame system. -/
  𝔤 : FrameSystem X W
  T_eq : 𝔤.T = ∅
  /-- The identification of the fibres. -/
  φ : X.S → W ≃L[ℝ] E
  φ_I : ∀ z w, φ z (Complex.I • w) = JJ.J z (φ z w)
  /-- The frame at `y` read in the chart of `Q` at `u(y)`. -/
  P : X.S → X.S → W →L[ℝ] E
  smooth : ∀ y, SmoothNear (P y) y
  inv : ∀ y, ∀ᶠ z in 𝓝 y, ∃ e : W ≃L[ℝ] E, P y z = e
  read : ∀ y, ∀ᶠ z in 𝓝 y, ∀ v, rd (chartAt E (u y)) (u z) (φ z (𝔤.g y z v)) = P y z v
  eqn : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ nodalPts X → ∀ (f : X.S → W) (η : Section E X),
    DifferentiableAt ℝ (fun w => f ((ctr y).symm w)) (ctr y z) →
    (∀ᶠ x in 𝓝 z, secRead u (chartAt E (u y)) η x = P y x (f x)) →
      formRead u (ctr y) (chartAt E (u y)) (D.toFun η) z = P y z (surfaceDbar (ctr y) f z)

lemma surfaceDbar_apply {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ)
    {M : X.S → W →L[ℂ] W} {x : X.S} (hx : x ∈ κ.source) (hM : SmoothNear M x) (w : W) :
    surfaceDbar κ M x w = surfaceDbar κ (fun z => M z w) x := by
  let ev : (W →L[ℂ] W) →L[ℂ] W := ContinuousLinearMap.apply ℂ W w
  exact (dbarW_clm_apply (h := fun _ => ev) (differentiableAt_const _)
    (hM.differentiableAt hκ hx)).symm

lemma eventually_not_nodal (y : X.S) : ∀ᶠ z in 𝓝 y, z ≠ y → z ∉ nodalPts X := by
  have h := ((finite_nodalPts X).subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds
    (fun h : y ∈ nodalPts X \ {y} => h.2 rfl)
  filter_upwards [h] with z hz h1 h2 using hz ⟨h2, h1⟩

/-- **The operator `D` defines a frame system.** -/
theorem exists_operatorSystem (D : CROperator JJ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hD : IsComplexCR D) (hd : finrank ℝ E = 2 * finrank ℂ W) : Nonempty (OperatorSystem W D) := by
  choose φ hφ using fun z => exists_complex_frame (W := W) (K := JJ.J z) (JJ.sq z) hd
  choose P hPs hPe hPI hPD using exists_operator_frame W D hu hD hd
  have hψ : ∀ y, chartAt E (u y) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := fun y =>
    chartAt_mem (u y)
  have hsrc : ∀ y, ∀ᶠ z in 𝓝 y, u z ∈ (chartAt E (u y)).source := fun y =>
    eventually_source hu.continuous (mem_chart_source E (u y))
  let C : X.S → X.S → W →L[ℝ] W := fun y z =>
    ((φ z).symm : E →L[ℝ] W).comp ((rdInv (chartAt E (u y)) (u z)).comp (P y z))
  let g : X.S → X.S → W →L[ℂ] W := fun y z => cxPartFun (C y z)
  have hg : ∀ y, ∀ᶠ z in 𝓝 y, ∀ v, φ z (g y z v) = rdInv (chartAt E (u y)) (u z) (P y z v) := by
    intro y
    filter_upwards [hsrc y, hPI y] with z hz hI v
    have h1 : ∀ w, C y z (Complex.I • w) = Complex.I • C y z w := fun w => by
      apply (φ z).injective
      rw [hφ]
      change φ z ((φ z).symm _) = JJ.J z (φ z ((φ z).symm _))
      rw [(φ z).apply_symm_apply, (φ z).apply_symm_apply]
      apply rd_injective (hψ y) hz
      rw [← JJ.mat_rd (hψ y) hz]
      change rd _ (u z) (rdInv _ (u z) (P y z (Complex.I • w))) =
        JJ.mat _ z (rd _ (u z) (rdInv _ (u z) (P y z w)))
      rw [rd_rdInv (hψ y) hz, rd_rdInv (hψ y) hz, hI]
    rw [show g y z v = C y z v from cxPartFun_of_comm h1 v]
    exact (φ z).apply_symm_apply _
  have hread : ∀ y, ∀ᶠ z in 𝓝 y, ∀ v, rd (chartAt E (u y)) (u z) (φ z (g y z v)) = P y z v := by
    intro y
    filter_upwards [hg y, hsrc y] with z h1 h2 v
    rw [h1, rd_rdInv (hψ y) h2]
  have hunit : ∀ y, ∀ᶠ z in 𝓝 y, IsUnit (g y z) := by
    intro y
    filter_upwards [hread y, hPe y, hsrc y] with z h1 ⟨e, he⟩ hz
    have hi : Injective (g y z) := fun v w hvw => by
      apply e.injective
      change (e : W →L[ℝ] E) v = (e : W →L[ℝ] E) w
      rw [← he, ← h1, ← h1, hvw]
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (g y z : W →ₗ[ℂ] W))).1 hi⟩
  -- the transition maps
  have hhol : ∀ y, ∀ᶠ z in 𝓝 y, HolAtW (fun x => Ring.inverse (g z x) * g y x) z := by
    intro y
    filter_upwards [(hunit y).eventually_nhds, (hread y).eventually_nhds, (hsrc y).eventually_nhds,
      eventually_not_nodal y, (hPs y).eventually_near, (hPD y).eventually_nhds,
      ((ctr y).open_source.mem_nhds (mem_ctr y))] with z h1 h2 h3 h4 h5 h6 h7
    by_cases hzy : z = y
    · subst hzy
      refine (HolAtW.const (1 : W →L[ℂ] W)).congr ?_
      filter_upwards [h1] with x hx using (Ring.inverse_mul_cancel _ hx).symm
    have hzn := h4 hzy
    have hzn' : ∀ᶠ x in 𝓝 z, x ∉ nodalPts X :=
      (finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hzn
    set M : X.S → W →L[ℂ] W := fun x => Ring.inverse (g z x) * g y x with hM
    have hMe : ∀ᶠ x in 𝓝 z, ∀ v, g z x (M x v) = g y x v := by
      filter_upwards [hunit z] with x hx v using mul_ringInverse_apply hx _
    have hMr : ∀ᶠ x in 𝓝 z, ∀ v, P z x (M x v) =
        chg (chartAt E (u y)) (chartAt E (u z)) (chartAt E (u y) (u x)) (P y x v) := by
      filter_upwards [hMe, hread z, h2, h3, hsrc z] with x e1 e2 e3 e4 e5 v
      rw [← e2, e1, ← e3]
      exact rd_trans (hψ y) (hψ z) e4 e5 _
    -- smoothness
    have hMs : SmoothNear M z := by
      obtain ⟨e, he⟩ := (hPe z).self_of_nhds
      obtain ⟨h8, h9⟩ := (hPs z).clm_inverse he
      have h10 := h8.clm_comp ((smoothNear_chg hu (hψ y) (hψ z) h3.self_of_nhds
        (hsrc z).self_of_nhds).clm_comp h5)
      refine (h10.clmR (cxPart W)).congr_near ?_
      filter_upwards [h9, hMr] with x ⟨e', he'⟩ h11
      have h12 : ∀ v, ((ContinuousLinearMap.inverse (P z x)).comp
          ((chg (chartAt E (u y)) (chartAt E (u z)) (chartAt E (u y) (u x))).comp (P y x))) v =
          M x v := fun v => by
        simp only [ContinuousLinearMap.comp_apply]
        rw [← h11, he', ContinuousLinearMap.inverse_equiv]
        exact e'.symm_apply_apply _
      ext v
      rw [cxPart_apply, cxPartFun_of_comm (fun w => by rw [h12, h12, _root_.map_smul]), h12]
    refine holAtW_of_dbar_zero' (ctr_hol z) (mem_ctr z) hMs (mem_nhdsWithin_of_mem_nhds ?_)
    filter_upwards [hzn', hMs.eventually_near, (ctr z).open_source.mem_nhds (mem_ctr z), hPD z,
      h6, h2.eventually_nhds, hMe.eventually_nhds, h3,
      hPe z, (hread z).eventually_nhds, (ctr y).open_source.mem_nhds h7] with x hxn hMx hx e1 e5 e3
        e4 e7 ⟨e, he⟩ e8 e9
    ext w
    rw [surfaceDbar_apply (ctr_hol z) hx hMx, zero_apply]
    let η : Section E X := fun x => φ x (g y x w)
    have f1 := e5 hxn (fun _ => w) η (differentiableAt_const _) (by
      filter_upwards [e3] with x' hx' using hx' w)
    have f2 : surfaceDbar (ctr y) (fun _ : X.S => w) x = 0 := by
      rw [surfaceDbar, dbarW_eq, fderiv_fun_const]; simp
    rw [f2, map_zero] at f1
    have hz : JJ.IsAnti (0 : Form E X) x := fun v => by simp
    have f3 : D.toFun η x = 0 := by
      refine form_eq_of_formRead (ξ' := 0) (ctr_hol y) (hψ y) e9 e7 (D.anti _ x hxn) hz ?_
      rw [f1, formRead]; simp
    have f4 := e1 hxn (fun x => M x w) η
      ((hMx.clm_applyC (SmoothNear.const w)).differentiableAt (ctr_hol z) hx) (by
        filter_upwards [e4, e8] with x' h11 h12
        rw [← h12, h11]; rfl)
    have f5 : formRead u (ctr z) (chartAt E (u z)) (D.toFun η) x = 0 := by
      rw [formRead, f3]; simp
    rw [f5, he] at f4
    exact (e.map_eq_zero_iff.1 f4.symm)
  exact ⟨{
    𝔤 := { T := ∅, g := g, unit := fun y => (hunit y).mono fun _ h _ => h
           hol := fun y => (hhol y).mono fun _ h _ => h }
    T_eq := rfl
    φ := φ
    φ_I := hφ
    P := P
    smooth := hPs
    inv := hPe
    read := hread
    eqn := hPD }⟩

end GWMemoir.General
