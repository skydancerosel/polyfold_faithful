import SFT.Examples.LiftPrimitive
import SFT.Examples.MappingTorusJ
import SFT.Invariance.EndLimit
import SFT.Invariance.LinearizedChart
import SFT.Invariance.SmoothCurvePosition

/-!
# The mapping torus: curves and fields in the coordinates of `ℝ³`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

Let `Q` be the mapping torus of a hyperbolic matrix with the almost complex structure `J e_U = e^{-2μt} e_S`. A holomorphic curve in `ℝ × Q` and a field along it are given locally by maps `û, η` to `ℝ × ℝ³`, and the equations for them have constant coefficients up to the factors `e^{±2μt}`.

* `EigenBasis.Ih`: the almost complex structure of `ℝ × ℝ³`; `EigenBasis.aK_par1`: it belongs to `J̃`.
* `EigenBasis.IsLift`: `û, η` are the coordinates of a holomorphic curve and of a solution of the linearized equation at a point.
* **`EigenBasis.exists_isLift`**: these coordinates exist near each point off the punctures.
* `IsLift.hol_t`, …, **`IsLift.lin_U`, `IsLift.lin_S`**: the equations in the coordinates `t, U, S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open MulAction QuotientMfd E3 SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change SFT.Perturbation

/-! ## 1. The projection -/

namespace QuotientMfd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : Type*} [Group Γ] [MulAction Γ E] [FiniteDimensional ℝ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E] [IsSmoothAction Γ E]

/-- **The derivative of the projection** in the frames of the charts. -/
theorem hasMFDerivAt_proj (z : E) : ∃ g : Γ, lift (proj Γ z) = g • z ∧ HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (proj Γ (E := E)) z (fderiv ℝ (fun x : E => g • x) z) := by
  obtain ⟨g, hg⟩ := exists_chart_proj (proj Γ z) (mem_chart_source E (proj Γ z))
  refine ⟨g, hg.self_of_nhds, continuous_proj.continuousAt, ?_⟩
  have h1 : HasFDerivAt (fun x : E => g • x) (fderiv ℝ (fun x : E => g • x) z) z := ((IsSmoothAction.contDiff_smul g).differentiable (by simp) z).hasFDerivAt
  exact (h1.congr_of_eventuallyEq hg).hasFDerivWithinAt

/-- The derivative of a map of a vector space, computed as a map of manifolds. -/
theorem fderiv_eq_of_hasMFDerivAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {L : E →L[ℝ] V} {z : E} (h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) f z L) : fderiv ℝ f z = L := mfderiv_eq_fderiv.symm.trans h.mfderiv

end QuotientMfd

variable {A : SL(2, ℤ)} (e : EigenBasis A)

/-- The map `Ψ = ε ∘ pr : ℝ³ → V`. -/
abbrev liftE {V : Type} (ε : MappingTorus A → V) (z : E3) : V := ε (proj (DeckGroup A) z)

namespace EigenBasis

/-! ## 2. The almost complex structure on `ℝ × ℝ³` -/

/-- `(r, v) ↦ (-t(v), r ∂_t + J v)`. -/
def Ih (z : E3) : ℝ × E3 →L[ℝ] ℝ × E3 :=
  (ContinuousLinearMap.inl ℝ ℝ E3).comp (-((coordL 1 none).comp (ContinuousLinearMap.snd ℝ ℝ E3))) +
    (ContinuousLinearMap.inr ℝ ℝ E3).comp ((ContinuousLinearMap.fst ℝ ℝ E3).smulRight (bas 1 none) + (e.JE z).comp (ContinuousLinearMap.snd ℝ ℝ E3))

theorem Ih_apply (z : E3) (w : ℝ × E3) : e.Ih z w = (-t w.2, w.1 • bas 1 none + e.JE z w.2) := Prod.ext (add_zero _) (zero_add _)

theorem contDiff_Ih : ContDiff ℝ ∞ e.Ih := contDiff_const.add (contDiff_const.clm_comp (contDiff_const.add (e.contDiff_JE.clm_comp contDiff_const)))

theorem fderiv_Ih (z ζ : E3) (w : ℝ × E3) : fderiv ℝ e.Ih z ζ w = (0, (-(2 * e.μ * t ζ) * (Real.exp (-(2 * e.μ * t z)) * e.U w.2)) • e.eS - ((2 * e.μ * t ζ) * (Real.exp (2 * e.μ * t z) * e.S w.2)) • e.eU) := by
  have ht : HasFDerivAt (fun z : E3 => 2 * e.μ * t z) ((2 * e.μ) • coordL 1 none) z := (coordL 1 none).hasFDerivAt.const_mul _
  have h2 := ((ht.neg.exp.mul_const (e.U w.2)).smul_const e.eS).sub ((ht.exp.mul_const (e.S w.2)).smul_const e.eU)
  have h1 : HasFDerivAt (fun z => e.Ih z w) _ z := ((hasFDerivAt_const (-t w.2) z).prodMk (h2.const_add (w.1 • bas 1 none))).congr_of_eventuallyEq (Eventually.of_forall fun z => (e.Ih_apply z w).trans (Prod.ext rfl (congrArg (w.1 • bas 1 none + ·) (e.JE_apply z w.2))))
  have h3 := ((e.contDiff_Ih.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)).unique h1
  have h4 := congrArg (fun L : E3 →L[ℝ] ℝ × E3 => L ζ) h3
  have h6 : coordL 1 none ζ = t ζ := rfl
  have h5 : fderiv ℝ e.Ih z ζ w = (0, (e.U w.2 * (Real.exp (-(2 * e.μ * t z)) * -(2 * e.μ * t ζ))) • e.eS - (e.S w.2 * (Real.exp (2 * e.μ * t z) * (2 * e.μ * t ζ))) • e.eU) := by
    simpa [h6] using h4
  rw [h5]
  congr 3 <;> ring

/-- `J̃` in the frames of the charts. -/
theorem Jtilde_proj {z : E3} {g : DeckGroup A} (hg : lift (proj (DeckGroup A) z) = g • z) (w : ℝ × E3) :
    e.mappingTorusJ.Jtilde (proj (DeckGroup A) z) (w.1, fderiv ℝ (fun x : E3 => g • x) z w.2) = ((e.Ih z w).1, fderiv ℝ (fun x : E3 => g • x) z (e.Ih z w).2) := by
  have h1 : t (fderiv ℝ (fun x : E3 => g • x) z w.2) = t w.2 := by rw [DeckGroup.fderiv_smul]; rfl
  have h2 : fderiv ℝ (fun x : E3 => g • x) z (bas 1 none) = bas 1 none := by
    rw [DeckGroup.fderiv_smul]
    refine ext' rfl ?_ ?_
    · change (A ^ g.k) 0 0 * x (bas 1 none) + (A ^ g.k) 0 1 * y (bas 1 none) = x (bas 1 none)
      simp [bas]
    · change (A ^ g.k) 1 0 * x (bas 1 none) + (A ^ g.k) 1 1 * y (bas 1 none) = y (bas 1 none)
      simp [bas]
  rw [e.mappingTorusJ.Jtilde_apply, mappingTorusSH_reeb, mappingTorusJ_J, hg, e.isInvariantEnd_JE g z w.2, Ih_apply, map_add, map_smul, h2]
  exact Prod.ext (congrArg Neg.neg h1) rfl

section Ambient

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ε : MappingTorus A → ι → ℝ} (𝒜 : Ambient e.mappingTorusJ ε)

include 𝒜 in
theorem contDiff_liftE : ContDiff ℝ ∞ (liftE ε) := contDiff_comp_proj 𝒜.emb.contMDiff

include 𝒜 in
theorem fderiv_liftE {z : E3} {g : DeckGroup A} (h : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (proj (DeckGroup A)) z (fderiv ℝ (fun x : E3 => g • x) z)) (v : E3) :
    fderiv ℝ (liftE ε) z v = tanMap E3 ε (proj (DeckGroup A) z) (fderiv ℝ (fun x : E3 => g • x) z v) := by
  have h0 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ι → ℝ) (liftE ε) z ((tanMap E3 ε (proj (DeckGroup A) z)).comp (fderiv ℝ (fun x : E3 => g • x) z)) := HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) z (𝒜.hasMFDerivAt_emb (proj (DeckGroup A) z)) h
  have h1 := fderiv_eq_of_hasMFDerivAt h0
  exact congrArg (fun L : E3 →L[ℝ] ι → ℝ => L v) h1

theorem injective_smul (g : DeckGroup A) (z : E3) : Injective (fderiv ℝ (fun x : E3 => g • x) z) := fun v w h => by
  rw [DeckGroup.fderiv_smul] at h
  have h1 := congrArg (mapL (A ^ (-g.k))) h
  rwa [← mapL_mul, ← mapL_mul, ← zpow_add, neg_add_cancel, zpow_zero, mapL_one, mapL_one] at h1

include 𝒜 in
theorem injective_fderiv_liftE (z : E3) : Injective (fderiv ℝ (liftE ε) z) := fun v w h => by
  obtain ⟨g, -, h2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) z
  rw [e.fderiv_liftE 𝒜 h2, e.fderiv_liftE 𝒜 h2] at h
  exact injective_smul g z (𝒜.injective_tan _ h)

include 𝒜 in
theorem par1_eq_zero {z : E3} {w : ℝ × E3} (h : par1 (fderiv ℝ (liftE ε) z) w = 0) : w = 0 :=
  Prod.ext (congrArg (fun p : ℝ × (ι → ℝ) => p.1) h) (e.injective_fderiv_liftE 𝒜 z ((congrArg (fun p : ℝ × (ι → ℝ) => p.2) h).trans (map_zero _).symm))

include 𝒜 in
/-- The vectors `(r, DΨ v)` are tangent. -/
theorem par1_eq_tv (z : E3) (w : ℝ × E3) : ∃ ξ : E3, par1 (fderiv ℝ (liftE ε) z) w = Ambient.tv (E := E3) ε (proj (DeckGroup A) z) w.1 ξ := by
  obtain ⟨g, -, h2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) z
  exact ⟨_, Prod.ext rfl (e.fderiv_liftE 𝒜 h2 w.2)⟩

theorem aP_par1 (z : E3) (w : ℝ × E3) : 𝒜.aP (liftE ε z) (par1 (fderiv ℝ (liftE ε) z) w) = par1 (fderiv ℝ (liftE ε) z) w := by
  obtain ⟨ξ, h⟩ := e.par1_eq_tv 𝒜 z w
  rw [h]; exact 𝒜.aP_tv _ _

/-- **The extension of `J̃` in the coordinates of `ℝ × ℝ³`.** -/
theorem aK_par1 (z : E3) (w : ℝ × E3) : 𝒜.aK (liftE ε z) (par1 (fderiv ℝ (liftE ε) z) w) = par1 (fderiv ℝ (liftE ε) z) (e.Ih z w) := by
  obtain ⟨g, h1, h2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) z
  have h3 : ∀ w : ℝ × E3, par1 (fderiv ℝ (liftE ε) z) w = Ambient.tv (E := E3) ε (proj (DeckGroup A) z) w.1 (fderiv ℝ (fun x : E3 => g • x) z w.2) := fun w => Prod.ext rfl (e.fderiv_liftE 𝒜 h2 w.2)
  change 𝒜.A _ (𝒜.aP _ _) = _
  rw [e.aP_par1, h3, h3, 𝒜.A_tv, e.Jtilde_proj h1]

end Ambient

/-! ## 3. Curves and fields -/

variable {δ : WeightSequence e.mappingTorusJ} {X : ChartData δ}

variable (X) in
/-- **Coordinates `û, η` at a point** of a holomorphic curve and of a solution of the linearized equation. -/
structure IsLift (w : (ZSp δ X.hB X.N) 0) (û η : X.Srf.S → ℝ × E3) (z : X.Srf.S) : Prop where
  mu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E3) û z
  mη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E3) η z
  a_eq : X.B.a z = (û z).1
  u_eq : X.B.u z = proj (DeckGroup A) (û z).2
  fld : X.fldPair w z = liftP (liftE (emC X.L)) ((û z).2, η z)
  d_fld : ∀ v, X.Srf.d (X.fldPair w) z v = fderiv ℝ (liftP (liftE (emC X.L))) ((û z).2, η z) ((X.Srf.d û z v).2, X.Srf.d η z v)
  hol : ∀ v, X.Srf.d û z v + e.Ih (û z).2 (X.Srf.d û z (X.Srf.j.J z v)) = 0
  lin : ∀ v, linK X.Srf e.Ih û η z v = 0

set_option maxHeartbeats 1000000 in
/-- **The coordinates exist.** -/
theorem exists_isLift (𝒜 : Ambient e.mappingTorusJ (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) (hh : ∀ y, (bld X.hB).crSection δ y = 0) {w : (ZSp δ X.hB X.N) 0}
    (ht : ∀ y ∉ X.B.punct, 𝒜.aP (emC X.L (X.B.u y)) (fldA X.𝓕.𝔅 X.L X.v₀ w y) = fldA X.𝓕.𝔅 X.L X.v₀ w y)
    (hw : ∀ y ∉ (endSystem δ X.hB).pts, ∀ v, 𝒜.aP (glW X X.center y).2 (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ w) y v) = 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) :
    ∃ û η : X.Srf.S → ℝ × E3, ∀ᶠ z in 𝓝 y, e.IsLift X w û η z := by
  have hsm := Building.isSmoothCylMap hl
  have hP : ∀ z ∉ (endSystem δ X.hB).pts, z ∉ X.B.punct := fun z hz h1 => hz ((mem_pts_iff X.hB).2 (Or.inl h1))
  obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (X.B.u y)
  obtain ⟨ρ, r1, r2, r3⟩ := exists_localLift 𝒜.emb z₀
  rw [hz₀] at r1 r3
  have hΨ := e.contDiff_liftE 𝒜
  have hcu : ContinuousAt X.B.u y := (hsm.smooth y hy).2.continuousAt
  have hcq : ContinuousAt (emC X.L) (X.B.u y) := 𝒜.emb.contMDiff.continuous.continuousAt
  let û : X.Srf.S → ℝ × E3 := fun z => (X.B.a z, ρ (emC X.L (X.B.u z)))
  let η : X.Srf.S → ℝ × E3 := fun z => ((fldA X.𝓕.𝔅 X.L X.v₀ w z).1, fderiv ℝ ρ (emC X.L (X.B.u z)) (fldA X.𝓕.𝔅 X.L X.v₀ w z).2)
  -- the simple properties near `y`
  have key : ∀ᶠ z in 𝓝 y, z ∉ (endSystem δ X.hB).pts ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E3) 1 û z ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E3) 1 η z ∧ X.B.u z = proj (DeckGroup A) (û z).2 ∧
      fldA X.𝓕.𝔅 X.L X.v₀ w z = par1 (fderiv ℝ (liftE (emC X.L)) (û z).2) (η z) := by
    filter_upwards [EndSystem.eventually_notMem hy, (hcq.comp hcu).eventually r1, hcu.eventually r3.eventually_nhds] with z b1 b2 b3
    have c1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Fin X.N → ℝ) 1 (fun z => emC X.L (X.B.u z)) z := ((𝒜.emb.contMDiff _).comp z (hsm.smooth z b1).2).of_le (by simp)
    have c2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) 1 (fun z => ρ (emC X.L (X.B.u z))) z := ContMDiffAt.comp (I' := 𝓘(ℝ, Fin X.N → ℝ)) z (b2.of_le (by simp)).contMDiffAt c1
    have c3 := ChartData.contMDiffAt_fldA w b1
    have c4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (Fin X.N → ℝ) →L[ℝ] E3) 1 (fun z => fderiv ℝ ρ (emC X.L (X.B.u z))) z := ContMDiffAt.comp (I' := 𝓘(ℝ, Fin X.N → ℝ)) z ((b2.fderiv_right (m := ∞) (by simp)).of_le (by simp)).contMDiffAt c1
    have c5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 (fun z => (fldA X.𝓕.𝔅 X.L X.v₀ w z).1) z := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) z (contDiff_fst (n := 1)).contMDiff.contMDiffAt c3
    have c6 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Fin X.N → ℝ) 1 (fun z => (fldA X.𝓕.𝔅 X.L X.v₀ w z).2) z := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) z (contDiff_snd (n := 1)).contMDiff.contMDiffAt c3
    refine ⟨b1, ((hsm.smooth z b1).1.of_le (by simp)).prodMk_space c2, c5.prodMk_space (c4.clm_apply c6), b3.self_of_nhds.symm, ?_⟩
    -- the field is tangent
    obtain ⟨r, ξ, hξ⟩ := 𝒜.exists_tv_of (ht z (hP z b1))
    obtain ⟨z₁, hz₁⟩ := surjective_proj (Γ := DeckGroup A) (X.B.u z)
    obtain ⟨g, -, hg⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) z₁
    have hs : ∃ v, fderiv ℝ (fun x : E3 => g • x) z₁ v = ξ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ (fun x : E3 => g • x) z₁ : E3 →ₗ[ℝ] E3))).1 (injective_smul g z₁) ξ
    obtain ⟨v, rfl⟩ := hs
    have d1 : tanMap E3 (emC X.L) (X.B.u z) (fderiv ℝ (fun x : E3 => g • x) z₁ v) = fderiv ℝ (liftE (emC X.L)) z₁ v := by rw [← hz₁]; exact (e.fderiv_liftE 𝒜 hg v).symm
    have d2 : (fun z' => liftE (emC X.L) (ρ (liftE (emC X.L) z'))) =ᶠ[𝓝 z₁] liftE (emC X.L) := by
      have d3 : Tendsto (proj (DeckGroup A)) (𝓝 z₁) (𝓝 (X.B.u z)) := by rw [← hz₁]; exact continuous_proj.continuousAt
      filter_upwards [d3.eventually b3] with z' hz'
      exact congrArg (emC X.L) hz'
    have d4 : liftE (emC X.L) z₁ = emC X.L (X.B.u z) := congrArg (emC X.L) hz₁
    have d5 : DifferentiableAt ℝ ρ (liftE (emC X.L) z₁) := by rw [d4]; exact b2.differentiableAt (by simp)
    have d6 := congrArg (fun L : E3 →L[ℝ] (Fin X.N → ℝ) => L v) d2.fderiv_eq
    rw [show (fun z' => liftE (emC X.L) (ρ (liftE (emC X.L) z'))) = liftE (emC X.L) ∘ (ρ ∘ liftE (emC X.L)) from rfl, fderiv_comp z₁ (hΨ.differentiable (by simp) _) (d5.comp z₁ (hΨ.differentiable (by simp) _)),
      fderiv_comp z₁ d5 (hΨ.differentiable (by simp) _)] at d6
    have d7 : fderiv ℝ (liftE (emC X.L)) (ρ (emC X.L (X.B.u z))) (fderiv ℝ ρ (emC X.L (X.B.u z)) (fderiv ℝ (liftE (emC X.L)) z₁ v)) = fderiv ℝ (liftE (emC X.L)) z₁ v := by rw [← d4]; exact d6
    refine Prod.ext rfl ?_
    change _ = fderiv ℝ (liftE (emC X.L)) (ρ (emC X.L (X.B.u z))) (fderiv ℝ ρ (emC X.L (X.B.u z)) (fldA X.𝓕.𝔅 X.L X.v₀ w z).2)
    have d8 : (fldA X.𝓕.𝔅 X.L X.v₀ w z).2 = fderiv ℝ (liftE (emC X.L)) z₁ v := (congrArg Prod.snd hξ).trans d1
    rw [d8, d7]
  refine ⟨û, η, ?_⟩
  filter_upwards [key.eventually_nhds] with z hz
  obtain ⟨b1, b2, b3, b4, b5⟩ := hz.self_of_nhds
  have m1 := b2.mdifferentiableAt one_ne_zero
  have m2 := b3.mdifferentiableAt one_ne_zero
  have f1 : X.fldPair w =ᶠ[𝓝 z] fun z => liftP (liftE (emC X.L)) ((û z).2, η z) := by
    filter_upwards [hz] with z' hz'
    exact Prod.ext (congrArg (emC X.L) hz'.2.2.2.1) hz'.2.2.2.2
  have f2 : glW X X.center =ᶠ[𝓝 z] fun z => ((û z).1, liftE (emC X.L) (û z).2) := by
    filter_upwards [ChartData.glW_center_near (hP z b1), hz] with z' h1 hz'
    exact h1.trans (Prod.ext rfl (congrArg (emC X.L) hz'.2.2.2.1))
  have f3 : ∀ v, X.Srf.d û z v + e.Ih (û z).2 (X.Srf.d û z (X.Srf.j.J z v)) = 0 := fun v => by
    have h1 := ChartData.glW_holo 𝒜 hl b1 (hh z) v
    have h2 : ∀ v, X.Srf.d (glW X X.center) z v = par1 (fderiv ℝ (liftE (emC X.L)) (û z).2) (X.Srf.d û z v) := fun v => by
      have a1 : HasFDerivAt (fun p : ℝ × E3 => (p.1, liftE (emC X.L) p.2)) (par1 (fderiv ℝ (liftE (emC X.L)) (û z).2)) (û z) :=
        hasFDerivAt_fst.prodMk ((hΨ.differentiable (by simp) _).hasFDerivAt.comp (û z) hasFDerivAt_snd)
      exact congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T v) ((HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × E3)) z a1.hasMFDerivAt m1.hasMFDerivAt).congr_of_eventuallyEq f2).mfderiv
    rw [h2, h2, show (glW X X.center z).2 = liftE (emC X.L) (û z).2 from congrArg Prod.snd f2.self_of_nhds, e.aK_par1, ← map_add] at h1
    exact e.par1_eq_zero 𝒜 h1
  refine ⟨m1, m2, rfl, b4, f1.self_of_nhds, fun v => ?_, f3, fun v => ?_⟩
  · have a1 : HasFDerivAt (liftP (liftE (emC X.L))) _ ((û z).2, η z) := ((contDiffAt_liftP hΨ.contDiffAt).differentiableAt (by simp)).hasFDerivAt
    have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun z => (û z).2) z ((ContinuousLinearMap.snd ℝ ℝ E3).comp (X.Srf.d û z)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × E3)) (g := Prod.snd) z (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt.hasMFDerivAt m1.hasMFDerivAt
    have a3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 × (ℝ × E3)) (fun z => ((û z).2, η z)) z (((ContinuousLinearMap.snd ℝ ℝ E3).comp (X.Srf.d û z)).prod (X.Srf.d η z)) :=
      ⟨a2.1.prodMk m2.hasMFDerivAt.1, a2.2.prodMk m2.hasMFDerivAt.2⟩
    exact congrArg (fun T : E2 →L[ℝ] (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)) => T v) ((HasMFDerivAt.comp (I' := 𝓘(ℝ, E3 × (ℝ × E3))) z a1.hasMFDerivAt a3).congr_of_eventuallyEq f1).mfderiv
  · have h1 := hw z b1 v
    have h2 := linK_chart X.Srf (Ψ := liftE (emC X.L)) (K := 𝒜.aK) (I := e.Ih) (û := û) (η := η) (y := z) (contDiff_infty.1 hΨ 2).contDiffAt (𝒜.contDiff_aK.differentiable (by simp) _) (e.contDiff_Ih.differentiable (by simp) _)
      (Eventually.of_forall fun z' w' => e.aK_par1 𝒜 z' w') m1 m2 (f3 v) f2 (hz.mono fun z' hz' => hz'.2.2.2.2)
    rw [ChartData.linV_eq_linK, h2, show (glW X X.center z).2 = liftE (emC X.L) (û z).2 from congrArg Prod.snd f2.self_of_nhds, e.aP_par1] at h1
    exact e.par1_eq_zero 𝒜 h1

namespace IsLift

variable {e} {w : (ZSp δ X.hB X.N) 0} {û η : X.Srf.S → ℝ × E3} {z : X.Srf.S} (h : e.IsLift X w û η z) (v : E2)

theorem jj (f : X.Srf.S → ℝ × E3) : X.Srf.d f z (X.Srf.j.J z (X.Srf.j.J z v)) = -X.Srf.d f z v := by
  have h1 : X.Srf.j.J z (X.Srf.j.J z v) = -v := DFunLike.congr_fun (X.Srf.j.sq z) v
  rw [h1, map_neg]

include h

theorem hol_a : (X.Srf.d û z v).1 = t (X.Srf.d û z (X.Srf.j.J z v)).2 := eq_of_sub_eq_zero (by
  have := congrArg Prod.fst (h.hol v); rw [Ih_apply] at this; rw [sub_eq_add_neg]; exact this)

theorem hol_t : (X.Srf.d û z (X.Srf.j.J z v)).1 = -t (X.Srf.d û z v).2 := by
  rw [h.hol_a, jj v û]; rfl

theorem hol_U : e.U (X.Srf.d û z v).2 = Real.exp (2 * e.μ * t (û z).2) * e.S (X.Srf.d û z (X.Srf.j.J z v)).2 := by
  have h1 := congrArg (fun p : ℝ × E3 => e.U p.2) (h.hol v)
  rw [Ih_apply] at h1
  simp only [Prod.snd_add, map_add, map_smul, U_bas, U_JE, Prod.snd_zero, map_zero, smul_zero, zero_add] at h1
  linarith

theorem hol_S : e.S (X.Srf.d û z v).2 = -(Real.exp (-(2 * e.μ * t (û z).2)) * e.U (X.Srf.d û z (X.Srf.j.J z v)).2) := by
  have h1 := congrArg (fun p : ℝ × E3 => e.S p.2) (h.hol v)
  rw [Ih_apply] at h1
  simp only [Prod.snd_add, map_add, map_smul, S_bas, S_JE, Prod.snd_zero, map_zero, smul_zero, zero_add] at h1
  linarith

theorem lin_a : (X.Srf.d η z v).1 = t (X.Srf.d η z (X.Srf.j.J z v)).2 := eq_of_sub_eq_zero (by
  have h1 := congrArg Prod.fst (h.lin v)
  rw [linK, Ih_apply, fderiv_Ih] at h1
  simp only [Prod.fst_add, zero_add] at h1
  rw [sub_eq_add_neg]; exact h1)

theorem lin_t : (X.Srf.d η z (X.Srf.j.J z v)).1 = -t (X.Srf.d η z v).2 := by
  rw [h.lin_a, jj v η]; rfl

/-- `dU' = e^{2μt} (dS' + 2μ t' dS) ∘ j`. -/
theorem lin_U : e.U (X.Srf.d η z v).2 = Real.exp (2 * e.μ * t (û z).2) * (e.S (X.Srf.d η z (X.Srf.j.J z v)).2 + 2 * e.μ * t (η z).2 * e.S (X.Srf.d û z (X.Srf.j.J z v)).2) := by
  have h1 := congrArg (fun p : ℝ × E3 => e.U p.2) (h.lin v)
  rw [linK, Ih_apply, fderiv_Ih] at h1
  simp only [Prod.snd_add, map_add, map_sub, map_smul, U_bas, U_JE, U_eU, U_eS, Prod.snd_zero, map_zero, smul_eq_mul, mul_zero, zero_add, mul_one, zero_sub] at h1
  linarith

/-- `dS' + 2μ t' dS = -e^{-2μt} dU' ∘ j`. -/
theorem lin_S : e.S (X.Srf.d η z v).2 + 2 * e.μ * t (η z).2 * e.S (X.Srf.d û z v).2 = -(Real.exp (-(2 * e.μ * t (û z).2)) * e.U (X.Srf.d η z (X.Srf.j.J z v)).2) := by
  have h1 := congrArg (fun p : ℝ × E3 => e.S p.2) (h.lin v)
  rw [linK, Ih_apply, fderiv_Ih] at h1
  simp only [Prod.snd_add, map_add, map_sub, map_smul, S_bas, S_JE, S_eU, S_eS, Prod.snd_zero, map_zero, smul_eq_mul, mul_zero, zero_add, mul_one, sub_zero] at h1
  rw [h.hol_S v]
  linarith

end IsLift

end EigenBasis

end SFT
