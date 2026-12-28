import SFT.Building.UnstableArea
import SFT.Compactness.AreaMeasure
import SFT.Examples.MappingTorusSpheres
import SFT.Examples.UnitSquareCover

/-!
# The mapping torus: the unstable components of holomorphic buildings have area at least one

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.2, 3.9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5.

Let `Q` be the mapping torus of a hyperbolic matrix and `(a, u)` a holomorphic building. Spheres with at most two special points have area `0` (`EigenBasis.area_eq_zero_of_sphere`). Let `C` be a component without special points, of any genus, and with positive area.

1. `a + i t` is holomorphic in local lifts of `u`. By the maximum principle `a` and `t` are locally constant on `C`, so `u(C)` lies in a fibre `{t = c}`, a torus of area `1` (`exists_fibre`).
2. In local lifts `W = e^{-μc} U + i e^{μc} S` is holomorphic and `u^*ω = |W'|² ds ∧ dt`. By the identity theorem `W` is nowhere locally constant, so `u : C → {t = c}` is open (`nhds_le_map`), and `u(C)` is the whole fibre (`exists_cover_fibre`).
3. `C` is a countable disjoint union of measurable pieces in charts. The area of the image of a piece is at most the integral of the Jacobian, which is the area of the piece, and the images cover the fibre. So the area of `C` is `≥ 1` (`one_le_area`).

* `EigenBasis.exists_isPlaneLift`: the local form of a holomorphic building in a chart.
* **`EigenBasis.one_le_area`**: components without special points and with positive area have area `≥ 1`.
* **`EigenBasis.unstableAreaGE_one`**: the unstable components which are not trivial cylinders have area `≥ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff MatrixGroups ENNReal
open GWMemoir GWMemoir.General Polyfold SFT.Compactness

noncomputable section

namespace SFT

open NodedSurface QuotientMfd E3

variable {A : SL(2, ℤ)}

/-! ## 1. Local lifts in a holomorphic chart -/

/-- A pair of real functions with the Cauchy–Riemann equations is a holomorphic function. -/
theorem differentiableAt_of_cr {x y : ℂ → ℝ} {z : ℂ} (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z) (h1 : fderiv ℝ x z 1 = fderiv ℝ y z Complex.I) (h2 : fderiv ℝ x z Complex.I = -fderiv ℝ y z 1) :
    HasDerivAt (fun z => (x z : ℂ) + (y z : ℂ) * Complex.I) ((fderiv ℝ x z 1 : ℂ) + (fderiv ℝ y z 1 : ℂ) * Complex.I) z := by
  have e2 := Complex.ofRealCLM.hasFDerivAt.comp z hx.hasFDerivAt
  have e3 := Complex.ofRealCLM.hasFDerivAt.comp z hy.hasFDerivAt
  have e4 : HasFDerivAt (fun z => (x z : ℂ) + (y z : ℂ) * Complex.I) _ z := e2.add (e3.mul_const Complex.I)
  refine (hasFDerivAt_of_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ) (f := fun z => (x z : ℂ) + (y z : ℂ) * Complex.I) (f' := ContinuousLinearMap.toSpanSingleton ℂ ((fderiv ℝ x z 1 : ℂ) + (fderiv ℝ y z 1 : ℂ) * Complex.I)) e4 ?_).hasDerivAt.congr_deriv (by simp)
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : ∀ L : ℂ →L[ℝ] ℝ, L w = w.re * L 1 + w.im * L Complex.I := fun L => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; congr 1; rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have k1 := hw (fderiv ℝ x z)
  have k2 := hw (fderiv ℝ y z)
  rw [h2] at k1; rw [← h1] at k2
  change w • ((fderiv ℝ x z 1 : ℂ) + (fderiv ℝ y z 1 : ℂ) * Complex.I) = ((fderiv ℝ x z w : ℝ) : ℂ) + Complex.I • ((fderiv ℝ y z w : ℝ) : ℂ)
  rw [k1, k2]
  generalize fderiv ℝ x z 1 = r
  generalize fderiv ℝ y z 1 = r'
  apply Complex.ext
  · simp; try ring
  · simp; try ring

/-- The derivative of a map of the plane to the mapping torus. -/
def planeD (w : ℂ → MappingTorus A) (p : ℂ) : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) w p

/-- **Local lifts with a given value.** -/
theorem exists_planeLift {w : ℂ → MappingTorus A} {p₀ : ℂ} (hw : ∀ᶠ p in 𝓝 p₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ w p) {z₀ : E3} (hz₀ : proj (DeckGroup A) z₀ = w p₀) : ∃ F : ℂ → E3, F p₀ = z₀ ∧ ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ F p ∧ proj (DeckGroup A) (F p) = w p ∧
    ∃ g : DeckGroup A, lift (proj (DeckGroup A) (F p)) = g • F p ∧ ∀ v, planeD w p v = fderiv ℝ (fun x : E3 => g • x) (F p) (fderiv ℝ F p v) := by
  obtain ⟨N, ε, hε⟩ := exists_mappingTorus_emb (A := A)
  obtain ⟨ρ, r1, r2, r3⟩ := exists_localLift hε z₀
  have r0 : ρ (ε (w p₀)) = z₀ := hz₀ ▸ r2.self_of_nhds
  rw [hz₀] at r1 r3
  have hcw : ContinuousAt w p₀ := hw.self_of_nhds.continuousAt
  have hs : ContinuousAt (fun p => ε (w p)) p₀ := hε.contMDiff.continuous.continuousAt.comp hcw
  refine ⟨fun p => ρ (ε (w p)), r0, ?_⟩
  filter_upwards [hs.eventually r1, (hcw.eventually r3).eventually_nhds, hw] with p b1 b2 b0
  have b3 : ContDiffAt ℝ ∞ (fun p => ρ (ε (w p))) p := b1.comp p (contMDiffAt_iff_contDiffAt.1 ((hε.contMDiff _).comp p b0))
  obtain ⟨g, g1, g2⟩ := hasMFDerivAt_proj (Γ := DeckGroup A) (ρ (ε (w p)))
  refine ⟨b3, b2.self_of_nhds, g, g1, fun v => ?_⟩
  have k1 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) p g2 (b3.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (b2.mono fun s h => h.symm)
  exact congrArg (fun L : ℂ →L[ℝ] E3 => L v) k1.mfderiv

namespace EigenBasis

variable (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ} {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ}

/-- **The local form of a holomorphic building** in a chart `φ` at a point `y` which is not a special point. -/
structure IsPlaneLift (α : Building (mappingTorusSH A) 3 (δ.δ 0).δ) (φ : OpenPartialHomeomorph α.dom.S ℂ) (F : ℂ → E3) (z : ℂ) : Prop where
  tgt : z ∈ φ.target
  smooth_a : ContDiffAt ℝ ∞ (fun z => α.data.a (φ.symm z)) z
  smooth : ContDiffAt ℝ ∞ F z
  proj_eq : proj (DeckGroup A) (F z) = α.data.u (φ.symm z)
  a_I : fderiv ℝ (fun z => α.data.a (φ.symm z)) z Complex.I = -t (fderiv ℝ F z 1)
  t_I : t (fderiv ℝ F z Complex.I) = fderiv ℝ (fun z => α.data.a (φ.symm z)) z 1
  U_I : e.U (fderiv ℝ F z Complex.I) = -(Real.exp (2 * e.μ * t (F z)) * e.S (fderiv ℝ F z 1))
  S_I : e.S (fderiv ℝ F z Complex.I) = Real.exp (-(2 * e.μ * t (F z))) * e.U (fderiv ℝ F z 1)
  dens_eq : dens (pullOm (mappingTorusSH A).om α.data.u) φ z = stdOm 1 ![fderiv ℝ F z 1, fderiv ℝ F z Complex.I]

/-- **Local lifts of a holomorphic building** in a chart at a point which is not a special point. -/
theorem exists_isPlaneLift (hα : α.IsHolomorphic) {y : α.dom.S} (hy : y ∉ α.data.special) {φ : OpenPartialHomeomorph α.dom.S ℂ} (hφ : α.dom.IsHolChart φ y) {z₀ : E3} (hz₀ : proj (DeckGroup A) z₀ = α.data.u y) :
    ∃ F : ℂ → E3, F 0 = z₀ ∧ ∀ᶠ z in 𝓝 0, e.IsPlaneLift α φ F z := by
  have h0 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have hy0 : φ.symm 0 = y := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have hc : Tendsto φ.symm (𝓝 0) (𝓝 y) := hy0 ▸ (φ.continuousAt_symm h0).tendsto
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.target ∧ φ.symm z ∉ α.data.special := (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.target from φ.open_target.mem_nhds h0).and (hc.eventually (α.isBuilding.finite_special.isClosed.isOpen_compl.mem_nhds hy))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => α.data.a (φ.symm z)) z ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun z => α.data.u (φ.symm z)) z := h1.mono fun z hz => by
    have h3 := hα.contMDiffAt (y := φ.symm z) fun h => hz.2 ((Building.mem_pts_ends.1 h).elim (fun h => BuildingData.punct_subset_special h) Or.inr)
    exact ⟨ContMDiffAt.comp (g := α.data.a) z h3.1 (hφ.smooth_symm z hz.1), ContMDiffAt.comp (g := α.data.u) z h3.2 (hφ.smooth_symm z hz.1)⟩
  obtain ⟨F, F0, hF⟩ := exists_planeLift (h2.mono fun _ h => h.2) (hz₀.trans (congrArg α.data.u hy0.symm))
  refine ⟨F, F0, ?_⟩
  filter_upwards [h1, h2, hF] with z a1 a2 ⟨a3, a4, g, g1, g2⟩
  have hH : HolChart α.dom.j φ := ⟨hφ.smooth, hφ.smooth_symm, fun y hy => (hφ.2.2 y hy).2⟩
  have b1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z := (hφ.smooth_symm z a1.1).mdifferentiableAt (by simp)
  have b2 := hα.contMDiffAt (y := φ.symm z) fun h => a1.2 ((Building.mem_pts_ends.1 h).elim (fun h => BuildingData.punct_subset_special h) Or.inr)
  have b3 : ∀ v : ℂ, planeD (fun z => α.data.u (φ.symm z)) z v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) α.data.u (φ.symm z) : E2 →L[ℝ] E3) (dInv φ z v) := fun v =>
    congrArg (fun T : ℂ →L[ℝ] E3 => T v) (mfderiv_comp z (b2.2.mdifferentiableAt (by simp)) b1)
  have b4 : ∀ v : ℂ, fderiv ℝ (fun z => α.data.a (φ.symm z)) z v = α.dom.d α.data.a (φ.symm z) (dInv φ z v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (mfderiv_comp z (b2.1.mdifferentiableAt (by simp)) b1)
  have b5 : ((fderiv ℝ (fun z => α.data.a (φ.symm z)) z Complex.I, fderiv ℝ (fun x : E3 => g • x) (F z) (fderiv ℝ F z Complex.I)) : ℝ × E3) =
      e.mappingTorusJ.Jtilde (proj (DeckGroup A) (F z)) (fderiv ℝ (fun z => α.data.a (φ.symm z)) z 1, fderiv ℝ (fun x : E3 => g • x) (F z) (fderiv ℝ F z 1)) := by
    rw [← g2, ← g2, b3, b3, b4, b4, a4, dInv_I hH a1.1]
    exact hα (φ.symm z) (fun h => a1.2 (BuildingData.punct_subset_special h)) (fun h => a1.2 (Or.inr h)) (dInv φ z 1)
  obtain ⟨c1, c2, c3, c4⟩ := e.jtilde_lift_eq g1 b5
  refine ⟨a1.1, contMDiffAt_iff_contDiffAt.1 a2.1, a3, a4, c1, c2, c3, c4, ?_⟩
  rw [dens_pullOm b1 (b2.2.mdifferentiableAt (by simp))]
  change stdOm 1 ![planeD (fun z => α.data.u (φ.symm z)) z 1, planeD (fun z => α.data.u (φ.symm z)) z Complex.I] = _
  rw [g2, g2, DeckGroup.fderiv_smul, stdOm_mapL]

/-- The derivative of a linear function of a lift. -/
theorem fderiv_clm {F : ℂ → E3} {z : ℂ} (h : ContDiffAt ℝ ∞ F z) (L : E3 →L[ℝ] ℝ) (v : ℂ) : fderiv ℝ (fun p => L (F p)) z v = L (fderiv ℝ F z v) := by
  rw [show (fun p => L (F p)) = L ∘ F from rfl, fderiv_comp z L.differentiableAt (h.differentiableAt (by simp)), L.fderiv]; rfl

/-- `a + i t` is holomorphic. -/
theorem IsPlaneLift.hol_at {φ : OpenPartialHomeomorph α.dom.S ℂ} {F : ℂ → E3} {z : ℂ} (h : e.IsPlaneLift α φ F z) : DifferentiableAt ℂ (fun z => (α.data.a (φ.symm z) : ℂ) + (tL (F z) : ℂ) * Complex.I) z :=
  (differentiableAt_of_cr (y := fun z => tL (F z)) (h.smooth_a.differentiableAt (by simp)) ((tL.contDiff.contDiffAt.comp z h.smooth).differentiableAt (by simp))
    (by rw [fderiv_clm h.smooth tL]; exact h.t_I.symm) (by rw [fderiv_clm h.smooth tL]; exact h.a_I)).differentiableAt

/-- **On a part of the curve in the fibre `{t = c}` the function `e^{-μc} U + i e^{μc} S` is holomorphic**, and the density of the area is the square of the absolute value of its derivative. -/
theorem IsPlaneLift.hol_W {φ : OpenPartialHomeomorph α.dom.S ℂ} {F : ℂ → E3} {z : ℂ} (h : e.IsPlaneLift α φ F z) {c : ℝ} (hc : t (F z) = c) :
    ∃ w', HasDerivAt (fun z => ((Real.exp (-(e.μ * c)) * e.U (F z) : ℝ) : ℂ) + ((Real.exp (e.μ * c) * e.S (F z) : ℝ) : ℂ) * Complex.I) w' z ∧ dens (pullOm (mappingTorusSH A).om α.data.u) φ z = Complex.normSq w' := by
  have k1 := fun v => fderiv_clm h.smooth (Real.exp (-(e.μ * c)) • e.U) v
  have k2 := fun v => fderiv_clm h.smooth (Real.exp (e.μ * c) • e.S) v
  have hU := h.U_I
  have hS := h.S_I
  rw [hc] at hU hS
  have E1 : Real.exp (-(e.μ * c)) * Real.exp (2 * e.μ * c) = Real.exp (e.μ * c) := by rw [← Real.exp_add]; congr 1; ring
  have E2 : Real.exp (e.μ * c) * Real.exp (-(2 * e.μ * c)) = Real.exp (-(e.μ * c)) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨_, differentiableAt_of_cr (x := fun z => (Real.exp (-(e.μ * c)) • e.U) (F z)) (y := fun z => (Real.exp (e.μ * c) • e.S) (F z))
    (((Real.exp (-(e.μ * c)) • e.U).contDiff.contDiffAt.comp z h.smooth).differentiableAt (by simp)) (((Real.exp (e.μ * c) • e.S).contDiff.contDiffAt.comp z h.smooth).differentiableAt (by simp)) ?_ ?_, ?_⟩
  · rw [k1, k2]; simp only [_root_.smul_apply, smul_eq_mul]; rw [hS, ← mul_assoc, E2]
  · rw [k1, k2]; simp only [_root_.smul_apply, smul_eq_mul]; rw [hU, mul_neg, ← mul_assoc, E1]
  · rw [h.dens_eq, e.stdOm_eq_US, hU, hS, k1, k2, Complex.normSq_add_mul_I]
    simp only [_root_.smul_apply, smul_eq_mul]
    have E3 : Real.exp (-(2 * e.μ * c)) = Real.exp (-(e.μ * c)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have E4 : Real.exp (2 * e.μ * c) = Real.exp (e.μ * c) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [E3, E4]; ring


end EigenBasis

/-! ## 2. Components without special points -/

/-- A neighbourhood of `y` in a chart. -/
theorem eventually_chart_iff {X : NodedSurface} {y : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ y) {P : X.S → Prop} : (∀ᶠ z in 𝓝 0, P (φ.symm z)) ↔ ∀ᶠ y' in 𝓝 y, P y' := by
  have h0 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have hy0 : φ.symm 0 = y := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have h1 := φ.symm.map_nhds_eq (x := (0 : ℂ)) h0
  rw [hy0] at h1
  rw [← h1]; rfl

/-- A property which is locally constant on a component. -/
theorem forall_mem_component {X : NodedSurface} {x : X.S} {P : X.S → Prop} (h : ∀ y ∈ connectedComponent x, ∀ᶠ y' in 𝓝 y, (P y' ↔ P y)) {y₀ : X.S} (hy₀ : y₀ ∈ connectedComponent x) (h0 : P y₀) : ∀ y ∈ connectedComponent x, P y := by
  have hopen : IsOpen (connectedComponent x) := by
    have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
    exact isOpen_connectedComponent
  have hc : IsClopen {y | y ∈ connectedComponent x ∧ P y} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · by_cases hyx : y ∈ connectedComponent x
      · filter_upwards [h y hyx] with y' h1 h2
        exact hy ⟨hyx, h1.1 h2.2⟩
      · filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hyx] with y' h1 h2
        exact h1 h2.1
    · filter_upwards [h y hy.1, hopen.mem_nhds hy.1] with y' h1 h2
      exact ⟨h2, h1.2 hy.2⟩
  intro y hy
  have h1 := hc.connectedComponent_subset (show y₀ ∈ _ from ⟨hy₀, h0⟩)
  rw [← connectedComponent_eq hy₀] at h1
  exact (h1 hy).2

/-- A field of alternating forms vanishes where its density vanishes. -/
theorem eq_zero_of_dens {X : NodedSurface} {y : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ y) {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) {z : ℂ} (hz : z ∈ φ.target) (h : dens σ φ z = 0) : σ (φ.symm z) = 0 := by
  have hs : φ.symm z ∈ φ.source := φ.map_target hz
  have e : dInv φ z = X.vec φ (φ.symm z) := by rw [NodedSurface.vec, φ.right_inv hz]; rfl
  have h1 : ∀ v : E2, ∃ r r' : ℝ, v = r • dInv φ z 1 + r' • dInv φ z Complex.I := fun v => by
    refine ⟨(X.dφ φ (φ.symm z) v).re, (X.dφ φ (φ.symm z) v).im, ?_⟩
    rw [e, ← map_smul, ← map_smul, ← map_add]
    refine (hφ.vec_dφ hs v).symm.trans (congrArg _ ?_)
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have h2 : σ (φ.symm z) (dInv φ z 1) (dInv φ z Complex.I) = 0 := h
  have h3 : σ (φ.symm z) (dInv φ z Complex.I) (dInv φ z 1) = 0 := by
    have := halt (φ.symm z) (dInv φ z 1 + dInv φ z Complex.I)
    simp only [map_add, _root_.add_apply, halt, h2] at this
    linarith
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun v' => ?_
  obtain ⟨r, r', rfl⟩ := h1 v
  obtain ⟨s, s', rfl⟩ := h1 v'
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, halt, h2, h3, _root_.zero_apply, smul_zero, add_zero]

/-- The coordinates `x + i y`. -/
def lc : E3 →L[ℝ] ℂ := (coordL 1 (some (0, 0))).smulRight (1 : ℂ) + (coordL 1 (some (0, 1))).smulRight Complex.I

/-- The values of `x + i y`. -/
theorem lc_apply (v : E3) : lc v = ⟨x v, y v⟩ := by
  change x v • (1 : ℂ) + y v • Complex.I = _
  apply Complex.ext <;> simp

/-- The points of the fibre `{t = c}`. -/
def fibrePt (A : SL(2, ℤ)) (c : ℝ) (w : ℂ) : MappingTorus A := proj (DeckGroup A) (E3.mk c w.re w.im)

/-- The parametrization of the fibre is continuous. -/
theorem continuous_mk_plane (c : ℝ) : Continuous fun w : ℂ => E3.mk c w.re w.im := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun o => ?_)
  rcases o with _ | ⟨a, b⟩
  · exact continuous_const
  · change Continuous fun w : ℂ => if b = 0 then w.re else w.im
    split_ifs
    · exact Complex.continuous_re
    · exact Complex.continuous_im

/-- The points with `t = c` in the coordinates `x`, `y`. -/
theorem mk_eq_of_t {v : E3} {c : ℝ} (h : t v = c) : v = E3.mk c (lc v).re (lc v).im := by rw [lc_apply]; exact ext' h rfl rfl

/-- The Jacobian of `x + i y` is the density of `ω`. -/
theorem det_lc (T : ℂ →L[ℝ] E3) : (lc.comp T).det = stdOm 1 ![T 1, T Complex.I] := by
  rw [UnitSquare.det_eq, stdOm_eq]
  change (lc (T 1)).re * (lc (T Complex.I)).im - (lc (T Complex.I)).re * (lc (T 1)).im = _
  simp only [lc_apply]

namespace EigenBasis

variable (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ} {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ}

/-- **The maximum principle**: near a maximum of `a` the functions `a` and `t` are constant. -/
theorem const_of_max {y : α.dom.S} {φ : OpenPartialHomeomorph α.dom.S ℂ} (hφ : α.dom.IsHolChart φ y) {F : ℂ → E3} (hF : ∀ᶠ z in 𝓝 0, e.IsPlaneLift α φ F z) (hm : ∀ᶠ y' in 𝓝 y, α.data.a y' ≤ α.data.a y) :
    ∀ᶠ z in 𝓝 0, α.data.a (φ.symm z) = α.data.a y ∧ t (F z) = t (F 0) := by
  have hy0 : φ.symm 0 = y := by rw [← hφ.2.1, φ.left_inv hφ.1]
  let h : ℂ → ℂ := fun z => (α.data.a (φ.symm z) : ℂ) + (tL (F z) : ℂ) * Complex.I
  have hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ h z := hF.mono fun z hz => hz.hol_at
  have hn : ∀ z, ‖Complex.exp (h z)‖ = Real.exp (α.data.a (φ.symm z)) := fun z => by rw [Complex.norm_exp]; congr 1; simp [h]
  have hmax : IsLocalMax (norm ∘ fun z => Complex.exp (h z)) 0 := by
    filter_upwards [(eventually_chart_iff hφ).2 hm] with z hz
    simp only [comp_apply, hn, hy0]
    exact Real.exp_le_exp.2 hz
  have h1 := Complex.eventually_eq_of_isLocalMax_norm (hd.mono fun z hz => hz.cexp) hmax
  -- `h` is constant
  have h2 : ∀ᶠ z in 𝓝 0, deriv h z = 0 := by
    filter_upwards [h1.eventually_nhds, hd] with z a1 a2
    have a3 : deriv (fun z => Complex.exp (h z)) z = 0 := by
      have : (fun z => Complex.exp (h z)) =ᶠ[𝓝 z] fun _ => Complex.exp (h 0) := a1
      rw [this.deriv_eq]; simp
    rw [(a2.hasDerivAt.cexp).deriv] at a3
    exact (mul_eq_zero.1 a3).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and h2)
  have h3 : ∀ z ∈ ball (0 : ℂ) r, h z = h 0 := fun z hz => (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected (fun z hz => (hb z hz).1.differentiableWithinAt) (fun z hz => (hb z hz).2) hz (mem_ball_self hr))
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  have h4 := h3 z hz
  have h5 := congrArg Complex.re h4
  have h6 := congrArg Complex.im h4
  simp only [h, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h5 h6
  exact ⟨h5.trans (by rw [hy0]), h6⟩

section Component

variable (hα : α.IsHolomorphic) {x : α.dom.S} (hsp : α.data.special ∩ connectedComponent x = ∅)
include hα hsp

/-- `a` is constant on the component. -/
theorem a_eq_of_component : ∀ y ∈ connectedComponent x, ∀ᶠ y' in 𝓝 y, α.data.a y' = α.data.a y := by
  have hns : ∀ y ∈ connectedComponent x, y ∉ α.data.special := fun y hy h => (hsp.subset ⟨h, hy⟩ : y ∈ (∅ : Set _))
  have hcont : ∀ y ∈ connectedComponent x, ContinuousAt α.data.a y := fun y hy => (α.isBuilding.continuousAt fun h => hns y hy (BuildingData.punct_subset_special h)).1
  have hopen : IsOpen (connectedComponent x) := by
    have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    exact isOpen_connectedComponent
  obtain ⟨y₀, hy₀, hmax⟩ := isClosed_connectedComponent.isCompact.exists_isMaxOn ⟨x, mem_connectedComponent⟩ fun y hy => (hcont y hy).continuousWithinAt
  have h1 : ∀ y ∈ connectedComponent x, α.data.a y = α.data.a y₀ := forall_mem_component (fun y hy => by
    by_cases hm : α.data.a y = α.data.a y₀
    · obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart y
      obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (α.data.u y)
      obtain ⟨F, -, hF⟩ := e.exists_isPlaneLift hα (hns y hy) hφ hz₀
      have h2 := e.const_of_max hφ hF (by filter_upwards [hopen.mem_nhds hy] with y' hy'; rw [hm]; exact hmax hy')
      filter_upwards [(eventually_chart_iff (P := fun y' => α.data.a y' = α.data.a y) hφ).1 (h2.mono fun _ h => h.1)] with y' h3
      rw [h3]
    · filter_upwards [(hcont y hy).eventually (isOpen_ne.mem_nhds hm)] with y' h3
      exact iff_of_false h3 hm) hy₀ rfl
  intro y hy
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  rw [h1 y hy, h1 y' hy']

/-- **The image of the component lies in one fibre `{t = c}`.** -/
theorem exists_fibre : ∃ c : ℝ, ∀ y ∈ connectedComponent x, ∃ z₀ : E3, proj (DeckGroup A) z₀ = α.data.u y ∧ t z₀ = c := by
  have hns : ∀ y ∈ connectedComponent x, y ∉ α.data.special := fun y hy h => (hsp.subset ⟨h, hy⟩ : y ∈ (∅ : Set _))
  obtain ⟨x₀, hx₀⟩ := surjective_proj (Γ := DeckGroup A) (α.data.u x)
  refine ⟨t x₀, forall_mem_component (fun y hy => ?_) mem_connectedComponent ⟨x₀, hx₀, rfl⟩⟩
  obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart y
  obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (α.data.u y)
  obtain ⟨F, F0, hF⟩ := e.exists_isPlaneLift hα (hns y hy) hφ hz₀
  have h2 := e.const_of_max hφ hF ((e.a_eq_of_component hα hsp y hy).mono fun _ h => h.le)
  refine (eventually_chart_iff hφ).1 ?_
  filter_upwards [hF, h2] with z h3 h4
  rw [F0] at h4
  have key : ∀ {v v' : E3} {q q' : MappingTorus A}, proj (DeckGroup A) v = q → proj (DeckGroup A) v' = q' → t v = t v' → (∃ z₀, proj (DeckGroup A) z₀ = q ∧ t z₀ = t x₀) → ∃ z₀, proj (DeckGroup A) z₀ = q' ∧ t z₀ = t x₀ := by
    rintro v v' _ _ rfl rfl ht ⟨w, hw, hw'⟩
    obtain ⟨g, rfl⟩ := proj_eq_iff.1 hw
    exact ⟨g • v', proj_smul g v', by rw [← hw']; change t v' + g.k = t v + g.k; rw [ht]⟩
  exact ⟨key h3.proj_eq hz₀ h4.2, key hz₀ h3.proj_eq h4.2.symm⟩

/-- **Where the area is positive the curve is open in the fibre.** -/
theorem not_eventually_zero (hpos : 0 < α.data.area x) : ∀ y ∈ connectedComponent x, ¬ ∀ᶠ y' in 𝓝 y, pullOm (mappingTorusSH A).om α.data.u y' = 0 := by
  have hns : ∀ y ∈ connectedComponent x, y ∉ α.data.special := fun y hy h => (hsp.subset ⟨h, hy⟩ : y ∈ (∅ : Set _))
  intro y₁ hy₁ h0
  have h1 := forall_mem_component (P := fun y => ∀ᶠ y' in 𝓝 y, pullOm (mappingTorusSH A).om α.data.u y' = 0) (fun y hy => ?_) hy₁ h0
  · refine hpos.ne' ?_
    have h6 : α.data.area x = α.dom.surfaceIntegral fun _ => 0 := surfaceIntegral_congr (N := ∅) finite_empty fun y _ => by
      by_cases hyx : y ∈ connectedComponent x
      · rw [indicator_of_mem hyx]; exact (h1 y hyx).self_of_nhds
      · rw [indicator_of_notMem hyx]
    have : Nonempty α.dom.S := ⟨x⟩
    exact h6.trans (surfaceIntegral_zero (X := α.dom.conn))
  · by_cases hP : ∀ᶠ y' in 𝓝 y, pullOm (mappingTorusSH A).om α.data.u y' = 0
    · filter_upwards [hP.eventually_nhds] with y' hy'
      exact iff_of_true hy' hP
    obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart y
    obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (α.data.u y)
    obtain ⟨F, F0, hF⟩ := e.exists_isPlaneLift hα (hns y hy) hφ hz₀
    have h2 := e.const_of_max hφ hF ((e.a_eq_of_component hα hsp y hy).mono fun _ h => h.le)
    let W : ℂ → ℂ := fun z => ((Real.exp (-(e.μ * t (F 0))) * e.U (F z) : ℝ) : ℂ) + ((Real.exp (e.μ * t (F 0)) * e.S (F z) : ℝ) : ℂ) * Complex.I
    have hW : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ W z ∧ z ∈ φ.target ∧ dens (pullOm (mappingTorusSH A).om α.data.u) φ z = Complex.normSq (deriv W z) := by
      filter_upwards [hF, h2] with z a1 a2
      obtain ⟨w', b1, b2⟩ := IsPlaneLift.hol_W e a1 a2.2
      exact ⟨b1.differentiableAt, a1.tgt, by rw [b2, b1.deriv]⟩
    have hA : AnalyticAt ℂ (deriv W) 0 := (Complex.analyticAt_iff_eventually_differentiableAt.2 (hW.mono fun _ h => h.1)).deriv
    rcases hA.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
    · refine absurd ((eventually_chart_iff hφ).1 ?_) hP
      filter_upwards [h3, hW] with z a1 a2
      exact eq_zero_of_dens (σ := pullOm (mappingTorusSH A).om α.data.u) hφ (fun _ a => pullOm_self a) a2.2.1 (by rw [a2.2.2, a1, map_zero])
    · refine (eventually_chart_iff hφ).1 ?_
      have hy0 : φ.symm 0 = y := by rw [← hφ.2.1, φ.left_inv hφ.1]
      filter_upwards [eventually_nhdsWithin_iff.1 h3, hW] with z a1 a2
      refine iff_of_false ?_ hP
      by_cases hz : z = 0
      · rw [hz, hy0]; exact hP
      · intro h4
        have h5 := h4.self_of_nhds
        have h6 : dens (pullOm (mappingTorusSH A).om α.data.u) φ z = 0 := by
          have h7 : pullOm (mappingTorusSH A).om α.data.u (φ.symm z) = 0 := h5
          unfold dens; rw [h7]; rfl
        rw [a2.2.2] at h6
        exact a1 hz (Complex.normSq_eq_zero.1 h6)

/-- **The curve is open in the fibre**: `x + i y` is an open map in local coordinates. -/
theorem nhds_le_map (hpos : 0 < α.data.area x) {y : α.dom.S} (hy : y ∈ connectedComponent x) {φ : OpenPartialHomeomorph α.dom.S ℂ} (hφ : α.dom.IsHolChart φ y) {F : ℂ → E3} (hF : ∀ᶠ z in 𝓝 0, e.IsPlaneLift α φ F z) :
    𝓝 (lc (F 0)) ≤ map (fun z => lc (F z)) (𝓝 0) := by
  have h2 := e.const_of_max hφ hF ((e.a_eq_of_component hα hsp y hy).mono fun _ h => h.le)
  set c := t (F 0) with hc
  let W : ℂ → ℂ := fun z => ((Real.exp (-(e.μ * c)) * e.U (F z) : ℝ) : ℂ) + ((Real.exp (e.μ * c) * e.S (F z) : ℝ) : ℂ) * Complex.I
  have hW : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ W z ∧ z ∈ φ.target ∧ dens (pullOm (mappingTorusSH A).om α.data.u) φ z = Complex.normSq (deriv W z) := by
    filter_upwards [hF, h2] with z a1 a2
    obtain ⟨w', b1, b2⟩ := IsPlaneLift.hol_W e a1 a2.2
    exact ⟨b1.differentiableAt, a1.tgt, by rw [b2, b1.deriv]⟩
  have h3 : 𝓝 (W 0) ≤ map W (𝓝 0) := by
    refine ((Complex.analyticAt_iff_eventually_differentiableAt.2 (hW.mono fun _ h => h.1)).eventually_constant_or_nhds_le_map_nhds).resolve_left fun h3 => ?_
    refine e.not_eventually_zero hα hsp hpos y hy ((eventually_chart_iff hφ).1 ?_)
    filter_upwards [h3.eventually_nhds, hW] with z a1 a2
    refine eq_zero_of_dens (σ := pullOm (mappingTorusSH A).om α.data.u) hφ (fun _ a => pullOm_self a) a2.2.1 ?_
    have : W =ᶠ[𝓝 z] fun _ => W 0 := a1
    rw [a2.2.2, this.deriv_eq]; simp
  -- the linear change of the coordinates
  let M : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight (Real.exp (e.μ * c) • lc e.eU) + Complex.imCLM.smulRight (Real.exp (-(e.μ * c)) • lc e.eS)
  have hE : Real.exp (e.μ * c) * Real.exp (-(e.μ * c)) = 1 := by rw [← Real.exp_add]; simp
  have hdec : ∀ v : E3, lc v = e.U v • lc e.eU + e.S v • lc e.eS := fun v => by
    have k0 : lc (bas 1 none) = 0 := by
      change coordL 1 (some (0, 0)) (bas 1 none) • (1 : ℂ) + coordL 1 (some (0, 1)) (bas 1 none) • Complex.I = 0
      rw [coordL_bas, coordL_bas]; simp
    have k1 : t (v - t v • bas 1 none) = 0 := by
      change coordL 1 none (v - t v • bas 1 none) = 0
      rw [map_sub, map_smul, coordL_bas]; simp [t]; exact sub_self _
    have k2 := e.eq_of_t_eq_zero k1
    have k4 : e.U (v - t v • bas 1 none) = e.U v := by rw [map_sub, map_smul, e.U_bas]; simp
    have k5 : e.S (v - t v • bas 1 none) = e.S v := by rw [map_sub, map_smul, e.S_bas]; simp
    rw [k4, k5] at k2
    have k3 := congrArg lc k2
    rw [map_sub, map_smul, k0, smul_zero, sub_zero, map_add, map_smul, map_smul] at k3
    exact k3
  have hMW : ∀ p q : ℝ, M ((Real.exp (-(e.μ * c)) * p : ℝ) + (Real.exp (e.μ * c) * q : ℝ) * Complex.I) = p • lc e.eU + q • lc e.eS := fun p q => by
    have k0 : ∀ w : ℂ, M w = w.re • (Real.exp (e.μ * c) • lc e.eU) + w.im • (Real.exp (-(e.μ * c)) • lc e.eS) := fun w => rfl
    rw [k0]
    rw [smul_smul, smul_smul]
    congr 2
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]; linear_combination p * hE
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]; linear_combination q * hE
  have hMs : Surjective M := fun ζ => ⟨_, (hMW (e.U (E3.mk 0 ζ.re ζ.im)) (e.S (E3.mk 0 ζ.re ζ.im))).trans ((hdec _).symm.trans (by rw [lc_apply]; rfl))⟩
  have hMo : IsOpenMap M := M.isOpenMap hMs
  have h4 : ∀ z, lc (F z) = M (W z) := fun z => (hdec _).trans (hMW _ _).symm
  rw [show (fun z => lc (F z)) = M ∘ W from funext h4, h4, ← Filter.map_map]
  exact (hMo.nhds_le (W 0)).trans (Filter.map_mono h3)

/-- **The component covers its fibre.** -/
theorem exists_cover_fibre (hpos : 0 < α.data.area x) {c : ℝ} (hc : ∀ y ∈ connectedComponent x, ∃ z₀ : E3, proj (DeckGroup A) z₀ = α.data.u y ∧ t z₀ = c) (w : ℂ) : ∃ y ∈ connectedComponent x, α.data.u y = fibrePt A c w := by
  have hns : ∀ y ∈ connectedComponent x, y ∉ α.data.special := fun y hy h => (hsp.subset ⟨h, hy⟩ : y ∈ (∅ : Set _))
  have hopen : IsOpen (connectedComponent x) := by
    have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    exact isOpen_connectedComponent
  have hcont : ContinuousOn α.data.u (connectedComponent x) := fun y hy => (α.isBuilding.continuousAt fun h => hns y hy (BuildingData.punct_subset_special h)).2.continuousWithinAt
  have hK : IsClosed (α.data.u '' connectedComponent x) := (isClosed_connectedComponent.isCompact.image_of_continuousOn hcont).isClosed
  have hcl : IsClopen (fibrePt A c ⁻¹' (α.data.u '' connectedComponent x)) := by
    refine ⟨hK.preimage (continuous_proj.comp (continuous_mk_plane c)), isOpen_iff_mem_nhds.2 ?_⟩
    rintro w ⟨y, hy, hyw⟩
    obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart y
    obtain ⟨F, F0, hF⟩ := e.exists_isPlaneLift hα (hns y hy) hφ (z₀ := E3.mk c w.re w.im) hyw.symm
    have h2 := e.const_of_max hφ hF ((e.a_eq_of_component hα hsp y hy).mono fun _ h => h.le)
    have h3 := e.nhds_le_map hα hsp hpos hy hφ hF
    rw [F0] at h2 h3
    have h4 : lc (E3.mk c w.re w.im) = w := by rw [lc_apply]; rfl
    rw [h4] at h3
    refine h3 (mem_map.2 ?_)
    filter_upwards [hF, h2, (eventually_chart_iff (P := fun y' => y' ∈ connectedComponent x) hφ).2 (hopen.mem_nhds hy)] with z a1 a2 a3
    refine ⟨φ.symm z, a3, a1.proj_eq.symm.trans ?_⟩
    exact congrArg (proj (DeckGroup A)) (mk_eq_of_t (a2.2.trans rfl))
  obtain ⟨z₀, h1, h2⟩ := hc x mem_connectedComponent
  have h3 : lc z₀ ∈ fibrePt A c ⁻¹' (α.data.u '' connectedComponent x) := ⟨x, mem_connectedComponent, h1.symm.trans (congrArg (proj (DeckGroup A)) (mk_eq_of_t h2))⟩
  have h4 : w ∈ fibrePt A c ⁻¹' (α.data.u '' connectedComponent x) := (hcl.eq_univ ⟨_, h3⟩).symm ▸ mem_univ w
  exact h4

/-- **A component without special points and with positive area has area `≥ 1`.** -/
theorem one_le_area (hpos : 0 < α.data.area x) : 1 ≤ α.data.area x := by
  classical
  let mS : MeasurableSpace α.dom.S := borel _
  have bS : BorelSpace α.dom.S := ⟨rfl⟩
  have hne : Nonempty α.dom.S := ⟨x⟩
  set C := connectedComponent x with hC
  have hns : ∀ y ∈ C, y ∉ α.data.special := fun y hy h => (hsp.subset ⟨h, hy⟩ : y ∈ (∅ : Set _))
  have hopen : IsOpen C := by
    have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    exact isOpen_connectedComponent
  obtain ⟨c, hc⟩ := e.exists_fibre hα hsp
  let σ : α.dom.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := C.indicator (pullOm (mappingTorusSH A).om α.data.u)
  have s1 : ∀ y ∈ C, σ y = pullOm (mappingTorusSH A).om α.data.u y := fun y hy => indicator_of_mem hy _
  have s0 : ∀ y ∉ C, σ y = 0 := fun y hy => indicator_of_notMem hy _
  have halt : ∀ y a, σ y a a = 0 := fun y a => by
    by_cases hy : y ∈ C
    · rw [s1 y hy]; exact pullOm_self a
    · rw [s0 y hy]; rfl
  have hN : (α.data.punct ∪ α.dom.nodalPts).Finite := α.isBuilding.finite_punct.union α.dom.finite_nodalPts
  have hnn : ∀ z ∉ α.data.punct ∪ α.dom.nodalPts, ∀ v, 0 ≤ σ z v (α.dom.j.J z v) := fun z hz v => by
    by_cases hy : z ∈ C
    · rw [s1 z hy]; exact om_nonneg_of_hol (hα z (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)) v)
    · rw [s0 z hy]; exact le_rfl
  have hint : SurfIntegrable α.dom.conn σ := SurfIntegrable.indicator (X := α.dom.conn) (α.isBuilding.integrable le_rfl (δ.δ 0).pos hne) ⟨isClosed_connectedComponent, hopen⟩
  have hμ : formMeasure α.dom.conn σ univ = ENNReal.ofReal (α.data.area x) := formMeasure_univ (X := α.dom.conn) halt hN hnn hint
  -- the pieces
  have key : ∀ y : C, ∃ (φ : OpenPartialHomeomorph α.dom.S ℂ) (F : ℂ → E3) (O : Set ℂ), α.dom.IsHolChart φ y.1 ∧ IsOpen O ∧ (0 : ℂ) ∈ O ∧ ∀ z ∈ O, e.IsPlaneLift α φ F z ∧ t (F z) = c ∧ φ.symm z ∈ C := fun ⟨y, hy⟩ => by
    obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart y
    obtain ⟨z₀, hz₀, hz₁⟩ := hc y hy
    obtain ⟨F, F0, hF⟩ := e.exists_isPlaneLift hα (hns y hy) hφ hz₀
    have h2 := e.const_of_max hφ hF ((e.a_eq_of_component hα hsp y hy).mono fun _ h => h.le)
    rw [F0, hz₁] at h2
    obtain ⟨O, h3, h4, h5⟩ := _root_.eventually_nhds_iff.1 (hF.and (h2.and ((eventually_chart_iff (P := fun y' => y' ∈ C) hφ).2 (hopen.mem_nhds hy))))
    exact ⟨φ, F, O, hφ, h4, h5, fun z hz => ⟨(h3 z hz).1, (h3 z hz).2.1.2, (h3 z hz).2.2⟩⟩
  choose φ F O hφ hO h0 hL using key
  have hsub : ∀ y, O y ⊆ (φ y).target := fun y z hz => (hL y z hz).1.tgt
  let V : C → Set α.dom.S := fun y => (φ y).symm '' O y
  have hV : ∀ y, IsOpen (V y) := fun y => (φ y).symm.isOpen_image_of_subset_source (hO y) (hsub y)
  have hyV : ∀ y : C, y.1 ∈ V y := fun y => ⟨0, h0 y, by rw [← (hφ y).2.1, (φ y).left_inv (hφ y).1]⟩
  obtain ⟨T, hcov⟩ := isClosed_connectedComponent.isCompact.elim_finite_subcover V hV fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  have hTne : (T : Set C).Nonempty := by
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hcov (mem_connectedComponent (x := x)))
    exact ⟨y, (mem_iUnion.1 hy).1⟩
  obtain ⟨f, hfT⟩ := T.countable_toSet.exists_eq_range hTne
  let P : ℕ → Set α.dom.S := disjointed fun n => V (f n)
  have hPm : ∀ n, MeasurableSet (P n) := fun n => MeasurableSet.disjointed (fun n => (hV (f n)).measurableSet) n
  have hPV : ∀ n, P n ⊆ V (f n) := fun n => disjointed_subset _ n
  let R : ℕ → Set ℂ := fun n => O (f n) ∩ (φ (f n)).symm ⁻¹' P n
  have hRm : ∀ n, MeasurableSet (R n) := fun n => by
    have h1 : ContinuousOn (φ (f n)).symm (O (f n)) := (φ (f n)).continuousOn_symm.mono (hsub (f n))
    have h2 : R n = Subtype.val '' ((O (f n)).domRestrict (φ (f n)).symm ⁻¹' P n) := by
      ext z; constructor
      · rintro ⟨h3, h4⟩; exact ⟨⟨z, h3⟩, h4, rfl⟩
      · rintro ⟨⟨z, h3⟩, h4, rfl⟩; exact ⟨h3, h4⟩
    rw [h2]
    exact (MeasurableEmbedding.subtype_coe (hO (f n)).measurableSet).measurableSet_image.2 ((continuousOn_iff_continuous_domRestrict.1 h1).measurable (hPm n))
  have hRP : ∀ n, (φ (f n)).symm '' R n = P n := fun n => by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz.2
    · intro hy
      obtain ⟨z, hz, rfl⟩ := hPV n hy
      exact ⟨z, ⟨hz, hy⟩, rfl⟩
  have hd : ∀ n, ∀ z ∈ O (f n), dens σ (φ (f n)) z = (lc.comp (fderiv ℝ (F (f n)) z)).det := fun n z hz => by
    rw [det_lc, ← (hL (f n) z hz).1.dens_eq]
    unfold dens
    rw [s1 _ (hL (f n) z hz).2.2]
  have hfm : ∀ n, volume ((fun z => lc (F (f n) z)) '' R n) ≤ formMeasure α.dom.conn σ (P n) := fun n => by
    have hH : HolChart α.dom.j (φ (f n)) := ⟨(hφ (f n)).smooth, (hφ (f n)).smooth_symm, fun y hy => ((hφ (f n)).2.2 y hy).2⟩
    have h1 : ContinuousOn (dens σ (φ (f n))) (O (f n)) := by
      refine ContinuousOn.congr (f := fun z => stdOm 1 ![fderiv ℝ (F (f n)) z 1, fderiv ℝ (F (f n)) z Complex.I]) (fun z hz => ?_) fun z hz => by rw [hd n z hz, det_lc]
      have h2 := (((hL (f n) z hz).1.smooth.fderiv_right (m := 0) (by simp)).continuousAt)
      have h3 : ∀ v (i), ContinuousAt (fun z => coordL 1 i (fderiv ℝ (F (f n)) z v)) z := fun v i => (coordL 1 i).continuous.continuousAt.comp (h2.clm_apply continuousAt_const)
      have h4 := ((h3 1 (some (0, 0))).mul (h3 Complex.I (some (0, 1)))).sub ((h3 Complex.I (some (0, 0))).mul (h3 1 (some (0, 1))))
      exact (h4.congr (Eventually.of_forall fun z => (stdOm_eq _ _).symm)).continuousWithinAt
    have h2 := formMeasure_image (X := α.dom.conn) (σ := σ) halt hN hnn hH (hRm n) (fun z hz => hsub (f n) hz.1) ((h1.aemeasurable (hO (f n)).measurableSet).mono_set inter_subset_left)
    rw [← hRP n]
    refine le_trans ?_ h2.ge
    refine (addHaar_image_le_lintegral_abs_det_fderiv volume (hRm n) (f' := fun z => lc.comp (fderiv ℝ (F (f n)) z)) fun z hz => ?_).trans_eq (setLIntegral_congr_fun (hRm n) fun z hz => congrArg (fun r => ENNReal.ofReal |r|) (hd n z hz.1).symm)
    exact (lc.hasFDerivAt.comp z ((hL (f n) z hz.1).1.smooth.differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hone := UnitSquare.one_le_tsum (fun n => (fun z => lc (F (f n) z)) '' R n) fun w hw => by
    obtain ⟨y, hy, hyw⟩ := e.exists_cover_fibre hα hsp hpos hc w
    have h1 : y ∈ ⋃ n, P n := by
      rw [iUnion_disjointed]
      obtain ⟨y', hy'⟩ := mem_iUnion.1 (hcov hy)
      obtain ⟨h3, h2⟩ := mem_iUnion.1 hy'
      obtain ⟨n, rfl⟩ : y' ∈ range f := hfT ▸ h3
      exact mem_iUnion.2 ⟨n, h2⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    rw [← hRP n] at hn
    obtain ⟨z, hz, rfl⟩ := hn
    have h3 := (hL (f n) z hz.1)
    obtain ⟨g, hg⟩ := proj_eq_iff.1 (h3.1.proj_eq.trans hyw)
    have hk : g.k = 0 := by
      have h4 : t (F (f n) z) = c + g.k := by rw [← hg]; rfl
      rw [h3.2.1] at h4
      have h5 : (g.k : ℝ) = 0 := by linarith
      exact_mod_cast h5
    refine ⟨n, (g.m, g.n), z, hz, ?_⟩
    change lc (F (f n) z) = _
    rw [← hg, lc_apply, DeckGroup.smul_def, hk, zpow_zero, mapL_one]
    apply Complex.ext
    · simp [DeckGroup.shift, E3.x, E3.mk]
    · simp [DeckGroup.shift, E3.y, E3.mk]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (α.data.area x) := by
    rw [← hμ]
    refine hone.trans ((ENNReal.tsum_le_tsum hfm).trans ?_)
    let ν : Measure α.dom.S := formMeasure α.dom.conn σ
    exact (measure_iUnion (μ := ν) (f := P) (disjoint_disjointed _) hPm).symm.le.trans (measure_mono (subset_univ _))
  exact ENNReal.one_le_ofReal.1 h1

end Component

/-- **In the mapping torus of a hyperbolic matrix the unstable components of the holomorphic buildings which are not trivial cylinders have area `≥ 1`.** -/
theorem unstableAreaGE_one (δ : WeightSequence e.mappingTorusJ) : UnstableAreaGE δ 1 := fun α hα x ht hu => by
  have hpos := α.isBuilding.stable x ht hu
  rcases hu with ⟨h1, h2⟩ | ⟨-, h2⟩
  · exact absurd (e.area_eq_zero_of_sphere hα h1 h2) hpos.ne'
  · exact e.one_le_area hα h2 hpos

end EigenBasis
end SFT
