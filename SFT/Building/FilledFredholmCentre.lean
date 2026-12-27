import SFT.Building.FilledCoreLevel
import SFT.Building.FilledFredholmPlus
import SFT.Building.FilledNecksCentre
import SFT.Building.NeckPatch

/-!
# The derivative of the filled section at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`f` satisfies `IsReadSection`; the map `ũ₀ = (a, u)` at the centre need not be holomorphic. On the line `t ↦ kcen + t (0, 0, k, 0)`, `k ∈ ker conOp` without a change of the parameters, nothing is glued, so every point `y` off the
punctures and the nodal points is on the core, and the value of `f` at `y` is given by the map `e_y(t η(y))`, `η` the section of `k` (`IsReadSection.value_solved`).

* `hasDerivAt_fderiv_chart`: `t ↦ D_z (M(z, t g(z)))` has at `0` the derivative `D g`, if `D₂M(z, 0) g(z) = g(z)`; `M` is of class `C²`, `g` is only differentiable.
* `coreW_line`: the map on the line.
* `IsReadSection.hasDerivAt_line_apply`: the derivative of `t ↦ f(kcen + t (0, 0, k, 0))(y)` at `0` is the linearized operator `cr (mapTerm 𝒜 a u) η y`, and the term of order zero `cenS(η) f(kcen)`.
* **`IsReadSection.exists_hasDerivAt_line`**: the second summand is an sc⁺-operator, applied to `η`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)

noncomputable section

namespace SFT.Filler

/-! ## 1. The derivative of a map `z ↦ M(z, t g(z))` -/

/-- **The mixed derivative**, for `M` of class `C²` and `g` differentiable at `z₀`. -/
theorem hasDerivAt_fderiv_chart {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] {M : A × V → V} {z₀ : A}
    (hM : ContDiffAt ℝ 2 M (z₀, 0)) {g : A → V} (hg : DifferentiableAt ℝ g z₀) (h : ∀ᶠ z in 𝓝 z₀, fderiv ℝ M (z, 0) (0, g z) = g z) (v : A) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun z => M (z, t • g z)) z₀ v) (fderiv ℝ g z₀ v) 0 := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ M) (z₀, 0) := (hM.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])).differentiableAt one_ne_zero
  have hL := h2.hasFDerivAt
  have e1 : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℝ (fun z => M (z, t • g z)) z₀ v = fderiv ℝ M (z₀, t • g z₀) (v, t • fderiv ℝ g z₀ v) := by
    have h3 : ∀ᶠ p in 𝓝 (z₀, (0 : V)), DifferentiableAt ℝ M p := (hM.eventually (by simp)).mono fun p hp => hp.differentiableAt two_ne_zero
    have h4 : Tendsto (fun t : ℝ => (z₀, t • g z₀)) (𝓝 0) (𝓝 (z₀, (0 : V))) := by
      have : Continuous fun t : ℝ => (z₀, t • g z₀) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h4.eventually h3] with t ht
    have h5 : HasFDerivAt (fun z => (z, t • g z)) ((ContinuousLinearMap.id ℝ A).prod (t • fderiv ℝ g z₀)) z₀ := (hasFDerivAt_id z₀).prodMk (hg.hasFDerivAt.const_smul t)
    exact congrArg (fun T : A →L[ℝ] V => T v) (HasFDerivAt.comp (g := M) z₀ ht.hasFDerivAt h5).fderiv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e1
  -- the derivative of the right side
  have h3 : HasDerivAt (fun t : ℝ => (z₀, t • g z₀)) ((0 : A), g z₀) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) z₀).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (g z₀))
  have h3' : HasDerivAt (fun t : ℝ => (v, t • fderiv ℝ g z₀ v)) ((0 : A), fderiv ℝ g z₀ v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ g z₀ v))
  have h4a : HasDerivAt (fun t : ℝ => fderiv ℝ M (z₀, t • g z₀)) (fderiv ℝ (fderiv ℝ M) (z₀, 0) (0, g z₀)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL h3 (by rw [zero_smul])
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ M (z₀, t • g z₀) (v, t • fderiv ℝ g z₀ v))
      (fderiv ℝ (fderiv ℝ M) (z₀, 0) (0, g z₀) (v, (0 : ℝ) • fderiv ℝ g z₀ v) + fderiv ℝ M (z₀, (0 : ℝ) • g z₀) (0, fderiv ℝ g z₀ v)) 0 := h4a.clm_apply h3'
  -- the derivative of the condition
  have h5 : HasFDerivAt (fun z : A => (z, (0 : V))) (ContinuousLinearMap.inl ℝ A V) z₀ := (ContinuousLinearMap.inl ℝ A V).hasFDerivAt
  have h6 : HasFDerivAt (fun z : A => ((0 : A), g z)) ((ContinuousLinearMap.inr ℝ A V).comp (fderiv ℝ g z₀)) z₀ := (ContinuousLinearMap.inr ℝ A V).hasFDerivAt.comp z₀ hg.hasFDerivAt
  have h7 := (HasFDerivAt.comp (g := fderiv ℝ M) z₀ hL h5).clm_apply h6
  have h8 := congrArg (fun T : A →L[ℝ] V => T v) (h7.unique (hg.hasFDerivAt.congr_of_eventuallyEq h))
  have hs := (hM.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, g z₀)
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, comp_apply] at h8
  refine h4.congr_deriv ?_
  simp only [zero_smul]
  rw [← hs]
  exact (add_comm _ _).trans h8

/-- A map into the linear maps on `E2` is differentiable if its values are. -/
theorem hasDerivAt_clm_of_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → E2 →L[ℝ] V} {g' : E2 →L[ℝ] V} {t : ℝ} (h : ∀ v, HasDerivAt (fun s => g s v) (g' v) t) : HasDerivAt g g' t := by
  let b := Module.finBasis ℝ E2
  let l : Fin (finrank ℝ E2) → E2 →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have e : ∀ A : E2 →L[ℝ] V, A = ∑ i, (l i).smulRight (A (b i)) := fun A => ContinuousLinearMap.ext fun v => by
    rw [_root_.sum_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h1 : HasDerivAt (fun s => ∑ i, (l i).smulRight (g s (b i))) (∑ i, (l i).smulRight (g' (b i))) t :=
    HasDerivAt.fun_sum fun i _ => ((ContinuousLinearMap.smulRightL ℝ E2 V (l i)).hasFDerivAt.comp_hasDerivAt t (h (b i)))
  rw [e g']
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => e (g s))

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord
attribute [local instance] fintypeFreeX

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 2. The line -/

/-- The line `t ↦ kcen + t (0, 0, k, 0)`. -/
def lineK (k : (kerSp X 𝒜 h) 0) (t : ℝ) : (KSrc X 𝒜 h) 0 := ((0, 0, (kcen X 𝒜 h).1.2.2 + t • k), 0)

theorem lineK_zero (k : (kerSp X 𝒜 h) 0) : lineK k 0 = kcen X 𝒜 h := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  change (kcen X 𝒜 h).1.2.2 + (0 : ℝ) • k = _
  rw [zero_smul, add_zero]

theorem tendsto_lineK (k : (kerSp X 𝒜 h) 0) : Tendsto (lineK k) (𝓝 0) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t m => le_rfl⟩
  have h1 : Continuous (lineK k) := (continuous_const.prodMk (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))).prodMk continuous_const
  exact lineK_zero k ▸ h1.tendsto 0

theorem kerIncl_lineK (C : SecCoord X 𝒜 h) (k : (kerSp X 𝒜 h) 0) (t : ℝ) : kerIncl X 𝒜 h 0 (lineK k t).1.2.2 = SecSp.cen 𝒜 h X.v₀ + t • kerIncl X 𝒜 h 0 k := by
  have h1 : kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 = SecSp.cen 𝒜 h X.v₀ := kerIncl_proj C.cen_mem_core.2.2
  change kerIncl X 𝒜 h 0 ((kcen X 𝒜 h).1.2.2 + t • k) = _
  rw [map_add, map_smul, h1]

theorem lineK_mem_kcore (C : SecCoord X 𝒜 h) (k : (kerSp X 𝒜 h) 0) (t : ℝ) : lineK k t ∈ C.kcore := ⟨fun _ => le_rfl, fun j => C.crE_zero _ j⟩

/-- Nothing is glued on the line. -/
theorem isLow_lineK (C : SecCoord X 𝒜 h) (k : (kerSp X 𝒜 h) 0) (t : ℝ) (y : X.Srf.S) : IsLow X (C.fwd (inclK (lineK k t))) y := fun i _ _ _ h0 =>
  absurd (BuildingFamily.glPar_zero (C.fwd (inclK (lineK k t))).1.2.2 i.1) h0

/-- **The map on the line.** -/
theorem coreW_line (k : (kerSp X 𝒜 h) 0) (hk : SecSp.par (kerIncl X 𝒜 h 0 k) = 0) (t : ℝ) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) :
    coreW C (lineK k t) y = C.S.map X.B.a y (t • SecSp.val (kerIncl X 𝒜 h 0 k) y) := by
  have hy' : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have h1 : SecSp.par (SecSp.cen 𝒜 h X.v₀ + t • kerIncl X 𝒜 h 0 k) = SecSp.par (SecSp.cen 𝒜 h X.v₀) := by
    change SecSp.par (SecSp.cen 𝒜 h X.v₀) + t • SecSp.par (kerIncl X 𝒜 h 0 k) = _
    rw [hk, smul_zero, add_zero]
  have h2 : SecSp.val (SecSp.cen 𝒜 h X.v₀ + t • kerIncl X 𝒜 h 0 k) y = SecSp.val (SecSp.cen 𝒜 h X.v₀) y + t • SecSp.val (kerIncl X 𝒜 h 0 k) y := by
    change sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (SecSp.sect (SecSp.cen 𝒜 h X.v₀) + t • SecSp.sect (kerIncl X 𝒜 h 0 k)) = _
    rw [map_add, map_smul]; rfl
  rw [coreW, kfix_eq_self C (lineK_mem_kcore C k t), kerIncl_lineK C, SecSp.tot, h1, h2, ← add_assoc]
  have h3 := tot_cen C (y := y) hy'
  rw [SecSp.tot] at h3
  rw [h3, zero_add]

/-! ## 3. The derivative -/

/-- The derivative of a map on the surface which is `G ∘ φ` near `y`. -/
theorem d_of_chart {Y : NodedSurface} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : OpenPartialHomeomorph Y.S ℂ} {c y : Y.S} (hφ : Y.IsHolChart φ c) (hy : y ∈ φ.source) {f : Y.S → V} {G : ℂ → V}
    (hG : DifferentiableAt ℝ G (φ y)) (hf : f =ᶠ[𝓝 y] fun z => G (φ z)) (v : E2) : Y.d f y v = fderiv ℝ G (φ y) (Y.dφ φ y v) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun z => G (φ z)) y ((fderiv ℝ G (φ y)).comp (Y.dφ φ y)) := hG.hasFDerivAt.hasMFDerivAt.comp y (hφ.hasMFDerivAt hy)
  exact congrArg (fun T : E2 →L[ℝ] V => T v) (h1.congr_of_eventuallyEq hf).mfderiv

/-- The structure at the centre is that of the building. -/
theorem strJ_zero (y : X.Srf.S) : (X.strJ 0).J y = X.Srf.j.J y := congrArg (fun κ => κ.J y.2) (X.𝓕.S.G y.1).𝔡.j_zero

/-- The derivative of the map in the direction of `t`. -/
theorem hasDerivAt_map (y : X.Srf.S) (hy : y ∉ (endSystem δ X.hB).pts) (ξ : (SecSp 𝒜 h) 0) :
    HasDerivAt (fun t : ℝ => C.S.map X.B.a y (t • SecSp.val ξ y)) (SecSp.val ξ y) 0 := by
  obtain ⟨φ, hφ⟩ := X.Srf.exists_isHolChart y
  have hy' : φ.symm (φ y) = y := φ.left_inv hφ.1
  have h1 : DifferentiableAt ℝ (mCh C φ) (φ y, 0) := (contDiffAt_mCh (C := C) hφ (x := (φ y, 0)) (φ.map_source hφ.1) (by rw [hy']; exact hy)).differentiableAt (by simp)
  have h2 : HasFDerivAt (C.S.map X.B.a y) ((fderiv ℝ (mCh C φ) (φ y, 0)).comp (ContinuousLinearMap.inr ℝ ℂ _)) 0 := by
    have h3 := HasFDerivAt.comp (g := mCh C φ) (0 : ℝ × (Fin X.N → ℝ)) h1.hasFDerivAt (hasFDerivAt_prodMk_right (φ y) (0 : ℝ × (Fin X.N → ℝ)))
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change _ = C.S.map X.B.a (φ.symm (φ y)) w
    rw [hy']
  have h4 : HasDerivAt (fun t : ℝ => t • SecSp.val ξ y) (SecSp.val ξ y) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (SecSp.val ξ y)
  obtain ⟨v, hv⟩ := SecSp.val_tan ξ y
  have h5 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by rw [zero_smul])
  rw [← h2.fderiv] at h5
  have h6 : fderiv ℝ (C.S.map X.B.a y) 0 (SecSp.val ξ y) = SecSp.val ξ y := by
    have h7 := C.S.fderiv_map (a := X.B.a) y (SecSp.val ξ y).1 v
    rw [← hv] at h7; exact h7
  rwa [h6] at h5

/-- **The derivative of the differentials** of the maps `y ↦ e_y(t η(y))`. -/
theorem hasDerivAt_d_map (y : X.Srf.S) (hy : y ∉ (endSystem δ X.hB).pts) (ξ : (SecSp 𝒜 h) 0) (v : E2) :
    HasDerivAt (fun t : ℝ => X.Srf.d (fun z => C.S.map X.B.a z (t • SecSp.val ξ z)) y v) (X.Srf.d (SecSp.val ξ) y v) 0 := by
  obtain ⟨φ, hφ⟩ := X.Srf.exists_isHolChart y
  have hy' : φ.symm (φ y) = y := φ.left_inv hφ.1
  have hM : ContDiffAt ℝ ∞ (mCh C φ) (φ y, 0) := contDiffAt_mCh (C := C) hφ (x := (φ y, 0)) (φ.map_source hφ.1) (by rw [hy']; exact hy)
  have hη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (SecSp.val ξ) y := mdiff_sev (hB := isMatched_mapBundle 𝒜 h) le_rfl (Nat.le_succ 2) 0 (SecSp.sect ξ) hy
  have hg : DifferentiableAt ℝ (fun z => SecSp.val ξ (φ.symm z)) (φ y) := (hφ.d_vec hφ.1 hη).differentiableAt
  have hnear : ∀ᶠ z in 𝓝 (φ y), z ∈ φ.target ∧ φ.symm z ∉ (endSystem δ X.hB).pts := by
    have h3 : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
      have := φ.continuousAt_symm (φ.map_source hφ.1)
      rwa [ContinuousAt, hy'] at this
    exact (show ∀ᶠ z in 𝓝 (φ y), z ∈ φ.target from φ.open_target.mem_nhds (φ.map_source hφ.1)).and (h3.eventually (EndSystem.eventually_notMem hy))
  have h1 : ∀ᶠ z in 𝓝 (φ y), fderiv ℝ (mCh C φ) (z, 0) (0, SecSp.val ξ (φ.symm z)) = SecSp.val ξ (φ.symm z) := by
    filter_upwards [hnear] with z ⟨a1, a2⟩
    have b1 : DifferentiableAt ℝ (mCh C φ) (z, 0) := (contDiffAt_mCh (C := C) hφ (x := (z, 0)) a1 a2).differentiableAt (by simp)
    have b2 := HasFDerivAt.comp (g := mCh C φ) (0 : ℝ × (Fin X.N → ℝ)) b1.hasFDerivAt (hasFDerivAt_prodMk_right z (0 : ℝ × (Fin X.N → ℝ)))
    obtain ⟨w, hw⟩ := SecSp.val_tan ξ (φ.symm z)
    have h7 := C.S.fderiv_map (a := X.B.a) (φ.symm z) (SecSp.val ξ (φ.symm z)).1 w
    rw [← hw] at h7
    exact (congrArg (fun T : ℝ × (Fin X.N → ℝ) →L[ℝ] ℝ × (Fin X.N → ℝ) => T (SecSp.val ξ (φ.symm z))) (show HasFDerivAt (C.S.map X.B.a (φ.symm z)) _ 0 from b2).fderiv).symm.trans h7
  have h2 := hasDerivAt_fderiv_chart (contDiffAt_infty.1 hM 2) hg h1 (X.Srf.dφ φ y v)
  have hs : ∀ᶠ z in 𝓝 y, z ∈ φ.source := φ.open_source.mem_nhds hφ.1
  have e2 : X.Srf.d (SecSp.val ξ) y v = fderiv ℝ (fun z => SecSp.val ξ (φ.symm z)) (φ y) (X.Srf.dφ φ y v) :=
    d_of_chart hφ hφ.1 hg (hs.mono fun z hz => by beta_reduce; rw [φ.left_inv hz]) v
  rw [e2]
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ p in 𝓝 (φ y, (0 : ℝ × (Fin X.N → ℝ))), DifferentiableAt ℝ (mCh C φ) p := ((contDiffAt_infty.1 hM 1).eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have h4 : Tendsto (fun t : ℝ => (φ y, t • SecSp.val ξ (φ.symm (φ y)))) (𝓝 0) (𝓝 (φ y, (0 : ℝ × (Fin X.N → ℝ)))) := by
    have : Continuous fun t : ℝ => (φ y, t • SecSp.val ξ (φ.symm (φ y))) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h4.eventually h3] with t ht
  exact d_of_chart hφ hφ.1 (DifferentiableAt.comp (g := mCh C φ) (φ y) ht (differentiableAt_id.prodMk (hg.const_smul t))) (hs.mono fun z hz => by
    change _ = C.S.map X.B.a (φ.symm (φ z)) (t • SecSp.val ξ (φ.symm (φ z))); rw [φ.left_inv hz]) v

/-- `chV` at the centre is the identity. -/
theorem chV_zero (y : X.Srf.S) (v : E2) : chV X 0 y v = v := shiftJ_eq_id (j := X.Srf.j) (κ := X.strJ 0) (strJ_zero y) v

/-- **The derivative of the value on one vector `v`**, for the vectors for which the equation on the core is known: the linearized operator and the term `cenS` in the value of `f` at the centre. -/
theorem IsReadSection.hasDerivAt_line_apply {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂)
    (k : (kerSp X 𝒜 h) 0) (hk : SecSp.par (kerIncl X 𝒜 h 0 k) = 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2)
    (hv : Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = X.Srf.polar (X.𝓕.𝔅.chart x) z ∧ v = X.Srf.ds (X.𝓕.𝔅.chart x) y) :
    HasDerivAt (fun t : ℝ => evM 𝒜 h y (f (lineK k t)) v) ((mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y v +
      cenS C (emC X.L (X.B.u y)) (Fc.χ y) (SecSp.val (kerIncl X 𝒜 h 0 k) y).2 (evM 𝒜 h y (f (kcen X 𝒜 h)) v)) 0 := by
  set ξ := kerIncl X 𝒜 h 0 k with hξ
  set U := ambMap (emC X.L) X.B.a X.B.u with hU
  let w : ℝ → Fin X.N → ℝ := fun t => (C.S.map X.B.a y (t • SecSp.val ξ y)).2
  let d : ℝ → E2 → ℝ × (Fin X.N → ℝ) := fun t v => X.Srf.d (fun z => C.S.map X.B.a z (t • SecSp.val ξ z)) y v
  let R : ℝ → ℝ × (Fin X.N → ℝ) := fun t => (1 / 2 : ℝ) • (d t v + 𝒜.aK (w t) (d t (X.Srf.j.J y v)))
  have ha := (h.smooth y hy).1.mdifferentiableAt (n := ∞) (by simp)
  have hu := (h.smooth y hy).2.mdifferentiableAt (n := ∞) (by simp)
  -- the values at `t = 0`
  have w0 : w 0 = emC X.L (X.B.u y) := by change (C.S.map X.B.a y ((0 : ℝ) • SecSp.val ξ y)).2 = _; rw [zero_smul, C.S.map_zero]
  have d0 : ∀ v, d 0 v = X.Srf.d U y v := fun v => by
    change X.Srf.d (fun z => C.S.map X.B.a z ((0 : ℝ) • SecSp.val ξ z)) y v = _
    congr 2
    funext z; rw [zero_smul, C.S.map_zero]; rfl
  have hT : ∀ v, 𝒜.aP (emC X.L (X.B.u y)) (X.Srf.d U y v) = X.Srf.d U y v := aP_d_ambMap 𝒜 ha hu
  set u := emC X.L (X.B.u y) with hu0
  have R0 : (2 : ℝ) • R 0 = X.Srf.d U y v + 𝒜.A u (X.Srf.d U y (X.Srf.j.J y v)) := by
    change (2 : ℝ) • (1 / 2 : ℝ) • (d 0 v + 𝒜.aK (w 0) (d 0 (X.Srf.j.J y v))) = _
    rw [d0, d0, w0, 𝒜.aK_of (hT _)]; module
  have hβ : 𝒜.aP u (R 0) = R 0 := by
    change 𝒜.aP u ((1 / 2 : ℝ) • (d 0 v + 𝒜.aK (w 0) (d 0 (X.Srf.j.J y v)))) = (1 / 2 : ℝ) • (d 0 v + 𝒜.aK (w 0) (d 0 (X.Srf.j.J y v)))
    rw [d0, d0, w0, map_smul, map_add, hT, 𝒜.aP_aK]
  -- the derivative of the right side
  have hw : HasDerivAt w (SecSp.val ξ y).2 0 := (hasDerivAt_map (C := C) y hy ξ).snd
  have hd : ∀ v, HasDerivAt (fun t => d t v) (X.Srf.d (SecSp.val ξ) y v) 0 := hasDerivAt_d_map y hy ξ
  have hKc : HasDerivAt (fun t => 𝒜.aK (w t)) (fderiv ℝ 𝒜.aK (emC X.L (X.B.u y)) (SecSp.val ξ y).2) 0 :=
    ((𝒜.contDiff_aK.differentiable (by simp)) (emC X.L (X.B.u y))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hw w0.symm
  set G : ℝ × (Fin X.N → ℝ) := (1 / 2 : ℝ) • (X.Srf.d (SecSp.val ξ) y v + (fderiv ℝ 𝒜.aK (emC X.L (X.B.u y)) (SecSp.val ξ y).2 (X.Srf.d U y (X.Srf.j.J y v)) +
    𝒜.aK (emC X.L (X.B.u y)) (X.Srf.d (SecSp.val ξ) y (X.Srf.j.J y v)))) with hG
  have hR : HasDerivAt R G 0 := by
    have h1 := ((hd v).add (hKc.clm_apply (hd (X.Srf.j.J y v)))).const_smul (1 / 2 : ℝ)
    rw [d0, w0] at h1
    exact h1
  -- the equation on the core
  obtain ⟨T, ε, hε, hT1, hT2⟩ := exists_fibInv Fc
  have hwε : ∀ᶠ t in 𝓝 0, dist (w t) (emC X.L (X.B.u y)) < ε := by
    have h1 := hw.continuousAt.tendsto
    rw [w0] at h1
    exact h1.eventually (ball_mem_nhds _ hε)
  have hcore := (tendsto_lineK k).eventually hf.value_core
  have hnear : ∀ t, coreW C (lineK k t) =ᶠ[𝓝 y] fun z => C.S.map X.B.a z (t • SecSp.val ξ z) := fun t => (EndSystem.eventually_notMem hy).mono fun z hz => coreW_line k hk t hz
  have hg : ∀ᶠ t in 𝓝 0, evM 𝒜 h y (f (lineK k t)) v = T (w t, emC X.L (X.B.u y), Fc.χ y) (R t) := by
    filter_upwards [hwε, hcore] with t a1 a2
    have a3 := a2 y hy (isLow_lineK C k t y) v (hv.imp_right fun ⟨x, hx, z, hz, r1, r2⟩ => ⟨x, hx, z, hz, r1, (chV_zero y v).trans r2⟩)
    have a4 : ∀ v, X.Srf.d (coreW C (lineK k t)) y v = d t v := fun v => congrArg (fun L : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => L v) (hnear t).mfderiv_eq
    have a5 : (coreW C (lineK k t) y).2 = w t := congrArg Prod.snd (coreW_line k hk t hy)
    have a6 : jV X (lineK k t).2 y v = X.Srf.j.J y v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (strJ_zero y)
    have a7 : chV X (lineK k t).2 y v = v := chV_zero y v
    rw [a4, a6, a4, a5, a7] at a3
    exact (hT2 y hy _ a1 _).symm.trans (congrArg _ a3)
  have hTc : HasDerivAt (fun t => T (w t, emC X.L (X.B.u y), Fc.χ y)) (fderiv ℝ T (emC X.L (X.B.u y), emC X.L (X.B.u y), Fc.χ y) ((SecSp.val ξ y).2, 0, 0)) 0 :=
    ((hT1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hw.prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))) (by rw [w0])
  have hdiag : ∀ z, T (emC X.L (X.B.u y), emC X.L (X.B.u y), Fc.χ y) z = z := fun z => by
    have h1 := hT2 y hy (emC X.L (X.B.u y)) (by rw [dist_self]; exact hε) z
    have h2 : fibG C (emC X.L (X.B.u y)) (emC X.L (X.B.u y)) (Fc.χ y) = 1 := fibM_diag (fibLaw_ambient 𝒜 _) fun j hj => chM_diag C (Fc.mem_K y hy j hj)
    rw [h2] at h1; exact h1
  set η := SecSp.val ξ y with hη0
  have hcen : evM 𝒜 h y (f (kcen X 𝒜 h)) v = R 0 := by
    have h1 := hg.self_of_nhds
    rwa [lineK_zero, w0, hdiag] at h1
  -- the derivative of the left inverse of the change of the fibre
  set T' := fderiv ℝ T (u, u, Fc.χ y) (η.2, 0, 0) with hT'
  have hdT : T' (R 0) = -dG C u (Fc.χ y) η.2 (R 0) := by
    have a1 : HasDerivAt (fun t => fibG C (w t) u (Fc.χ y) (R 0)) (dG C u (Fc.χ y) η.2 (R 0)) 0 := by
      have b1 := ((hasFDerivAt_fibG C u (Fc.χ y)).comp_hasDerivAt_of_eq (0 : ℝ) hw w0.symm).clm_apply (hasDerivAt_const (0 : ℝ) (R 0))
      rw [map_zero, add_zero] at b1; exact b1
    have a2 := hTc.clm_apply a1
    have a3 : (fun t => T (w t, u, Fc.χ y) (fibG C (w t) u (Fc.χ y) (R 0))) =ᶠ[𝓝 0] fun _ => R 0 := hwε.mono fun t ht => hT2 y hy _ ht _
    have a4 := a2.unique ((hasDerivAt_const (0 : ℝ) (R 0)).congr_of_eventuallyEq a3)
    have a5 : fibG C (w 0) u (Fc.χ y) (R 0) = R 0 := by
      have h1 := hT2 y hy (w 0) (by rw [w0, dist_self]; exact hε) (R 0)
      rw [w0] at h1 ⊢
      rwa [hdiag] at h1
    rw [a5, w0, hdiag] at a4
    exact eq_neg_of_add_eq_zero_left a4
  have h1 : HasDerivAt (fun t : ℝ => evM 𝒜 h y (f (lineK k t)) v) (T' (R 0) + G) 0 := by
    have h2 := (hTc.clm_apply hR).congr_of_eventuallyEq hg
    rw [w0, hdiag] at h2
    exact h2
  -- the values are in the fibre
  have hP : 𝒜.aP u (T' (R 0) + G) = T' (R 0) + G := by
    have h2 := (𝒜.aP u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique h1
    exact ((((mapBundle 𝒜 h).ev_mem_forms (f (lineK k t))).1.proj hy v)).symm
  have hη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (SecSp.val ξ) y := mdiff_sev (hB := isMatched_mapBundle 𝒜 h) le_rfl (Nat.le_succ 2) 0 (SecSp.sect ξ) hy
  have hPη : ∀ z, 𝒜.aP (emC X.L (X.B.u z)) (SecSp.val ξ z) = SecSp.val ξ z := fun z => sev_proj (isMatched_mapBundle 𝒜 h) (SecSp.sect ξ) z
  have hG' : 𝒜.aP u G = (mapBundle 𝒜 h).dbar (SecSp.val ξ) y v + (1 / 2 : ℝ) • 𝒜.zA u (X.Srf.d U y (X.Srf.j.J y v)) η := by
    rw [dbar_apply _ _ hy, mapBundle_P, mapBundle_K, 𝒜.zA_apply, hG]
    have e1 : fderiv ℝ 𝒜.aK u η.2 (X.Srf.d U y (X.Srf.j.J y v)) = 𝒜.dA u η (X.Srf.d U y (X.Srf.j.J y v)) + 𝒜.A u (𝒜.dP u (X.Srf.d U y (X.Srf.j.J y v)) η) := by
      have e2 := ((𝒜.hasFDerivAt_A u).clm_comp (𝒜.hasFDerivAt_aP u)).fderiv
      rw [show 𝒜.aK = fun v => (𝒜.A v).comp (𝒜.aP v) from rfl, e2, ← 𝒜.fderiv_aP_symm (hPη y) (hT _), 𝒜.dA_apply, 𝒜.dP_apply]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
      rw [hT, add_comm]
    rw [e1, map_smul, map_add, map_add, map_add, map_add, 𝒜.aP_aK]
    module
  have hfin : (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val ξ) y v + cenS C u (Fc.χ y) η.2 (evM 𝒜 h y (f (kcen X 𝒜 h)) v) = T' (R 0) + G := by
    rw [hcen, ← hP, map_add, hG', hdT, cr_off _ _ hy, _root_.add_apply, mapTerm_apply, zB_eq_add 𝒜 (hT _) R0.symm (hPη y)]
    change _ + 𝒜.aP u (dG C u 0 η.2 (R 0) - dG C u (Fc.χ y) η.2 (R 0)) = _
    rw [map_sub, aP_dG_zero C hβ (hPη y), map_neg]
    abel
  rw [hfin]
  exact h1

/-- **The derivative of the filled section at the centre**, at every point off the punctures and the nodal points: along `k ∈ ker conOp` without a change of the parameters it is the linearized operator, applied to the
section of `k`, and an sc⁺-operator, applied to this section. -/
theorem IsReadSection.exists_hasDerivAt_line {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hb : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth) :
    ∃ Z : ScPlus (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) ((mapBundle 𝒜 h).sp 2 le_rfl), ∀ k : (kerSp X 𝒜 h) 0, SecSp.par (kerIncl X 𝒜 h 0 k) = 0 → ∀ y ∉ (endSystem δ X.hB).pts,
      HasDerivAt (fun t : ℝ => evM 𝒜 h y (f (lineK k t))) ((mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y +
        (mapBundle 𝒜 h).ev le_rfl 1 y (Z 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)))) 0 := by
  obtain ⟨Z, hZ⟩ := exists_cenPlus Fc hs hb
  refine ⟨Z, fun k hk y hy => ?_⟩
  have key : ∀ v, (Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = X.Srf.polar (X.𝓕.𝔅.chart x) z ∧ v = X.Srf.ds (X.𝓕.𝔅.chart x) y) →
      HasDerivAt (fun t : ℝ => evM 𝒜 h y (f (lineK k t)) v) (((mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y +
        (mapBundle 𝒜 h).ev le_rfl 1 y (Z 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)))) v) 0 := fun v hv => by
    have h1 := hf.hasDerivAt_line_apply k hk hy v hv
    rw [_root_.add_apply, hZ _ y hy v hv]
    exact h1
  have hd : ∀ x ∈ (endSystem δ X.hB).pts, (endSystem δ X.hB).IsDisk (X.𝓕.𝔅.chart x) x := fun x hx => X.𝓕.𝔅.isDisk X.hB hx
  rcases polar_or hd hy with h1 | ⟨x, hx, z, hz, rfl⟩
  · exact hasDerivAt_clm_of_apply fun v => key v (Or.inl (Fc.cut.core y hy h1))
  · set y := X.Srf.polar (X.𝓕.𝔅.chart x) z with hyz
    have h2 := key _ (Or.inr ⟨x, hx, z, hz, rfl, rfl⟩)
    obtain ⟨T, hT⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) le_rfl
    have hform : (mapBundle 𝒜 h).IsForm fun y => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y +
        (mapBundle 𝒜 h).ev le_rfl 1 y (Z 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))) := by
      have h3 := ((mapBundle 𝒜 h).ev_mem_forms (T 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)) + ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (Z 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))))).1
      have h5 : (fun y => (mapBundle 𝒜 h).ev le_rfl 0 y (T 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)) + ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (Z 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))))) =
          fun y => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y + (mapBundle 𝒜 h).ev le_rfl 1 y (Z 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))) := funext fun y => by
        rw [map_add, (mapBundle 𝒜 h).ev_base]
        exact congrArg (· + _) (hT 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)) y)
      rw [← h5]; exact h3
    have hs : y ∈ (X.𝓕.𝔅.chart x).source ∧ X.𝓕.𝔅.chart x y ≠ 0  :=
      ⟨(hd x hx).polar_mem (by linarith), by rw [hyz, (hd x hx).apply_polar (by linarith)]; exact Complex.exp_ne_zero _⟩
    have h4 := ((mapBundle 𝒜 h).antiForm (X.𝓕.𝔅.chart x) y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    rw [antiForm_eq hform hy (hd x hx).1 hs.1 hs.2] at h4
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun t => (antiForm_eq ((mapBundle 𝒜 h).ev_mem_forms (f (lineK k t))).1 hy (hd x hx).1 hs.1 hs.2).symm)

end SFT.Filler
