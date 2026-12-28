import SFT.Examples.PolarDerivatives
import SFT.Examples.MappingTorusStrip

/-!
# The mapping torus: spheres with at most two special points have area zero

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.2, 3.9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5.

Let `Q` be the mapping torus of a hyperbolic matrix. In coordinates `e^{-2π(s+it)}` of a sphere without two points, which contain all special points of the component, a holomorphic building is a holomorphic map of `ℝ × ℝ/ℤ`, and `∂_s u → 0` at both ends. So `EigenBasis.strip_om_eq_zero` applies. The two points can be punctures, nodal points or other points; so planes, cylinders and closed spheres are included.

* `EigenBasis.pullOm_eq_zero_of_sphere`: `u^*ω = 0` off the two points.
* **`EigenBasis.area_eq_zero_of_sphere`**: the area of the component is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface QuotientMfd E3

variable {A : SL(2, ℤ)}

/-- An embedding of the mapping torus. -/
theorem exists_mappingTorus_emb : ∃ (N : ℕ) (ε : MappingTorus A → EuclideanSpace ℝ (Fin N)), IsProperEmbedding E3 ε := by
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E3)) (M := MappingTorus A)
  exact ⟨m, e, IsProperEmbedding.of_compactSpace he he'.injective he''⟩

namespace EigenBasis

variable (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ} {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ}

/-- **`u^*ω = 0` on a sphere with at most two special points**, off these points. -/
theorem pullOm_eq_zero_of_sphere (hα : α.IsHolomorphic) {z z' : α.dom.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hz' : z' ∈ connectedComponent z) (hne : z ≠ z')
    (hsp : α.data.special ∩ connectedComponent z ⊆ {z, z'}) {y : α.dom.S} (hy : y ∈ connectedComponent z) (h1 : y ≠ z) (h2 : y ≠ z') : pullOm (mappingTorusSH A).om α.data.u y = 0 := by
  obtain ⟨N, ε, hε⟩ := exists_mappingTorus_emb (A := A)
  obtain ⟨φ, φ', hc⟩ := exists_cylCoord hs hz' hne
  let σ : ℝ × ℝ → α.dom.S := fun p => α.dom.polar φ p
  have hwt : ∀ p, expPolar p ∈ φ.target := fun p => hc.target ▸ mem_univ _
  have hw' : ∀ p, α.dom.polar φ' (-p) = σ p := fun p => by rw [hc.polar_neg, neg_neg]
  have hws : ∀ p, σ p ∈ connectedComponent z \ {z'} := fun p => hc.source ▸ φ.map_target (hwt p)
  have hwz : ∀ p, σ p ≠ z := fun p h1 => expPolar_ne_zero p (by
    have h2 : φ (σ p) = expPolar p := φ.right_inv (hwt p)
    rw [← h2, h1]; exact hc.pos.2.1)
  have hwp : ∀ p, σ p ∉ α.data.punct ∧ σ p ∉ α.dom.nodalPts := fun p => by
    have h0 : σ p ∉ α.data.special := fun h => (hsp ⟨h, (hws p).1⟩).elim (hwz p) (hws p).2
    exact ⟨fun h => h0 (BuildingData.punct_subset_special h), fun h => h0 (Or.inr h)⟩
  have hsm := fun p => hα.contMDiffAt (y := σ p) fun h => (Building.mem_pts_ends.1 h).elim (hwp p).1 (hwp p).2
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ σ := fun p => (hc.pos.smooth_symm _ (hwt p)).comp p GWMemoir.General.contDiff_expPolar.contDiffAt.contMDiffAt
  have sa : ContDiff ℝ ∞ fun p => α.data.a (σ p) := contMDiff_iff_contDiff.1 fun p => ContMDiffAt.comp (g := α.data.a) p (hsm p).1 (hσ p)
  have su : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun p => α.data.u (σ p) := fun p => ContMDiffAt.comp (g := α.data.u) p (hsm p).2 (hσ p)
  -- the derivatives
  let Du : ∀ y : α.dom.S, E2 →L[ℝ] E3 := fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) α.data.u y
  have hdu : ∀ p, stripD (fun p => α.data.u (σ p)) p (1, 0) = Du (σ p) (α.dom.ds φ (σ p)) ∧ stripD (fun p => α.data.u (σ p)) p (0, 1) = Du (σ p) (α.dom.j.J (σ p) (α.dom.ds φ (σ p))) := fun p => by
    let L : E3 →L[ℝ] EuclideanSpace ℝ (Fin N) := mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ε (α.data.u (σ p))
    have hL : Injective L := hε.injective_mfderiv _
    have k0 := ((hε.contMDiff (α.data.u (σ p))).mdifferentiableAt (by simp)).hasMFDerivAt
    have k1 : ∀ v, fderiv ℝ (fun p => ε (α.data.u (σ p))) p v = L (stripD (fun p => α.data.u (σ p)) p v) := fun v => by
      have := HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) p k0 ((su p).mdifferentiableAt (by simp)).hasMFDerivAt
      exact congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) => T v) (HasFDerivAt.fderiv this.hasFDerivAt)
    have k2 : ∀ v, α.dom.d (fun y => ε (α.data.u y)) (σ p) v = L (Du (σ p) v) := fun v => by
      have := HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) (σ p) k0 ((hsm p).2.mdifferentiableAt (by simp)).hasMFDerivAt
      exact congrArg (fun T : E2 →L[ℝ] EuclideanSpace ℝ (Fin N) => T v) this.mfderiv
    have k3 := hc.pos.fderiv_st (hwt p) (h := fun y => ε (α.data.u y)) (((hε.contMDiff _).comp (σ p) (hsm p).2).mdifferentiableAt (by simp))
    exact ⟨hL ((k1 _).symm.trans (k3.1.trans (k2 _))), hL ((k1 _).symm.trans (k3.2.trans (k2 _)))⟩
  have hda := fun p => hc.pos.fderiv_st (hwt p) ((hsm p).1.mdifferentiableAt (by simp))
  -- the two ends
  obtain ⟨⟨C, b1⟩, b2, b3⟩ := hα.end_derivs hε hc.pos
  obtain ⟨⟨C', c1⟩, c2, c3⟩ := hα.end_derivs hε hc.neg
  have hn : Tendsto (fun p : ℝ × ℝ => -p) (comap Prod.fst atBot) (comap Prod.fst atTop) := tendsto_comap_iff.2 (tendsto_neg_atBot_atTop.comp tendsto_comap)
  have hrev : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : α.dom.S → W), (Differentiable ℝ fun p => h (σ p)) → ∀ p : ℝ × ℝ, fderiv ℝ (fun p => h (σ p)) p = -fderiv ℝ (fun p => h (α.dom.polar φ' p)) (-p) := fun {W _ _} h hd p => by
    have k1 : (fun p => h (α.dom.polar φ' p)) = fun p => h (σ (-p)) := funext fun p => by rw [hc.polar_neg]
    have k2 : HasFDerivAt (fun p => h (σ (-p))) ((fderiv ℝ (fun p => h (σ p)) p).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (-p) := by
      have k3 : HasFDerivAt (fun p => h (σ p)) (fderiv ℝ (fun p => h (σ p)) p) (- -p) := by rw [neg_neg]; exact (hd p).hasFDerivAt
      exact k3.comp (-p) (hasFDerivAt_id (-p)).neg
    rw [k1, k2.fderiv]; ext <;> simp
  have da : Differentiable ℝ fun p => α.data.a (σ p) := sa.differentiable (by simp)
  have dε : Differentiable ℝ fun p => ε (α.data.u (σ p)) := (contMDiff_iff_contDiff.1 (hε.contMDiff.comp su)).differentiable (by simp)
  have hone : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ), ‖v‖ ≤ 1 → |L v| ≤ ‖L‖ := fun L v hv => (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have n1 : ‖((1, 0) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  have n2 : ‖((0, 1) : ℝ × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  have key : ∀ p, stdOm 1 ![Du (σ p) (α.dom.ds φ (σ p)), Du (σ p) (α.dom.j.J (σ p) (α.dom.ds φ (σ p)))] = 0 := fun p => by
    rw [← (hdu p).1, ← (hdu p).2]
    refine e.strip_om_eq_zero hε sa su (fun s t => congrArg α.data.a (α.dom.polar_add_one _ s t)) (fun s t => congrArg α.data.u (α.dom.polar_add_one _ s t)) (fun p => ?_)
      ⟨C, b1.mono fun p hp => (hone _ _ n1).trans hp⟩ ⟨C', (hn.eventually c1).mono fun p hp => ?_⟩ b2 ⟨C', (hn.eventually c1).mono fun p hp => ?_⟩ b3 ?_ p
    · rw [(hdu p).1, (hdu p).2]
      have k1 : (α.dom.d α.data.a (σ p) (α.dom.j.J (σ p) (α.dom.ds φ (σ p))), Du (σ p) (α.dom.j.J (σ p) (α.dom.ds φ (σ p)))) = e.mappingTorusJ.Jtilde (α.data.u (σ p)) (α.dom.d α.data.a (σ p) (α.dom.ds φ (σ p)), Du (σ p) (α.dom.ds φ (σ p))) := hα (σ p) (hwp p).1 (hwp p).2 (α.dom.ds φ (σ p))
      have k2 : StripMax.pt (fun p => α.data.a (σ p)) p = _ := (hda p).2
      have k3 : StripMax.ps (fun p => α.data.a (σ p)) p = _ := (hda p).1
      rw [k2, k3]; exact k1
    · refine (hone _ _ n1).trans ?_; rw [hrev _ da, norm_neg]; exact hp
    · refine (hone _ _ n2).trans ?_; rw [hrev _ da, norm_neg]; exact hp
    · have := (c3.comp hn).neg
      rw [neg_zero] at this
      exact this.congr fun p => by rw [hrev (fun y => ε (α.data.u y)) dε]; rfl
  -- the point `y`
  have hys : y ∈ φ.source := hc.source ▸ ⟨hy, h2⟩
  have hy0 : φ y ≠ 0 := fun h => h1 (by rw [← φ.left_inv hys, h, hc.symm_zero])
  obtain ⟨p, hp⟩ : ∃ p, σ p = y := ⟨logP (φ y), by
    change φ.symm (expPolar (logP (φ y))) = y
    rw [expPolar_logP hy0, φ.left_inv hys]⟩
  have hk := key p
  rw [hp] at hk
  have hds : ∀ v : E2, ∃ a b : ℝ, v = a • α.dom.ds φ y + b • α.dom.j.J y (α.dom.ds φ y) := fun v => by
    have hc0 : (-2 * Real.pi : ℂ) * φ y ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) hy0
    refine ⟨(α.dom.dφ φ y v / (-2 * Real.pi * φ y)).re, (α.dom.dφ φ y v / (-2 * Real.pi * φ y)).im, ?_⟩
    rw [NodedSurface.ds, hc.pos.J_vec hys, ← map_smul, ← map_smul, ← map_add]
    refine (hc.pos.vec_dφ hys v).symm.trans (congrArg _ ?_)
    have h3 : α.dom.dφ φ y v = (α.dom.dφ φ y v / (-2 * Real.pi * φ y)) * (-2 * Real.pi * φ y) := (div_mul_cancel₀ _ hc0).symm
    generalize α.dom.dφ φ y v / (-2 * Real.pi * φ y) = w at h3 ⊢
    rw [h3, Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im w]
    ring
  have hω : ∀ a b, pullOm (mappingTorusSH A).om α.data.u y a b = stdOm 1 ![Du y a, Du y b] := fun a b => (pullOm_apply _ _).trans (twoL_apply _ _ _)
  have hω' : ∀ a : E2, stdOm 1 ![Du y a, Du y a] = 0 := fun a => by rw [stdOm_eq]; ring
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun v' => ?_
  obtain ⟨a, b, rfl⟩ := hds v
  obtain ⟨a', b', rfl⟩ := hds v'
  have h3 := hω' (α.dom.ds φ y)
  have h4 := hω' (α.dom.j.J y (α.dom.ds φ y))
  have h5 : pullOm (mappingTorusSH A).om α.data.u y (α.dom.j.J y (α.dom.ds φ y)) (α.dom.ds φ y) = 0 := by
    rw [hω, stdOm_eq]; rw [stdOm_eq] at hk; linarith
  rw [← hω] at hk h3 h4
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, hk, h3, h4, h5, _root_.zero_apply, smul_zero, add_zero]

/-- **Spheres with at most two special points have area `0`.** -/
theorem area_eq_zero_of_sphere (hα : α.IsHolomorphic) {x : α.dom.S} (hs : SimplyConnectedSpace (connectedComponent x)) (h2 : (α.data.special ∩ connectedComponent x).ncard ≤ 2) : α.data.area x = 0 := by
  have hopen : IsOpen (connectedComponent x) := by
    have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    exact isOpen_connectedComponent
  have : (𝓝[≠] x).NeBot := p1so_neBot α.dom.conn x
  have hinf : (connectedComponent x).Infinite := infinite_of_mem_nhds x (hopen.mem_nhds mem_connectedComponent)
  obtain ⟨S, h3, h4, h5⟩ := hinf.exists_superset_ncard_eq inter_subset_right (α.isBuilding.finite_special.subset inter_subset_left) h2
  obtain ⟨z, z', hne, rfl⟩ := ncard_eq_two.1 h5
  have hz : z ∈ connectedComponent x := h4 (Or.inl rfl)
  have hcc : connectedComponent z = connectedComponent x := (connectedComponent_eq hz).symm
  have h6 : α.data.area x = α.dom.surfaceIntegral fun _ => 0 := surfaceIntegral_congr (N := {z, z'}) (toFinite _) fun y hy => by
    by_cases hyx : y ∈ connectedComponent x
    · rw [indicator_of_mem hyx]
      exact e.pullOm_eq_zero_of_sphere hα (hcc ▸ hs) (hcc ▸ h4 (Or.inr rfl)) hne (hcc ▸ h3) (hcc ▸ hyx) (fun h => hy (Or.inl h)) fun h => hy (Or.inr h)
    · rw [indicator_of_notMem hyx]
  rw [h6]
  have : Nonempty α.dom.S := ⟨x⟩
  exact surfaceIntegral_zero (X := α.dom.conn)

end EigenBasis

end SFT
