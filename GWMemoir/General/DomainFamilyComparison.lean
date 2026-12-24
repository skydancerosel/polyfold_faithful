import GWMemoir.General.DomainFamilyComparisonSmooth

/-!
# The comparison of two families of complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.6, p. 16, and the proofs of Theorems 2.13 and 2.19.

Let `k(w)`, `k'(w)` be families of complex structures on a noded surface `S`, smooth at `w = 0`, with `k(0) = k'(0) = j`, and let
`g_w : (S, k(w)) → (S, k'(w))` be isomorphisms with `g₀ = id` which are smooth in `(w, p)` off the nodal points and fix the points of
`Z`.  The derivative `ξ = ∂_δ g_w` at `w = 0` is a smooth vector field which vanishes on `Z`, and by the differentiation of
`Tg_w ∘ k(w) = k'(w) ∘ Tg_w`

  `Dk(0)δ - Dk'(0)δ = j Tξ - Tξ j = 2 i ∂̄ξ`.

So the two families have the same Kodaira–Spencer classes in `H¹(S, j, Z)`.

## Main results

* **`dbar_variation`**: the formula in the plane.
* `variationField`, `smooth_variationField`: the vector field `ξ`.
* **`comparison_of_isomorphisms`**: `Dk(0)δ - Dk'(0)δ ∈ ∂̄Γ₀(Z)`; **`ks_eq_of_isomorphisms`**: the classes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. The plane -/

section Plane

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The derivative of a family of holomorphic maps at the identity.** -/
theorem dbar_variation {F : W × ℂ → ℂ} {K K' : W × ℂ → ℂ →L[ℝ] ℂ} {z₀ : ℂ} (hF : ContDiffAt ℝ ∞ F (0, z₀))
    (hK : ContDiffAt ℝ ∞ K (0, z₀)) (hK' : ContDiffAt ℝ ∞ K' (0, z₀)) (h0 : ∀ᶠ z in 𝓝 z₀, F (0, z) = z)
    (hK0 : ∀ v, K (0, z₀) v = I * v) (hK0' : ∀ᶠ z in 𝓝 z₀, ∀ v, K' (0, z) v = I * v)
    (h : ∀ᶠ q in 𝓝 ((0 : W), z₀), ∀ v, fderiv ℝ (fun z => F (q.1, z)) q.2 (K q v) =
      K' (q.1, F q) (fderiv ℝ (fun z => F (q.1, z)) q.2 v)) (δ : W) :
    fderiv ℝ K (0, z₀) (δ, 0) 1 - fderiv ℝ K' (0, z₀) (δ, 0) 1 =
      2 * I * dbar nodeKS_J (fun z => fderiv ℝ F (0, z) (δ, 0)) z₀ := by
  have hF1 := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ F) (0, z₀) with hD2
  have hD2' : HasFDerivAt (fderiv ℝ F) D2 (0, z₀) := hF1.hasFDerivAt
  have hF0 : F (0, z₀) = z₀ := h0.self_of_nhds
  have hsym : ∀ v w, D2 v w = D2 w v := fun v w =>
    (hF.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w
  -- the partial derivative
  have hdP : ∀ᶠ q in 𝓝 ((0 : W), z₀), ∀ v, fderiv ℝ (fun z => F (q.1, z)) q.2 v = fderiv ℝ F q (0, v) := by
    filter_upwards [(hF.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)] with q hq v
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (dPt_eq (hq.differentiableAt (by simp)))
  have hid : ∀ v, fderiv ℝ F (0, z₀) (0, v) = v := fun v => by
    rw [← hdP.self_of_nhds v]
    have h1 : (fun z => F ((0 : W), z)) =ᶠ[𝓝 z₀] id := h0
    dsimp only
    rw [h1.fderiv_eq, fderiv_id]; rfl
  -- the two sides
  have hKd := (hK.differentiableAt (by simp)).hasFDerivAt
  have hKd' := (hK'.differentiableAt (by simp)).hasFDerivAt
  have hFd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hpair : HasFDerivAt (fun q : W × ℂ => ((0 : W), K q 1))
      ((ContinuousLinearMap.inr ℝ W ℂ).comp ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ K (0, z₀)))) (0, z₀) :=
    (ContinuousLinearMap.inr ℝ W ℂ).hasFDerivAt.comp (0, z₀)
      ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp (0, z₀) hKd)
  have hL := hD2'.clm_apply hpair
  have hK'c : HasFDerivAt (fun q : W × ℂ => K' (q.1, F q))
      ((fderiv ℝ K' (0, z₀)).comp ((ContinuousLinearMap.fst ℝ W ℂ).prod (fderiv ℝ F (0, z₀)))) (0, z₀) := by
    have h1 : HasFDerivAt (fun q : W × ℂ => (q.1, F q)) ((ContinuousLinearMap.fst ℝ W ℂ).prod (fderiv ℝ F (0, z₀))) (0, z₀) :=
      hasFDerivAt_fst.prodMk hFd
    exact HasFDerivAt.comp (0, z₀) (g := K') (f := fun q : W × ℂ => (q.1, F q)) (by dsimp only; rw [hF0]; exact hKd') h1
  have hR := hK'c.clm_apply (hD2'.clm_apply (hasFDerivAt_const ((0 : W), (1 : ℂ)) ((0 : W), z₀)))
  have he : (fun q : W × ℂ => fderiv ℝ F q ((0 : W), K q 1)) =ᶠ[𝓝 (0, z₀)]
      fun q => K' (q.1, F q) (fderiv ℝ F q (0, 1)) := by
    filter_upwards [h, hdP] with q h1 h2
    rw [← h2, ← h2]; exact h1 1
  have key := congrArg (fun L : W × ℂ →L[ℝ] ℂ => L (δ, 0)) (hL.unique (hR.congr_of_eventuallyEq he))
  have hK'0 : ∀ u : ℂ, fderiv ℝ K' (0, z₀) (0, u) = 0 := fun u => by
    have h1 : HasFDerivAt (fun z : ℂ => K' (0, z)) ((fderiv ℝ K' (0, z₀)).comp (ContinuousLinearMap.inr ℝ W ℂ)) z₀ :=
      HasFDerivAt.comp z₀ (g := K') (f := fun z : ℂ => ((0 : W), z)) hKd' (hasFDerivAt_prodMk_right _ _)
    have h2 : (fun z : ℂ => K' (0, z)) =ᶠ[𝓝 z₀] fun _ => K' (0, z₀) := by
      filter_upwards [hK0'] with z hz
      exact ContinuousLinearMap.ext fun v => (hz v).trans (hK0'.self_of_nhds v).symm
    have h3 := h1.unique ((hasFDerivAt_const (K' (0, z₀)) z₀).congr_of_eventuallyEq h2)
    exact congrArg (fun L => L u) h3
  have hsplit : fderiv ℝ K' (0, z₀) (δ, fderiv ℝ F (0, z₀) (δ, 0)) = fderiv ℝ K' (0, z₀) (δ, 0) := by
    have : ((δ, fderiv ℝ F (0, z₀) (δ, 0)) : W × ℂ) = (δ, 0) + (0, fderiv ℝ F (0, z₀) (δ, 0)) := by simp
    rw [this, map_add, hK'0, add_zero]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst', _root_.zero_apply,
    map_zero, zero_add, hid, hF0, hK0, hK0'.self_of_nhds, mul_one, hsplit] at key
  -- the right side
  have hη : ∀ v, fderiv ℝ (fun z => fderiv ℝ F (0, z) (δ, 0)) z₀ v = D2 (δ, 0) (0, v) := fun v => by
    have h1 : HasFDerivAt (fun z : ℂ => fderiv ℝ F ((0 : W), z)) (D2.comp (ContinuousLinearMap.inr ℝ W ℂ)) z₀ :=
      HasFDerivAt.comp z₀ (g := fderiv ℝ F) (f := fun z : ℂ => ((0 : W), z)) hD2' (hasFDerivAt_prodMk_right _ _)
    have h2 := h1.clm_apply (hasFDerivAt_const ((δ, 0) : W × ℂ) z₀)
    rw [h2.fderiv, hsym (δ, 0)]
    simp
  rw [nodeKS_dbar_apply, hη, hη]
  linear_combination key - D2 (δ, 0) (0, I) * I_mul_I

end Plane

/-! ## 2. The surface -/

section Surface

variable {m : ℕ} {Y : NodalSurface m} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The vector field `∂_δ g_w` at `w = 0`. -/
def variationField (g : W → Y.S → Y.S) (δ : W) (p : Y.S) : E2 :=
  mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E2) (fun w => g w p) 0 δ

variable {g : W → Y.S → Y.S} (h0 : ∀ p, g 0 p = p)
  (hg : ∀ p, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × Y.S => g z.1 z.2) (0, p))

include h0 hg

lemma contDiffAt_read_variation {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ φ.target) :
    ContDiffAt ℝ ∞ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (0, z) := by
  have hz' := φ.map_target hz
  rw [← contMDiffAt_iff_contDiffAt]
  have h5 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := by
    have := hφ.smooth_symm _ (φ.map_source hz')
    rwa [φ.right_inv hz] at this
  have h6 : ContMDiffAt 𝓘(ℝ, W × ℂ) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞ (fun q : W × ℂ => (q.1, φ.symm q.2)) (0, z) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) ((0 : W), z) h5 contDiff_snd.contMDiff.contMDiffAt)
  have h7 := ContMDiffAt.comp ((0 : W), z) (g := fun q : W × Y.S => g q.1 q.2) (hg _) h6
  exact ContMDiffAt.comp ((0 : W), z) (g := φ) (by
    change ContMDiffAt _ _ _ _ (g 0 (φ.symm z)); rw [h0]; exact hφ.smooth _ hz') h7

lemma readV_variationField {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : SmoothChart φ) {z : ℂ} (hz : z ∈ φ.target) (δ : W) :
    readV φ (variationField g δ) z = fderiv ℝ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (0, z) (δ, 0) := by
  have hz' := φ.map_target hz
  have h1 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => g w (φ.symm z)) 0 :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (0 : W) (g := fun q : W × Y.S => g q.1 q.2)
      (f := fun w => (w, φ.symm z)) (hg _) (contMDiffAt_id.prodMk contMDiffAt_const)
  let T : W →L[ℝ] E2 := mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E2) (fun w => g w (φ.symm z)) 0
  have h2 : HasMFDerivAt 𝓘(ℝ, W) 𝓘(ℝ, E2) (fun w => g w (φ.symm z)) 0 T := (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasFDerivAt (fun w => φ (g w (φ.symm z)))
      ((dc φ (g 0 (φ.symm z))).comp T) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (0 : W) (g := φ)
      (hφ.hasMFDerivAt (x := g 0 (φ.symm z)) (by rw [h0]; exact hz')) h2)
  have h4 := ((contDiffAt_read_variation h0 hg hφ hz).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt (fun w => φ (g w (φ.symm z)))
      ((fderiv ℝ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (0, z)).comp (ContinuousLinearMap.inl ℝ W ℂ)) 0 :=
    HasFDerivAt.comp (0 : W) (g := fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (f := fun w : W => (w, z)) h4
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : W) z)
  have h6 : dc φ (g 0 (φ.symm z)) (T δ) =
      fderiv ℝ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (0, z) (δ, 0) :=
    congrArg (fun L : W →L[ℝ] ℂ => L δ) (h3.unique h5)
  rw [h0] at h6
  exact h6

/-- The variation field is smooth. -/
theorem smooth_variationField (δ : W) : SmoothVectorField (variationField g δ) :=
  smoothVectorField_of_read (F := ℂ) fun x => by
    obtain ⟨φ, hφ, hx⟩ := exists_holChart Y Y.j x
    have hz := φ.map_source hx
    refine ⟨φ, hφ.smoothChart, hx, ?_⟩
    have h1 := (contDiffAt_read_variation h0 hg hφ.smoothChart hz).fderiv_right (m := ∞) (by simp)
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => fderiv ℝ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (0, z) (δ, 0)) (φ x) :=
      (ContDiffAt.comp (φ x) (g := fderiv ℝ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2)))) (f := fun z : ℂ => ((0 : W), z))
        h1 (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_target.mem_nhds hz] with z hz' using readV_variationField h0 hg hφ.smoothChart hz' δ

omit h0 hg

/-- The coefficient of `c · A`. -/
lemma coeff_smul {k : AlmostComplexStructure E2 Y.S} {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : HolChart k φ)
    (c : ℂ) (A : Omega01 k) {z : ℂ} (hz : z ∈ φ.target) : coeff φ (c • A).val z = c * coeff φ A.val z := by
  change dc φ (φ.symm z) ((c • A).val (φ.symm z) (dci φ (φ.symm z) 1)) = c * dc φ (φ.symm z) (A.val (φ.symm z) (dci φ (φ.symm z) 1))
  rw [Omega01.smul_apply, map_add, map_smul, map_smul]
  have h1 : ∀ v, dc φ (φ.symm z) (k.J (φ.symm z) v) = I * dc φ (φ.symm z) v := hφ.holo _ (φ.map_target hz)
  rw [h1, real_smul, real_smul]
  conv_rhs => rw [← re_add_im c]
  ring

variable [FiniteDimensional ℝ W] {Z : Set Y.S} {k k' : W → AlmostComplexStructure E2 Y.S}

/-- **The comparison of two families.**  Let `k(w)`, `k'(w)` be smooth at `w = 0` with `k(0) = k'(0)`, and `g_w : (S, k(w)) → (S, k'(w))`
isomorphisms with `g₀ = id`, which fix the points of `Z` off the nodal points and are smooth in `(w, p)` at `(0, p)` if `p` is
not nodal.  Then `Dk(0)δ - Dk'(0)δ` is of the form `∂̄ξ` with `ξ` in `Γ₀(Z)`. -/
theorem comparison_of_isomorphisms (hZ : Z.Finite) (hk : SmoothJ k 0) (hk' : SmoothJ k' 0) (hkk : k 0 = k' 0)
    (hiso : ∀ᶠ w in 𝓝 (0 : W), ∃ Φ : (withJ Y (k w)).Iso (withJ Y (k' w)), ∀ p, Φ.φ p = g w p) (h0 : ∀ p, g 0 p = p)
    (hfix : ∀ᶠ w in 𝓝 (0 : W), ∀ z ∈ Z, z ∉ nodalPts Y → g w z = z)
    (hoff : ∀ p ∉ nodalPts Y, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × Y.S => g z.1 z.2) (0, p))
    (δ : W) : ∃ A ∈ imDbar (k' 0) Z, ∀ p, A.val p = (KSfield k hk δ).val p - (KSfield k' hk' δ).val p := by
  have hg := contMDiffAt_isomorphisms hk hk' hiso h0 hoff
  have hnod := eventually_fix_nodal hiso h0 fun p => (hg p).continuousAt
  have hξ := smooth_variationField h0 hg δ
  have hξ0 : ∀ z ∈ Z, variationField g δ z = 0 := fun z hz => by
    have h1 : (fun w => g w z) =ᶠ[𝓝 0] fun _ => z := by
      filter_upwards [hnod, hfix] with w a1 a2
      by_cases h : z ∈ nodalPts Y
      · exact a1 z h
      · exact a2 z hz h
    have h2 := ((hasMFDerivAt_const (I := 𝓘(ℝ, W)) (I' := 𝓘(ℝ, E2)) z (0 : W)).congr_of_eventuallyEq h1).mfderiv
    exact congrArg (fun L : W →L[ℝ] E2 => L δ) h2
  obtain ⟨S, hS⟩ := exists_isDbar (k' 0) hξ
  let D : Omega01 (k' 0) := Omega01.mk (KSfield k hk δ).val (KSfield k hk δ).smooth fun x v => by
    have h1 : (k 0).J x = (k' 0).J x := by rw [hkk]
    rw [← h1]; exact (KSfield k hk δ).anti x v
  refine ⟨(2 * I : ℂ) • S, (imDbar (k' 0) Z).smul_mem _ ⟨_, ⟨hξ, hξ0⟩, hS⟩, fun p => ?_⟩
  obtain ⟨φ, hφ', hp⟩ := exists_holChart Y (k' 0) p
  have hφ : HolChart (k 0) φ := by rw [hkk]; exact hφ'
  have hs := hφ.smoothChart
  set z₀ := φ p with hz₀
  have hz₀t : z₀ ∈ φ.target := φ.map_source hp
  have hgc : ContinuousAt (fun q : W × ℂ => g q.1 (φ.symm q.2)) (0, z₀) := by
    refine ContinuousAt.comp (x := ((0 : W), z₀)) (g := fun q : W × Y.S => g q.1 q.2) (f := fun q : W × ℂ => (q.1, φ.symm q.2))
      (hg _).continuousAt ?_
    exact continuousAt_fst.prodMk (ContinuousAt.comp (x := ((0 : W), z₀)) (g := φ.symm) (φ.continuousAt_symm hz₀t) continuousAt_snd)
  have hJ : ∀ {κ : W → AlmostComplexStructure E2 Y.S}, HolChart (κ 0) φ → ∀ z ∈ φ.target, ∀ v,
      readE φ (κ 0).J z v = I * v := fun h z hz v => by
    have hx := φ.map_target hz
    refine (h.holo _ hx _).trans (congrArg _ ?_)
    exact h.smoothChart.dc_dci hx v
  have key := dbar_variation (F := fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (K := fun q => readE φ (k q.1).J q.2)
    (K' := fun q => readE φ (k' q.1).J q.2) (z₀ := z₀) (contDiffAt_read_variation h0 hg hs hz₀t)
    (contDiffAt_readE_family hφ hk hz₀t) (contDiffAt_readE_family hφ hk' hz₀t)
    (by filter_upwards [φ.open_target.mem_nhds hz₀t] with z hz; rw [h0, φ.right_inv hz])
    (hJ hφ z₀ hz₀t) (by filter_upwards [φ.open_target.mem_nhds hz₀t] with z hz using hJ hφ' z hz)
    (by
      filter_upwards [(continuousAt_fst (p := ((0 : W), z₀))).eventually hiso,
        hgc.eventually (φ.open_source.mem_nhds (by
          change g 0 _ ∈ φ.source; rw [h0]; exact φ.map_target hz₀t)),
        (continuousAt_snd (p := ((0 : W), z₀))).eventually (φ.open_target.mem_nhds hz₀t)] with q ⟨Φ, hΦ⟩ a1 a2
      have h8 := (fderiv_read_diffeo (k := k q.1) (k' := k' q.1) (Φ := Φ.φ) Φ.holo hs hs a2 (by rw [hΦ]; exact a1)).2
      have h9 : (fun z => φ (Φ.φ (φ.symm z))) = fun z => φ (g q.1 (φ.symm z)) := funext fun z => by rw [hΦ]
      rw [h9, hΦ] at h8
      exact h8) δ
  rw [fderiv_readE_family hφ hk hz₀t, fderiv_readE_family hφ' hk' hz₀t] at key
  have h1 : readV φ (variationField g δ) =ᶠ[𝓝 z₀]
      fun z => fderiv ℝ (fun q : W × ℂ => φ (g q.1 (φ.symm q.2))) (0, z) (δ, 0) := by
    filter_upwards [φ.open_target.mem_nhds hz₀t] with z hz using readV_variationField h0 hg hs hz δ
  rw [← dbar_congr h1, (isDbar_iff_coeff hξ S).1 hS φ hφ' p hp, ← coeff_smul hφ' _ _ hz₀t] at key
  have h2 : coeff φ ((2 * I : ℂ) • S).val z₀ = coeff φ (D - KSfield k' hk' δ).val z₀ := by
    rw [← key]
    change _ = dc φ (φ.symm z₀) (D.val (φ.symm z₀) _ - (KSfield k' hk' δ).val (φ.symm z₀) _)
    rw [map_sub]; rfl
  exact (val_eq_ext hφ' ((2 * I : ℂ) • S) hp (s := coeff φ (D - KSfield k' hk' δ).val) h2.symm).trans
    (val_eq_ext hφ' (D - KSfield k' hk' δ) hp rfl).symm

/-- **The Kodaira–Spencer classes agree.** -/
theorem ks_eq_of_isomorphisms (hZ : Z.Finite) (hk : SmoothJ k 0) (hk' : SmoothJ k' 0) (hkk : k 0 = k' 0)
    (hiso : ∀ᶠ w in 𝓝 (0 : W), ∃ Φ : (withJ Y (k w)).Iso (withJ Y (k' w)), ∀ p, Φ.φ p = g w p) (h0 : ∀ p, g 0 p = p)
    (hfix : ∀ᶠ w in 𝓝 (0 : W), ∀ z ∈ Z, z ∉ nodalPts Y → g w z = z)
    (hoff : ∀ p ∉ nodalPts Y, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × Y.S => g z.1 z.2) (0, p)) :
    Bijective (ks k Z hk) ↔ Bijective (ks k' Z hk') := by
  have key : ∀ {j j' : AlmostComplexStructure E2 Y.S} (_ : j = j') (a : W → Omega01 j) (a' : W → Omega01 j'),
      (∀ δ, ∃ A ∈ imDbar j' Z, ∀ p, A.val p = (a δ).val p - (a' δ).val p) →
        (Bijective (fun δ => H1.mk j Z (a δ)) ↔ Bijective (fun δ => H1.mk j' Z (a' δ))) := by
    rintro j _ rfl a a' h
    have : (fun δ => H1.mk j Z (a δ)) = fun δ => H1.mk j Z (a' δ) := funext fun δ => by
      obtain ⟨A, hA, h1⟩ := h δ
      refine (Submodule.Quotient.eq _).2 ?_
      have h2 : a δ - a' δ = A := Omega01.ext fun x v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) (h1 x)).symm
      rwa [h2]
    rw [this]
  exact key hkk (KSfield k hk) (KSfield k' hk')
    (comparison_of_isomorphisms hZ hk hk' hkk hiso h0 hfix hoff)

end Surface

end GWMemoir.General
