import SFT.Orbit.StraightenVaryMap

/-!
# Families of holomorphic coordinates at a puncture as families of maps of the disk

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B, for the coordinates at a nodal pair.  This file constructs the families `DiscFamily` which are used in the
straightening in a coordinate which varies.

* `eventually_small_fderiv`: a smooth family of maps with compact support and small derivative at one parameter has small derivative at all near parameters.
* **`exists_inverse`**, **`DiscFamily.exists_inv`**: a family of maps near the identity in `C¹` has an inverse, which is again a `DiscFamily`.
* **`exists_discFamily`**: let `U(w, z, ζ)` be smooth near `(w₀, 0, 0)`, `U(w, 0, 0) = 0`, `U(w, z, 0)` holomorphic in `z`.  There is `ε > 0` such that for every `r ∈ (0, ε)` there is a
  `DiscFamily` with the parameters `(w, c)` near `(w₀, 0)`, with an inverse, which is `z ↦ z exp(U(w, z, c/z))` for `r ≤ |z| ≤ ε`, and `z ↦ z exp(U(w, z, 0))` near `0`.
  So `ε` does not depend on the depth `r`.  For `U` independent of `ζ` this is a family of holomorphic coordinates `z exp(U(w, z))`, up to a constant factor.
* **`DiscFamily.exists_reach`**: the bound `Reach` holds near each parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold NNReal
open GWMemoir GWMemoir.General GWMemoir.Neck

noncomputable section

namespace SFT

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-! ## 1. Maps near the identity -/

section Near

omit [FiniteDimensional ℝ W] in
lemma contDiff_slice {F : W × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (p : W) : ContDiff ℝ ∞ fun z => F (p, z) := hF.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ W] in
/-- **Small derivatives for near parameters.** -/
theorem eventually_small_fderiv {F : W × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ} (h0 : ∀ p z, R < ‖z‖ → F (p, z) = 0) {p₀ : W} {a : ℝ} (ha : 0 < a)
    (hp : ∀ z, ‖fderiv ℝ (fun z => F (p₀, z)) z‖ < a) : ∀ᶠ p in 𝓝 p₀, ∀ z, ‖fderiv ℝ (fun z => F (p, z)) z‖ < a := by
  have hc : Continuous fun y : W × ℂ => fderiv ℝ (fun z => F (y.1, z)) y.2 := by
    have e : ∀ y : W × ℂ, fderiv ℝ (fun z => F (y.1, z)) y.2 = (fderiv ℝ F y).comp (ContinuousLinearMap.inr ℝ W ℂ) := fun y => by
      have h1 := (hF.differentiable (by simp)) y
      exact (h1.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)).fderiv
    simp only [e]
    exact (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have h2 : ∀ z, ∀ᶠ y : W × ℂ in 𝓝 (p₀, z), ‖fderiv ℝ (fun z => F (y.1, z)) y.2‖ < a := fun z =>
    (hc.norm.tendsto (p₀, z)).eventually (gt_mem_nhds (hp z))
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ (fun z => F (p, z)) z‖ < a :=
    (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually (P := fun p z => ‖fderiv ℝ (fun z => F (p, z)) z‖ < a) fun z _ => h2 z
  refine h1.mono fun p h z => ?_
  by_cases hz : ‖z‖ ≤ R
  · exact h z (mem_closedBall_zero_iff.2 hz)
  · have e : (fun z => F (p, z)) =ᶠ[𝓝 z] fun _ => 0 := (continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.1 hz))).mono fun y hy => h0 p y hy
    rw [e.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]; exact ha

/-- `g` is near the identity in `C¹`. -/
def NearId (g : ℂ → ℂ) : Prop := ContDiff ℝ ∞ g ∧ ∀ z, ‖fderiv ℝ (fun z => g z - z) z‖ ≤ 1 / 2

namespace NearId

variable {g : ℂ → ℂ} (hg : NearId g)
include hg

lemma lipschitz : LipschitzWith (1 / 2) fun z => g z - z :=
  lipschitzWith_of_nnnorm_fderiv_le ((hg.1.sub contDiff_id).differentiable (by simp)) fun z => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]; simpa using hg.2 z

lemma dist_le (x y : ℂ) : ‖x - y‖ ≤ 2 * ‖g x - g y‖ := by
  have h := hg.lipschitz.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  have h1 : ‖x - y‖ ≤ ‖g x - g y‖ + ‖(g x - x) - (g y - y)‖ := by
    have e : x - y = (g x - g y) - ((g x - x) - (g y - y)) := by ring
    conv_lhs => rw [e]
    exact norm_sub_le _ _
  norm_num at h
  linarith

lemma injective : Injective g := fun x y h => by
  have := hg.dist_le x y
  rw [h, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma surjective : Surjective g := fun y => by
  have h : ContractingWith (1 / 2) fun z => y - (g z - z) := ⟨by norm_num, by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have := hg.lipschitz.dist_le_mul a b
    rwa [dist_sub_left]⟩
  refine ⟨h.fixedPoint, ?_⟩
  have e : y - (g h.fixedPoint - h.fixedPoint) = h.fixedPoint := h.fixedPoint_isFixedPt
  linear_combination -e

lemma injective_fderiv (z : ℂ) : Injective (fderiv ℝ g z) := by
  have h1 : fderiv ℝ (fun z => g z - z) z = fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ := by
    rw [fderiv_fun_sub ((hg.1.differentiable (by simp)) z) differentiableAt_fun_id, fderiv_fun_id]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 := (fderiv ℝ (fun z => g z - z) z).le_of_opNorm_le (hg.2 z) v
  rw [h1, sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h2
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])

end NearId

/-- **The inverse of a smooth family of maps near the identity** is a smooth family. -/
theorem exists_inverse {G : W × ℂ → ℂ} {O : Set W} (hO : IsOpen O) (hG : ∀ w ∈ O, ∀ z, ContDiffAt ℝ ∞ G (w, z)) (hn : ∀ w ∈ O, NearId fun z => G (w, z)) :
    ∃ G' : W × ℂ → ℂ, (∀ w ∈ O, ∀ z, G (w, G' (w, z)) = z ∧ G' (w, G (w, z)) = z) ∧ ∀ w ∈ O, ∀ z, ContDiffAt ℝ ∞ G' (w, z) := by
  classical
  let G' : W × ℂ → ℂ := fun y => if h : y.1 ∈ O then ((hn y.1 h).surjective y.2).choose else 0
  have h1 : ∀ w ∈ O, ∀ z, G (w, G' (w, z)) = z := fun w hw z => by
    simp only [G', dif_pos hw]; exact ((hn w hw).surjective z).choose_spec
  refine ⟨G', fun w hw z => ⟨h1 w hw z, (hn w hw).injective (h1 w hw _)⟩, fun w hw y => ?_⟩
  set z := G' (w, y) with hz
  let Φ : W × ℂ → W × ℂ := fun q => (q.1, G q)
  have hΦ : ContDiffAt ℝ ∞ Φ (w, z) := contDiffAt_fst.prodMk (hG w hw z)
  have hd := (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hdG := ((hG w hw z).differentiableAt (by simp)).hasFDerivAt
  have e1 : fderiv ℝ Φ (w, z) = (ContinuousLinearMap.fst ℝ W ℂ).prod (fderiv ℝ G (w, z)) := (hasFDerivAt_fst.prodMk hdG).fderiv
  have e2 : fderiv ℝ (fun z => G (w, z)) z = (fderiv ℝ G (w, z)).comp (ContinuousLinearMap.inr ℝ W ℂ) :=
    (hdG.comp z (hasFDerivAt_prodMk_right w z)).fderiv
  have hinj : Injective (fderiv ℝ Φ (w, z)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [e1] at hv
    have a1 : v.1 = 0 := congrArg Prod.fst hv
    have a2 : fderiv ℝ G (w, z) v = 0 := congrArg Prod.snd hv
    have a3 : v = ((0 : W), v.2) := Prod.ext a1 rfl
    refine Prod.ext a1 ((injective_iff_map_eq_zero _).1 ((hn w hw).injective_fderiv z) v.2 ?_)
    rw [e2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← a3, a2]
  let T : (W × ℂ) ≃L[ℝ] (W × ℂ) := (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ (w, z)).toLinearMap hinj).toContinuousLinearEquiv
  have hT : HasFDerivAt Φ (T : (W × ℂ) →L[ℝ] (W × ℂ)) (w, z) := by
    have : (T : (W × ℂ) →L[ℝ] (W × ℂ)) = fderiv ℝ Φ (w, z) := ContinuousLinearMap.ext fun v => rfl
    rw [this]; exact hd
  have hs := hΦ.to_localInverse hT (by simp)
  have eΦ : Φ (w, z) = (w, y) := Prod.ext rfl (h1 w hw y)
  rw [eΦ] at hs
  have hr : ∀ᶠ q in 𝓝 (w, y), Φ (hΦ.localInverse hT (by simp) q) = q := by
    have := (hΦ.hasStrictFDerivAt' hT (by simp)).eventually_right_inverse
    rwa [eΦ] at this
  refine (contDiffAt_snd.comp (w, y) hs).congr_of_eventuallyEq ?_
  filter_upwards [hr, (continuous_fst.tendsto (w, y)).eventually (hO.mem_nhds hw)] with q h2 h3
  have a1 : (hΦ.localInverse hT (by simp) q).1 = q.1 := (congrArg Prod.fst h2 : (Φ _).1 = q.1)
  have a2 : G (hΦ.localInverse hT (by simp) q) = q.2 := (congrArg Prod.snd h2 : (Φ _).2 = q.2)
  refine (hn q.1 h3).injective ((h1 q.1 h3 q.2).trans ?_)
  rw [← a2, ← a1]; rfl

end Near

/-! ## 2. The inverse of a `DiscFamily`, and the bound `Reach` -/

section Disc

variable {O : Set W}

/-- The derivative at `0` of a holomorphic function with injective real derivative. -/
lemma deriv_ne_zero_of_injective {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) (hi : Injective (fderiv ℝ g z)) : deriv g z ≠ 0 := fun h => by
  have a2 : fderiv ℝ g z 1 = 0 := by
    rw [hg.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', fderiv_apply_one_eq_deriv, h]
  exact one_ne_zero (hi (a2.trans (map_zero _).symm))

/-- **Families near the identity**: a smooth family of maps of `ℂ` near the identity in `C¹`, holomorphic near `0`, with `G_w(0) = 0`, and the identity for `s ≤ 4`, is a
`DiscFamily`. -/
def DiscFamily.ofNearId (G : W × ℂ → ℂ) (hG : ∀ w ∈ O, ∀ z, ContDiffAt ℝ ∞ G (w, z)) (hn : ∀ w ∈ O, NearId fun z => G (w, z))
    (hol : ∀ w ∈ O, ∀ᶠ y : W × ℂ in 𝓝 (w, (0 : ℂ)), DifferentiableAt ℂ (fun z => G (y.1, z)) y.2) (h0 : ∀ w ∈ O, G (w, 0) = 0)
    (he : ∀ w ∈ O, ∀ z, radS 4 ≤ ‖z‖ → G (w, z) = z) : DiscFamily W O where
  G := G
  smooth := hG
  holo := hol
  zero := h0
  ne_zero w hw z hz h := hz ((hn w hw).injective (h.trans (h0 w hw).symm))
  imm w hw z := (hn w hw).injective_fderiv z
  eq_self := he
  maps w hw z hz := by
    by_contra h
    have h1 := he w hw _ (not_le.1 h).le
    exact h (((hn w hw).injective h1).symm ▸ hz)

/-- **The inverse family.** -/
theorem DiscFamily.exists_inv (hO : IsOpen O) (Γ : DiscFamily W O) (hn : ∀ w ∈ O, NearId fun z => Γ.G (w, z)) :
    ∃ Γ' : DiscFamily W O, ∀ w ∈ O, ∀ z, Γ.G (w, Γ'.G (w, z)) = z ∧ Γ'.G (w, Γ.G (w, z)) = z := by
  obtain ⟨G', h, hs⟩ := exists_inverse hO Γ.smooth hn
  have h0 : ∀ w ∈ O, G' (w, 0) = 0 := fun w hw => by
    have := (h w hw 0).2
    rwa [Γ.zero w hw] at this
  refine ⟨{ G := G', smooth := hs, holo := fun w hw => ?_, zero := h0, ne_zero := fun w hw z hz h1 => ?_, imm := fun w hw z => ?_,
            eq_self := fun w hw z hz => ?_, maps := fun w hw z hz => ?_ }, h⟩
  · have hc : Tendsto (fun y : W × ℂ => (y.1, G' y)) (𝓝 (w, 0)) (𝓝 (w, 0)) := by
      have := (continuousAt_fst (p := (w, (0 : ℂ)))).prodMk (hs w hw 0).continuousAt
      rw [ContinuousAt, h0 w hw] at this
      exact this
    filter_upwards [hc.eventually (Γ.holo w hw), (continuous_fst.tendsto (w, (0 : ℂ))).eventually (hO.mem_nhds hw)] with y h1 h2
    have h3 : ContinuousAt (fun z => G' (y.1, z)) y.2 := ContinuousAt.comp (g := G') (f := fun z => (y.1, z)) (hs y.1 h2 y.2).continuousAt (by fun_prop)
    exact (HasDerivAt.of_local_left_inverse h3 (h1.hasDerivAt) (deriv_ne_zero_of_injective h1 (Γ.imm y.1 h2 _))
      (Eventually.of_forall fun z => (h y.1 h2 z).1)).differentiableAt
  · have := (h w hw z).1
    rw [h1, Γ.zero w hw] at this
    exact hz this.symm
  · have a1 : DifferentiableAt ℝ (fun z => Γ.G (w, z)) (G' (w, z)) :=
      ((Γ.smooth w hw _).comp (G' (w, z)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have a2 : DifferentiableAt ℝ (fun z => G' (w, z)) z := ((hs w hw _).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have a3 : HasFDerivAt (fun z => Γ.G (w, G' (w, z))) _ z := HasFDerivAt.comp (g := fun z => Γ.G (w, z)) (f := fun z => G' (w, z)) z a1.hasFDerivAt a2.hasFDerivAt
    have a4 : (fun z => Γ.G (w, G' (w, z))) = id := funext fun z => (h w hw z).1
    rw [a4] at a3
    have a5 := a3.unique (hasFDerivAt_id z)
    exact Function.LeftInverse.injective (g := fderiv ℝ (fun z => Γ.G (w, z)) (G' (w, z))) fun v => congrArg (fun T : ℂ →L[ℝ] ℂ => T v) a5
  · have := (h w hw z).2
    rwa [Γ.eq_self w hw z hz] at this
  · by_contra h1
    have h2 := Γ.eq_self w hw _ (not_le.1 h1).le
    rw [(h w hw z).1] at h2
    exact h1 (h2 ▸ hz)

/-- The restriction to a smaller set of parameters. -/
def DiscFamily.restr (Γ : DiscFamily W O) {O' : Set W} (h : O' ⊆ O) : DiscFamily W O' where
  G := Γ.G
  smooth w hw := Γ.smooth w (h hw)
  holo w hw := Γ.holo w (h hw)
  zero w hw := Γ.zero w (h hw)
  ne_zero w hw := Γ.ne_zero w (h hw)
  imm w hw := Γ.imm w (h hw)
  eq_self w hw := Γ.eq_self w (h hw)
  maps w hw := Γ.maps w (h hw)

omit [FiniteDimensional ℝ W] in
/-- **The bound `Reach` holds near every parameter**, for every depth `L`. -/
theorem DiscFamily.exists_reach (hO : IsOpen O) (Γ : DiscFamily W O) {w₀ : W} (hw₀ : w₀ ∈ O) (L : ℝ) :
    ∃ (K : ℝ) (O' : Set W) (h : O' ⊆ O), 0 < K ∧ IsOpen O' ∧ w₀ ∈ O' ∧ (Γ.restr h).Reach L K := by
  have hS : IsCompact (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 (radS (L + 3))) := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hz0 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 (radS (L + 3)), z ≠ 0 := fun z hz h => hz.2 (by
    rw [h]; exact Metric.mem_ball_self (Real.exp_pos _))
  have hcz : ∀ w ∈ O, ∀ z, ContinuousAt (fun z => Γ.G (w, z)) z := fun w hw z =>
    ContinuousAt.comp (g := Γ.G) (f := fun z => (w, z)) (Γ.smooth w hw z).continuousAt (by fun_prop)
  -- a lower bound for `|G|`
  obtain ⟨a, ha, hab⟩ : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 (radS (L + 3)), a < ‖Γ.G (w₀, z)‖ := by
    rcases (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 (radS (L + 3))).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, fun z hz => absurd hz (he ▸ notMem_empty z)⟩
    · obtain ⟨z₁, h1, h2⟩ := hS.exists_isMinOn he (f := fun z => ‖Γ.G (w₀, z)‖) fun z _ => ((hcz w₀ hw₀ z).norm).continuousWithinAt
      have h3 := norm_pos_iff.2 (Γ.ne_zero w₀ hw₀ z₁ (hz0 z₁ h1))
      exact ⟨‖Γ.G (w₀, z₁)‖ / 2, half_pos h3, fun z hz => (half_lt_self h3).trans_le (h2 hz)⟩
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 (radS (L + 3)), a < ‖Γ.G (w, z)‖ :=
    hS.eventually_forall_of_forall_eventually (P := fun w z => a < ‖Γ.G (w, z)‖) fun z hz => (Γ.smooth w₀ hw₀ z).continuousAt.norm.eventually (lt_mem_nhds (hab z hz))
  obtain ⟨O', h2, h3, h4⟩ := _root_.mem_nhds_iff.1 (h1.and (hO.mem_nhds hw₀))
  have lim : Tendsto radS atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  obtain ⟨K, hK1, hK2⟩ := ((lim.eventually (gt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
  refine ⟨K, O', fun w hw => (h2 hw).2, hK2, h3, h4, fun w hw p hp => ?_⟩
  have hp0 : 0 ≤ p.1.1 := p.1.2
  have hd := norm_discZ p
  have h5 := (h2 hw).1 (discZ p) ⟨mem_closedBall_zero_iff.2 (by rw [hd]; simpa [radS] using radS_le.2 hp0), fun h => by
    rw [mem_ball_zero_iff, hd] at h; exact absurd (radS_le.2 hp) (not_le.2 h)⟩
  have hne := Γ.ne_zero w (h2 hw).2 _ (discZ_ne_zero p)
  change max (logP (Γ.G (w, discZ p))).1 0 ≤ K + 3
  refine max_le ?_ (by linarith)
  by_contra h
  have h6 := (le_logP hne).1 (not_le.1 h).le
  have h7 : radS (K + 3) ≤ radS K := radS_le.2 (by linarith)
  linarith

end Disc

/-! ## 3. The family of a holomorphic coordinate -/

section Exists

/-- A cut-off: `1` for `|z| ≤ 1`, and `0` for `|z| ≥ 2`. -/
def cutIn (z : ℂ) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2)

lemma contDiff_cutIn : ContDiff ℝ ∞ cutIn := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma cutIn_one {z : ℂ} (h : ‖z‖ ≤ 1) : cutIn z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])

lemma cutIn_zero {z : ℂ} (h : 2 ≤ ‖z‖) : cutIn z = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])

/-- `θ(z)/z` with a cut-off `θ` which is `0` for `|z| ≤ r/2` and `1` for `|z| ≥ r`. -/
def cutInv (r : ℝ) (z : ℂ) : ℂ := (Real.smoothTransition (2 * ‖z‖ ^ 2 / r ^ 2 - 1) : ℂ) * z⁻¹

lemma cutInv_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (h : ‖z‖ ≤ r / 2) : cutInv r z = 0 := by
  rw [cutInv, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero, zero_mul]
  rw [sub_nonpos, div_le_one (by positivity)]
  nlinarith [norm_nonneg z]

lemma cutInv_of_le {r : ℝ} (hr : 0 < r) {z : ℂ} (h : r ≤ ‖z‖) : cutInv r z = z⁻¹ := by
  rw [cutInv, Real.smoothTransition.one_of_one_le, Complex.ofReal_one, one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

lemma contDiff_cutInv {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (cutInv r) := contDiff_iff_contDiffAt.2 fun z => by
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.tendsto z).eventually (gt_mem_nhds (by rw [hz, norm_zero]; exact half_pos hr : ‖z‖ < r / 2))] with y hy
    exact cutInv_zero hr hy.le
  · have h : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (2 * ‖z‖ ^ 2 / r ^ 2 - 1) :=
      Real.smoothTransition.contDiff.comp (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _).sub contDiff_const)
    exact (Complex.ofRealCLM.contDiff.comp h).contDiffAt.mul (contDiffAt_inv ℝ hz)

/-- **The families of holomorphic coordinates.**  Let `U(w, z, ζ)` be smooth near `(w₀, 0, 0)`, with `U(w₀, 0, 0) = 0`, and holomorphic in `z` for `ζ = 0`.  There is `ε > 0` such that for
every `r ∈ (0, ε)` there are a `DiscFamily` `Γ` with the parameters `(w, c)` near `(w₀, 0)` and its inverse `Γ'`, with `G(z) = z exp(U(w, z, c/z))` for `r ≤ |z| ≤ ε` and
`G(z) = z exp(U(w, z, 0))` for `|z| ≤ r/2`.  The map with the parameter `(w₀, 0)` does not depend on `r`. -/
theorem exists_discFamily {U : W × (ℂ × ℂ) → ℂ} {w₀ : W} (hU : ∀ᶠ y in 𝓝 (w₀, ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ U y)
    (hol : ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), DifferentiableAt ℂ (fun z => U (y.1, (z, 0))) y.2) (h0 : U (w₀, (0, 0)) = 0) :
    ∃ (ε : ℝ) (g₀ : ℂ → ℂ), 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε → ∃ (O : Set (W × ℂ)) (Γ Γ' : DiscFamily (W × ℂ) O), IsOpen O ∧ (w₀, 0) ∈ O ∧
      (∀ z, Γ.G ((w₀, 0), z) = g₀ z) ∧
      (∀ q ∈ O, ∀ z, Γ.G (q, Γ'.G (q, z)) = z ∧ Γ'.G (q, Γ.G (q, z)) = z) ∧
      (∀ q ∈ O, ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ ε → Γ.G (q, z) = z * Complex.exp (U (q.1, (z, q.2 / z)))) ∧
      ∀ q ∈ O, ∀ z, ‖z‖ ≤ r / 2 → Γ.G (q, z) = z * Complex.exp (U (q.1, (z, 0))) := by
  obtain ⟨V, hV, hVU⟩ := exists_contDiff_eventuallyEq hU
  obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.1 hVU
  obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.1 hol
  set ε₀ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have memB : ∀ {w : W} {z ζ : ℂ}, dist w w₀ < ε₀ → ‖z‖ < ε₀ → ‖ζ‖ < ε₀ → V (w, (z, ζ)) = U (w, (z, ζ)) := fun h1 h2 h3 => hB₁ _ (by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact (max_lt h1 (max_lt h2 h3)).trans_le (min_le_left _ _))
  have memH : ∀ {w : W} {z : ℂ}, dist w w₀ < ε₀ → ‖z‖ < ε₀ → DifferentiableAt ℂ (fun z => U (w, (z, 0))) z := fun h1 h2 => hB₂ (_, _) (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
    exact (max_lt h1 h2).trans_le (min_le_right _ _))
  have V0 : V (w₀, (0, 0)) = 0 := (memB (by rw [dist_self]; exact hε₀) (by rw [norm_zero]; exact hε₀) (by rw [norm_zero]; exact hε₀)).trans h0
  -- the number `ε`, by scaling
  let F₁ : ℝ × ℂ → ℂ := fun y => y.2 * (Complex.exp ((cutIn y.2 : ℂ) * V (w₀, ((y.1 : ℂ) * y.2, 0))) - 1)
  have hF₁ : ContDiff ℝ ∞ F₁ := contDiff_snd.mul ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_cutIn.comp contDiff_snd)).mul
    (hV.comp (contDiff_const.prodMk (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).prodMk contDiff_const))))).sub contDiff_const)
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ z, ‖fderiv ℝ (fun z => F₁ (e, z)) z‖ < 1 / 2 := by
    refine eventually_small_fderiv hF₁ (R := 2) (fun p z hz => ?_) (by norm_num) fun z => ?_
    · simp only [F₁]; rw [cutIn_zero hz.le]; simp
    · have e : (fun z => F₁ (0, z)) = fun _ => 0 := funext fun z => by simp only [F₁]; rw [Complex.ofReal_zero, zero_mul, V0]; simp
      rw [e, fderiv_fun_const, Pi.zero_apply, norm_zero]; norm_num
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), e < ε₀ ∧ 2 * e < radS 4 := (gt_mem_nhds hε₀).and
    (((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually (gt_mem_nhds (by change 2 * (0 : ℝ) < radS 4; rw [mul_zero]; exact Real.exp_pos _)))
  obtain ⟨ε, ⟨hs, hε3, hε4⟩, hε'⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε : 0 < ε := hε'
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  refine ⟨ε, fun z => z * Complex.exp ((cutIn ((ε : ℂ)⁻¹ * z) : ℂ) * V (w₀, (z, 0))), hε, fun r hr hrε => ?_⟩
  -- the family
  let G : (W × ℂ) × ℂ → ℂ := fun y => y.2 * Complex.exp ((cutIn ((ε : ℂ)⁻¹ * y.2) : ℂ) * V (y.1.1, (y.2, y.1.2 * cutInv r y.2)))
  have hG : ContDiff ℝ ∞ G := contDiff_snd.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_cutIn.comp (contDiff_const.mul contDiff_snd))).mul
    (hV.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk ((contDiff_snd.comp contDiff_fst).mul ((contDiff_cutInv hr).comp contDiff_snd)))))))
  have hnε : ∀ z : ℂ, ‖(ε : ℂ)⁻¹ * z‖ = ‖z‖ / ε := fun z => by rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le, inv_mul_eq_div]
  have hGout : ∀ q z, 2 * ε ≤ ‖z‖ → G (q, z) = z := fun q z hz => by
    simp only [G]; rw [cutIn_zero (by rw [hnε, le_div_iff₀ hε]; exact hz)]; simp
  have hGin : ∀ q z, ‖z‖ ≤ ε → G (q, z) = z * Complex.exp (V (q.1, (z, q.2 * cutInv r z))) := fun q z hz => by
    simp only [G]; rw [cutIn_one (by rw [hnε, div_le_one hε]; exact hz)]; simp
  have h3 : ∀ᶠ q in 𝓝 (w₀, (0 : ℂ)), ∀ z, ‖fderiv ℝ (fun z => G (q, z) - z) z‖ < 1 / 2 := by
    refine eventually_small_fderiv (F := fun y => G y - y.2) (hG.sub contDiff_snd) (R := 2 * ε) (fun p z hz => sub_eq_zero.2 (hGout p z hz.le)) (by norm_num) fun z => ?_
    have e : (fun z => G ((w₀, 0), z) - z) = fun z => ε • (fun z => F₁ (ε, z)) (ε⁻¹ • z) := funext fun z => by
      have e1 : ε⁻¹ • z = (ε : ℂ)⁻¹ * z := by rw [Complex.real_smul, Complex.ofReal_inv]
      simp only [G, F₁]
      rw [e1, Complex.real_smul, zero_mul, ← mul_assoc, mul_inv_cancel_left₀ hεc]
      ring
    change ‖fderiv ℝ (fun z => G ((w₀, 0), z) - z) z‖ < 1 / 2
    have hd : Differentiable ℝ fun z => F₁ (ε, z) := (contDiff_slice hF₁ ε).differentiable (by simp)
    have e2 : HasFDerivAt (fun z => ε • (fun z => F₁ (ε, z)) (ε⁻¹ • z)) (fderiv ℝ (fun z => F₁ (ε, z)) (ε⁻¹ • z)) z := by
      have a1 : HasFDerivAt (fun z : ℂ => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).const_smul ε⁻¹
      have a2 := (HasFDerivAt.comp (g := fun z => F₁ (ε, z)) z (hd _).hasFDerivAt a1).const_smul ε
      refine a2.congr_fderiv ?_
      rw [ContinuousLinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, ContinuousLinearMap.comp_id]
    rw [e, e2.fderiv]
    exact hs _
  have h4 : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), dist q.1 w₀ < ε₀ ∧ ‖q.2‖ < r * ε₀ :=
    ((continuous_fst.tendsto (w₀, (0 : ℂ))).eventually (Metric.ball_mem_nhds w₀ hε₀)).and
      ((continuous_snd.norm.tendsto (w₀, (0 : ℂ))).eventually (gt_mem_nhds (by rw [norm_zero]; positivity)))
  obtain ⟨O, hOs, hO, hO0⟩ := _root_.mem_nhds_iff.1 (h3.and h4)
  have hn : ∀ q ∈ O, NearId fun z => G (q, z) := fun q hq => ⟨contDiff_slice hG q, fun z => ((hOs hq).1 z).le⟩
  have hin : ∀ q ∈ O, ∀ z, ‖z‖ ≤ r / 2 → G (q, z) = z * Complex.exp (U (q.1, (z, 0))) := fun q hq z hz => by
    rw [hGin q z (by linarith), cutInv_zero hr hz, mul_zero, memB (hOs hq).2.1 (by linarith) (by rw [norm_zero]; exact hε₀)]
  let Γ : DiscFamily (W × ℂ) O := DiscFamily.ofNearId G (fun q _ z => hG.contDiffAt) hn (fun q hq => by
      filter_upwards [(continuous_fst.tendsto (q, (0 : ℂ))).eventually (hO.mem_nhds hq), (continuous_snd.norm.tendsto (q, (0 : ℂ))).eventually
        (gt_mem_nhds (by rw [norm_zero]; exact half_pos hr : ‖((q, (0 : ℂ)) : (W × ℂ) × ℂ).2‖ < r / 2))] with y h5 h6
      have h7 : DifferentiableAt ℂ (fun z => z * Complex.exp (U (y.1.1, (z, 0)))) y.2 :=
        differentiableAt_fun_id.mul (memH (hOs h5).2.1 (by linarith)).cexp
      refine h7.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.tendsto y.2).eventually (gt_mem_nhds h6)] with z hz
      exact hin y.1 h5 z hz.le)
    (fun q _ => by simp only [G]; rw [zero_mul]) fun q _ z hz => hGout q z (hε4.le.trans hz)
  obtain ⟨Γ', hΓ'⟩ := Γ.exists_inv hO hn
  refine ⟨O, Γ, Γ', hO, hO0, fun z => (by simp only [G]; rw [zero_mul] : G ((w₀, 0), z) = _), hΓ', fun q hq z h5 h6 => ?_, hin⟩
  change G (q, z) = _
  have hz : 0 < ‖z‖ := hr.trans_le h5
  rw [hGin q z h6, cutInv_of_le hr h5, ← div_eq_mul_inv, memB (hOs hq).2.1 (by linarith)]
  rw [norm_div, div_lt_iff₀ hz]
  exact (hOs hq).2.2.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h5 hε₀.le)

end Exists

end SFT
