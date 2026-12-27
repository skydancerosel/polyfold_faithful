import SFT.Building.FilledCollarKer
import SFT.Building.FilledCoreDisc

/-!
# The mean values after the shears

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4.

The sheared section `Sh_ϑ ξ` is not differentiable in `ϑ` on one level. The coefficients `λ(p, h)` of the projection of the neck are defined on `H^{2,δ₀/2}`, with a norm which tends to `0` for `a(p) → 0`; on this space `Sh_ϑ ξ`, `ξ ∈ H^{3,δ₀}`, is `C¹` in
`(ϑ, ξ)`.

* **`contracts_lam_lip`**: if `w` is `C¹` at `0` as a map into the pairs of class `H^{2,δ₀/2}`, then `λ(p(b, x), w(x))` satisfies the contraction estimate with the derivative `0`.
* `contDiff_shear`, `contDiff_preL_shear`: `(ϑ, ξ) ↦ Sh_ϑ ξ` has this property.
* **`exists_isMean_varN`**: the mean values of the filled section in the variables `(b, (c, x))` with shears.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT

section Abstract

variable {P ι κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) {hmono : StrictMono δ}

/-- **The contraction estimate for `λ`** and a map `w` which is `C¹` in the weaker norm. -/
theorem contracts_lam_lip {G V : Type*} [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] {b₀ : G} {g : G → P} (hg : ContinuousAt g b₀) (hD : g b₀ ∈ N.D) (T : V →L[ℝ] P) (ha : ∀ x, N.a (g b₀ + T x) = 0)
    {w : V → (pairSc 3 δ h0.le hmono (Option ι)) 0} (hw : ContinuousAt w 0)
    (hw' : ContDiffAt ℝ 1 (fun x => (pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (w x))) 0) (j : κ) :
    Contracts (fun b x => N.lam (ℓ := 3) (by norm_num) δ h0.le hmono (g b + T x) 0 (w x) j) (fun _ => 0) b₀ := by
  have ha0 : N.a (g b₀) = 0 := by simpa using ha 0
  obtain ⟨K, U, hU, hKU⟩ := hw'.exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, hrU⟩ := Metric.mem_nhds_iff.1 hU
  replace hw' : ∀ x y, ‖x‖ < r₀ → ‖y‖ < r₀ → ‖(pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (w x - w y))‖ ≤ K * ‖x - y‖ := fun x y hx hy => by
    have h1 := hKU.dist_le_mul x (hrU (mem_ball_zero_iff.2 hx)) y (hrU (mem_ball_zero_iff.2 hy))
    rwa [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub] at h1
  have hK : (0 : ℝ) ≤ K := K.2
  set F : P × (pairSc 3 δ h0.le hmono (Option ι)) 0 → ℝ := fun q => N.lam (ℓ := 3) (by norm_num) δ h0.le hmono q.1 0 q.2 j with hF
  obtain ⟨L, hL⟩ := N.strict_lam (h0 := h0.le) (hmono := hmono) h0 hD ha0 (w 0) j
  have hLT : ∀ x, L (T x) = 0 := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => F (g b₀ + t • T x, w 0)) (L (T x)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (g b₀ + t • T x, w 0)) (T x, 0) 0 := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T x)).const_add (g b₀)
      have h3 : HasFDerivAt F (L.comp (ContinuousLinearMap.fst ℝ P _)) (g b₀ + (0 : ℝ) • T x, w 0) := by rw [zero_smul, add_zero]; exact hL.hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h4 : (fun t : ℝ => F (g b₀ + t • T x, w 0)) = fun _ => 0 := funext fun t => N.lam_zero h0 (by rw [← map_smul]; exact ha _) _ _
    rw [h4] at h1
    exact h1.unique (hasDerivAt_const _ _)
  let Tp : P → ScOperator (pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)) (ScBanach.const ℝ) := N.lamOp (ℓ := 2) le_rfl (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) j
  have hop : ∀ p ∈ N.D, ∀ x y, |F (p, x) - F (p, y)| ≤ ‖Tp p 0‖ * ‖(pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (x - y))‖ := fun p hp x y => by
    have e1 : F (p, x) - F (p, y) = F (p, x - y) := by simp only [hF, map_sub, Pi.sub_apply]
    have e2 : F (p, x - y) = (show ℝ from Tp p 1 (preL (h0 := h0.le) (hmono := hmono) h0 (x - y))) := (N.lam_pre h0 j hp _).trans (N.lamOp_apply le_rfl j p 1 _).symm
    have e3 : (show ℝ from Tp p 1 (preL (h0 := h0.le) (hmono := hmono) h0 (x - y))) = (show ℝ from Tp p 0 ((pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (x - y)))) := (Tp p).incl_comm 0 _
    rw [e1, e2, e3]
    exact ContinuousLinearMap.le_opNorm (Tp p 0) _
  intro ε hε
  have hT : 0 < ‖T‖ + 1 := by positivity
  have h1 := hL.isLittleO.def (show 0 < ε / 2 / (‖T‖ + 1) by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨O, hO, h1⟩ := (Filter.eventually_prod_self_iff'.1 h1)
  obtain ⟨O₁, hO₁, O₂, hO₂, hO'⟩ := mem_nhds_prod_iff.1 hO
  have h2 : ∀ᶠ p in 𝓝 (g b₀), p ∈ O₁ ∧ p ∈ N.D ∧ ‖Tp p 0‖ < ε / 2 / (K + 1) :=
    (show ∀ᶠ p in 𝓝 (g b₀), p ∈ O₁ from hO₁).and ((show ∀ᶠ p in 𝓝 (g b₀), p ∈ N.D from N.isOpen_D.mem_nhds hD).and ((N.tendsto_norm_lamOp (ℓ := 2) (h0 := (preWt_pos h0).le) (hmono := preWt_mono h0 hmono) le_rfl (preWt_pos h0) j hD ha0 0).eventually (gt_mem_nhds (by positivity))))
  have h3 : Tendsto (fun q : G × V => g q.1 + T q.2) (𝓝 (b₀, 0)) (𝓝 (g b₀)) := by
    have h4 : ContinuousAt (fun q : G × V => g q.1 + T q.2) (b₀, 0) := (hg.comp (f := fun q : G × V => q.1) continuousAt_fst).add (T.continuous.continuousAt.comp continuousAt_snd)
    simpa [ContinuousAt] using h4
  have h5 := h3.eventually h2
  rw [nhds_prod_eq, eventually_prod_iff] at h5
  obtain ⟨pa, hpa, pb, hpb, h5⟩ := h5
  obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff.1 (hpb.and (show ∀ᶠ x in 𝓝 (0 : V), w x ∈ O₂ from hw hO₂))
  refine ⟨min r r₀, lt_min hr hr₀, hpa.mono fun b hb x x' hx hx' => ?_⟩
  have hx1 : dist x 0 < r := by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _)
  have hx1' : dist x' 0 < r := by rw [dist_zero_right]; exact hx'.trans_le (min_le_left _ _)
  obtain ⟨p1, p2, p3⟩ := h5 hb (h6 hx1).1
  obtain ⟨p1', -, -⟩ := h5 hb (h6 hx1').1
  have hx2 := (h6 hx1').2
  change g b + T x ∈ O₁ at p1
  change g b + T x' ∈ O₁ at p1'
  set p := g b + T x with hp
  have a1 : |F (p, w x) - F (p, w x')| ≤ ε / 2 * ‖x - x'‖ := by
    refine (hop p p2 _ _).trans ?_
    calc ‖Tp p 0‖ * _ ≤ ε / 2 / (K + 1) * (K * ‖x - x'‖) := mul_le_mul p3.le (hw' x x' (hx.trans_le (min_le_right _ _)) (hx'.trans_le (min_le_right _ _))) (norm_nonneg _) (by positivity)
      _ ≤ ε / 2 / (K + 1) * ((K + 1) * ‖x - x'‖) := by gcongr; linarith
      _ = ε / 2 * ‖x - x'‖ := by field_simp
  have a2 : |F (p, w x') - F (g b + T x', w x')| ≤ ε / 2 * ‖x - x'‖ := by
    have e1 := h1 (p, w x') (hO' ⟨p1, hx2⟩) (g b + T x', w x') (hO' ⟨p1', hx2⟩)
    have e2 : ((p, w x') : P × (pairSc 3 δ h0.le hmono (Option ι)) 0) - (g b + T x', w x') = (T (x - x'), 0) := by
      rw [Prod.mk_sub_mk, sub_self, hp, add_sub_add_left_eq_sub, map_sub]
    rw [e2] at e1
    have e3 : (L.comp (ContinuousLinearMap.fst ℝ P ((pairSc 3 δ h0.le hmono (Option ι)) 0))) (T (x - x'), 0) = 0 := hLT _
    rw [e3, sub_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at e1
    refine e1.trans ?_
    calc ε / 2 / (‖T‖ + 1) * ‖T (x - x')‖ ≤ ε / 2 / (‖T‖ + 1) * ((‖T‖ + 1) * ‖x - x'‖) := by
          gcongr
          exact (T.le_opNorm _).trans (by gcongr; linarith)
      _ = ε / 2 * ‖x - x'‖ := by field_simp
  rw [zero_apply, sub_zero, Real.norm_eq_abs]
  change |F (p, w x) - F (g b + T x', w x')| ≤ _
  calc _ = |(F (p, w x) - F (p, w x')) + (F (p, w x') - F (g b + T x', w x'))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add a1 a2).trans (by linarith))

/-- The shear on `H^{3,δ₀}` is the one on `H^{2,δ₀/2}`, one level higher. -/
lemma preL_shear {χ : ℝ → ℝ} (hχ : IsShearProfile χ) (θ : ℝ) (x : (pairSc 3 δ h0.le hmono (Option ι)) 0) : preL (h0 := h0.le) (hmono := hmono) h0 (pairShear 3 δ h0.le hmono (Option ι) χ θ 0 x) =
    pairShear 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι) χ θ 1 (preL (h0 := h0.le) (hmono := hmono) h0 x) := by
  obtain ⟨u, v, rfl⟩ := exists_pr 0 x
  exact (pairShear_pr (ℓ := 3) (δ := δ) (h0 := h0.le) (hmono := hmono) (m := 0) hχ θ u v).trans (pairShear_pr (ℓ := 2) (δ := preWt δ) (h0 := (preWt_pos h0).le) (hmono := preWt_mono h0 hmono) (m := 1) hχ θ u v).symm

/-- **The shears are `C¹` with loss of one level.** -/
theorem contDiff_shear {ι : Type} [Fintype ι] {ℓ : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {χ : ℝ → ℝ} (hχ : IsShearProfile χ) :
    ContDiff ℝ 1 fun q : ℝ × (pairSc ℓ d h0 hmono ι) 1 => (pairSc ℓ d h0 hmono ι).incl 0 (pairShear ℓ d h0 hmono ι χ q.1 1 q.2) := by
  have h1 := IsSck.contDiffOn_base (k := 1) (isScDomain_of_isOpen isOpen_univ) ((isScSmooth_pairShear ι (ℓ := ℓ) (δ := d) (h0 := h0) (hmono := hmono) hχ) 1)
  have h2 : ContDiff ℝ 1 (GWMemoir.Neck.famMap (pairShear ℓ d h0 hmono ι χ) ∘ ((ScBanach.const ℝ).prod (pairSc ℓ d h0 hmono ι)).toBase 1) := contDiffOn_univ.1 (h1.mono fun x _ => mem_univ _)
  have h3 : (fun q : ℝ × (pairSc ℓ d h0 hmono ι) 1 => (pairSc ℓ d h0 hmono ι).incl 0 (pairShear ℓ d h0 hmono ι χ q.1 1 q.2)) = GWMemoir.Neck.famMap (pairShear ℓ d h0 hmono ι χ) ∘ ((ScBanach.const ℝ).prod (pairSc ℓ d h0 hmono ι)).toBase 1 :=
    funext fun q => (pairShear ℓ d h0 hmono ι χ q.1).incl_comm 0 q.2
  rw [h3]; exact h2

/-- The sheared pairs satisfy the hypothesis of `contracts_lam_lip`. -/
theorem contDiff_preL_shear {χ : ℝ → ℝ} (hχ : IsShearProfile χ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → ℝ} {ζ : V → (pairSc 3 δ h0.le hmono (Option ι)) 0} (hθ : ContDiff ℝ 1 θ) (hζ : ContDiff ℝ 1 ζ) :
    ContDiff ℝ 1 fun x => (pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (pairShear 3 δ h0.le hmono (Option ι) χ (θ x) 0 (ζ x))) := by
  have h1 := (contDiff_shear (ι := Option ι) (ℓ := 2) (d := preWt δ) (h0 := (preWt_pos h0).le) (hmono := preWt_mono h0 hmono) hχ).comp (hθ.prodMk ((preL (h0 := h0.le) (hmono := hmono) (ι := Option ι) h0).contDiff.comp hζ))
  have h2 := funext fun x : V => congrArg ((pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0) (preL_shear h0 hχ (θ x) (ζ x))
  rw [h2]; exact h1

/-- The map `x ↦ c₀ + (Sh_{θ(x)} ζ(x) - c₁)` is continuous, and `C¹` in the weaker norm. -/
theorem continuous_contDiff_shear {χ : ℝ → ℝ} (hχ : IsShearProfile χ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → ℝ} {ζ : V → (pairSc 3 δ h0.le hmono (Option ι)) 0} (hθ : ContDiff ℝ 1 θ) (hζ : ContDiff ℝ 1 ζ) (c₀ c₁ : (pairSc 3 δ h0.le hmono (Option ι)) 0) :
    (Continuous fun x => c₀ + (pairShear 3 δ h0.le hmono (Option ι) χ (θ x) 0 (ζ x) - c₁)) ∧
      ContDiff ℝ 1 fun x => (pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (c₀ + (pairShear 3 δ h0.le hmono (Option ι) χ (θ x) 0 (ζ x) - c₁))) := by
  constructor
  · have h1 := (isScFam_pairShear (Option ι) (ℓ := 3) (δ := δ) (h0 := h0.le) (hmono := hmono) hχ 0).famC 0
    exact continuous_const.add ((h1.comp_continuous (hθ.continuous.prodMk hζ.continuous) fun x => ⟨mem_univ _, mem_univ _⟩).sub continuous_const)
  · simp only [map_add, map_sub]
    exact contDiff_const.add ((contDiff_preL_shear h0 hχ hθ hζ).sub contDiff_const)

/-- The contraction estimate depends only on the map near `(b₀, 0)`. -/
lemma contracts_congr_near {G V W : Type} [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {b₀ : G} {f f' : G → V → W} {T : G → V →L[ℝ] W} (hf : Contracts f T b₀) (e : ∀ᶠ q in 𝓝 (b₀, (0 : V)), f' q.1 q.2 = f q.1 q.2) : Contracts f' T b₀ := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_ball_of_eventually e
  intro ε hε
  obtain ⟨r, hr, h2⟩ := hf ε hε
  refine ⟨min r r₁, lt_min hr hr₁, ?_⟩
  filter_upwards [h1, h2] with b h3 h4 k k' hk hk'
  have e1 := h3 k (hk.trans_le (min_le_right _ _))
  have e2 := h3 k' (hk'.trans_le (min_le_right _ _))
  rw [e1, e2]
  exact h4 k k' (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))

/-- Near a parameter with `a(p₀) = 0` the neck is as long as we want. -/
lemma eventually_long_neck {p₀ : P} (hD : p₀ ∈ N.D) (ha0 : N.a p₀ = 0) (S : ℝ) : ∀ᶠ p in 𝓝 p₀, p ∈ N.D ∧ (N.a p ≠ 0 → S < glLength (N.a p) / 2) := by
  have h1 : Tendsto (fun a : ℂ => glLength a) (𝓝[≠] 0) atTop :=
    tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))))
  have h2 : Tendsto N.a (𝓝 p₀) (𝓝 0) := ha0 ▸ (N.smooth_a.continuousOn.continuousAt (N.isOpen_D.mem_nhds hD)).tendsto
  filter_upwards [N.isOpen_D.mem_nhds hD, h2.eventually (eventually_nhdsWithin_iff.1 (h1.eventually_gt_atTop (2 * S)))] with p h3 h4
  exact ⟨h3, fun h5 => by linarith [h4 h5]⟩

/-- **The coefficients of the mean values**, for a reading `y b x` which near the ends is `w x`, where `w` is `C¹` in the weaker norm. -/
theorem contracts_lam_near {G V : Type} [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] {b₀ : G} {g : G → P} (hg : ContinuousAt g b₀) (hD : g b₀ ∈ N.D) (T : V →L[ℝ] P) (ha : ∀ x, N.a (g b₀ + T x) = 0)
    {w : V → (pairSc 3 δ h0.le hmono (Option ι)) 0} (hw : ContinuousAt w 0)
    (hw' : ContDiffAt ℝ 1 (fun x => (pairSc 2 (preWt δ) (preWt_pos h0).le (preWt_mono h0 hmono) (Option ι)).incl 0 (preL (h0 := h0.le) (hmono := hmono) h0 (w x))) 0)
    {y : G → V → (pairSc 3 δ h0.le hmono (Option ι)) 0} {S : ℝ} (hS : 0 ≤ S) (hy : ∀ b x, NearAt S (y b x) (w x)) :
    Contracts (fun b x => (N.lam (ℓ := 3) (by norm_num) δ h0.le hmono (g b + T x) 0 (y b x) : κ → ℝ)) (fun _ => 0) b₀ ∧ Tendsto (fun b => (N.lam (ℓ := 3) (by norm_num) δ h0.le hmono (g b + T 0) 0 (y b 0) : κ → ℝ)) (𝓝 b₀) (𝓝 0) := by
  have ha0 : N.a (g b₀) = 0 := by simpa using ha 0
  have h3 : Tendsto (fun q : G × V => g q.1 + T q.2) (𝓝 (b₀, 0)) (𝓝 (g b₀)) := by
    have h4 : ContinuousAt (fun q : G × V => g q.1 + T q.2) (b₀, 0) := (hg.comp (f := fun q : G × V => q.1) continuousAt_fst).add (T.continuous.continuousAt.comp continuousAt_snd)
    simpa [ContinuousAt] using h4
  have h1 := h3.eventually (eventually_long_neck N hD ha0 S)
  refine ⟨contracts_pi fun k => contracts_congr_near (contracts_lam_lip N h0 hg hD T ha hw hw' k) ?_, tendsto_pi_nhds.2 fun k => ?_⟩
  · filter_upwards [h1] with q h2
    exact NearAt.lam_eq N h0 hS h2.1 h2.2 (hy q.1 q.2) k
  · have h5 := tendsto_lam N (hmono := hmono) h0 hg hD ha0 (w 0) k
    refine h5.congr' ?_
    filter_upwards [hg.eventually (eventually_long_neck N hD ha0 S)] with b h2
    have h6 : g b + T 0 = g b := by rw [map_zero, add_zero]
    rw [h6]
    exact (NearAt.lam_eq N h0 hS h2.1 h2.2 (hy b 0) k).symm

end Abstract

section Means

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)
  {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j))
  {χ : Pr X.B → ℝ → ℝ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

include C in
/-- The point `secX` of the variables with shears is the projection of `ptN`. -/
lemma secX_varN (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : secX 𝒜 h Φ m (varN M χ x₀ m b x) = kerIncl X 𝒜 h 0 (Φ 0 (ptN M χ x₀ m b x)) :=
  (kerIncl_srcB C hΦ m (kPV b) (varN M χ x₀ m b x)).symm

/-- The projection keeps the parameters. -/
lemma kMap_par (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) (m : ℕ) (x : NPar X.B × secM 𝒜 h m) : (kMap 𝒜 h Φ m x).1 = x.1 := by
  have h1 : (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m x)) = kerIncl X 𝒜 h 0 (Φ 0 ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m x))) :=
    ((kerIncl X 𝒜 h).toBase_comm m _).trans (congrArg _ (Φ.toBase_comm m _))
  have h2 : ∀ y : NPar X.B × secM 𝒜 h m, SecSp.par ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m y)) = y.1 := fun y => (congrArg Prod.fst (ScBanach.prod_toBase _ _ m _)).trans (ScBanach.const_toBase _ m _)
  rw [← h2, h1, hp, h2]

include hχ in
/-- **The reading of the sheared variables near an interface pair**: `rd(cen) + (Sh_ϑ(ρ(x + x₀)) - ρ x₀)`, for every `x₀`. -/
theorem nearAt_rdW_iface (hM : ∀ j, Matched C j (𝒯 j)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (z : IfacePair X.B) (m : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m), NearAt S (rdW C (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x)))
      (rdW C (.inl z) (SecSp.cen 𝒜 h X.v₀) + (Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2 0
        ((pS X (.inl z)).toBase m (rhoN M (.inl z) m (x.2 + x₀ m))) - (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m)))) := by
  obtain ⟨S₂, h2⟩ := rd_add_iface C z (hM (.inl z)) (M (.inl z))
  have h3 : ∀ b, ∃ S : ℝ, ∀ y : ℝ × ℝ, S ≤ y.1 → ∀ w : (mapBundle 𝒜 h).nodVal, (mapBundle 𝒜 h).nodField w (polP X (.inl z) b y) = 0 := fun b =>
    exists_polP_mem (.inl z) b (nodField_zero_near (by cases b; exacts [(iface_punct z).1, (iface_punct z).2]))
  choose S₃ h3 using h3
  obtain ⟨S, hS2, hS4, hS5, hS3⟩ : ∃ S, S₂ ≤ S ∧ C.T.s₁ ≤ S ∧ 2 ≤ S ∧ ∀ b, S₃ b ≤ S := ⟨max (max S₂ C.T.s₁) (max 2 (max (S₃ false) (S₃ true))), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), fun b => by cases b; exacts [(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))]⟩
  refine ⟨S, zero_le_two.trans hS5, fun b x => ?_⟩
  have a1 := rd_iface_congr C z (hp (ptN M χ x₀ m b x)) hS4 fun b' p hp => hv _ _ b' p (hS5.trans hp)
  have a2 := h2 S hS2 (SecSp.cen 𝒜 h X.v₀) (ptN M χ x₀ m b x) ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2))
    fun b' p hp => by rw [val_ptN, h3 b' p ((hS3 b').trans hp), SecSp.val_cen]; rfl
  have a3 : (M (.inl z)).ρ 0 ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2)) = Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2 0
        ((pS X (.inl z)).toBase m (rhoN M (.inl z) m (x.2 + x₀ m))) - (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m)) := by
    refine ((M (.inl z)).ρ.toBase_comm m _).symm.trans ((congrArg _ (ρ_shF M hχ x₀ (.inl z) m x.1 x.2)).trans ((map_sub _ _ _).trans (congrArg (· - (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m))) ?_)))
    exact ((Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2).toBase_comm m _).trans (congrArg _ (congrArg _ (map_add _ _ _).symm))
  rw [secX_varN C M x₀ hΦ]
  exact a1.2.trans' (a2.trans' (NearAt.of_eq (congrArg (fun q : (pS X (.inl z)) 0 => rdW C (.inl z) (SecSp.cen 𝒜 h X.v₀) + q) a3)))

/-- The reading at a node of the values at the nodes is smooth. -/
lemma contDiff_nodRd_pair (e : FloorNode X.B) : ContDiff ℝ 1 fun w : (mapBundle 𝒜 h).nodVal => unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e w).2 := by
  have h1 := IsSck.contDiffOn_base (k := 1) (isScDomain_of_isOpen isOpen_univ) (isScSmooth_nodRd (h := h) C e 1)
  have h2 : ContDiff ℝ 1 (nodRd (h := h) C e) := by
    have h3 : (nodRd (h := h) C e) = nodRd C e ∘ (ScBanach.const (mapBundle 𝒜 h).nodVal).toBase 1 := funext fun w => (congrArg _ (ScBanach.const_toBase _ 1 w)).symm
    rw [h3]; exact contDiffOn_univ.1 (h1.mono fun x _ => mem_univ _)
  exact ((unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0).contDiff).comp (contDiff_snd.comp h2)

include hχ in
/-- The reading of the sheared variables is continuous, and `C¹` in the weaker norm. -/
lemma continuous_contDiff_pair (z : IfacePair X.B) (m : ℕ) :
    (Continuous fun x : CV X 𝒜 h × secF 𝒜 h m => (rdW C (.inl z) (SecSp.cen 𝒜 h X.v₀) + (Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2 0
        ((pS X (.inl z)).toBase m (rhoN M (.inl z) m (x.2 + x₀ m))) - (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m))) : (pS X (.inl z)) 0)) ∧
    ContDiff ℝ 1 fun x : CV X 𝒜 h × secF 𝒜 h m => (pairSc 2 (preWt (wtP X (.inl z))) (preWt_pos (wtP_pos X (.inl z))).le (preWt_mono (wtP_pos X (.inl z)) (wtP_mono X (.inl z))) (Option (Fin (finrank ℝ E)))).incl 0 (preL (h0 := (wtP_pos X (.inl z)).le) (hmono := wtP_mono X (.inl z)) (wtP_pos X (.inl z)) (rdW C (.inl z) (SecSp.cen 𝒜 h X.v₀) + (Fredholm.pairShear 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E))) (χ (.inl z)) (x.1.1 z).2 0
        ((pS X (.inl z)).toBase m (rhoN M (.inl z) m (x.2 + x₀ m))) - (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m))) : (pS X (.inl z)) 0)) := by
  let θ : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj z).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  let ζ₁ : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] (pS X (.inl z)) 0 := ((pS X (.inl z)).toBase m).comp ((rhoN M (.inl z) m).comp (ContinuousLinearMap.snd ℝ _ _))
  have hζ : ∀ x : CV X 𝒜 h × secF 𝒜 h m, (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x.2 + x₀ m)) = ζ₁ x + (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x₀ m)) := fun x => (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
  have hζ1 : ContDiff ℝ 1 fun x : CV X 𝒜 h × secF 𝒜 h m => (pS X (.inl z)).toBase m (rhoN M (.inl z) m (x.2 + x₀ m)) := by
    rw [funext hζ]; exact ζ₁.contDiff.add contDiff_const
  exact continuous_contDiff_shear (wtP_pos X (.inl z)) (hmono := wtP_mono X (.inl z)) (hχ (.inl z)).prof θ.contDiff hζ1 _ _

set_option maxHeartbeats 800000 in
include hχ in
/-- **The mean values in the variables with shears.** For every point `p₀` of the surface there are smooth functions `B_k` and coefficients `Λ_k(b, x)`, which satisfy the contraction estimate with the derivative `0`, such that `∑ Λ_k B_k` are the mean values which
the filled section uses near `p₀`, in the variables `(b, (c, x))`. -/
theorem exists_isMean_varN (hM : ∀ j, Matched C j (𝒯 j)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (m : ℕ) (p₀ : X.Srf.S) :
    ∃ (κ : Type) (_ : Fintype κ) (Λ : ↥(pvQ X) → CV X 𝒜 h × secF 𝒜 h m → κ → ℝ) (B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)),
      (∀ k, ContDiff ℝ ∞ (B k)) ∧ Contracts Λ (fun _ => 0) (pv₀ X) ∧ Tendsto (fun b => Λ b 0) (𝓝 (pv₀ X)) (𝓝 0) ∧ ∀ b x, IsMean C Φ m p₀ B (kPV b) (varN M χ x₀ m b x) (Λ b x) := by
  by_cases hpr : ∃ q : Pr X.B × Bool, pairPt q = p₀
  swap
  · exact ⟨Empty, inferInstance, fun _ _ => 0, fun k => k.elim, fun k => k.elim, fun ε hε => ⟨1, one_pos, Eventually.of_forall fun _ x x' _ _ => by simp; positivity⟩, tendsto_const_nhds, fun b x j c e => (hpr ⟨_, e⟩).elim⟩
  obtain ⟨⟨j, c⟩, rfl⟩ := hpr
  suffices hs : ∃ (κ : Type) (_ : Fintype κ) (Λ : ↥(pvQ X) → CV X 𝒜 h × secF 𝒜 h m → κ → ℝ) (B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)),
      (∀ k, ContDiff ℝ ∞ (B k)) ∧ Contracts Λ (fun _ => 0) (pv₀ X) ∧ Tendsto (fun b => Λ b 0) (𝓝 (pv₀ X)) (𝓝 0) ∧
      ∀ b x t, avE C (kPV b).1.1 (kPV b).1.2 j c (C.T.rd j (secX 𝒜 h Φ m (varN M χ x₀ m b x))) t = ∑ k, Λ b x k • B k (((kPV b).1, (kMap 𝒜 h Φ m ((varN M χ x₀ m b x).1.1, (varN M χ x₀ m b x).2)).1), t) by
    obtain ⟨κ, hκ, Λ, B, hB, hc, h0, hav⟩ := hs
    refine ⟨κ, hκ, Λ, B, hB, hc, h0, fun b x j' c' e t => ?_⟩
    have e' : (j', c') = (j, c) := pairPt_injective X.hB e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e'
    exact hav b x t
  rcases j with z | e
  · let N := shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)
    let g : ↥(pvQ X) → PPar := fun b => ((b.1.1 (ifaceIdx X.hB z), (ZSp.par X.v₀).1 z + ((b.1.2.1 z).1, ((b.1.2.1 z).2, (0, 0)))), 0)
    let T : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] PPar :=
      ((ContinuousLinearMap.inr ℝ ℝ Par4).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ))).comp ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp ((ContinuousLinearMap.proj z).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))))).prod 0
    have hg : Continuous g := by fun_prop
    have hT : ∀ b x, g b + T x = ((b.1.1 (ifaceIdx X.hB z), (ZSp.par X.v₀).1 z + (nB b x.1).1 z), 0) := fun b x => by
      refine Prod.ext (Prod.ext (add_zero _) ?_) (add_zero _)
      refine (add_assoc _ _ _).trans (congrArg ((ZSp.par X.v₀).1 z + ·) ?_)
      exact Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))
    have ha : ∀ x, N.a (g (pv₀ X) + T x) = 0 := fun x => by rw [hT]; exact coreGl_zero _ _
    have hD : g (pv₀ X) ∈ N.D := by
      refine ⟨⟨zero_mem_rhoDomain (kOrb C.Λ (toRN (finrank ℝ E)) z).T_pos _, ?_⟩, ?_⟩
      · change ‖coreGl _ (0, _)‖ < 1 / 4
        rw [coreGl_zero, norm_zero]; norm_num
      · change |(0 : ℝ)| < _
        rw [abs_zero]; exact (kB C.Λ (toRN (finrank ℝ E)) z).η_pos
    let φ : (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → PPar := fun q => ((q.1.1.1 (ifaceIdx X.hB z), (ZSp.par X.v₀).1 z + q.1.2.1 z), 0)
    have hφ : ContDiff ℝ ∞ φ := by fun_prop
    obtain ⟨S, hS, hn⟩ := nearAt_rdW_iface C M hχ x₀ hM hΦ hp hv z m
    obtain ⟨hw, hw'⟩ := continuous_contDiff_pair C M hχ x₀ z m
    obtain ⟨r1, r2⟩ := contracts_lam_near N (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos hg.continuousAt hD T ha hw.continuousAt hw'.contDiffAt hS hn
    refine ⟨Fin 2, inferInstance, _, fun k q => ofCrd fun i => cond c (N.Xy.B i k (φ q, -q.2)) (N.Xx.B i k (φ q, q.2)), fun k => ?_, r1, r2, fun b x t => ?_⟩
    · refine contDiff_ofCrd fun i => ?_
      cases c
      · exact (N.Xx.smooth i k).comp (hφ.prodMk contDiff_snd)
      · exact (N.Xy.smooth i k).comp (hφ.prodMk contDiff_snd.neg)
    · have e1 : (((kPV b).1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x))).1), 0) = g b + T x := by
        rw [hT, C.T.rd_par, par_secX, kMap_par hp]; rfl
      have e2 : ∀ q, q = (((kPV b).1, (kMap 𝒜 h Φ m ((varN M χ x₀ m b x).1.1, (varN M χ x₀ m b x).2)).1), t) → φ q = g b + T x := fun q hq => by
        subst hq; rw [hT, kMap_par hp]; rfl
      have e0 : avE C (kPV b).1.1 (kPV b).1.2 (.inl z) c (C.T.rd (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x))) t = ofCrd fun i => ∑ k, N.lam (ℓ := 3) (by norm_num) _ (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos.le (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono
          (((kPV b).1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x))).1), 0) 0 (rdW C (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x))) k *
          cond c (N.Xy.B i k ((((kPV b).1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x))).1), 0), -t)) (N.Xx.B i k ((((kPV b).1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m (varN M χ x₀ m b x))).1), 0), t)) := by rfl
      rw [e0, ← sum_smul_ofCrd]
      refine congrArg ofCrd (funext fun i => Finset.sum_congr rfl fun k _ => ?_)
      beta_reduce
      rw [e1, e2 _ rfl]
  · let g : ↥(pvQ X) → ℂ := fun b => b.1.2.2 e
    have hg : Continuous g := by fun_prop
    have hD : g (pv₀ X) ∈ (ndNeck (finrank ℝ E)).D := Metric.mem_ball_self (by norm_num)
    obtain ⟨S, hS, hn⟩ := rd_ptN_node C M hχ x₀ hM hv e
    let L₁ : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] (pS X (.inr e)) 0 := ((pS X (.inr e)).toBase m).comp ((rhoN M (.inr e) m).comp (ContinuousLinearMap.snd ℝ _ _))
    have hw : ContDiff ℝ 1 fun x : CV X 𝒜 h × secF 𝒜 h m => (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e x.1.2.2.2).2 + (pS X (.inr e)).toBase m (rhoN M (.inr e) m x.2) : (pS X (.inr e)) 0) :=
      ((contDiff_nodRd_pair C e).comp (contDiff_fst.snd.snd.snd)).add L₁.contDiff
    obtain ⟨r1, r2⟩ := contracts_lam_near (ndNeck (finrank ℝ E)) (wtP_pos X (.inr e)) (hmono := wtP_mono X (.inr e)) hg.continuousAt hD (0 : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] ℂ) (fun _ => add_zero _) hw.continuous.continuousAt
      ((((pairSc 2 (preWt (wtP X (.inr e))) (preWt_pos (wtP_pos X (.inr e))).le (preWt_mono (wtP_pos X (.inr e)) (wtP_mono X (.inr e))) (Option (Fin (finrank ℝ E)))).incl 0).contDiff.comp ((preL (h0 := (wtP_pos X (.inr e)).le) (hmono := wtP_mono X (.inr e)) (wtP_pos X (.inr e))).contDiff.comp hw)).contDiffAt)
      (y := fun b x => rdW C (.inr e) (secX 𝒜 h Φ m (varN M χ x₀ m b x))) hS (fun b x => by rw [secX_varN C M x₀ hΦ]; exact (hn S le_rfl m b x).2)
    refine ⟨Option (Fin (finrank ℝ E)), inferInstance, _, fun k _ => ofCrd (Pi.single k 1), fun k => contDiff_const, r1, r2, fun b x t => ?_⟩
    rw [← sum_smul_ofCrd]
    refine congrArg ofCrd (funext fun i => ?_)
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, mul_zero]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]
    have h1 : g b + (0 : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] ℂ) x = (kPV b).1.2 e := add_zero _
    rw [h1]
    rfl

end Means

end SFT.Filler
