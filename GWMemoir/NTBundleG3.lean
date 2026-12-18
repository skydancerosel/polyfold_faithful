import GWMemoir.NTBundleG2Neck
import GWMemoir.NTBundleG2Mob
import GWMemoir.Torus4NodeFillZerosChart

/-!
# The glued map of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` on three regions of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50),
§3.1 (Definition 3.9, p. 70), (4.18) (p. 116), for Theorem 1.12 with genus `0`, three marked
points and `Q = ℙ¹ = S²`, local addition `p1NLoc`.

Let `W = exp_{u₀}(η) = p1NPre p1NLoc η`, `R = R(a)`, `χ = σ₋₁` the holomorphic chart at `e₂`,
`φ` the chart of `S²` at `e₂` (`‖φ‖ = 2 |χ|`), and `H = nodeSec_G β a (φ ∘ W)` the convex
combination of Theorem 2.49.  The glued map `⊕_a W = p1NGl β a W` is, near a point `y`:

* `W ∘ inl` where `y = -e₂` or `‖φ(y)‖ > 2 e^{-πR}` (`g3_gl_far_ev`);
* `W ∘ inr ∘ m_c`, `m_c(y) = χ⁻¹(c / χ(y))` the Möbius map of `S²` (`g3Inv`, a holomorphic
  diffeomorphism, `c = c(a)`), where `‖φ(y)‖ < 2 e^{-2π(R/2 + 2)}` (`g3_gl_ghost_ev`);
* `φ⁻¹ ∘ H` where `‖φ(y)‖ < 1` (`g3_gl_mid_ev`).

On the third region `∂̄(⊕_a W)(y) = 0` iff `H` is `J₀`-holomorphic at `y` (`g3_dbar_mid_iff`),
iff `g = H ∘ χ⁻¹` is at `χ(y)` (`g3_holo_chart_iff`), iff the reading
`F(s, t) = g(e^{-2π(s + 1 + it)})` satisfies `∂_s F + J₀ ∂_t F = 0` (`g3_cyl_iff`).

`P1NGlReg η` collects the regularity of `η` used: `W ∘ inl` differentiable, the reading
`ζ = Γ η` of `η` near the node smooth, `η` smooth on the ghost sphere; it holds at `η = 0`
(`p1NGlReg_zero`).  Under it `g` is smooth on `0 < |w| < 1/2` (`g3_contDiffAt_g`) and the glued
map is differentiable at every point (`g3_gl_mdifferentiableAt`).

## Main results

* **`g3_dbar_gl_of_pieces`**: for `R ≥ 6`, if `∂̄ W = 0` on the main sphere where
  `‖φ‖ > 2 e^{-6π}` (and at `-e₂`), on the ghost sphere likewise, and the reading `F` satisfies
  `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × (0, 1)`, then `∂̄(⊕_a W) = 0` on `S²`;
* **`g3_pieces_of_dbar_gl`**: if `∂̄(⊕_a W) = 0`, then `∂̄ W = 0` on both spheres
  where `‖φ‖ > 2 e^{-πR}` (and at `-e₂`), and `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × ℝ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Locality of `∂̄`, and the Möbius map `z ↦ c / z` -/

/-- `∂̄` at `y` depends only on the map near `y`. -/
lemma g3_dbar_congr {h₁ h₂ : S2 → S2} {y : S2} (h : h₁ =ᶠ[𝓝 y] h₂) :
    sphere3.dbar jStd h₁ y = sphere3.dbar jStd h₂ y := by
  have e1 : h₁ y = h₂ y := h.self_of_nhds
  set A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h₁ y with hA
  set B : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h₂ y with hB
  have e2 : A = B := h.mfderiv_eq
  refine ContinuousLinearMap.ext fun v => ?_
  change (1 / 2 : ℝ) • (A v + jStdMap (h₁ y) (A (jStdMap y v))) =
    (1 / 2 : ℝ) • (B v + jStdMap (h₂ y) (B (jStdMap y v)))
  rw [e2, e1]

variable {c : ℂ}

/-- **The Möbius map `m_c : y ↦ χ⁻¹(c / χ(y))`** of `S²` (`e₂ ↦ -e₂`, `-e₂ ↦ e₂`), a
holomorphic diffeomorphism for `c ≠ 0`. -/
def g3Inv (hc : c ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p := 0) (q := c) (r := 1) (t := 0) one_ne_zero (nodeSaMfd_det_inv hc)

lemma g3Inv_holo (hc : c ≠ 0) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g3Inv hc) y).comp (jStdMap y) =
      (jStdMap (g3Inv hc y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g3Inv hc) y) :=
  (nodeSaMfd_mob_smooth one_ne_zero (nodeSaMfd_det_inv hc) y).2

lemma g3Inv_of (hc : c ≠ 0) {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    g3Inv hc y = nodeU_chart.symm (c / nodeU_chart y) := by
  change nodeSaMfd_mob 0 c 1 0 y = _
  rw [nodeSaMfd_mob_of hy (by simpa using h0)]
  congr 1
  simp [nodeSaMfd_F]

lemma g3Inv_pt2 (hc : c ≠ 0) : g3Inv hc (pt 2) = -pt 2 := by
  change nodeSaMfd_mob 0 c 1 0 (pt 2) = _
  exact nodeSaMfd_mob_pole (pt_ne_neg 2) (by rw [holChart_neg_pt2]; simp)

/-- The differential of a diffeomorphism of `S²` is onto. -/
lemma g3_mfderiv_surj (M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (z : S2) (v : E2) :
    ∃ u, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm z) u = v := by
  have hM : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm z) :=
    M.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hMs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M.symm z :=
    M.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp z hM hMs
  have e : (M ∘ M.symm : S2 → S2) = id := funext fun z => M.apply_symm_apply z
  rw [e, mfderiv_id] at h
  exact ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M.symm z v,
    (congrArg (fun T : E2 →L[ℝ] E2 => T v) h).symm⟩

/-! ## 2. The three regions -/

lemma g3_norm_chi {y : S2} (hy : y ≠ -pt 2) : ‖nodeU_chart y‖ = ‖φp y‖ / 2 := by
  rw [p1ng_norm_phi hy]; ring

lemma g3_norm_phi_symm (w : ℂ) : ‖φp (nodeU_chart.symm w)‖ = 2 * ‖w‖ := by
  rw [p1ng_norm_phi (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

/-- The far region `y = -e₂ ∨ ‖φ(y)‖ > r` is open. -/
lemma g3_isOpen_far (r : ℝ) : IsOpen {y : S2 | y = -pt 2 ∨ r < ‖φp y‖} := by
  have h := (p1ng_isClosed_disc r).isOpen_compl
  convert h using 1
  ext y
  simp only [mem_ofPred_eq, mem_compl_iff, not_and_or, not_not, not_le]

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **Near the far region the glued map is `W ∘ inl`.** -/
lemma g3_gl_far_ev (a : ℂ) (W : twoSpheres.S → S2) {y : S2}
    (h : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) :
    p1NGl β a W =ᶠ[𝓝 y] W ∘ Sum.inl := by
  filter_upwards [(g3_isOpen_far _).mem_nhds h] with y' hy'
  exact p1NGl_of_far hβ a W hy'

lemma g3_pre_inr_mem (η : Section E2 twoSpheres) (y : S2) :
    p1NPre p1NLoc η (Sum.inr y) ∈ (φp).source := by
  rw [p1nc_pre_inr]; exact p1ng_mem_source (p1ng_symm_ne _)

lemma g3_phi_pre_inr (η : Section E2 twoSpheres) (y : S2) :
    φp (p1NPre p1NLoc η (Sum.inr y)) = η (Sum.inr y) := by
  rw [p1nc_pre_inr, p1ng_phi_symm]

include hβ in
/-- **On the ghost region the glued map is `W ∘ inr ∘ m_c`**, `c = c(a)`. -/
lemma g3_gl_ghost (a : ℂ) (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))) :
    p1NGl β a (p1NPre p1NLoc η) y =
      p1NPre p1NLoc η (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y)) := by
  have hχ : ‖nodeU_chart y‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
    rw [g3_norm_chi hy]; linarith
  have hb0 : nodeSec_b β (glLength a) (nodeU_chart y) = 0 := nodeSec_b_eq_zero hβ hχ
  rw [p1NGl, if_neg (by
    rintro (h | h)
    · exact hy h
    · rw [hb0] at h; exact zero_ne_one h)]
  by_cases h0 : nodeU_chart y = 0
  · have hy2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hy).1 h0
    simp only [nodeSec_G, if_neg hy, if_pos h0]
    rw [hy2, g3Inv_pt2]
    exact (φp).left_inv (g3_pre_inr_mem η _)
  · simp only [nodeSec_G, if_neg hy, if_neg h0, hb0, zero_smul, zero_add, sub_zero, one_smul]
    rw [g3Inv_of _ hy h0]
    exact (φp).left_inv (g3_pre_inr_mem η _)

include hβ in
lemma g3_gl_ghost_ev (a : ℂ) (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))) :
    p1NGl β a (p1NPre p1NLoc η) =ᶠ[𝓝 y]
      (p1NPre p1NLoc η ∘ Sum.inr) ∘ g3Inv (nodeSa_c_ne_zero a) := by
  filter_upwards [(p1ng_isOpen_disc _).mem_nhds (show y ∈ {y : S2 | y ≠ -pt 2 ∧
    ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))} from ⟨hy, hr⟩)] with y' hy'
  exact g3_gl_ghost hβ a η hy'.1 hy'.2

/-- **On the disc `‖φ‖ < 1` the glued map is `φ⁻¹ ∘ H`**, `H = nodeSec_G β a (φ ∘ W)`. -/
lemma g3_gl_mid (a : ℂ) (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2)
    (h1 : ‖φp y‖ < 1) :
    p1NGl β a (p1NPre p1NLoc η) y =
      (φp).symm (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x)) y) := by
  by_cases hb : nodeSec_b β (glLength a) (nodeU_chart y) = 1
  · have h0 : nodeU_chart y ≠ 0 := by
      intro h
      rw [h, nodeSec_b, if_pos rfl] at hb
      exact zero_ne_one hb
    rw [p1NGl_of_one _ hb]
    simp only [nodeSec_G, if_neg hy, if_neg h0, hb, one_smul, sub_self, zero_smul, add_zero]
    rw [p1nc_main_chart η (p1ng_mem_source hy) h1, p1ng_phi_symm]
  · rw [p1NGl, if_neg (not_or.2 ⟨hy, hb⟩)]

lemma g3_gl_mid_ev (a : ℂ) (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2)
    (h1 : ‖φp y‖ < 1) :
    p1NGl β a (p1NPre p1NLoc η) =ᶠ[𝓝 y]
      (φp).symm ∘ nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x)) := by
  filter_upwards [(p1ng_isOpen_disc 1).mem_nhds (show y ∈ {y : S2 | y ≠ -pt 2 ∧
    ‖φp y‖ < 1} from ⟨hy, h1⟩)] with y' hy'
  exact g3_gl_mid a η hy'.1 hy'.2

/-! ## 3. `∂̄` on the third region, in the charts -/

/-- The tangent coordinate change to the chart at `e₂` is injective. -/
lemma g3_tcc_inj {z : S2} (hz : z ∈ (φp).source) {w : E2}
    (h : tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z w = 0) : w = 0 := by
  have hc := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := z) (x := (pt 2 : S2)) (y := z)
    (z := z) (v := w) ⟨⟨mem_extChartAt_source z, hz⟩, mem_extChartAt_source z⟩
  rw [h, map_zero, tangentCoordChange_self (mem_extChartAt_source z)] at hc
  exact hc.symm

/-- **`∂̄` of the glued map on the disc `‖φ‖ < 1`**: it vanishes at `y` iff
`dH(j v) = J₀ dH(v)`, `H = nodeSec_G β a (φ ∘ W)`, when `H` is differentiable at `y`. -/
theorem g3_dbar_mid_iff (a : ℂ) (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2)
    (h1 : ‖φp y‖ < 1)
    (hH : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))) y) :
    sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) y = 0 ↔ ∀ v,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))) y
          (jStdMap y v) =
        p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))) y v) := by
  set H := nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x)) with hHdef
  have hev := g3_gl_mid_ev (β := β) a η hy h1
  have key := fun v => p1nc_dbar_chart hev hH v
  have hsrc : p1NGl β a (p1NPre p1NLoc η) y ∈ (φp).source := by
    rw [hev.self_of_nhds]; exact p1ng_mem_source (p1ng_symm_ne _)
  constructor
  · intro h0 v
    have k := key v
    rw [h0] at k
    change tangentCoordChange 𝓘(ℝ, E2) (p1NGl β a (p1NPre p1NLoc η) y) (pt 2 : S2)
      (p1NGl β a (p1NPre p1NLoc η) y) 0 = _ at k
    rw [map_zero] at k
    have k2 : p1ncD H y v + p1ncJ0 (p1ncD H y (jStdMap y v)) = 0 := by
      have := k.symm
      rwa [smul_eq_zero, or_iff_right (by norm_num)] at this
    have k3 := congrArg p1ncJ0 k2
    rw [map_add, p1ncJ0_sq, map_zero] at k3
    change p1ncJ0 (p1ncD H y v) + -(p1ncD H y (jStdMap y v)) = 0 at k3
    exact (add_neg_eq_zero.1 k3).symm
  · intro hJ
    ext1 v
    refine g3_tcc_inj hsrc ?_
    rw [key v]
    change (1 / 2 : ℝ) • (p1ncD H y v + p1ncJ0 (p1ncD H y (jStdMap y v))) = 0
    have e : p1ncD H y (jStdMap y v) = p1ncJ0 (p1ncD H y v) := hJ v
    rw [e, p1ncJ0_sq, add_neg_cancel, smul_zero]

/-- **Holomorphy in the chart `χ`**: for `H : S² → E2` differentiable at `χ⁻¹(w)`,
`dH(j v) = J₀ dH(v)` there iff `g = H ∘ χ⁻¹` satisfies `dg(i v) = J₀ dg(v)` at `w`. -/
theorem g3_holo_chart_iff {J₀ : E2 →L[ℝ] E2} {H : S2 → E2} {w : ℂ}
    (hH : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (nodeU_chart.symm w)) :
    (∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (nodeU_chart.symm w) (jStdMap (nodeU_chart.symm w) v) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (nodeU_chart.symm w) v)) ↔
      ∀ v, fderiv ℝ (fun u => H (nodeU_chart.symm u)) w (Complex.I * v) =
        J₀ (fderiv ℝ (fun u => H (nodeU_chart.symm u)) w v) := by
  have hmf : ∀ v, fderiv ℝ (fun u => H (nodeU_chart.symm u)) w v =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) H (nodeU_chart.symm w) (DtauS (-1) (by norm_num) w v) := by
    intro v
    have h := mfderiv_comp w hH (mdifferentiable_holChart_symm (-1) (by norm_num) w)
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun T => T v) h
  constructor
  · intro h v
    rw [hmf, hmf, DtauS_I]
    exact h _
  · intro h u
    have e : u = DtauS (-1) (by norm_num) w
        (DsigS (-1) (by norm_num) (nodeU_chart.symm w) u) := (DtauS_DsigS _ _ w u).symm
    set v := DsigS (-1) (by norm_num) (nodeU_chart.symm w) u
    rw [e, ← DtauS_I, ← hmf, ← hmf]
    exact h v

/-- **The Cauchy–Riemann equation on the cylinder and in the chart**, both directions: for `g`
differentiable at `w = e^{-2π(x₁ + 1 + i x₂)}` and `F(s, t) = g(e^{-2π(s + 1 + it)})`,
`∂_s F + J₀ ∂_t F = 0` at `x` iff `dg(i v) = J₀ dg(v)` at `w`. -/
theorem g3_cyl_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J₀ : E →L[ℝ] E} (hJ : ∀ e, J₀ (J₀ e) = -e) {g : ℂ → E} {x : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (expPolar (x.1 + 1, x.2))) :
    fderiv ℝ (fun y : ℝ × ℝ => g (expPolar (y.1 + 1, y.2))) x (1, 0) +
        J₀ (fderiv ℝ (fun y : ℝ × ℝ => g (expPolar (y.1 + 1, y.2))) x (0, 1)) = 0 ↔
      ∀ v, fderiv ℝ g (expPolar (x.1 + 1, x.2)) (Complex.I * v) =
        J₀ (fderiv ℝ g (expPolar (x.1 + 1, x.2)) v) := by
  set p : ℝ × ℝ := (x.1 + 1, x.2)
  obtain ⟨L, hL, hLI⟩ := hasFDerivAt_expPolar p
  have hL10 : L (1, 0) = -2 * Real.pi * expPolar p := by
    rw [← hL.fderiv]; exact fderiv_expPolar_one_zero p
  have hT : HasFDerivAt (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) L x := by
    have hA : HasFDerivAt (fun y : ℝ × ℝ => y + (1, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (hasFDerivAt_id x).add_const _
    have e1 : x + (1, 0) = p := Prod.ext rfl (add_zero _)
    rw [← e1] at hL
    have h := hL.comp x hA
    rw [ContinuousLinearMap.comp_id] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change expPolar (y.1 + 1, y.2) = expPolar (y + (1, 0))
    congr 1
    exact Prod.ext rfl (add_zero _).symm
  have hgT := hg.hasFDerivAt.comp x hT
  have eF : (fun y : ℝ × ℝ => g (expPolar (y.1 + 1, y.2))) =
      g ∘ fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2) := rfl
  rw [eF, hgT.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hLI]
  have hu0 : L (1, 0) ≠ 0 := by
    rw [hL10]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (expPolar_ne_zero p)
  constructor
  · intro h v
    exact t4fz_CR_of_one hJ _ hu0 h v
  · intro h
    rw [h, hJ, add_neg_cancel]

/-! ## 4. The regularity of the section -/

/-- **The regularity of `η` used for the glued map**: `exp_{u₀}(η)` is differentiable on the
main sphere, the reading `ζ = Γ η` is smooth on the disc `‖φ‖ < 1` of the main sphere, and `η`
is smooth on the ghost sphere. -/
structure P1NGlReg (η : Section E2 twoSpheres) : Prop where
  main : ∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1NPre p1NLoc η (Sum.inl y)) y
  zeta : ∀ y : S2, y ≠ -pt 2 → ‖φp y‖ < 1 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ncZeta η) y
  ghost : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => η (Sum.inr y))

/-- **`P1NGlReg` holds at `η = 0`.** -/
theorem p1NGlReg_zero : P1NGlReg 0 where
  main y := by
    rw [p1NPre_zero]
    exact mdifferentiableAt_id
  zeta y _ _ := by
    have e : p1ncZeta 0 = fun _ : S2 => (0 : E2) := funext fun x => by
      change tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x (0 : E2) = 0
      exact map_zero _
    rw [e]; exact contMDiffAt_const
  ghost := contMDiff_const

variable {η : Section E2 twoSpheres}

/-- On the disc `‖φ‖ < 1` of the main sphere, `φ ∘ W = φ + ζ`. -/
lemma g3_phi_pre_inl {x : S2} (hx : x ≠ -pt 2) (h1 : ‖φp x‖ < 1) :
    φp (p1NPre p1NLoc η (Sum.inl x)) = φp x + p1ncZeta η x := by
  rw [p1nc_main_chart η (p1ng_mem_source hx) h1, p1ng_phi_symm]

include hβ in
/-- **`g = H ∘ χ⁻¹` is smooth on `0 < |w| < 1/2`.** -/
theorem g3_contDiffAt_g (hη : P1NGlReg η) (a : ℂ) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 2) :
    ContDiffAt ℝ ∞ (fun u => nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))
      (nodeU_chart.symm u)) w := by
  set c := nodeSa_c a
  set b : ℂ → ℝ := nodeSec_b β (glLength a)
  have hev : (fun u => nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x)) (nodeU_chart.symm u))
      =ᶠ[𝓝 w] fun u => b u • (φp (nodeU_chart.symm u) + p1ncZeta η (nodeU_chart.symm u)) +
        (1 - b u) • η (Sum.inr (nodeU_chart.symm (c / u))) := by
    filter_upwards [isOpen_ne.mem_nhds hw0, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show w ∈ {u : ℂ | ‖u‖ < 1 / 2} from hw)] with u hu0 hu
    rw [nodeSec_G_chi, if_neg hu0]
    have h1 : ‖φp (nodeU_chart.symm u)‖ < 1 := by
      rw [g3_norm_phi_symm]; linarith
    rw [g3_phi_pre_inl (nodeSa_chi_symm_ne u) h1, g3_phi_pre_inr]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hb : ContDiffAt ℝ ∞ b w := nodeSec_contDiffAt_b hβ hw0
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  have hs : nodeU_chart.symm w ∈ (φp).source := p1ng_mem_source (nodeSa_chi_symm_ne w)
  have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by rw [g3_norm_phi_symm]; linarith
  have hφ : ContDiffAt ℝ ∞ (fun u => φp (nodeU_chart.symm u)) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp : S2 → E2) (nodeU_chart.symm w) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact contMDiffAt_iff_contDiffAt.1 (this.comp w (hτ w))
  have hζ : ContDiffAt ℝ ∞ (fun u => p1ncZeta η (nodeU_chart.symm u)) w :=
    contMDiffAt_iff_contDiffAt.1 ((hη.zeta _ (nodeSa_chi_symm_ne w) h1).comp w (hτ w))
  have hdiv : ContDiffAt ℝ ∞ (fun u : ℂ => c / u) w := by
    have : ContDiffAt ℝ ∞ (fun u : ℂ => c * u⁻¹) w :=
      contDiffAt_const.mul (contDiffAt_inv ℝ hw0)
    simpa [div_eq_mul_inv] using this
  have hg : ContDiffAt ℝ ∞ (fun u => η (Sum.inr (nodeU_chart.symm (c / u)))) w :=
    contMDiffAt_iff_contDiffAt.1 (((hη.ghost.comp hτ) (c / w)).comp w hdiv.contMDiffAt)
  exact (hb.smul (hφ.add hζ)).add ((contDiffAt_const.sub hb).smul hg)

include hβ in
/-- `H = g ∘ χ` is differentiable on `0 < |χ| < 1/2`. -/
theorem g3_mdiff_H (hη : P1NGlReg η) (a : ℂ) {y : S2} (hy : y ≠ -pt 2)
    (hw0 : nodeU_chart y ≠ 0) (hw : ‖nodeU_chart y‖ < 1 / 2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))) y := by
  have hg := g3_contDiffAt_g hβ hη a hw0 hw
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hy)
  have hc := (hg.contMDiffAt.comp y hχ).mdifferentiableAt (by simp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne : IsOpen {z : S2 | z ≠ -pt 2}).mem_nhds hy] with z hz
  simp only [Function.comp_apply, nodeSa_chi_symm_chi hz]

lemma g3_mdiff_pre_inr (hη : P1NGlReg η) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) y := by
  have e : p1NPre p1NLoc η ∘ Sum.inr = (φp).symm ∘ fun y => η (Sum.inr y) :=
    funext fun y => p1nc_pre_inr η y
  rw [e]
  exact ((contMDiff_s2_symm (pt 2 : S2)).comp hη.ghost).mdifferentiableAt (by simp)

include hβ in
/-- **The glued map is differentiable at every point** under `P1NGlReg`. -/
theorem g3_gl_mdifferentiableAt (hη : P1NGlReg η) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (y : S2) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NGl β a (p1NPre p1NLoc η)) y := by
  have hR := nb_glLength_gt ha0 ha
  have hpi := Real.pi_pos
  by_cases hy : y = -pt 2
  · exact ((hη.main y).congr_of_eventuallyEq (g3_gl_far_ev hβ a _ (Or.inl hy)))
  by_cases h0 : nodeU_chart y = 0
  · have hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [p1ng_norm_phi hy, h0, norm_zero, mul_zero]; positivity
    have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        ((p1NPre p1NLoc η ∘ Sum.inr) ∘ g3Inv (nodeSa_c_ne_zero a)) y :=
      (g3_mdiff_pre_inr hη _).comp y
        ((g3Inv (nodeSa_c_ne_zero a)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    exact hd.congr_of_eventuallyEq (g3_gl_ghost_ev hβ a η hy hr)
  by_cases h1 : ‖φp y‖ < 1
  · have hw : ‖nodeU_chart y‖ < 1 / 2 := by rw [g3_norm_chi hy]; linarith
    have hd := ((contMDiff_s2_symm (pt 2 : S2)) _).mdifferentiableAt (by simp) |>.comp y
      (g3_mdiff_H hβ hη a hy h0 hw)
    exact hd.congr_of_eventuallyEq (g3_gl_mid_ev a η hy h1)
  · have hfar : 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖ := by
      have : Real.exp (-Real.pi * glLength a) < 1 / 2 := by
        have h2 : Real.exp (-Real.pi * glLength a) < Real.exp (-1) :=
          Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
        have h3 := Real.exp_neg_one_lt_half
        linarith
      linarith [not_lt.1 h1]
    exact ((hη.main y).congr_of_eventuallyEq (g3_gl_far_ev hβ a _ (Or.inr hfar)))

/-! ## 5. The glued map is holomorphic iff its pieces are -/

/-- **Holomorphy on the positive real axis by continuity**: if `g` is smooth at `e^{-2πu}` and
`dg(i v) = J₀ dg(v)` at `e^{-2π(u + it)}` for `0 < t < 1`, then also at `e^{-2πu}`. -/
lemma g3_holo_of_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J₀ : E →L[ℝ] E}
    {g : ℂ → E} {u : ℝ} (hg : ContDiffAt ℝ ∞ g (expPolar (u, 0)))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v, fderiv ℝ g (expPolar (u, t)) (Complex.I * v) =
      J₀ (fderiv ℝ g (expPolar (u, t)) v)) (v : ℂ) :
    fderiv ℝ g (expPolar (u, 0)) (Complex.I * v) = J₀ (fderiv ℝ g (expPolar (u, 0)) v) := by
  have hc : ContinuousAt (fderiv ℝ g) (expPolar (u, 0)) :=
    (hg.fderiv_right (m := 0) (by simp)).continuousAt
  have hγ : Continuous fun t : ℝ => expPolar (u, t) :=
    continuous_expPolar.comp (continuous_const.prodMk continuous_id)
  set f : ℝ → E := fun t => fderiv ℝ g (expPolar (u, t)) (Complex.I * v) -
    J₀ (fderiv ℝ g (expPolar (u, t)) v) with hf
  have hcf : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun t : ℝ => fderiv ℝ g (expPolar (u, t))) 0 :=
      ContinuousAt.comp (g := fderiv ℝ g) (f := fun t : ℝ => expPolar (u, t)) hc
        hγ.continuousAt
    exact (h1.clm_apply continuousAt_const).sub
      (J₀.continuous.continuousAt.comp (h1.clm_apply continuousAt_const))
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hcf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp only [hf, h t ht v, sub_self]
  have := tendsto_nhds_unique h1 h2
  simp only [hf, sub_eq_zero] at this
  exact this

variable (β) in
/-- The convex combination `H = nodeSec_G β a (φ ∘ W)` of Theorem 2.49 for `W = exp_{u₀}(η)`. -/
abbrev g3H (a : ℂ) (η : Section E2 twoSpheres) : S2 → E2 :=
  nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))

variable (β) in
/-- The reading `F(s, t) = H(χ⁻¹(e^{-2π(s + 1 + it)}))` of the glued map in the neck. -/
abbrev g3F (a : ℂ) (η : Section E2 twoSpheres) : ℝ × ℝ → E2 :=
  fun y => g3H β a η (nodeU_chart.symm (expPolar (y.1 + 1, y.2)))

lemma g3_exp_lt (x : ℝ) (hx : 1 < x) : Real.exp (-2 * Real.pi * (x + 1)) < 1 / 2 := by
  have h2 : Real.exp (-2 * Real.pi * (x + 1)) < Real.exp (-1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
  linarith [Real.exp_neg_one_lt_half]

include hβ in
/-- **The glued map is holomorphic on the neck where its reading is**: at `y = χ⁻¹(w)`,
`w = e^{-2π(x₁ + 1 + i x₂)}`, `x₁ > 1`, `∂̄(⊕_a W)(y) = 0` iff `∂_s F + J₀ ∂_t F = 0` at `x`. -/
theorem g3_dbar_neck_iff (hη : P1NGlReg η) (a : ℂ) {x : ℝ × ℝ} (hx : 1 < x.1) :
    sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η))
        (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 ↔
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0 := by
  set w := expPolar (x.1 + 1, x.2)
  have hw0 : w ≠ 0 := expPolar_ne_zero _
  have hwn : ‖w‖ < 1 / 2 := by rw [norm_expPolar]; exact g3_exp_lt x.1 hx
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by rw [g3_norm_phi_symm]; linarith
  have hH := g3_mdiff_H hβ hη a hy (by rwa [nodeSa_chi_chi_symm])
    (by rwa [nodeSa_chi_chi_symm])
  have hg := g3_contDiffAt_g hβ hη a hw0 hwn
  rw [g3_dbar_mid_iff a η hy h1 hH, g3_holo_chart_iff hH]
  exact (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) p1ncJ0_sq
    (hg.differentiableAt (by simp))).symm

include hβ in
/-- **The glued map is holomorphic when its pieces are**: for `R ≥ 6`, if `∂̄ W = 0` on the
main and on the ghost sphere at `-e₂` and where `‖φ‖ > 2 e^{-6π}`, and the reading `F` of the
neck satisfies `∂_s F + J₀ ∂_t F = 0` on `(1, R - 1) × (0, 1)`, then `∂̄(⊕_a W) = 0`. -/
theorem g3_dbar_gl_of_pieces (hη : P1NGlReg η) {a : ℂ} (hR : 6 ≤ glLength a)
    (hi : ∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y) = 0)
    (hii : ∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y) = 0)
    (hiii : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0) :
    sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) = 0 := by
  set R := glLength a with hRdef
  have hpi := Real.pi_pos
  set m := g3Inv (nodeSa_c_ne_zero a)
  refine funext fun y : S2 => ?_
  change sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) y = (0 : E2 →L[ℝ] E2)
  -- the far region of the main sphere
  by_cases hA : y = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp y‖
  · have hfar : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * R) < ‖φp y‖ := by
      refine hA.imp id fun h => lt_of_le_of_lt ?_ h
      have : Real.exp (-Real.pi * R) ≤ Real.exp (-6 * Real.pi) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    rw [g3_dbar_congr (g3_gl_far_ev hβ a _ hfar)]
    exact (p1nc_dbar_inl (p1NPre p1NLoc η) y).symm.trans (hi y hA)
  obtain ⟨hy, hA'⟩ := not_or.1 hA
  have hA'' := not_lt.1 hA'
  -- the ghost region
  by_cases hB : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (R - 1))
  · have hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (R / 2 + 2)) := by
      have : Real.exp (-2 * Real.pi * (R - 1)) ≤ Real.exp (-2 * Real.pi * (R / 2 + 2)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    have e := nb_dbar_comp_holo m (g3Inv_holo _) (u := p1NPre p1NLoc η ∘ Sum.inr)
      (w := (p1NPre p1NLoc η ∘ Sum.inr) ∘ m) rfl (y := y) (g3_mdiff_pre_inr hη _)
    rw [g3_dbar_congr (g3_gl_ghost_ev hβ a η hy hr), e]
    have hz : sphere3.dbar jStd (p1NPre p1NLoc η ∘ Sum.inr) (m y) = 0 := by
      refine (p1nc_dbar_inr (p1NPre p1NLoc η) (m y)).symm.trans (hii _ ?_)
      by_cases h0 : nodeU_chart y = 0
      · left
        rw [(nodeSa_chi_eq_zero_iff hy).1 h0]
        exact g3Inv_pt2 _
      · right
        rw [g3Inv_of _ hy h0, g3_norm_phi_symm, norm_div, nodeSa_norm_c, g3_norm_chi hy]
        have hpos : 0 < ‖φp y‖ := by
          rw [p1ng_norm_phi hy]; have := norm_pos_iff.2 h0; linarith
        rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
        have e2 : Real.exp (-2 * Real.pi * (R + 2)) =
            Real.exp (-6 * Real.pi) * Real.exp (-2 * Real.pi * (R - 1)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e2]
        have := Real.exp_pos (-6 * Real.pi)
        nlinarith
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) m y)) hz).trans
      (ContinuousLinearMap.zero_comp _)
  -- the neck
  have hB' := not_lt.1 hB
  have h0 : nodeU_chart y ≠ 0 := by
    intro h
    rw [p1ng_norm_phi hy, h, norm_zero, mul_zero] at hB'
    have := Real.exp_pos (-2 * Real.pi * (R - 1))
    linarith
  obtain ⟨p, hp, hp1⟩ := exists_expPolar_eq h0
  have hn := norm_expPolar p
  rw [hp, g3_norm_chi hy] at hn
  have hp3 : 3 ≤ p.1 := by
    by_contra hc
    have : Real.exp (-6 * Real.pi) < Real.exp (-2 * Real.pi * p.1) :=
      Real.exp_lt_exp.2 (by nlinarith)
    linarith
  have hpR : p.1 ≤ R - 1 := by
    by_contra hc
    have : Real.exp (-2 * Real.pi * p.1) < Real.exp (-2 * Real.pi * (R - 1)) :=
      Real.exp_lt_exp.2 (by nlinarith)
    linarith
  set n : ℤ := ⌊p.2⌋
  set t : ℝ := p.2 - n
  have ht0 : 0 ≤ t := sub_nonneg.2 (Int.floor_le p.2)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one p.2; simp only [t]; linarith
  set x : ℝ × ℝ := (p.1 - 1, t)
  have hx1 : 1 < x.1 := by simp only [x]; linarith
  have hwx : expPolar (x.1 + 1, x.2) = nodeU_chart y := by
    rw [← hp]
    have := expPolar_add_int p.1 t n
    simp only [x, sub_add_cancel, t] at this ⊢
    rw [this]
  have hyx : y = nodeU_chart.symm (expPolar (x.1 + 1, x.2)) := by
    rw [hwx, nodeSa_chi_symm_chi hy]
  rw [hyx, g3_dbar_neck_iff hβ hη a hx1]
  rcases ht0.lt_or_eq with ht | ht
  · exact hiii x ⟨hx1, by simp only [x]; linarith⟩ ⟨ht, ht1⟩
  · -- `t = 0`: by continuity from `0 < t < 1`
    have hxeq : x = (p.1 - 1, 0) := by simp only [x, ← ht]
    rw [hxeq]
    have hw0 : expPolar (p.1 - 1 + 1, 0) ≠ 0 := expPolar_ne_zero _
    have hwn : ‖expPolar (p.1 - 1 + 1, 0)‖ < 1 / 2 := by
      rw [norm_expPolar]; exact g3_exp_lt _ (by linarith)
    have hg := g3_contDiffAt_g hβ hη a hw0 hwn
    refine (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) (x := (p.1 - 1, 0))
      p1ncJ0_sq (hg.differentiableAt (by simp))).2 ?_
    refine g3_holo_of_near hg fun t' ht' v => ?_
    have hwn' : ‖expPolar (p.1 - 1 + 1, t')‖ < 1 / 2 := by
      rw [norm_expPolar]; exact g3_exp_lt _ (by linarith)
    have hg' := g3_contDiffAt_g hβ hη a (expPolar_ne_zero _) hwn'
    exact (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) (x := (p.1 - 1, t'))
      p1ncJ0_sq (hg'.differentiableAt (by simp))).1
      (hiii (p.1 - 1, t') ⟨by simp only; linarith, by simp only; linarith⟩ ht') v

include hβ in
/-- **The pieces of a holomorphic glued map are holomorphic**: if
`∂̄(⊕_a W) = 0`, then `∂̄ W = 0` on the main and on the ghost sphere at `-e₂` and where
`‖φ‖ > 2 e^{-πR}`, and the reading `F` of the neck satisfies `∂_s F + J₀ ∂_t F = 0` on
`(1, R - 1) × ℝ`. -/
theorem g3_pieces_of_dbar_gl (hη : P1NGlReg η) {a : ℂ}
    (h0 : sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) = 0) :
    (∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y) = 0) ∧
    (∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y) = 0) ∧
    (∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a - 1) →
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0) := by
  set R := glLength a with hRdef
  have hpi := Real.pi_pos
  set m := g3Inv (nodeSa_c_ne_zero a)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx => (g3_dbar_neck_iff hβ hη a hx.1).1
    (congrFun h0 _)⟩
  · exact (p1nc_dbar_inl _ y).trans
      ((g3_dbar_congr (g3_gl_far_ev hβ a _ hy)).symm.trans (congrFun h0 y))
  · -- the point `y₀ = m⁻¹(y)` of the ghost region
    have key : m.symm y ≠ -pt 2 ∧
        ‖φp (m.symm y)‖ < 2 * Real.exp (-2 * Real.pi * (R / 2 + 2)) := by
      by_cases hyn : y = -pt 2
      · have e : m.symm y = pt 2 := by
          rw [hyn, ← g3Inv_pt2 (nodeSa_c_ne_zero a)]; exact m.symm_apply_apply _
        rw [e, p1ng_phi_pt2, norm_zero]
        exact ⟨pt_ne_neg 2, by positivity⟩
      · have hy' : 2 * Real.exp (-Real.pi * R) < ‖φp y‖ := hy.resolve_left hyn
        have hχ : Real.exp (-Real.pi * R) < ‖nodeU_chart y‖ := by
          rw [g3_norm_chi hyn]; linarith
        have h0 : nodeU_chart y ≠ 0 := by
          intro h; rw [h, norm_zero] at hχ; linarith [Real.exp_pos (-Real.pi * R)]
        set z := nodeU_chart.symm (nodeSa_c a / nodeU_chart y)
        have hz : z ≠ -pt 2 := nodeSa_chi_symm_ne _
        have hcz : nodeU_chart z = nodeSa_c a / nodeU_chart y := nodeSa_chi_chi_symm _
        have hz0 : nodeU_chart z ≠ 0 := by
          rw [hcz]; exact div_ne_zero (nodeSa_c_ne_zero a) h0
        have hmz : m z = y := by
          rw [g3Inv_of _ hz hz0, hcz, div_div_cancel₀ (nodeSa_c_ne_zero a),
            nodeSa_chi_symm_chi hyn]
        have e : m.symm y = z := by rw [← hmz]; exact m.symm_apply_apply _
        rw [e]
        refine ⟨hz, ?_⟩
        rw [p1ng_norm_phi hz, hcz, norm_div, nodeSa_norm_c]
        have hpos := Real.exp_pos (-Real.pi * R)
        have e2 : Real.exp (-2 * Real.pi * (R + 2)) =
            Real.exp (-2 * Real.pi * (R / 2 + 2)) * Real.exp (-Real.pi * R) := by
          rw [← Real.exp_add]; ring_nf
        have hq : 0 < ‖nodeU_chart y‖ := by linarith
        rw [e2, mul_div_assoc]
        have := Real.exp_pos (-2 * Real.pi * (R / 2 + 2))
        have h3 : Real.exp (-Real.pi * R) / ‖nodeU_chart y‖ < 1 := (div_lt_one hq).2 hχ
        nlinarith
    set y₀ := m.symm y
    have hmy : m y₀ = y := m.apply_symm_apply y
    have hz := congrFun h0 y₀
    have e := nb_dbar_comp_holo m (g3Inv_holo _) (u := p1NPre p1NLoc η ∘ Sum.inr)
      (w := (p1NPre p1NLoc η ∘ Sum.inr) ∘ m) rfl (y := y₀) (g3_mdiff_pre_inr hη _)
    rw [g3_dbar_congr (g3_gl_ghost_ev hβ a η key.1 key.2), e, hmy] at hz
    refine (p1nc_dbar_inr _ y).trans ?_
    ext1 v
    obtain ⟨u, hu⟩ := g3_mfderiv_surj m y v
    have := congrArg (fun T : E2 →L[ℝ] E2 => T u) hz
    rw [← hu]
    exact this

end GWMemoir
