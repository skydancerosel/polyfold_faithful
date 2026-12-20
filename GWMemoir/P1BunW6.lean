import GWMemoir.P1BunZ5
import GWMemoir.P1CornerGlueOne

/-!
# The one-node glued map of an arbitrary pair, read locally

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50: the
glued map `⊕_a W` near a node), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the one-node glued
map `p1NGl β a W` of `GWMemoir.P1NodeGlue` with an arbitrary pair `W : S² ⊔ S² → S²`.

`GWMemoir.NTBundleG3`, `GWMemoir.NTBundleG4`, `GWMemoir.P1BunZ5` treat `W = exp_{u₀}(η)` under a
regularity of `η` on the whole of both spheres.  The corner charts glue pairs whose second sphere
carries a further nodal point (`GWMemoir.P1CornerGlueMap`: `p1cgW1`, `p1cgW2`), where such a
regularity is not available.  Here every statement is pointwise, with the regularity of `W` asked
only at the points which are read.

Let `φ` be the chart of `S²` at `e₂`, `χ = σ₋₁`, `c = c(a)`, `b = nodeSec_b β R(a)` and

* `H = nodeSec_G β a (φ ∘ W)` (`p1bw6H`), `g = H ∘ χ⁻¹` (`p1bw6g`),
  `F(s, t) = g(e^{-2π(s + 1 + it)})` (`p1bw6F`); for `W = exp_{u₀}(η)` these are `g3H`, `g3F`.

## Main results

* `p1bw6_gl_mid_ev`, `p1bw6_gl_deep_ev`: near `y ≠ -e₂` the glued map is `φ⁻¹ ∘ H`, when `W ∘ inl`
  avoids `-e₂` near `y`, or with no condition where `b = 0`;
* **`p1bw6_dbar_mid_iff`**: there `∂̄(⊕_a W)(y) = 0` iff `dH(j v) = J₀ dH(v)`;
* `p1bw6_g_eq`: `g(u) = b(u) φ(W(inl χ⁻¹ u)) + (1 - b(u)) φ(W(inr χ⁻¹(c/u)))` for `u ≠ 0`;
  **`p1bw6_contDiffAt_g`**, `p1bw6_differentiableAt_g`: the regularity of `g` at `w ≠ 0` from
  that of the two readings at `w` and at `c / w`; `p1bw6_mdiff_H`;
* **`p1bw6_dbar_neck_iff`**: at `y = χ⁻¹(e^{-2π(x₁ + 1 + i x₂)})`, `∂̄(⊕_a W)(y) = 0` iff
  `∂_s F + J₀ ∂_t F = 0` at `x`; **`p1bw6_dbar_strip`**: the Cauchy–Riemann equation of `F` on
  `(s₀, s₁) × (0, 1)` gives `∂̄(⊕_a W) = 0` at every point of the annulus (the line `t ∈ ℤ`
  included, by continuity, `p1bw6_holo_of_near`);
* **`p1bw6_dbar_far`**: on the far region `∂̄(⊕_a W)(y) = ∂̄ W(inl y)`;
  `p1bw6_gl_ghost`, `p1bw6_gl_ghost_ev`: on the ghost region `⊕_a W = W ∘ inr ∘ m_c`;
  **`p1bw6_dbar_ghost_iff`**: there `∂̄(⊕_a W)(y) = 0` iff `∂̄ W(inr (m_c y)) = 0`;
  `p1bw6_ghost_pt`: the far points of the second sphere are `m_c` of ghost-region points;
* **`p1bw6_contDiffOn_F`**: elliptic regularity: if `∂̄(⊕_a W) = 0` on the points of an open set
  `V` of the strip and `g` is differentiable there, `F` is `C^∞` on `V`;
* `p1bw6_const_sat`, `p1bw6_pre_inl_ev`: the hypotheses hold for the constant pair `e₂`, and the
  avoidance near the node holds for `W = exp_{u₀}(η)`.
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

/-! ## 1. The readings -/

section Def

variable (β : ℝ → ℝ) (a : ℂ) (W : twoSpheres.S → S2)

/-- The convex combination `H = nodeSec_G β a (φ ∘ W)` of Theorem 2.49. -/
abbrev p1bw6H : S2 → E2 := nodeSec_G β a (fun x => φp (W x))

/-- `g = H ∘ χ⁻¹`. -/
abbrev p1bw6g : ℂ → E2 := fun u => p1bw6H β a W (nodeU_chart.symm u)

/-- The reading `F(s, t) = H(χ⁻¹(e^{-2π(s + 1 + it)}))` in the neck. -/
abbrev p1bw6F : ℝ × ℝ → E2 := fun y => p1bw6g β a W (expPolar (y.1 + 1, y.2))

lemma p1bw6H_pre (η : Section E2 twoSpheres) : p1bw6H β a (p1NPre p1NLoc η) = g3H β a η := rfl

lemma p1bw6F_pre (η : Section E2 twoSpheres) : p1bw6F β a (p1NPre p1NLoc η) = g3F β a η := rfl

end Def

/-! ## 2. The middle region -/

section Mid

variable {β : ℝ → ℝ} (a : ℂ) {W : twoSpheres.S → S2}

/-- **Near `y ≠ -e₂` the glued map is `φ⁻¹ ∘ H`** when `W ∘ inl` avoids `-e₂` near `y`. -/
lemma p1bw6_gl_mid_ev {y : S2} (hy : y ≠ -pt 2)
    (hl : ∀ᶠ y' in 𝓝 y, W (Sum.inl y') ≠ -pt 2) :
    p1NGl β a W =ᶠ[𝓝 y] (φp).symm ∘ p1bw6H β a W := by
  filter_upwards [hl, isOpen_ne.mem_nhds hy] with y' h1 h2
  exact p1cg_gl_eq_chart a h2 h1

variable {a} in
include a in
/-- **Where `b = 0` the glued map is `φ⁻¹ ∘ H`**, with no condition on `W`. -/
lemma p1bw6_gl_deep_ev (hβ : IsCutoff β) {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))) :
    p1NGl β a W =ᶠ[𝓝 y] (φp).symm ∘ p1bw6H β a W := by
  filter_upwards [(p1ng_isOpen_disc _).mem_nhds (show y ∈ {y : S2 | y ≠ -pt 2 ∧
    ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))} from ⟨hy, hr⟩)] with y' hy'
  have hχ : ‖nodeU_chart y'‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
    rw [g3_norm_chi hy'.1]; linarith [hy'.2]
  have hb : nodeSec_b β (glLength a) (nodeU_chart y') = 0 := nodeSec_b_eq_zero hβ hχ
  exact if_neg (not_or.2 ⟨hy'.1, by rw [hb]; exact zero_ne_one⟩)

/-- **`∂̄` of the glued map in the middle region**: where `⊕_a W = φ⁻¹ ∘ H` near `y` and `H` is
differentiable at `y`, `∂̄(⊕_a W)(y) = 0` iff `dH(j v) = J₀ dH(v)`. -/
theorem p1bw6_dbar_mid_iff {y : S2} (hev : p1NGl β a W =ᶠ[𝓝 y] (φp).symm ∘ p1bw6H β a W)
    (hH : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bw6H β a W) y) :
    sphere3.dbar jStd (p1NGl β a W) y = 0 ↔ ∀ v,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bw6H β a W) y (jStdMap y v) =
        p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bw6H β a W) y v) := by
  set H := p1bw6H β a W with hHdef
  have key := fun v => p1nc_dbar_chart hev hH v
  have hsrc : p1NGl β a W y ∈ (φp).source := by
    rw [hev.self_of_nhds]; exact p1ng_mem_source (p1ng_symm_ne _)
  constructor
  · intro h0 v
    have k := key v
    rw [h0] at k
    change tangentCoordChange 𝓘(ℝ, E2) (p1NGl β a W y) (pt 2 : S2)
      (p1NGl β a W y) 0 = _ at k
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
    have e : p1ncD H y (jStdMap y v) = p1ncJ0 (p1ncD H y v) := hJ v
    rw [e, p1ncJ0_sq, add_neg_cancel, smul_zero]

end Mid

/-! ## 3. The regularity of `g` -/

section G

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) {W : twoSpheres.S → S2}

variable (β) in
/-- **`g` through the two spheres**: for `u ≠ 0`,
`g(u) = b(u) φ(W(inl χ⁻¹ u)) + (1 - b(u)) φ(W(inr χ⁻¹(c / u)))`. -/
theorem p1bw6_g_eq (W : twoSpheres.S → S2) {u : ℂ} (hu : u ≠ 0) :
    p1bw6g β a W u = nodeSec_b β (glLength a) u • φp (W (Sum.inl (nodeU_chart.symm u))) +
      (1 - nodeSec_b β (glLength a) u) •
        φp (W (Sum.inr (nodeU_chart.symm (nodeSa_c a / u)))) := by
  change nodeSec_G β a (fun x => φp (W x)) (nodeU_chart.symm u) = _
  rw [nodeSec_G_chi, if_neg hu]

lemma p1bw6_g_ev {w : ℂ} (hw0 : w ≠ 0) :
    p1bw6g β a W =ᶠ[𝓝 w] fun u => nodeSec_b β (glLength a) u •
      φp (W (Sum.inl (nodeU_chart.symm u))) + (1 - nodeSec_b β (glLength a) u) •
        φp (W (Sum.inr (nodeU_chart.symm (nodeSa_c a / u)))) := by
  filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
  exact p1bw6_g_eq β a W hu

include hβ in
/-- **`g` is `C^n` at `w ≠ 0`** if the reading `φ ∘ W ∘ inl ∘ χ⁻¹` is `C^n` at `w` and the reading
`φ ∘ W ∘ inr ∘ χ⁻¹` is `C^n` at `c / w`. -/
theorem p1bw6_contDiffAt_g {n : WithTop ℕ∞} (hn : n ≤ ∞) {w : ℂ} (hw0 : w ≠ 0)
    (hl : ContDiffAt ℝ n (fun u => φp (W (Sum.inl (nodeU_chart.symm u)))) w)
    (hr : ContDiffAt ℝ n (fun u => φp (W (Sum.inr (nodeU_chart.symm u)))) (nodeSa_c a / w)) :
    ContDiffAt ℝ n (p1bw6g β a W) w := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (p1bw6_g_ev a hw0)
  have hb : ContDiffAt ℝ n (nodeSec_b β (glLength a)) w :=
    (nodeSec_contDiffAt_b hβ hw0).of_le hn
  have hdiv : ContDiffAt ℝ n (fun u : ℂ => nodeSa_c a / u) w := by
    have : ContDiffAt ℝ n (fun u : ℂ => nodeSa_c a * u⁻¹) w :=
      contDiffAt_const.mul (contDiffAt_inv ℝ hw0)
    simpa [div_eq_mul_inv] using this
  have hr' : ContDiffAt ℝ n
      (fun u => φp (W (Sum.inr (nodeU_chart.symm (nodeSa_c a / u))))) w :=
    hr.comp w hdiv
  exact (hb.smul hl).add ((contDiffAt_const.sub hb).smul hr')

include hβ in
/-- **`g` is differentiable at `w ≠ 0`** if the two readings are, at `w` and at `c / w`. -/
theorem p1bw6_differentiableAt_g {w : ℂ} (hw0 : w ≠ 0)
    (hl : DifferentiableAt ℝ (fun u => φp (W (Sum.inl (nodeU_chart.symm u)))) w)
    (hr : DifferentiableAt ℝ (fun u => φp (W (Sum.inr (nodeU_chart.symm u)))) (nodeSa_c a / w)) :
    DifferentiableAt ℝ (p1bw6g β a W) w := by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (p1bw6_g_ev a hw0)
  have hb : DifferentiableAt ℝ (nodeSec_b β (glLength a)) w :=
    (nodeSec_contDiffAt_b hβ hw0).differentiableAt (by simp)
  have hdiv : DifferentiableAt ℝ (fun u : ℂ => nodeSa_c a / u) w := by
    have : DifferentiableAt ℝ (fun u : ℂ => nodeSa_c a * u⁻¹) w :=
      (differentiableAt_const _).mul (differentiableAt_inv hw0)
    simpa [div_eq_mul_inv] using this
  have hr' : DifferentiableAt ℝ
      (fun u => φp (W (Sum.inr (nodeU_chart.symm (nodeSa_c a / u))))) w :=
    hr.comp w hdiv
  exact (hb.smul hl).add (((differentiableAt_const _).sub hb).smul hr')

/-- **`H = g ∘ χ` is differentiable at `y ≠ -e₂`** if `g` is at `χ(y)`. -/
theorem p1bw6_mdiff_H {y : S2} (hy : y ≠ -pt 2)
    (hg : DifferentiableAt ℝ (p1bw6g β a W) (nodeU_chart y)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bw6H β a W) y := by
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hy)
  have hc := hg.mdifferentiableAt.comp y (hχ.mdifferentiableAt (by simp))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne : IsOpen {z : S2 | z ≠ -pt 2}).mem_nhds hy] with z hz
  change p1bw6H β a W z = p1bw6H β a W (nodeU_chart.symm (nodeU_chart z))
  rw [nodeSa_chi_symm_chi hz]

/-- `F` is differentiable at `x` if `g` is at `e^{-2π(x₁ + 1 + i x₂)}`. -/
lemma p1bw6_differentiableAt_F {x : ℝ × ℝ}
    (hg : DifferentiableAt ℝ (p1bw6g β a W) (expPolar (x.1 + 1, x.2))) :
    DifferentiableAt ℝ (p1bw6F β a W) x := by
  have hT : ContDiff ℝ ∞ (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) :=
    contDiff_expPolar.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  exact hg.comp x (hT.contDiffAt.differentiableAt (by simp))

end G

/-! ## 4. The neck -/

section Neck

variable {β : ℝ → ℝ} (a : ℂ) {W : twoSpheres.S → S2}

/-- **The glued map is holomorphic in the neck where its reading is**: at
`y = χ⁻¹(e^{-2π(x₁ + 1 + i x₂)})`, where `⊕_a W = φ⁻¹ ∘ H` near `y` and `g` is differentiable,
`∂̄(⊕_a W)(y) = 0` iff `∂_s F + J₀ ∂_t F = 0` at `x`. -/
theorem p1bw6_dbar_neck_iff (x : ℝ × ℝ)
    (hev : p1NGl β a W =ᶠ[𝓝 (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))]
      (φp).symm ∘ p1bw6H β a W)
    (hg : DifferentiableAt ℝ (p1bw6g β a W) (expPolar (x.1 + 1, x.2))) :
    sphere3.dbar jStd (p1NGl β a W) (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 ↔
      fderiv ℝ (p1bw6F β a W) x (1, 0) + p1ncJ0 (fderiv ℝ (p1bw6F β a W) x (0, 1)) = 0 := by
  set w := expPolar (x.1 + 1, x.2)
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have hH := p1bw6_mdiff_H a hy (by rwa [nodeSa_chi_chi_symm])
  rw [p1bw6_dbar_mid_iff a hev hH, g3_holo_chart_iff hH]
  exact (g3_cyl_iff (g := p1bw6g β a W) p1ncJ0_sq hg).symm

/-- **Holomorphy on the line `t = 0` by continuity** (`C¹` version of `g3_holo_of_near`). -/
lemma p1bw6_holo_of_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J₀ : E →L[ℝ] E}
    {g : ℂ → E} {u : ℝ} (hg : ContDiffAt ℝ 1 g (expPolar (u, 0)))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v, fderiv ℝ g (expPolar (u, t)) (Complex.I * v) =
      J₀ (fderiv ℝ g (expPolar (u, t)) v)) (v : ℂ) :
    fderiv ℝ g (expPolar (u, 0)) (Complex.I * v) = J₀ (fderiv ℝ g (expPolar (u, 0)) v) := by
  have hc : ContinuousAt (fderiv ℝ g) (expPolar (u, 0)) :=
    (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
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

/-- **The glued map is holomorphic on the annulus of a strip where its reading is**: if, for
`s₀ < x₁ < s₁`, `⊕_a W = φ⁻¹ ∘ H` near `χ⁻¹(e^{-2π(x₁ + 1 + i x₂)})`, `g` is `C¹` at
`e^{-2π(x₁ + 1 + i x₂)}`, and `∂_s F + J₀ ∂_t F = 0` on `(s₀, s₁) × (0, 1)`, then
`∂̄(⊕_a W) = 0` at every point `χ⁻¹(e^{-2π(x₁ + 1 + i x₂)})`, `s₀ < x₁ < s₁`. -/
theorem p1bw6_dbar_strip {s₀ s₁ : ℝ}
    (hev : ∀ x : ℝ × ℝ, x.1 ∈ Ioo s₀ s₁ →
      p1NGl β a W =ᶠ[𝓝 (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))]
        (φp).symm ∘ p1bw6H β a W)
    (hg : ∀ x : ℝ × ℝ, x.1 ∈ Ioo s₀ s₁ →
      ContDiffAt ℝ 1 (p1bw6g β a W) (expPolar (x.1 + 1, x.2)))
    (hcr : ∀ x : ℝ × ℝ, x.1 ∈ Ioo s₀ s₁ → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a W) x (1, 0) + p1ncJ0 (fderiv ℝ (p1bw6F β a W) x (0, 1)) = 0)
    (x : ℝ × ℝ) (hx : x.1 ∈ Ioo s₀ s₁) :
    sphere3.dbar jStd (p1NGl β a W) (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 := by
  set n : ℤ := ⌊x.2⌋
  set t : ℝ := x.2 - n
  have ht0 : 0 ≤ t := sub_nonneg.2 (Int.floor_le x.2)
  have ht1 : t < 1 := by have := Int.lt_floor_add_one x.2; simp only [t, n]; linarith
  have hw : expPolar (x.1 + 1, x.2) = expPolar (x.1 + 1, t) := by
    have e := expPolar_add_int (x.1 + 1) t n
    have e2 : t + (n : ℝ) = x.2 := by simp only [t]; ring
    rw [e2] at e
    exact e
  rw [hw]
  have hx' : ((x.1, t) : ℝ × ℝ).1 ∈ Ioo s₀ s₁ := hx
  refine (p1bw6_dbar_neck_iff a (x.1, t) (hev (x.1, t) hx')
    ((hg (x.1, t) hx').differentiableAt (by norm_num))).2 ?_
  rcases ht0.lt_or_eq with ht | ht
  · exact hcr (x.1, t) hx ⟨ht, ht1⟩
  · rw [← ht]
    have hg0 : ContDiffAt ℝ 1 (p1bw6g β a W) (expPolar (x.1 + 1, 0)) := hg (x.1, 0) hx
    refine (g3_cyl_iff (g := p1bw6g β a W) (x := (x.1, 0)) p1ncJ0_sq
      (hg0.differentiableAt (by norm_num))).2 ?_
    refine p1bw6_holo_of_near hg0 fun t' ht' v => ?_
    exact (g3_cyl_iff (g := p1bw6g β a W) (x := (x.1, t')) p1ncJ0_sq
      ((hg (x.1, t') hx).differentiableAt (by norm_num))).1 (hcr (x.1, t') hx ht') v

/-- **The Cauchy–Riemann equation of `F` at a point where the glued map is holomorphic.** -/
theorem p1bw6_cr_of_dbar (x : ℝ × ℝ)
    (hev : p1NGl β a W =ᶠ[𝓝 (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))]
      (φp).symm ∘ p1bw6H β a W)
    (hg : DifferentiableAt ℝ (p1bw6g β a W) (expPolar (x.1 + 1, x.2)))
    (h : sphere3.dbar jStd (p1NGl β a W) (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0) :
    fderiv ℝ (p1bw6F β a W) x (1, 0) + p1ncJ0 (fderiv ℝ (p1bw6F β a W) x (0, 1)) = 0 :=
  (p1bw6_dbar_neck_iff a x hev hg).1 h

/-- **Elliptic regularity of the reading in the neck**: if, on an open set `V` of `ℝ²`,
`⊕_a W = φ⁻¹ ∘ H` near the points `χ⁻¹(e^{-2π(x₁ + 1 + i x₂)})`, `g` is differentiable at
`e^{-2π(x₁ + 1 + i x₂)}` and the glued map is holomorphic there, then `F` is `C^∞` on `V`
(`GWMemoir.p1bz5_contDiffOn_of_cyl`). -/
theorem p1bw6_contDiffOn_F {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hev : ∀ x ∈ V, p1NGl β a W =ᶠ[𝓝 (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))]
      (φp).symm ∘ p1bw6H β a W)
    (hg : ∀ x ∈ V, DifferentiableAt ℝ (p1bw6g β a W) (expPolar (x.1 + 1, x.2)))
    (h0 : ∀ x ∈ V,
      sphere3.dbar jStd (p1NGl β a W) (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0) :
    ContDiffOn ℝ ∞ (p1bw6F β a W) V :=
  p1bz5_contDiffOn_of_cyl (finrank_euclideanSpace_fin) p1ncJ0_sq hV
    (fun x hx => p1bw6_differentiableAt_F a (hg x hx))
    (fun x hx => p1bw6_cr_of_dbar a x (hev x hx) (hg x hx) (h0 x hx))

end Neck

/-! ## 5. The far and the ghost regions -/

section Regions

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) {W : twoSpheres.S → S2}

include hβ in
/-- **On the far region `∂̄` of the glued map is that of `W` on the first sphere.** -/
theorem p1bw6_dbar_far {y : S2}
    (h : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) :
    sphere3.dbar jStd (p1NGl β a W) y = twoSpheres.dbar jStd W (Sum.inl y) :=
  (g3_dbar_congr (g3_gl_far_ev hβ a W h)).trans (p1nc_dbar_inl W y).symm

/-- The partner point `Θ_a y` is `m_c y`, for `y ≠ -e₂`. -/
lemma p1bw6_theta_eq {y : S2} (hy : y ≠ -pt 2) :
    p1cgTheta a y = g3Inv (nodeSa_c_ne_zero a) y := by
  by_cases h0 : nodeU_chart y = 0
  · rw [(nodeSa_chi_eq_zero_iff hy).1 h0, p1cgTheta_pt2, g3Inv_pt2]
  · rw [p1cgTheta_of a hy h0, g3Inv_of _ hy h0]

include hβ in
/-- **On the ghost region the glued map is `W ∘ inr ∘ m_c`**, where that value avoids `-e₂`. -/
theorem p1bw6_gl_ghost {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)))
    (hW : W (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y)) ≠ -pt 2) :
    p1NGl β a W y = W (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y)) := by
  have hχ : ‖nodeU_chart y‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
    rw [g3_norm_chi hy]; linarith
  rw [← p1bw6_theta_eq a hy] at hW ⊢
  exact p1cg_gl_inner hβ a W hy hχ hW

include hβ in
lemma p1bw6_gl_ghost_ev {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)))
    (hW : ∀ᶠ y' in 𝓝 y, W (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y')) ≠ -pt 2) :
    p1NGl β a W =ᶠ[𝓝 y] (W ∘ Sum.inr) ∘ g3Inv (nodeSa_c_ne_zero a) := by
  filter_upwards [hW, (p1ng_isOpen_disc _).mem_nhds (show y ∈ {y : S2 | y ≠ -pt 2 ∧
    ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))} from ⟨hy, hr⟩)]
    with y' h1 h2
  exact p1bw6_gl_ghost hβ a h2.1 h2.2 h1

include hβ in
/-- **`∂̄` of the glued map on the ghost region**: `∂̄(⊕_a W)(y) = 0` iff
`∂̄(W ∘ inr)(m_c y) = 0`, where `W ∘ inr` is differentiable at `m_c y`. -/
theorem p1bw6_dbar_ghost_iff {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)))
    (hW : ∀ᶠ y' in 𝓝 y, W (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y')) ≠ -pt 2)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (W ∘ Sum.inr)
      (g3Inv (nodeSa_c_ne_zero a) y)) :
    sphere3.dbar jStd (p1NGl β a W) y = 0 ↔
      twoSpheres.dbar jStd W (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y)) = 0 := by
  set m := g3Inv (nodeSa_c_ne_zero a)
  have e := nb_dbar_comp_holo m (g3Inv_holo _) (u := W ∘ Sum.inr)
    (w := (W ∘ Sum.inr) ∘ m) rfl (y := y) hd
  have e2 : twoSpheres.dbar jStd W (Sum.inr (m y)) = sphere3.dbar jStd (W ∘ Sum.inr) (m y) :=
    p1nc_dbar_inr W (m y)
  rw [g3_dbar_congr (p1bw6_gl_ghost_ev hβ a hy hr hW), e, e2]
  constructor
  · intro h
    ext1 v
    obtain ⟨u, hu⟩ := g3_mfderiv_surj m (m y) v
    rw [m.symm_apply_apply] at hu
    have := congrArg (fun T : E2 →L[ℝ] E2 => T u) h
    rw [← hu]
    exact this
  · intro h
    ext1 v
    exact congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) m y v)) h

/-- **The far points of the second sphere come from the ghost region**: if `z = -e₂` or
`‖φ z‖ > 2 e^{-πR}`, then `m_c⁻¹ z ≠ -e₂` and `‖φ(m_c⁻¹ z)‖ < 2 e^{-2π(R/2 + 2)}`. -/
lemma p1bw6_ghost_pt {z : S2}
    (hz : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp z‖) :
    (g3Inv (nodeSa_c_ne_zero a)).symm z ≠ -pt 2 ∧
      ‖φp ((g3Inv (nodeSa_c_ne_zero a)).symm z)‖ <
        2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
  set R := glLength a
  set m := g3Inv (nodeSa_c_ne_zero a)
  by_cases hyn : z = -pt 2
  · have e : m.symm z = pt 2 := by
      rw [hyn, ← g3Inv_pt2 (nodeSa_c_ne_zero a)]; exact m.symm_apply_apply _
    rw [e, p1ng_phi_pt2, norm_zero]
    exact ⟨pt_ne_neg 2, by positivity⟩
  · have hy' : 2 * Real.exp (-Real.pi * R) < ‖φp z‖ := hz.resolve_left hyn
    have hχ : Real.exp (-Real.pi * R) < ‖nodeU_chart z‖ := by
      rw [g3_norm_chi hyn]; linarith
    have h0 : nodeU_chart z ≠ 0 := by
      intro h; rw [h, norm_zero] at hχ; linarith [Real.exp_pos (-Real.pi * R)]
    set q := nodeU_chart.symm (nodeSa_c a / nodeU_chart z)
    have hq : q ≠ -pt 2 := nodeSa_chi_symm_ne _
    have hcq : nodeU_chart q = nodeSa_c a / nodeU_chart z := nodeSa_chi_chi_symm _
    have hq0 : nodeU_chart q ≠ 0 := by
      rw [hcq]; exact div_ne_zero (nodeSa_c_ne_zero a) h0
    have hmq : m q = z := by
      rw [g3Inv_of _ hq hq0, hcq, div_div_cancel₀ (nodeSa_c_ne_zero a),
        nodeSa_chi_symm_chi hyn]
    have e : m.symm z = q := by rw [← hmq]; exact m.symm_apply_apply _
    rw [e]
    refine ⟨hq, ?_⟩
    rw [p1ng_norm_phi hq, hcq, norm_div, nodeSa_norm_c]
    have hpos := Real.exp_pos (-Real.pi * R)
    have e2 : Real.exp (-2 * Real.pi * (R + 2)) =
        Real.exp (-2 * Real.pi * (R / 2 + 2)) * Real.exp (-Real.pi * R) := by
      rw [← Real.exp_add]; ring_nf
    have hq' : 0 < ‖nodeU_chart z‖ := by linarith
    rw [e2, mul_div_assoc]
    have := Real.exp_pos (-2 * Real.pi * (R / 2 + 2))
    have h3 : Real.exp (-Real.pi * R) / ‖nodeU_chart z‖ < 1 := (div_lt_one hq').2 hχ
    nlinarith

end Regions

/-! ## 6. The hypotheses are satisfiable -/

section Sat

/-- **The constant pair `e₂`**: `W ∘ inl` and `W ∘ inr ∘ m_c` avoid `-e₂` everywhere, `W ∘ inr`
is differentiable, and `g = 0` is `C^∞`. -/
theorem p1bw6_const_sat (β : ℝ → ℝ) (a : ℂ) :
    (∀ y : S2, ∀ᶠ y' in 𝓝 y, (fun _ : twoSpheres.S => (pt 2 : S2)) (Sum.inl y') ≠ -pt 2) ∧
    (∀ y : S2, ∀ᶠ y' in 𝓝 y, (fun _ : twoSpheres.S => (pt 2 : S2))
      (Sum.inr (g3Inv (nodeSa_c_ne_zero a) y')) ≠ -pt 2) ∧
    (∀ y : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      ((fun _ : twoSpheres.S => (pt 2 : S2)) ∘ Sum.inr) y) ∧
    ContDiff ℝ ∞ (p1bw6g β a (fun _ : twoSpheres.S => (pt 2 : S2))) := by
  refine ⟨fun _ => Eventually.of_forall fun _ => pt_ne_neg 2,
    fun _ => Eventually.of_forall fun _ => pt_ne_neg 2,
    fun _ => mdifferentiableAt_const, ?_⟩
  have e : p1bw6g β a (fun _ : twoSpheres.S => (pt 2 : S2)) = fun _ => 0 := by
    funext u
    change nodeSec_G β a (fun _ => φp (pt 2 : S2)) (nodeU_chart.symm u) = 0
    rw [p1ng_phi_pt2]
    exact p1cg_G_zero β a _
  rw [e]
  exact contDiff_const

/-- **`W = exp_{u₀}(η)` avoids `-e₂` near the node of the first sphere**: near every `y ≠ -e₂`
with `‖φ y‖ < 1`. -/
theorem p1bw6_pre_inl_ev (η : Section E2 twoSpheres) {y : S2} (hy : y ≠ -pt 2)
    (h1 : ‖φp y‖ < 1) : ∀ᶠ y' in 𝓝 y, p1NPre p1NLoc η (Sum.inl y') ≠ -pt 2 := by
  filter_upwards [(p1ng_isOpen_disc 1).mem_nhds (show y ∈ {y : S2 | y ≠ -pt 2 ∧
    ‖φp y‖ < 1} from ⟨hy, h1⟩)] with y' hy'
  rw [p1nc_main_chart η (p1ng_mem_source hy'.1) hy'.2]
  exact p1ng_symm_ne _

end Sat

end GWMemoir
