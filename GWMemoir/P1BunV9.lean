import GWMemoir.P1BunV8
import GWMemoir.P1Mob9
import GWMemoir.P1Fin7

/-!
# The glued maps stay in the hemispheres of the identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the gluing), Lemma 3.17
(pp. 72–74).

For a small section `η` and every gluing parameter `0 < |a| < 1/2` the glued map `G_{a,η}` of a
ghost bubble satisfies `⟪z, G(z)⟫ > 0` for all `z ∈ S²`: away from the neck `G` is `C⁰`-close to
the identity, and on the neck `z` and `G(z)` both lie near the nodal point.  The same holds for the
gluing at two nodes of the chain of three spheres.

* **`p1bvg_inner_pos`**: the inner product of two points of `S²` in a stereographic chart;
* `P1bvgClose`, **`p1bvg_hemi`**: the criterion for the glued map;
* **`p1bvg_exists_rad`**, **`p1bvg_exists_radC`**: small sections satisfy it;
* `P1bvgHemi`, **`p1bvg_small_hemi`**: the condition on a family, which holds for small sizes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-! ## 1. The inner product in a stereographic chart -/

/-- **`⟪σ⁻¹x, σ⁻¹y⟫ > 0`** when `8 |x - y|² < (4 + |x|²)(4 + |y|²)`. -/
theorem p1bvg_inner_pos (v : S2) {x y : E2}
    (h : 8 * ‖x - y‖ ^ 2 < (4 + ‖x‖ ^ 2) * (4 + ‖y‖ ^ 2)) :
    (extChartAt 𝓘(ℝ, E2) v).symm y ∈ ncM_hemi ((extChartAt 𝓘(ℝ, E2) v).symm x) := by
  change 0 < ⟪chartInv v x, chartInv v y⟫
  have hn : ∀ w : E2, ‖chartV v w‖ ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [← real_inner_self_eq_norm_sq, inner_chartV, real_inner_self_eq_norm_sq]
  have hv : ⟪((-v : S2) : E3), ((-v : S2) : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  have h1 := chartV_perp v x
  have h2 : ⟪((-v : S2) : E3), chartV v y⟫ = 0 := by rw [real_inner_comm]; exact chartV_perp v y
  have hs := norm_sub_sq_real x y
  rw [chartInv_eq, chartInv_eq, stereoInvFunAux_apply, stereoInvFunAux_apply, hn, hn]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h1, h2, hv,
    inner_chartV, RCLike.conj_to_real, mul_zero, add_zero, zero_add, mul_one]
  have hx : 0 < ‖x‖ ^ 2 + 4 := by positivity
  have hy : 0 < ‖y‖ ^ 2 + 4 := by positivity
  refine mul_pos (inv_pos.2 hy) ?_
  have e : 4 * ((‖x‖ ^ 2 + 4)⁻¹ * (4 * ⟪x, y⟫)) +
      (‖y‖ ^ 2 - 4) * ((‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4)) =
      (‖x‖ ^ 2 + 4)⁻¹ * (16 * ⟪x, y⟫ + (‖y‖ ^ 2 - 4) * (‖x‖ ^ 2 - 4)) := by ring
  rw [e]
  refine mul_pos (inv_pos.2 hx) ?_
  nlinarith

/-- Points of `S²` at chart distance `< 1` have positive inner product. -/
lemma p1bvg_hemi_of_chart (v : S2) {z w : S2} (hz : z ∈ (extChartAt 𝓘(ℝ, E2) v).source)
    (hw : w ∈ (extChartAt 𝓘(ℝ, E2) v).source)
    (h : ‖extChartAt 𝓘(ℝ, E2) v w - extChartAt 𝓘(ℝ, E2) v z‖ < 1) : w ∈ ncM_hemi z := by
  have h' := p1bvg_inner_pos v (x := extChartAt 𝓘(ℝ, E2) v z) (y := extChartAt 𝓘(ℝ, E2) v w) (by
    rw [norm_sub_rev]
    have h1 := norm_nonneg (extChartAt 𝓘(ℝ, E2) v w - extChartAt 𝓘(ℝ, E2) v z)
    nlinarith [sq_nonneg ‖extChartAt 𝓘(ℝ, E2) v z‖, sq_nonneg ‖extChartAt 𝓘(ℝ, E2) v w‖,
      mul_nonneg (sq_nonneg ‖extChartAt 𝓘(ℝ, E2) v z‖) (sq_nonneg ‖extChartAt 𝓘(ℝ, E2) v w‖)])
  rwa [(extChartAt 𝓘(ℝ, E2) v).left_inv hz, (extChartAt 𝓘(ℝ, E2) v).left_inv hw] at h'

/-! ## 2. The criterion -/

/-- **Closeness to `(id, e₂)`**: the first component is close to the identity in the charts at `e₂`
and `-e₂` on the closed hemispheres, the second to `e₂` in the chart at `e₂`. -/
structure P1bvgClose (W : twoSpheres.S → S2) : Prop where
  near : ∀ y : S2, y ≠ -pt 2 → ‖φp y‖ ≤ 2 → W (Sum.inl y) ∈ (φp).source ∧
    ‖φp (W (Sum.inl y)) - φp y‖ < 1
  far : ∀ x : E2, ‖x‖ ≤ 2 → W (Sum.inl ((ψm).symm x)) ≠ pt 2 ∧
    ‖ψm (W (Sum.inl ((ψm).symm x))) - x‖ < 1
  ghost : ∀ w : S2, ‖φp (W (Sum.inr w))‖ < 1

/-- The first component stays in the hemispheres of the identity. -/
lemma P1bvgClose.inl {W : twoSpheres.S → S2} (h : P1bvgClose W) (z : S2) :
    W (Sum.inl z) ∈ ncM_hemi z := by
  by_cases h1 : z ≠ -pt 2 ∧ ‖φp z‖ ≤ 2
  · obtain ⟨a, b⟩ := h.near z h1.1 h1.2
    exact p1bvg_hemi_of_chart _ (p1ng_mem_source h1.1) a b
  · have h2 : z ≠ pt 2 := fun e => h1 (by
      rw [e]
      exact ⟨pt_ne_neg 2, by rw [p1ng_phi_pt2, norm_zero]; norm_num⟩)
    have hs : z ∈ (ψm).source := by
      have := p1ns_mem_source (x := -(pt 2 : S2)) (y := z) (by rwa [neg_neg])
      exact this
    have hx : ‖ψm z‖ ≤ 2 := by
      by_cases h3 : z = -pt 2
      · rw [h3, p1ngA_chart_self, norm_zero]; norm_num
      · have hm := p1ngA_norm_mul h2 h3
        have h4 : 2 < ‖φp z‖ := not_le.1 fun hc => h1 ⟨h3, hc⟩
        by_contra hc
        push Not at hc
        nlinarith
    obtain ⟨a, b⟩ := h.far _ hx
    rw [(ψm).left_inv hs] at a b
    exact p1bvg_hemi_of_chart (-(pt 2 : S2)) hs
      (p1ns_mem_source (x := -(pt 2 : S2)) (by rwa [neg_neg])) b

/-- **The glued map stays in the hemispheres of the identity.** -/
theorem p1bvg_hemi {W : twoSpheres.S → S2} (h : P1bvgClose W) {a : ℂ} (ha : a ∈ t4kΛ) (z : S2) :
    p1NGl stdCutoff a W z ∈ ncM_hemi z := by
  by_cases hz : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp z‖
  · rw [p1NGl_of_far isCutoff_stdCutoff a W hz]; exact h.inl z
  push Not at hz
  obtain ⟨h2, hle⟩ := hz
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hx : ‖φp z‖ < 2 / 7 := by linarith [p1ns_exp_lt]
  rw [p1NGl]
  split_ifs with hc
  · exact h.inl z
  have hzs : z ∈ (φp).source := p1ng_mem_source h2
  have key := p1bvg_inner_pos (pt 2) (x := φp z)
    (y := nodeSec_G stdCutoff a (fun x => φp (W x)) z) (by
    have hb0 := nodeSec_b_mem isCutoff_stdCutoff (R := glLength a) (w := nodeU_chart z)
    have h1 := (h.near z h2 (by linarith)).2
    have h1' : ‖φp (W (Sum.inl z))‖ ≤ 1 + 2 / 7 := by
      have := norm_le_norm_add_norm_sub (φp z) (φp (W (Sum.inl z)))
      rw [norm_sub_rev] at this
      linarith
    have hy : ‖nodeSec_G stdCutoff a (fun x => φp (W x)) z‖ ≤ 9 / 7 := by
      rw [p1cg_G_eq stdCutoff a _ h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0.1,
        Real.norm_of_nonneg (by linarith [hb0.2])]
      have h3 := (h.ghost (p1cgTheta a z)).le
      nlinarith [hb0.1, hb0.2]
    set Y := nodeSec_G stdCutoff a (fun x => φp (W x)) z
    have ht := norm_sub_le (φp z) Y
    have h5 := norm_nonneg (φp z)
    have h6 := norm_nonneg Y
    have h7 := norm_nonneg (φp z - Y)
    have h8 : ‖φp z - Y‖ ^ 2 ≤ (2 / 7 + ‖Y‖) ^ 2 := by gcongr; linarith
    nlinarith [mul_nonneg (sq_nonneg ‖φp z‖) (sq_nonneg ‖Y‖)])
  rwa [(φp).left_inv hzs] at key

/-! ## 3. Small sections -/

section Small

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **Small sections of `E_{u₀}` satisfy the criterion.** -/
theorem p1bvg_exists_rad (hs0 : ∀ j, 1 ≤ A.s0 j) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      P1bvgClose (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) := by
  obtain ⟨r₁, hr₁, h1⟩ := p1nf_exists_close hA δ h0 hmono
  obtain ⟨r₂, hr₂, h2⟩ := p1nf_exists_far hA δ h0 hmono (fun j => zero_le_one.trans (hs0 j))
    one_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hc1 := h1 _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hc2 := h2 _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  refine ⟨fun y hy hy2 => hc1 _ (inl_mem_p1nfC.2 ⟨hy, hy2⟩),
    fun x hx => ⟨(hc2 x hx).1, (hc2 x hx).2.1⟩, fun w => ?_⟩
  have h := (hc1 _ (inr_mem_p1nfC w)).2
  rwa [p1NFold_inr, p1ng_phi_pt2, sub_zero] at h

end Small

section SmallC

variable (C : NTChart chain3 ntCentre3)

/-- **Small sections of the corner chart satisfy the criterion** for the section on two spheres,
for every second gluing parameter. -/
theorem p1bvg_exists_radC :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ a₂ : ℂ,
      P1bvgClose (p1NPre p1NLoc (p1bvcEta a₂ (ntKEta C x))) := by
  obtain ⟨r₁, hr₁, h1⟩ := ntoc_exists_close_phi C p1NLoc ntocStd_ntCentre3
  obtain ⟨r₂, hr₂, h2⟩ := ntoc_exists_far C p1NLoc ntocStd_ntCentre3 p1co_zero_mem_main one_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx a₂ => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntKEta_spec C x
  have hc1 := h1 _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hc2 := h2 _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  have hg : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ w : S2,
      ‖φp (p1cgCmp (p1byU (ntKEta C x)) v w)‖ < 1 := fun v hv w => by
    have hvm : v ∉ ntCentre3.main := fun h => hv (by simpa [ntCentre3] using h)
    have hf : ntCentre3.fold (NTSph.comp chain3.k v w) = pt 2 := p1ci_fold_ghost hv w
    have hm : NTSph.comp chain3.k v w ∈ ntocCl ntCentre3 := mem_ntocCl_ghost hvm w
    have h := (hc1 _ hm).2
    rwa [hf, p1ng_phi_pt2, sub_zero] at h
  refine ⟨fun y hy hy2 => ?_, fun x hx => ?_, fun w => ?_⟩
  · rw [p1bvc_pre_inl]
    have h := hc1 _ ((mem_ntocCl_main p1co_zero_mem_main).2 ⟨hy, hy2⟩)
    have hf : ntCentre3.fold (NTSph.comp chain3.k 0 y) = y := by
      rw [ntCentre3.fold_comp_apply, ntocStd_ntCentre3 0 p1co_zero_mem_main, id]
    rw [hf] at h
    exact h
  · rw [p1bvc_pre_inl]
    exact ⟨(hc2 x hx).1, (hc2 x hx).2.1⟩
  · rw [p1bvc_pre_inr, p1cgGl01_inr, p1NGl]
    split_ifs with hw
    · exact hg 1 (by decide) _
    · rw [(φp).right_inv (by rw [S2_target]; exact mem_univ _),
        p1cg_G_eq stdCutoff a₂ _ fun h => hw (Or.inl h)]
      have hb0 := nodeSec_b_mem isCutoff_stdCutoff (R := glLength a₂)
        (w := nodeU_chart (gwIso_R w))
      set b := nodeSec_b stdCutoff (glLength a₂) (nodeU_chart (gwIso_R w))
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0.1,
        Real.norm_of_nonneg (by linarith [hb0.2])]
      have h3 : ‖φp (p1cgW2 (p1byU (ntKEta C x)) (Sum.inl (gwIso_R w)))‖ < 1 := hg 1 (by decide) _
      have h4 : ‖φp (p1cgW2 (p1byU (ntKEta C x)) (Sum.inr (p1cgTheta a₂ (gwIso_R w))))‖ < 1 :=
        hg 2 (by decide) _
      rcases hb0.1.eq_or_lt with h5 | h5
      · rw [← h5]; simpa using h4
      · nlinarith [hb0.2]

end SmallC

/-! ## 4. The atlas at a glued point -/

section Near

variable {d : ℝ} {χ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {p : p1Conf3}
  {α : StableMap omS2 3 3 d}

/-- **An atlas adapted to a stable map** which is `C⁰`-close to `M_p ∘ χ`. -/
theorem p1bvg_exists_near (φ : α.dom.Iso sphere3) (h : ∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y)) :
    ∃ A' : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A' ∧ P1bvgNear χ p A' α := by
  have hc : Continuous fun z : S2 => p1bvgT p φ (χ.symm z) :=
    ((contMDiff_p1MobInv_left p).continuous.comp
      (α.continuous.comp φ.symm.φ.continuous)).comp χ.symm.continuous
  obtain ⟨A', h1, h2⟩ := p1bvg_exists_atlas hc fun z => by
    have := h (χ.symm z)
    rwa [χ.apply_symm_apply] at this
  exact ⟨A', h1, φ, h, h2⟩

/-- **At a glued point**: `χ = Θ`, `p = c`. -/
theorem P1bvgPt.exists_near {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach}
    {Rp : Form E2 X → Y 0 → Prop} {An : Form E2 X → Prop}
    {dn : Form E2 X → Form E2 twoSpheres} {up : Form E2 twoSpheres → Form E2 X}
    {PY : Y 0 → Y 0} {c : p1Conf3} {a : ℂ} {η : Section E2 twoSpheres} {L : Type 1}
    {rd : L → Y 0} {RpR : L → Form E2 α.dom → Prop}
    {E : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {Fm : Form E2 sphere3 → Form E2 X}
    {An₀ : Form E2 sphere3 → Prop} (K : P1bvgPt Rp An dn up PY c a χ η α rd RpR E Fm An₀)
    (h : P1bvgClose (p1NPre p1NLoc η)) :
    ∃ A' : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A' ∧ P1bvgNear χ c A' α := by
  obtain ⟨φ⟩ := K.dom
  refine p1bvg_exists_near φ fun y => ?_
  rw [K.T_eq φ y, p1bvgConf_mob, p1MobInv_p1Mob]
  exact p1bvg_hemi h K.ha (χ y)

end Near

/-! ## 5. The condition on a family -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The sections of the nodal charts of `D` are close to `u₀`.** -/
structure P1bvgHemi : Prop where
  N : ∀ s j, ∀ u : (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN) 0, ‖u‖ < D.rN s j →
    P1bvgClose (p1NPre p1NLoc (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN u))
  T : ∀ j, ∀ u : (ntEuSc D.CT) 0, ‖u‖ < D.rT j → P1bvgClose (p1NPre p1NLoc (ntKEta D.CT u))
  C : ∀ s j, ∀ u : (ntEuSc D.CC) 0, ‖u‖ < D.rC s j → ∀ a₂ : ℂ,
    P1bvgClose (p1NPre p1NLoc (p1bvcEta a₂ (ntKEta D.CC u)))

/-- **The condition holds on all families with small sizes.** -/
theorem p1bvg_small_hemi : P1faSmall fun F => P1bvgHemi F.D := by
  obtain ⟨r₁, hr₁, h1⟩ := p1bvg_exists_rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    p1mob9_hDN fun j => (p1mob9_h1N j).ge
  obtain ⟨r₂, hr₂, h2⟩ := p1bvg_exists_rad (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) fun j => (p1mob9_hT1 j).ge
  obtain ⟨r₃, hr₃, h3⟩ := p1bvg_exists_radC (p1gCC p1mob8CC p1mob8CT)
  refine ⟨{ p1faOne with
    N := fun _ _ => r₁, hN := fun _ _ => hr₁
    T := fun _ _ => r₂, hT := fun _ _ _ _ => hr₂
    C := fun _ _ => r₃, hC := fun _ _ => hr₃ }, fun F hF => ⟨fun s j => ?_, fun j => ?_,
      fun s j => ?_⟩⟩
  · have key : ∀ {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
        {CT : NTChart sphTree2 ntCentre2} (hA : IsStdNeck A)
        (hD : P1NDense hA CT.δ CT.h0 CT.hmono), A = ntA2 p1mob8CN → CT = p1mob8CT →
        ∀ u : (p1NEuSc hA CT.δ CT.h0 CT.hmono hD) 0, ‖u‖ < r₁ →
          P1bvgClose (p1NPre p1NLoc (p1NEta hA CT.δ CT.h0 CT.hmono hD u)) := by
      rintro _ _ hA hD rfl rfl
      exact h1
    exact fun u hu => key F.D.hA F.D.hDN (p1mob9_A_eq F.NF hF.CN) hF.CT u
      (hu.trans_le (hF.rN s j))
  · have key : ∀ {CT : NTChart sphTree2 ntCentre2} (hle : P1NBLe CT), CT = p1mob8CT →
        ∀ u : (ntEuSc CT) 0, ‖u‖ < r₂ → P1bvgClose (p1NPre p1NLoc (ntKEta CT u)) := by
      rintro _ hle rfl u hu
      rw [← p1bw_kEta p1mob8CT hle u]
      exact h2 _ (by rw [p1nb_norm_incl]; exact hu)
    exact fun u hu => key F.D.hle hF.CT u (hu.trans_le (hF.rT j))
  · have key : ∀ {CC : NTChart chain3 ntCentre3}, CC = p1gCC p1mob8CC p1mob8CT →
        ∀ u : (ntEuSc CC) 0, ‖u‖ < r₃ → ∀ a₂ : ℂ,
          P1bvgClose (p1NPre p1NLoc (p1bvcEta a₂ (ntKEta CC u))) := by
      rintro _ rfl
      exact h3
    exact fun u hu => key (by change p1gCC F.D.CC₀ F.D.CT = _; rw [hF.CC₀, hF.CT]) u
      (hu.trans_le (hF.rC s j))

end Fam

end GWMemoir
