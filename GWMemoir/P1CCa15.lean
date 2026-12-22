import GWMemoir.P1CCa14

/-!
# The corner charts near two nodes: tools for the relation of the glued maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a stable map on the chain `A – B – C`.

* `p1cc_ht_near`: a family of Möbius maps, equal to the identity at `κ₀`, changes heights by less
  than `ε` near `κ₀`;
* `p1cc_gl_low`, `p1cc_gl_ghost`: the values of `⊕_a W` away from the neck;
* **`p1cc_gl_rel`**: the relation `⊕_{a'} W' = g ∘ ⊕_a W ∘ D` at the points which are not over the
  excluded part of the second sphere, from the relations on the two spheres and on the neck;
* **`p1cc_neck_X`**: the reading at the node of a section which agrees on the main sphere with a
  small one and is small on the ghost sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Heights -/

/-- **A family of Möbius maps near the identity changes the heights by less than `ε`.** -/
theorem p1cc_ht_near {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]
    [FiniteDimensional ℝ Pa] {Λ : Set Pa} {cf : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (h : ∀ y, p1nf4Mu cf κ₀ y = y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ in 𝓝 κ₀, ∀ y : S2, |p1nsHt (p1Mob (cf κ) y) - p1nsHt y| < ε := by
  have hK : IsCompact (univ : Set S2) := isCompact_univ
  have key := hK.eventually_forall_of_forall_eventually (x₀ := κ₀)
    (P := fun κ y => |p1nsHt (p1nf4Mu cf κ y) - p1nsHt y| < ε) fun y _ => by
      have hc : ContinuousAt (fun q : Pa × S2 => p1nsHt (p1nf4Mu cf q.1 q.2)) (κ₀, y) :=
        contMDiff_p1nsHt.continuous.continuousAt.comp
          (contMDiffAt_p1nf4Mu hcf hκ₀ y).continuousAt
      have hc2 : ContinuousAt (fun q : Pa × S2 => p1nsHt q.2) (κ₀, y) :=
        (contMDiff_p1nsHt.continuous.comp continuous_snd).continuousAt
      refine (hc.sub hc2).abs.eventually (gt_mem_nhds ?_)
      change |p1nsHt (p1nf4Mu cf κ₀ y) - p1nsHt y| < ε
      rw [h y, sub_self, abs_zero]; exact hε
  filter_upwards [key] with κ hκ y
  exact hκ y (mem_univ y)

/-- `c/z = c · (1/z)`. -/
lemma p1cc_inv_eq (a : ℂ) (z : S2) : p1ng1Inv (nodeSa_c a) z = p1cgSc a (gwIso_R z) := by
  by_cases h2 : z = -pt 2
  · rw [h2, p1ng1_inv_neg, gwIso_R_neg_pt2, p1cgSc_pt2]
  · by_cases h0 : nodeU_chart z = 0
    · rw [(nodeSa_chi_eq_zero_iff h2).1 h0, gwIso_R_pt2, p1cgSc_neg, p1ng1Inv,
        nodeSaMfd_mob_pole nodeSa_pt2_ne_neg (by rw [p1ce_chi_pt2]; simp)]
    · rw [p1ng1_inv_of _ h2 h0]
      conv_rhs => rw [← nodeSa_chi_symm_chi h2, p1cg_R_chi h0, p1cgSc_chi]
      rw [div_eq_mul_inv]

lemma p1cc_pt_ne (s t : ℝ) : p1ng1Pt s t ≠ pt 2 := fun h => by
  have h1 := congrArg nodeU_chart h
  rw [p1ng1Pt, nodeSa_chi_chi_symm, p1ce_chi_pt2] at h1
  exact expPolar_ne_zero _ h1

/-! ## 2. The glued map away from the neck -/

section Gl

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (W : twoSpheres.S → S2) {b : ℝ}
  (hb : b + 1 ≤ glLength a / 2)

include hβ hb in
/-- **On the second sphere**: `⊕_a W (c/z) = W(inr z)` for `z` low, if `W(inr z) ≠ -e₂`. -/
theorem p1cc_gl_ghost {z : S2} (hz : p1nsHt z < p1nsHt (p1ng1Pt b 0))
    (hW : W (Sum.inr z) ≠ -pt 2) :
    p1NGl β a W (p1ng1Inv (nodeSa_c a) z) = W (Sum.inr z) := by
  have hz2 : z ≠ pt 2 := fun e => by
    rw [e, p1nsHt_pt2] at hz
    exact absurd hz (not_lt.2 (p1ng1_ht_lt_one (p1cc_pt_ne _ _)).le)
  have hθ : p1cgTheta a (p1cgSc a (gwIso_R z)) = z := by rw [p1cgTheta_Sc, gwIso_R_R]
  have hR : gwIso_R z ≠ -pt 2 := fun e => hz2 (by rw [← gwIso_R_R z, e, gwIso_R_neg_pt2])
  rw [p1cc_inv_eq]
  have h := p1cg_gl_inner hβ a W (p1cgSc_ne a hR) ?_ (by rw [hθ]; exact hW)
  · rw [h, hθ]
  · rw [p1cgSc_chi_apply a hR, norm_mul, nodeSa_norm_c]
    by_cases h2 : z = -pt 2
    · rw [h2, gwIso_R_neg_pt2, p1ce_chi_pt2, norm_zero, mul_zero]; exact (Real.exp_pos _).le
    · have h := (p1ng1_ht_lt_iff h2 b).1 hz
      have h0 : 0 < ‖nodeU_chart z‖ := (Real.exp_pos _).trans h
      have e : nodeU_chart (gwIso_R z) = (nodeU_chart z)⁻¹ := by
        conv_lhs => rw [← nodeSa_chi_symm_chi h2]
        rw [p1cg_R_chi (norm_pos_iff.1 h0), nodeSa_chi_chi_symm]
      rw [e, norm_inv, ← div_eq_mul_inv, div_le_iff₀ h0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

end Gl

/-- **The relation of the glued maps at one node, on a part of the sphere.** -/
theorem p1cc_gl_rel {β : ℝ → ℝ} (hβ : IsCutoff β) {a a' : ℂ} (ha0' : a' ≠ 0) {b b₁ σ : ℝ}
    (hb : b + 1 ≤ glLength a / 2) (hb' : b₁ + 1 ≤ glLength a' / 2) (hσ : σ < b₁)
    {W W' : twoSpheres.S → S2} {g D C : S2 → S2}
    (h1 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → p1nsHt (D y) < p1nsHt (p1ng1Pt b 0))
    (h2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → p1nsHt (C y) < p1nsHt (p1ng1Pt b 0))
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c a') z) = p1ng1Inv (nodeSa_c a) (C z))
    {G₁ G : Set S2} (hT : ∀ y ∈ G₁, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) →
      W' (Sum.inl y) = g (W (Sum.inl (D y))))
    (hTg : ∀ z ∈ G, p1nsHt z < p1nsHt (p1ng1Pt b₁ 0) →
      W' (Sum.inr z) = g (W (Sum.inr (C z))))
    (hW : ∀ z, W (Sum.inr z) ≠ -pt 2) (hW' : ∀ z, W' (Sum.inr z) ≠ -pt 2)
    (hK : ∀ s ∈ Ioo σ (glLength a' - σ), ∀ t, p1NGl β a' W' (p1ng1Pt s t) =
      g (p1NGl β a W (D (p1ng1Pt s t)))) (y : S2)
    (hy₁ : p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → y ∈ G₁)
    (hy₂ : ∀ z, p1nsHt z < p1nsHt (p1ng1Pt b₁ 0) → y = p1ng1Inv (nodeSa_c a') z → z ∈ G) :
    p1NGl β a' W' y = g (p1NGl β a W (D y)) := by
  rcases p1ng1_three ha0' b₁ y with hy | ⟨s, t, hs, hs', e⟩ | ⟨z, hz, e⟩
  · rw [p1ng1_gl_low hβ _ hb' hy, p1ng1_gl_low hβ _ hb (h1 _ hy), hT _ (hy₁ hy) hy]
  · rw [e]
    exact hK s ⟨by linarith, by linarith⟩ t
  · have hz' := hy₂ z hz e
    rw [e, p1cc_gl_ghost hβ _ hb' hz (hW' z), hDC, p1cc_gl_ghost hβ _ hb (h2 z hz) (hW _)]
    exact hTg z hz' hz

/-- `⊕_a W (y)` depends only on `W(inl y)` and the value of `W` at the partner of `y`. -/
lemma p1cc_gl_congr (β : ℝ → ℝ) (a : ℂ) {W W' : twoSpheres.S → S2} {y : S2}
    (h1 : W (Sum.inl y) = W' (Sum.inl y))
    (h2 : W (Sum.inr (p1cgTheta a y)) = W' (Sum.inr (p1cgTheta a y))) :
    p1NGl β a W y = p1NGl β a W' y := by
  unfold p1NGl
  split_ifs with h
  · exact h1
  · have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    rw [p1cg_G_eq β a _ hy, p1cg_G_eq β a _ hy]
    simp only [h1, h2]

/-- A point other than `± e₂` lies on the neck coordinates. -/
lemma p1cc_exists_pt {y : S2} (h : y ≠ pt 2) (h' : y ≠ -pt 2) : ∃ s t, y = p1ng1Pt s t := by
  have h0 : nodeU_chart y ≠ 0 := fun e => h ((nodeSa_chi_eq_zero_iff h').1 e)
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
  exact ⟨p.1 - 1, p.2, by rw [p1ng1Pt, sub_add_cancel, hp, nodeSa_chi_symm_chi h']⟩

/-- The partner of a point of the neck lies on the upper half of the second sphere. -/
lemma p1cc_theta_pt {a : ℂ} {s : ℝ} (hs : s + 1 ≤ glLength a) (t : ℝ) :
    0 ≤ p1nsHt (p1cgTheta a (p1ng1Pt s t)) := by
  have h0 : nodeU_chart (p1ng1Pt s t) ≠ 0 := by
    rw [p1ng1Pt, nodeSa_chi_chi_symm]; exact expPolar_ne_zero _
  rw [p1cgTheta_of a (p1ng1_pt_ne s t) h0, p1nsHt_symm]
  have h1 : ‖nodeSa_c a / nodeU_chart (p1ng1Pt s t)‖ ≤ 1 := by
    rw [norm_div, nodeSa_norm_c, div_le_one (norm_pos_iff.2 h0), p1ng1Pt, nodeSa_chi_chi_symm,
      norm_expPolar]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h2 := norm_nonneg (nodeSa_c a / nodeU_chart (p1ng1Pt s t))
  exact div_nonneg (by nlinarith) (by positivity)

/-! ## 3. The reading at the node -/

section NeckX

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The hypotheses on the reading hold for small sections. -/
theorem p1cc_exists_neckHyp (hD : P1NDense hA δ h0 hmono) (hs0 : ∀ j, 1 ≤ A.s0 j) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      P1NFNeckHyp (p1NEta hA δ h0 hmono hD x) := by
  obtain ⟨r₁, hr₁, hsm⟩ := p1nz_exists_small p1NLoc (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  obtain ⟨r₂, hr₂, hcl⟩ := p1ng1_exists_close hA δ h0 hmono hs0 (ε := 1 / 4) (by norm_num)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hs := hsm _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hclo := hcl _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  exact ⟨p1ng1_continuous_pre hc, fun z hz => ⟨(hclo z hz).1, (hclo z hz).2.trans (by norm_num)⟩,
    fun x' hx' hq => p1nz_sobInvHloc_chart hA p1NLoc (M := fun q : S2 => q) contMDiff_id hc hrep
      hs hx' (pt 2) hq⟩

/-- A section which vanishes on the main sphere and is small on the ghost sphere has a reading. -/
theorem p1cc_neck_ghost (hD : P1NDense hA δ h0 hmono) (hs0 : ∀ j, 1 ≤ A.s0 j)
    (v : (p1NEuSc hA δ h0 hmono hD) 0)
    (h1 : ∀ y, p1NEta hA δ h0 hmono hD v (Sum.inl y) = 0)
    (h2 : ∀ y, ‖(p1NEta hA δ h0 hmono hD v (Sum.inr y) : E2)‖ < 1) :
    ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD v) ζ ∧
      ∀ y, ζ (Sum.inl y) = 0 := by
  obtain ⟨r, hr, h⟩ := p1cc_exists_neckHyp hA (δ := δ) (h0 := h0) (hmono := hmono) hD hs0
  obtain ⟨t, ht, htv⟩ : ∃ t : ℝ, 0 < t ∧ ‖t • v‖ < r := by
    refine ⟨r / (2 * (‖v‖ + 1)), by positivity, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀
      (by positivity)]
    nlinarith [norm_nonneg v]
  have ht0 := ht.ne'
  have e : p1NEta hA δ h0 hmono hD (t • v) = t • p1NEta hA δ h0 hmono hD v := by
    obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD v
    exact p1NEta_eq _ _ _ _ _ (hc.smul t) (hrep.smul t)
  have hN := p1nf_gluNeck hA hs0 (p1NEta_spec hA δ h0 hmono hD (t • v)).2.2.1 (h _ htv)
  have hl : ∀ y : S2, p1nfZeta (p1NEta hA δ h0 hmono hD (t • v)) (Sum.inl y) = 0 := fun y => by
    have e1 : p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (t • v)) (Sum.inl y) = y := by
      have e2 : p1NEta hA δ h0 hmono hD (t • v) (Sum.inl y) = 0 := by
        refine (congrFun e _).trans ?_
        exact (congrArg (fun w : E2 => t • w) (h1 y)).trans (smul_zero t)
      exact (congrArg (fun w : E2 => p1NLoc.ex ⟨y, w⟩) e2).trans (p1NLoc.ex_zero y)
    change p1nfTheta (Sum.inl y) • (φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (t • v))
      (Sum.inl y)) - φp y) = 0
    rw [e1, sub_self, smul_zero]
  have hg : ∀ y : S2, t⁻¹ • p1nfZeta (p1NEta hA δ h0 hmono hD (t • v)) (Sum.inr y) =
      p1NEta hA δ h0 hmono hD v (Sum.inr y) := fun y => by
    rw [p1nfZeta_inr, e]
    exact inv_smul_smul₀ ht0 (p1NEta hA δ h0 hmono hD v (Sum.inr y) : E2)
  refine ⟨fun z => t⁻¹ • p1nfZeta (p1NEta hA δ h0 hmono hD (t • v)) z,
    ⟨nodeQH_sobInvSec_smul hN.sob _, fun z => ?_, fun y hy hy' => ?_, hg⟩, fun y => ?_⟩
  · rcases z with y | y
    · rw [hl, smul_zero, norm_zero]; exact one_pos
    · rw [hg]; exact h2 y
  · rw [hl, smul_zero, h1]; exact (map_zero _).symm
  · exact (congrArg (fun w : E2 => t⁻¹ • w) (hl y)).trans (smul_zero _)

/-- **The reading at the node** of `η_v`, if `η_v = η_x` on the main sphere for a small `x` and
`‖η_v‖ ≤ 1/4` on the ghost sphere. -/
theorem p1cc_neck_X (hD : P1NDense hA δ h0 hmono) (hs0 : ∀ j, 1 ≤ A.s0 j) :
    ∃ r > 0, ∀ x v : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      (∀ y, p1NEta hA δ h0 hmono hD v (Sum.inl y) = p1NEta hA δ h0 hmono hD x (Sum.inl y)) →
      (∀ y, ‖(p1NEta hA δ h0 hmono hD v (Sum.inr y) : E2)‖ ≤ 1 / 4) →
      ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD v) ζ ∧
        ∀ z, ‖ζ z‖ ≤ 1 / 4 := by
  obtain ⟨r, hr, h⟩ := p1ng1_exists_neck hA δ h0 hmono hD hs0
  refine ⟨r, hr, fun x v hx hl hg => ?_⟩
  obtain ⟨ζ₁, hN₁, hζ₁⟩ := h x hx
  have e : p1NEta hA δ h0 hmono hD (v - x) =
      p1NEta hA δ h0 hmono hD v - p1NEta hA δ h0 hmono hD x := p1cc_eta_sub hA δ h0 hmono hD v x
  have e' : p1NEta hA δ h0 hmono hD x + p1NEta hA δ h0 hmono hD (v - x) =
      p1NEta hA δ h0 hmono hD v := by rw [e]; exact add_sub_cancel _ _
  obtain ⟨ζ₂, hN₂, hζ₂⟩ := p1cc_neck_ghost hA hD hs0 (v - x) (fun y => by
      rw [e]; exact sub_eq_zero.2 (hl y)) fun y => by
    rw [e]
    have h1 := hζ₁ (Sum.inr y)
    rw [hN₁.ghost y] at h1
    refine lt_of_le_of_lt (norm_sub_le (p1NEta hA δ h0 hmono hD v (Sum.inr y) : E2)
      (p1NEta hA δ h0 hmono hD x (Sum.inr y) : E2)) ?_
    linarith [hg y]
  have hs : ∀ z, ‖ζ₁ z + ζ₂ z‖ ≤ 1 / 4 := fun z => by
    rcases z with y | y
    · rw [hζ₂, add_zero]; exact hζ₁ _
    · rw [hN₁.ghost y, hN₂.ghost y]
      have := hg y
      rw [← e'] at this
      exact this
  have hrep := (p1NEta_spec hA δ h0 hmono hD v).2.2.1
  rw [← e'] at hrep
  refine ⟨_, ?_, hs⟩
  rw [← e']
  exact p1cc_neck_add hA hs0 hN₁ hN₂ hrep fun z => (hs z).trans_lt (by norm_num)

end NeckX

end GWMemoir
