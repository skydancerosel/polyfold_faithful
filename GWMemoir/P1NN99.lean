import GWMemoir.P1NN97
import GWMemoir.P1NGluObj
import GWMemoir.NodeSaMfdMob

/-!
# The glued maps of two sections over the three parts of the glued sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §3.1, Lemmas
3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, `a ≠ 0`).

`y(s, t) = χ⁻¹(e^{−2π(s + 1 + it)})` (`p1ng1Pt`).  For `a ≠ 0` and `b + 1 ≤ R(a)/2` the sphere
model of the glued surface is the union of the main part `ht < ht(y(b, 0))`, of the neck points
`y(s, t)`, `b ≤ s ≤ R(a) − b`, and of the image of the ghost part `ht z < ht(y(b, 0))` under
`z ↦ c(a)/z`:

* `p1ng1_gl_low`, `p1ng1_gl_ghost`: on the main and ghost parts the glued map is the map of the
  nodal section;
* `p1ng1_three`: the three parts cover;
* **`p1ng1_rel_ne`**: if `D` is a homeomorphism-like change of the domain which intertwines the
  ghost parts through `C`, and the relation `⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ D` holds on the
  three parts separately (on the open neck), then it holds on the whole sphere.

The statements are for general sections, `g`, `D`, `C`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck

/-- `|χ(y)|` for a point below the height of `y(b, 0)`. -/
lemma p1ng1_ht_lt_iff {g : S2} (hg : g ≠ -pt 2) (b : ℝ) :
    p1nsHt g < p1nsHt (p1ng1Pt b 0) ↔ Real.exp (-2 * Real.pi * (b + 1)) < ‖nodeU_chart g‖ := by
  have e : g = nodeU_chart.symm (nodeU_chart g) := (nodeSa_chi_symm_chi hg).symm
  have h1 : p1nsHt g = (1 - ‖nodeU_chart g‖ ^ 2) / (1 + ‖nodeU_chart g‖ ^ 2) := by
    conv_lhs => rw [e]
    exact p1nsHt_symm _
  rw [h1, p1ng1Pt, p1nsHt_symm, norm_expPolar]
  set r := ‖nodeU_chart g‖
  change _ < (1 - Real.exp (-2 * Real.pi * (b + 1)) ^ 2) / _ ↔ _
  set r' := Real.exp (-2 * Real.pi * (b + 1))
  have h0 : 0 ≤ r := norm_nonneg _
  have h0' : 0 < r' := Real.exp_pos _
  change _ < (1 - r' ^ 2) / (1 + r' ^ 2) ↔ _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma p1ng1_ht_neg_lt (b : ℝ) : p1nsHt (-pt 2) < p1nsHt (p1ng1Pt b 0) := by
  rw [p1nsHt_neg_two, p1ng1Pt, p1nsHt_symm, lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖expPolar (b + 1, 0)‖]

section Gl

variable {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ} {β : ℝ → ℝ} {a : ℂ}

/-- **On the main part the glued map is the map of the main sphere.** -/
lemma p1ng1_gl_low (hβ : IsCutoff β) (W : twoSpheres.S → S2) {b : ℝ}
    (hb : b + 1 ≤ glLength a / 2) {y : S2} (hy : p1nsHt y < p1nsHt (p1ng1Pt b 0)) :
    p1NGl β a W y = W (Sum.inl y) := by
  by_cases h2 : y = -pt 2
  · exact if_pos (Or.inl h2)
  have h := (p1ng1_ht_lt_iff h2 b).1 hy
  have h0 : 0 < ‖nodeU_chart y‖ := (Real.exp_pos _).trans h
  refine p1NGl_of_one W (nodeSec_b_eq_one hβ (norm_pos_iff.1 h0) (le_trans ?_ h.le))
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

/-- The point `c/z` of the sphere. -/
abbrev p1ng1Inv (c : ℂ) (z : S2) : S2 := nodeSaMfd_mob 0 c 1 0 z

lemma p1ng1_inv_neg (c : ℂ) : p1ng1Inv c (-pt 2) = pt 2 := by
  rw [p1ng1Inv, nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]

lemma p1ng1_inv_of (c : ℂ) {z : S2} (hz : z ≠ -pt 2) (hz0 : nodeU_chart z ≠ 0) :
    p1ng1Inv c z = nodeU_chart.symm (c / nodeU_chart z) := by
  rw [p1ng1Inv, nodeSaMfd_mob_of hz (by rwa [neg_zero, zero_div])]
  congr 1
  simp [nodeSaMfd_F]

/-- **On the ghost part the glued map is the map of the ghost sphere**: at `c(a)/z`, for `z` below
the height of `y(b, 0)`, `b + 1 ≤ R(a)/2`. -/
lemma p1ng1_gl_ghost (hβ : IsCutoff β) {L : LocalAddition E2 S2} (hL : P1NAffine L 1)
    (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {b : ℝ}
    (hb : b + 1 ≤ glLength a / 2) {z : S2} (hz : p1nsHt z < p1nsHt (p1ng1Pt b 0)) :
    p1NGl β a (p1NPre L η) (p1ng1Inv (nodeSa_c a) z) = p1NPre L η (Sum.inr z) := by
  have hR := Neck.two_le_glLength ha0 ha
  have hpi := Real.pi_gt_three
  have hfin : ∀ w : ℂ, 2 * ‖w‖ < 1 → nodeSec_b β (glLength a) w = 0 →
      (nodeU_chart.symm w ≠ -pt 2) → ∀ v : E2,
      nodeSec_G β a ζ (nodeU_chart.symm w) = ζ (Sum.inr z) → v = v →
      p1NGl β a (p1NPre L η) (nodeU_chart.symm w) = p1NPre L η (Sum.inr z) := by
    intro w hw hb0 hne _ hG _
    have hlt : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)‖ < 1 := by
      rw [p1ng_norm_phi hne, nodeSa_chi_chi_symm]; exact hw
    rw [p1NGl_eq_neck hL hN β a hne hlt, nodeSa_chi_chi_symm, hb0, zero_smul, zero_add, hG]
    obtain ⟨h1, h2⟩ := p1ng_pre_inr hL hN z
    rw [← h2]
    exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv h1
  by_cases hz2 : z = -pt 2
  · subst hz2
    have e : p1ng1Inv (nodeSa_c a) (-pt 2) = nodeU_chart.symm 0 :=
      (p1ng1_inv_neg _).trans nodeSa_chi_symm_zero.symm
    rw [e]
    refine hfin 0 (by norm_num) (by rw [nodeSec_b, if_pos rfl]) (nodeSa_chi_symm_ne _) 0 ?_ rfl
    rw [nodeSec_G_chi, if_pos rfl]
  · have h := (p1ng1_ht_lt_iff hz2 b).1 hz
    have h0 : 0 < ‖nodeU_chart z‖ := (Real.exp_pos _).trans h
    have hz0 : nodeU_chart z ≠ 0 := norm_pos_iff.1 h0
    have hc0 := nodeSa_c_ne_zero a
    have hw0 : nodeSa_c a / nodeU_chart z ≠ 0 := div_ne_zero hc0 hz0
    have hw : ‖nodeSa_c a / nodeU_chart z‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [norm_div, nodeSa_norm_c, div_le_iff₀ h0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hb0 := nodeSec_b_eq_zero (β := β) (R := glLength a) hβ hw
    rw [p1ng1_inv_of _ hz2 hz0]
    refine hfin _ ?_ hb0 (nodeSa_chi_symm_ne _) 0 ?_ rfl
    · have h1 : Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith [Real.exp_neg_one_lt_half]
    · rw [nodeSec_G_chi, if_neg hw0, hb0, zero_smul, zero_add, sub_zero, one_smul,
        div_div_cancel₀ hc0, nodeSa_chi_symm_chi hz2]

end Gl

/-- **The three parts of the glued sphere**, `a ≠ 0`. -/
theorem p1ng1_three {a : ℂ} (ha0 : a ≠ 0) (b : ℝ) (y : S2) :
    p1nsHt y < p1nsHt (p1ng1Pt b 0) ∨
      (∃ s t, b ≤ s ∧ s ≤ glLength a - b ∧ y = p1ng1Pt s t) ∨
      ∃ z, p1nsHt z < p1nsHt (p1ng1Pt b 0) ∧ y = p1ng1Inv (nodeSa_c a) z := by
  by_cases h2 : y = -pt 2
  · exact Or.inl (h2 ▸ p1ng1_ht_neg_lt b)
  set w := nodeU_chart y with hw
  have hy : y = nodeU_chart.symm w := (nodeSa_chi_symm_chi h2).symm
  by_cases hw0 : w = 0
  · refine Or.inr (Or.inr ⟨-pt 2, p1ng1_ht_neg_lt b, ?_⟩)
    rw [p1ng1_inv_neg, hy, hw0, nodeSa_chi_symm_zero]
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hc0 := nodeSa_c_ne_zero a
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, expPolar p = w := by
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq hw0
    exact ⟨p, hp⟩
  have hn : ‖w‖ = Real.exp (-2 * Real.pi * p.1) := by rw [← hp, norm_expPolar]
  have hyP : y = p1ng1Pt (p.1 - 1) p.2 := by
    rw [p1ng1Pt, sub_add_cancel, hy, ← hp]
  have hpi := Real.pi_pos
  rcases lt_or_ge (p.1 - 1) b with h | h
  · left
    rw [hyP]
    exact (p1ng1_ht_pt_lt _ _).2 h
  rcases le_or_gt (p.1 - 1) (glLength a - b) with h' | h'
  · exact Or.inr (Or.inl ⟨_, _, h, h', hyP⟩)
  · have hcw : nodeSa_c a / w ≠ 0 := div_ne_zero hc0 hw0
    refine Or.inr (Or.inr ⟨nodeU_chart.symm (nodeSa_c a / w), ?_, ?_⟩)
    · rw [p1ng1_ht_lt_iff (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm, norm_div, nodeSa_norm_c, hn,
        ← Real.exp_sub, Real.exp_lt_exp]
      nlinarith
    · rw [p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by rwa [nodeSa_chi_chi_symm]),
        nodeSa_chi_chi_symm, div_div_cancel₀ hc0, hy]

lemma p1ng1_continuous_pt : Continuous fun p : ℝ × ℝ => p1ng1Pt p.1 p.2 :=
  nodeU_continuous_chart_symm.comp
    (continuous_expPolar.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))

lemma p1ng1_closed_pt {f f' : S2 → S2} (hf : Continuous f) (hf' : Continuous f') (t : ℝ) :
    IsClosed {s : ℝ | f (p1ng1Pt s t) = f' (p1ng1Pt s t)} := by
  have h0 : Continuous fun s : ℝ => ((s + 1, t) : ℝ × ℝ) :=
    (continuous_id.add continuous_const).prodMk continuous_const
  have hc : Continuous fun s : ℝ => p1ng1Pt s t :=
    nodeU_continuous_chart_symm.comp (continuous_expPolar.comp h0)
  exact isClosed_eq (hf.comp hc) (hf'.comp hc)

/-- **The relation of two glued maps from its three parts**, `a, a′ ≠ 0`. -/
theorem p1ng1_rel_ne {β : ℝ → ℝ} (hβ : IsCutoff β) {L : LocalAddition E2 S2}
    (hL : P1NAffine L 1) {η η' : Section E2 twoSpheres} {ζ ζ' : twoSpheres.S → E2} {d d' : ℝ}
    (hN : P1NGluNeck 1 d η ζ) (hN' : P1NGluNeck 1 d' η' ζ') {a a' : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2) {b b₁ : ℝ}
    (hb : b + 1 ≤ glLength a / 2) (hb' : b₁ + 1 ≤ glLength a' / 2) {g D C : S2 → S2}
    (hgc : Continuous g) (hDc : Continuous D)
    (hG : Continuous (p1NGl β a (p1NPre L η))) (hG' : Continuous (p1NGl β a' (p1NPre L η')))
    (h1 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → p1nsHt (D y) < p1nsHt (p1ng1Pt b 0))
    (h2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) → p1nsHt (C y) < p1nsHt (p1ng1Pt b 0))
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c a') z) = p1ng1Inv (nodeSa_c a) (C z))
    (hT : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) →
      p1NPre L η' (Sum.inl y) = g (p1NPre L η (Sum.inl (D y))))
    (hTg : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt b₁ 0) →
      p1NPre L η' (Sum.inr y) = g (p1NPre L η (Sum.inr (C y))))
    (hK : ∀ s ∈ Ioo b₁ (glLength a' - b₁), ∀ t, p1NGl β a' (p1NPre L η') (p1ng1Pt s t) =
      g (p1NGl β a (p1NPre L η) (D (p1ng1Pt s t)))) (y : S2) :
    p1NGl β a' (p1NPre L η') y = g (p1NGl β a (p1NPre L η) (D y)) := by
  rcases p1ng1_three ha0' b₁ y with hy | ⟨s, t, hs, hs', rfl⟩ | ⟨z, hz, rfl⟩
  · rw [p1ng1_gl_low hβ _ hb' hy, p1ng1_gl_low hβ _ hb (h1 y hy), hT y hy]
  · have hcl := p1ng1_closed_pt hG' (hgc.comp (hG.comp hDc)) t
    have hsub := hcl.closure_subset_iff.2 (fun s hs => hK s hs t)
    rw [closure_Ioo (by linarith : b₁ ≠ glLength a' - b₁)] at hsub
    exact hsub ⟨hs, hs'⟩
  · rw [p1ng1_gl_ghost hβ hL hN' ha0' ha' hb' hz, hDC,
      p1ng1_gl_ghost hβ hL hN ha0 ha hb (h2 z hz), hTg z hz]

end GWMemoir
