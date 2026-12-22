import GWMemoir.P1Inp36
import GWMemoir.P1Inp16

/-!
# The glued maps of the corner charts at the Möbius family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, §3.1, Lemmas 3.14–3.17,
for Theorem 1.12 (three marked points, degree 1: compactness near the small diagonal).

Let `V₀(a) = p1ijV` be the two-neck section of `GWMemoir.P1Inp35`: `exp_c(V₀(a))` is the identity
on the main sphere `A`, `χ⁻¹(c₁ σ)` on the ghost `B` and `χ⁻¹(c₁ c₂ σ)` on the ghost `C`, cut off
near the nodal points.  Let `g_w = M_{P'(w)}` be the four-parameter family of Möbius maps of
`GWMemoir.P1Inp16`.

* `p1ij_gl_match`: the glued map where both sides have the same value;
* `P1ijSm`: the range of the parameters `(w, a)`; `p1ijVW w a`: the point `Φ(w, V₀(a))` of `E_c`;
  **`p1ijVW_ex`**: `exp_c(Φ(w, V₀(a))) = g_w ∘ exp_c(V₀(a))`;
* `p1ij_eventually_sm`, **`continuousAt_p1ijVW`**: the range is a neighbourhood of the parameters
  `(w₀, (0, a₂))`, and `V` is continuous there; `p1ijVW_zero`: `V(w, (0, a₂)) = ζ_w`;
* **`p1ij_gl10_inl`**, **`p1ij_gl10_inr`**, **`p1ij_gl11`**: the glued maps of types `10` and `11`
  at `V(w, a)` are `g_w ∘ M_{c(a₁)}` on the main sphere, and the constant `g_w(e₂)` on the ghost of
  type `10`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Gluing of two maps that agree on the overlap -/

/-- **The glued map where both sides have the same value**: if `W` has the value `P` at `y` on the
first sphere and, wherever the cut-off weight is not `1`, also at the partner of `y` on the second
sphere, with `P ≠ -e₂`, then `⊕_a W (y) = P`. -/
theorem p1ij_gl_match {β : ℝ → ℝ} {a : ℂ} {W : twoSpheres.S → S2} {y P : S2}
    (h1 : W (Sum.inl y) = P)
    (h2 : y ≠ -pt 2 → nodeSec_b β (glLength a) (nodeU_chart y) ≠ 1 →
      W (Sum.inr (p1cgTheta a y)) = P ∧ P ≠ -pt 2) : p1NGl β a W y = P := by
  by_cases h : y = -pt 2 ∨ nodeSec_b β (glLength a) (nodeU_chart y) = 1
  · exact (if_pos h).trans h1
  · obtain ⟨hy, hb⟩ := not_or.1 h
    obtain ⟨h3, h4⟩ := h2 hy hb
    rw [p1NGl, if_neg h, p1cg_G_eq β a _ hy]
    beta_reduce
    rw [h1, h3, ← add_smul, add_sub_cancel, one_smul, p1ng_symm_phi h4]

/-- Where the cut-off weight is not `1`, `‖χ(y)‖ < e^{-πR}`. -/
lemma p1ij_chi_lt {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} {y : S2}
    (hb : nodeSec_b β (glLength a) (nodeU_chart y) ≠ 1) :
    ‖nodeU_chart y‖ < Real.exp (-Real.pi * glLength a) := by
  by_contra hge
  have hge' := not_lt.1 hge
  exact hb (nodeSec_b_eq_one hβ (norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) hge')) hge')

/-- The partner `θ_a(y)` of `y ≠ -e₂` is not `e₂` and `σ(θ_a(y)) = χ(y)/c(a)`. -/
lemma p1ij_sig_theta (a : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    p1cgTheta a y ≠ pt 2 ∧ sig (p1cgTheta a y) = nodeU_chart y / nodeSa_c a := by
  by_cases h0 : nodeU_chart y = 0
  · have hy2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hy).1 h0
    rw [h0, zero_div, hy2, p1cgTheta_pt2]
    exact ⟨nodeSa_pt2_ne_neg.symm, nodeSa_sig_neg_pt2⟩
  · have hc := div_ne_zero (nodeSa_c_ne_zero a) h0
    rw [p1cgTheta_of a hy h0, p1ce_sig_chi_symm hc, inv_div]
    exact ⟨sdlJ_chi_symm_ne_pt2 hc, rfl⟩

/-- On the overlap the outer cut-off of the ghost section is `1`. -/
lemma p1ij_cut_one {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ} (hm : 2 ≤ m₁) {a : ℂ} {u : ℂ}
    (hu : ‖u‖ < Real.exp (-Real.pi * glLength a)) :
    etaCw β (ntM m₁ (nodeSa_c a)) (u / nodeSa_c a) = 1 := by
  by_cases h0 : u = 0
  · rw [h0, zero_div, etaCw, if_pos rfl]
  refine etaCw_eq_one hβ ?_
  rw [ntM_of_norm (nodeSa_norm_c a)]
  have hpi := Real.pi_pos
  have hwpos : 0 < ‖u‖ := norm_pos_iff.2 h0
  have hl : Real.log ‖u / nodeSa_c a‖ < -Real.pi * glLength a +
      2 * Real.pi * (glLength a + 2) := by
    rw [norm_div, nodeSa_norm_c, Real.log_div hwpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have := (Real.log_lt_iff_lt_exp hwpos).2 hu
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## 2. The values of the two-neck section -/

section W

variable {β : ℝ → ℝ} {m₁ : ℝ} {c₁ c₂ : ℂ}

lemma p1ij_exW_main (z : S2) :
    p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 0 z),
      p1ijW β m₁ c₁ c₂ (NTSph.comp chain3.k 0 z)⟩ = z := by
  rw [p1ijW_comp0, ntCentre3.fold_comp_apply, p1cg_u_main]
  exact p1NLoc.ex_zero z

lemma p1ij_exW_B {z : S2} (hz : z ≠ pt 2) (hc : etaCw β (ntM m₁ c₁) (sig z) = 1)
    (h : 2 * ‖c₁ * sig z‖ < 1) :
    p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 1 z),
      p1ijW β m₁ c₁ c₂ (NTSph.comp chain3.k 1 z)⟩ = nodeU_chart.symm (c₁ * sig z) := by
  rw [p1ijW_comp1, etaGv_of_ne hz, hc, one_smul, p1cec_fold_ghost (by decide)]
  change p1NLoc.ex ⟨pt 2, p1cecF (c₁ * sig z) - p1cecF 0⟩ = _
  rw [p1cecF_zero, sub_zero]
  exact p1cec_ex_F h

lemma p1ij_exW_C {z : S2} (hz : z ≠ pt 2) (hc : etaCw β (ntM m₁ c₂) (sig z) = 1)
    (h : 2 * ‖c₁ * (c₂ * sig z)‖ < 1) :
    p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 2 z),
      p1ijW β m₁ c₁ c₂ (NTSph.comp chain3.k 2 z)⟩ = nodeU_chart.symm (c₁ * (c₂ * sig z)) := by
  rw [p1ijW_comp2, etaGv_of_ne hz, hc, one_smul, p1cec_fold_ghost (by decide)]
  change p1NLoc.ex ⟨pt 2, p1cecF (c₁ * (c₂ * sig z)) - p1cecF (c₁ * 0)⟩ = _
  rw [mul_zero, p1cecF_zero, sub_zero]
  exact p1cec_ex_F h

/-- Over `c₂ = 0` the section vanishes on `C`. -/
lemma p1ij_exW_C0 (z : S2) :
    p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 2 z),
      p1ijW β m₁ c₁ 0 (NTSph.comp chain3.k 2 z)⟩ = pt 2 := by
  have h : p1ijW β m₁ c₁ 0 (NTSph.comp chain3.k 2 z) = 0 := by
    rw [p1ijW_comp2]
    by_cases hz : z = pt 2
    · rw [hz, etaGv_pt2]
    · rw [etaGv_of_ne hz, zero_mul, sub_self, smul_zero]
  rw [h, p1cec_fold_ghost (by decide)]
  exact p1NLoc.ex_zero _

end W

/-! ## 3. The section composed with the Möbius family -/

section VW

variable (C : NTChart chain3 ntCentre3) (hσ : P1gcSig C) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁)

/-- The block `Φ(w, V₀(a))`. -/
def p1ijVb (w : Fin 4 → ℝ) (a : ℂ × ℂ) : (mcB C) 0 :=
  mcPhi (mcMobN C p1inuFamT) (w, (p1ijV C hβ hR a).1)

/-- **The range of the parameters**: `‖w‖ < mmRad`, `‖V₀(a)‖ < mmRad/mmKs`, `|a₁|, |a₂| < 1/2`. -/
structure P1ijSm (w : Fin 4 → ℝ) (a : ℂ × ℂ) : Prop where
  w : ‖w‖ < mmRad C p1inuFamT
  V : ‖(p1ijV C hβ hR a).1‖ < mmRad C p1inuFamT / mmKs C
  h₁ : ‖a.1‖ < 1 / 2
  h₂ : ‖a.2‖ < 1 / 2

variable {w : Fin 4 → ℝ} {a : ℂ × ℂ}

include hσ in
lemma p1ijVb_mem (h : P1ijSm C hβ hR w a) : p1ijVb C hβ hR w a ∈ ntEu C := by
  refine mcMob_mem_ntEu_fix p1inuFamT (mobNeckIn_std C) h.w (fun l => ?_)
    (by have := (p1ijV C hβ hR a).2; rwa [ScBanach.mem_levelSub] at this) h.V
  change p1inuFamT.g (w, ntCentre3.fold (C.σ l)) = ntCentre3.fold (C.σ l)
  rcases p1inv_fold_sig C hσ l with h | h <;> rw [h]
  · exact p1inuFamT_fix0 w
  · exact p1inuFamT_fix1 w

/-- An element of `ntEu C` as a point of level `0` of `E_c`. -/
def p1ijMk (x : (mcB C) 0) (h : x ∈ ntEu C) : (ntEuSc C) 0 :=
  ⟨x, by rw [ScBanach.mem_levelSub]; exact h⟩

open Classical in
/-- **The point `V(w, a) = Φ(w, V₀(a))` of `E_c`** (`0` outside the range). -/
def p1ijVW (w : Fin 4 → ℝ) (a : ℂ × ℂ) : (ntEuSc C) 0 :=
  if h : p1ijVb C hβ hR w a ∈ ntEu C then p1ijMk C (p1ijVb C hβ hR w a) h else 0

include hσ in
lemma p1ijVW_val (h : P1ijSm C hβ hR w a) :
    (p1ijVW C hβ hR w a).1 = p1ijVb C hβ hR w a := by
  rw [p1ijVW, dif_pos (p1ijVb_mem C hσ hβ hR h)]
  rfl

include hσ in
/-- **The section of `V(w, a)`** is `Θ_w` of the section of `V₀(a)`. -/
theorem p1ijVW_eta (h : P1ijSm C hβ hR w a) : ntocEta C (p1ijVW C hβ hR w a) =
    fun y => mmTh p1inuFamT w (ntCentre3.fold y) (p1teSec C (p1ijV C hβ hR a) y) := by
  obtain ⟨hc, -, hr⟩ := p1teSec_spec C (p1ijV C hβ hR a)
  have hs := mobSmallS_of_norm (C := C) hc hr (mm_norm_small h.V)
  rw [p1ij_eta_eq]
  refine p1teSec_eq C (mm_cont (c := ntCentre3) p1inuFamT hc
    (mm_img C p1inuFamT (mobNeckIn_std C) h.w hs)) ?_
  rw [p1ijVW_val C hσ hβ hR h]
  exact mcMob_target_norm C p1inuFamT (mobNeckIn_std C) h.w hc hr h.V

include hσ in
/-- **`exp_c(V(w, a)) = g_w ∘ exp_c(V₀(a))`**, with values off the antipode of the centre. -/
theorem p1ijVW_ex (h : P1ijSm C hβ hR w a) (y : chain3.X.S) :
    ntExp ntCentre3 p1NLoc (ntocEta C (p1ijVW C hβ hR w a)) y =
      p1Mob (p1inuPT w) (p1NLoc.ex ⟨ntCentre3.fold y,
        p1ijW β m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2) y⟩) ∧
    p1Mob (p1inuPT w) (p1NLoc.ex ⟨ntCentre3.fold y,
        p1ijW β m₁ (nodeDef212_cc a.1) (nodeDef212_cc a.2) y⟩) ∈
      p1NLocImg (ntCentre3.fold y) := by
  obtain ⟨hc, -, hr⟩ := p1teSec_spec C (p1ijV C hβ hR a)
  have hs := mobSmallS_of_norm (C := C) hc hr (mm_norm_small h.V)
  have himg := mm_img C p1inuFamT (mobNeckIn_std C) h.w hs y
  have e := p1ijV_sec C hβ hR (a := a) ⟨p1cec_cc_le h.h₁, p1cec_cc_le h.h₂⟩
  rw [e] at himg
  refine ⟨?_, himg⟩
  rw [p1ijVW_eta C hσ hβ hR h, e]
  exact mmTh_ex p1inuFamT himg

/-- Values of `p1NLocImg` at `e₂` are not `-e₂`. -/
lemma p1ij_img_ne {y : S2} (h : y ∈ p1NLocImg (pt 2)) : y ≠ -pt 2 := by
  rintro rfl
  apply h
  have h1 : inner ℝ ((pt 2 : S2) : E3) ((pt 2 : S2) : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (pt 2 : S2)]; norm_num
  rw [p1lCen_eq_pt (by rw [h1]; norm_num)]
  change 1 + inner ℝ ((pt 2 : S2) : E3) (-((pt 2 : S2) : E3)) = 0
  rw [inner_neg_right, h1]; norm_num

/-- Near `(w₀, (0, a₂))`, `‖w₀‖ < mmRad`, `|a₂| < 1/2`, the parameters are in the range. -/
theorem p1ij_eventually_sm {w₀ : Fin 4 → ℝ} {a₂ : ℂ} (h₂ : ‖a₂‖ < 1 / 2)
    (hw : ‖w₀‖ < mmRad C p1inuFamT) :
    ∀ᶠ p in 𝓝 (w₀, ((0 : ℂ), a₂)), P1ijSm C hβ hR p.1 p.2 := by
  have h01 : ‖((0 : ℂ), a₂).1‖ < 1 / 2 := by rw [show ((0 : ℂ), a₂).1 = 0 from rfl]; norm_num
  have hV : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => ‖p1ijV C hβ hR p.2‖)
      (w₀, ((0 : ℂ), a₂)) :=
    (ContinuousAt.comp (g := p1ijV C hβ hR) (f := Prod.snd)
      (continuousAt_p1ijV C hβ hR h01 h₂) continuousAt_snd).norm
  have e1 : ∀ᶠ p : (Fin 4 → ℝ) × (ℂ × ℂ) in 𝓝 (w₀, ((0 : ℂ), a₂)), ‖p.1‖ < mmRad C p1inuFamT :=
    continuousAt_fst.norm.eventually (gt_mem_nhds hw)
  have e2 : ∀ᶠ p : (Fin 4 → ℝ) × (ℂ × ℂ) in 𝓝 (w₀, ((0 : ℂ), a₂)),
      ‖p1ijV C hβ hR p.2‖ < mmRad C p1inuFamT / mmKs C :=
    hV.eventually (gt_mem_nhds (by
      change ‖p1ijV C hβ hR ((0 : ℂ), a₂)‖ < _
      rw [p1ijV_zero C hβ hR h₂, norm_zero]
      exact div_pos (mmRad_pos C p1inuFamT) (mmKs_pos C)))
  have e3 : ∀ᶠ p : (Fin 4 → ℝ) × (ℂ × ℂ) in 𝓝 (w₀, ((0 : ℂ), a₂)), ‖p.2.1‖ < 1 / 2 :=
    (continuous_fst.comp continuous_snd).continuousAt.norm.eventually (gt_mem_nhds h01)
  have e4 : ∀ᶠ p : (Fin 4 → ℝ) × (ℂ × ℂ) in 𝓝 (w₀, ((0 : ℂ), a₂)), ‖p.2.2‖ < 1 / 2 :=
    (continuous_snd.comp continuous_snd).continuousAt.norm.eventually (gt_mem_nhds h₂)
  filter_upwards [e1, e2, e3, e4] with p h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

include hσ in
/-- **`V(w, a)` depends continuously on `(w, a)`** at `(w₀, (0, a₂))`. -/
theorem continuousAt_p1ijVW {w₀ : Fin 4 → ℝ} {a₂ : ℂ} (h₂ : ‖a₂‖ < 1 / 2)
    (hw : ‖w₀‖ < mmRad C p1inuFamT) :
    ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijVW C hβ hR p.1 p.2)
      (w₀, ((0 : ℂ), a₂)) := by
  have h01 : ‖((0 : ℂ), a₂).1‖ < 1 / 2 := by rw [show ((0 : ℂ), a₂).1 = 0 from rfl]; norm_num
  have hV : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => (p1ijV C hβ hR p.2).1)
      (w₀, ((0 : ℂ), a₂)) :=
    continuous_subtype_val.continuousAt.comp (ContinuousAt.comp (g := p1ijV C hβ hR)
      (f := Prod.snd) (continuousAt_p1ijV C hβ hR h01 h₂) continuousAt_snd)
  have hb : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => p1ijVb C hβ hR p.1 p.2)
      (w₀, ((0 : ℂ), a₂)) :=
    (contDiff_mcPhiL (mcMobN C p1inuFamT) 0).continuous.continuousAt.comp
      (continuousAt_fst.prodMk hV)
  have key : ContinuousAt (fun p : (Fin 4 → ℝ) × (ℂ × ℂ) => (p1ijVW C hβ hR p.1 p.2).1)
      (w₀, ((0 : ℂ), a₂)) := by
    refine hb.congr ?_
    filter_upwards [p1ij_eventually_sm C hβ hR h₂ hw] with p hp
    exact (p1ijVW_val C hσ hβ hR hp).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

include hσ in
/-- **At `a₁ = 0` the point is `ζ_w`.** -/
theorem p1ijVW_zero {a₂ : ℂ} (h : P1ijSm C hβ hR w (0, a₂)) :
    p1ijVW C hβ hR w (0, a₂) = p1invEtaC C hσ h.w := by
  apply Subtype.ext
  rw [p1ijVW_val C hσ hβ hR h, p1ijVb, p1ijV_zero C hβ hR h.h₂]
  rfl

end VW

/-! ## 4. The glued maps -/

section Glued

variable (C : NTChart chain3 ntCentre3) (hσ : P1gcSig C) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁) {w : Fin 4 → ℝ} {a : ℂ × ℂ} (h : P1ijSm C hβ hR w a) (ha₁ : a.1 ≠ 0)

include hσ h ha₁

local notation "UU" => ntExp ntCentre3 p1NLoc (ntocEta C (p1ijVW C hβ hR w a))

/-- **The first sphere of type `10` is `g_w ∘ M_{c(a₁)}`.** -/
theorem p1ij_gl10_inl (y : S2) :
    p1cgGl10 UU β a.1 (Sum.inl y) = p1Mob (p1inuPT w) (p1cgSc a.1 y) := by
  rw [p1cgGl10_inl]
  have hcc : nodeDef212_cc a.1 = nodeSa_c a.1 := nodeDef212_cc_of_ne ha₁
  refine p1ij_gl_match ?_ fun hy hb => ?_
  · change UU (NTSph.comp chain3.k 0 (p1cgSc a.1 y)) = _
    rw [(p1ijVW_ex C hσ hβ hR h _).1, p1ij_exW_main]
  · have hlt := p1ij_chi_lt hβ hb
    obtain ⟨hz, hs⟩ := p1ij_sig_theta a.1 hy
    set x := p1cgSc a.1 y
    have hcs : nodeSa_c a.1 * sig (p1cgTheta a.1 x) = nodeU_chart x := by
      rw [hs, mul_div_cancel₀ _ (nodeSa_c_ne_zero _)]
    have hR4 := Neck.four_lt_glLength ha₁ h.h₁
    have hhalf : 2 * ‖nodeU_chart x‖ < 1 := by
      have h2 : Real.exp (-Real.pi * glLength a.1) ≤ Real.exp (-(2 * Real.pi)) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      linarith [p1np_exp_lt_half]
    obtain ⟨e1, e2⟩ := p1ijVW_ex C hσ hβ hR h (NTSph.comp chain3.k 1 (p1cgTheta a.1 x))
    have e3 := p1ij_exW_B (β := β) (m₁ := m₁) (c₁ := nodeDef212_cc a.1)
      (c₂ := nodeDef212_cc a.2) hz
      (by rw [hcc, hs]; exact p1ij_cut_one hβ hR.two_le hlt) (by rw [hcc, hcs]; exact hhalf)
    rw [hcc, hcs, nodeSa_chi_symm_chi hy] at e3
    rw [hcc] at e1 e2
    rw [e3] at e1 e2
    rw [p1cec_fold_ghost (by decide)] at e2
    exact ⟨e1, p1ij_img_ne e2⟩

/-- **The second sphere of type `10` over `a₂ = 0` is constant.** -/
theorem p1ij_gl10_inr (ha₂ : a.2 = 0) (z : S2) :
    p1cgGl10 UU β a.1 (Sum.inr z) = p1Mob (p1inuPT w) (pt 2) := by
  rw [p1cgGl10_inr]
  change UU (NTSph.comp chain3.k 2 z) = _
  rw [(p1ijVW_ex C hσ hβ hR h _).1, ha₂, nodeDef212_cc_zero, p1ij_exW_C0]

/-- **The map of type `11` is `g_w ∘ M_{c(a₁)}`.** -/
theorem p1ij_gl11 (ha₂ : a.2 ≠ 0) (y : S2) :
    p1cgGl11 UU β a.1 a.2 y = p1Mob (p1inuPT w) (p1cgSc a.1 y) := by
  have hcc : nodeDef212_cc a.1 = nodeSa_c a.1 := nodeDef212_cc_of_ne ha₁
  have hcc₂ : nodeDef212_cc a.2 = nodeSa_c a.2 := nodeDef212_cc_of_ne ha₂
  refine p1ij_gl_match (p1ij_gl10_inl C hσ hβ hR h ha₁ y) fun hy hb => ?_
  have hlt := p1ij_chi_lt hβ hb
  obtain ⟨hz, hs⟩ := p1ij_sig_theta a.2 hy
  have hcs : nodeSa_c a.1 * (nodeSa_c a.2 * sig (p1cgTheta a.2 y)) =
      nodeSa_c a.1 * nodeU_chart y := by
    rw [hs, mul_div_cancel₀ _ (nodeSa_c_ne_zero _)]
  have hR4 := Neck.four_lt_glLength ha₂ h.h₂
  have hhalf : 2 * ‖nodeSa_c a.1 * nodeU_chart y‖ < 1 := by
    have h2 : Real.exp (-Real.pi * glLength a.2) ≤ Real.exp (-(2 * Real.pi)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have h3 : ‖nodeSa_c a.1‖ < 1 / 4 := by rw [← hcc]; exact p1cpt_norm_cc_lt h.h₁
    rw [norm_mul]
    have h4 := mul_le_mul h3.le (hlt.le.trans h2) (norm_nonneg _) (by norm_num)
    linarith [p1np_exp_lt_half]
  obtain ⟨e1, e2⟩ := p1ijVW_ex C hσ hβ hR h (NTSph.comp chain3.k 2 (p1cgTheta a.2 y))
  have e3 := p1ij_exW_C (β := β) (m₁ := m₁) (c₁ := nodeDef212_cc a.1)
    (c₂ := nodeDef212_cc a.2) hz
    (by rw [hcc₂, hs]; exact p1ij_cut_one hβ hR.two_le hlt)
    (by rw [hcc, hcc₂, hcs]; exact hhalf)
  have e4 : nodeU_chart.symm (nodeSa_c a.1 * nodeU_chart y) = p1cgSc a.1 y := by
    rw [← p1cgSc_chi, nodeSa_chi_symm_chi hy]
  rw [hcc, hcc₂, hcs, e4] at e3
  rw [hcc, hcc₂] at e1 e2
  rw [e3] at e1 e2
  rw [p1cec_fold_ghost (by decide)] at e2
  exact ⟨e1, p1ij_img_ne e2⟩

end Glued

end GWMemoir
