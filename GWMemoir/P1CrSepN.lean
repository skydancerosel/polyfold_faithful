import GWMemoir.P1CrSepCC

/-!
# A ghost-bubble chart and a corner chart away from it have no isomorphic objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Proposition 3.12
(p. 69) and Theorem 3.13 (p. 70: the transition sets), for the ghost-bubble charts `N_s`
(`p1npUnif … s`) and the corner charts `C_{s'}` (`p1CornerUnif … (p1cdTau s')`) of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  On `N_s` the label `m = p1NMain s` sits on the main sphere and the two other
labels on the ghost; at the corner `τ_{s'}` the label `s'` sits on the middle ghost.  For
`m ≠ s'` no object of `N_s` is isomorphic to an object of `C_{s'}` (**`p1crs_N_C_isEmpty`**); for
`m = s'` the two charts both reach the stratum where `s'` is alone with the main component.

* `N_s` over `a = 0` (the label `m` alone on the main sphere) against `C_{s'}` over `a₂ = 0` (the
  label `s'` alone on the middle ghost): with the third label `v`, the labels `s', v` lie on the
  ghost of `N_s` but not on one component at `C_{s'}`;
* `N_s` over `a = 0` against `C_{s'}` over `a₂ ≠ 0` (the three labels on one component): `m` and
  `s'` lie on one component at `C_{s'}`, not on `N_s`;
* `N_s` over `a ≠ 0` (a sphere) against `C_{s'}` over `a₂ = 0`: `s', v` lie on one component of the
  sphere; against type `01`: zero and one nodal pairs;
* `N_s` over `a ≠ 0` against type `11`: the stabilization point `σ = -e₂` of `N_s` has the value
  `c₁ = M_c(e₁)` (`p1np_mapSa_sigma`), so the isomorphism maps it to a point `Q` of the corner
  object with the value `c₁`; under `P1crsFarV c₁ κ`, `Q` is `-e₂` or has `‖χ(Q)‖ > 8`
  (`p1crs_map11_loc`).  In the coordinate `w = χ/(χ - 2)` of the sphere of `N_s` (`p1crsT`) the
  marked points `e₀, -e₂, e₂, χ⁻¹(κ(c(a)))` of `S_a` sit at `-1, 1, 0, ε` with
  `ε = κ/(κ - 2)` tiny, so the cross-ratio of the three labels and `σ` lies in the region of `m`
  (`p1crsKN_reg`); at the corner it lies in the region of `s'` (`p1crsK_reg`).

## Main results

* **`p1crs_cr_eq_conj`**: holomorphic diffeomorphisms keep the cross-ratio read in two Möbius
  charts;
* `p1crsT`, `p1crsT_marked`: the coordinate `w = χ/(χ - 2)`; `p1crsNPos`, `p1crsKN`,
  **`p1crsKN_reg`**; `p1crs_norm_kappa_le`, `p1crs_norm_eps_le`;
* **`p1crs_coreN11`**: the cross-ratio argument on the domains;
* **`p1crs_N_C_obj`**, **`p1crs_N_C_isEmpty`**, **`p1crs_N_C_localTrans`**: no isomorphic objects
  for `p1NMain s ≠ s'`, the same chart weights `C.δ`, a radius of detection `P1csgRad` of the
  corner chart and `P1crsFarV c₁ κ`; the local transition property in both orders;
* **`p1crs_N_C_witness`**: the charts of `p1es_N_C_witness` at `c = κ = p1Std`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The cross-ratio read in two Möbius charts -/

/-- **A `j`-holomorphic diffeomorphism keeps the cross-ratio read in two charts**: with
holomorphic automorphisms `T₁, T₂` of the sphere, if `ψ` sends `T₁⁻¹ χ⁻¹ a, …` to
`T₂⁻¹ χ⁻¹ a', …` (`a, b, c` distinct, `d ≠ b`), then `(a, b, c; d) = (a', b', c'; d')`: apply
`p1cd_cr_eq_of_holo` to `T₂ ∘ ψ ∘ T₁⁻¹`. -/
theorem p1crs_cr_eq_conj (T₁ T₂ : p1crsSph0.Iso p1crsSph0)
    {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    {a b c d a' b' c' d' : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdb : d ≠ b)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') (hdb' : d' ≠ b')
    (ha : ψ (T₁.φ.symm (nodeU_chart.symm a)) = T₂.φ.symm (nodeU_chart.symm a'))
    (hb : ψ (T₁.φ.symm (nodeU_chart.symm b)) = T₂.φ.symm (nodeU_chart.symm b'))
    (hc : ψ (T₁.φ.symm (nodeU_chart.symm c)) = T₂.φ.symm (nodeU_chart.symm c'))
    (hd : ψ (T₁.φ.symm (nodeU_chart.symm d)) = T₂.φ.symm (nodeU_chart.symm d')) :
    p1cco_cr a b c d = p1cco_cr a' b' c' d' := by
  let H := T₁.symm.trans ((p1crsIso0 ψ hholo).trans T₂)
  have key : ∀ {z z' : ℂ}, ψ (T₁.φ.symm (nodeU_chart.symm z)) = T₂.φ.symm (nodeU_chart.symm z') →
      H.φ (nodeU_chart.symm z) = nodeU_chart.symm z' := fun {z z'} h => by
    change T₂.φ (ψ (T₁.φ.symm (nodeU_chart.symm z))) = _
    rw [h]
    exact T₂.φ.apply_symm_apply _
  exact p1cd_cr_eq_of_holo (ψ := H.φ) H.holo hab hac hbc hdb hab' hac' hbc' hdb' (key ha)
    (key hb) (key hc) (key hd)

/-- `R = gwIso_R` as an automorphism of the sphere. -/
def p1crsRIso : p1crsSph0.Iso p1crsSph0 := p1crsIso0 gwIso_R gwIso_R_holo

lemma p1crsRIso_symm (z : ℂ) : p1crsRIso.φ.symm (nodeU_chart.symm z) = p1crsPt z := by
  change gwIso_R.symm (nodeU_chart.symm z) = gwIso_R (nodeU_chart.symm z)
  calc gwIso_R.symm (nodeU_chart.symm z)
      = gwIso_R.symm (gwIso_R (gwIso_R (nodeU_chart.symm z))) := by rw [gwIso_R_R]
    _ = gwIso_R (nodeU_chart.symm z) := gwIso_R.symm_apply_apply _

/-! ## 2. The coordinate `w = χ/(χ - 2)` -/

lemma p1crsT_hr : (1 : ℂ) ≠ 0 := one_ne_zero

lemma p1crsT_hd : (1 : ℂ) * -2 - 0 * 1 ≠ 0 := by norm_num

/-- **The Möbius map `χ ↦ χ/(χ - 2)`** of `S²`: `e₀ ↦ -1`, `e₂ ↦ 0`, `-e₂ ↦ 1`. -/
def p1crsT : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := nodeSaMfd_mobD p1crsT_hr p1crsT_hd

/-- `p1crsT` as an automorphism of the sphere. -/
def p1crsTIso : p1crsSph0.Iso p1crsSph0 :=
  p1crsIso0 p1crsT fun y => (nodeSaMfd_mob_smooth p1crsT_hr p1crsT_hd y).2

lemma p1crsT_of {y : S2} (hy : y ≠ -pt 2) (h2 : nodeU_chart y ≠ 2) :
    p1crsT y = nodeU_chart.symm (nodeU_chart y / (nodeU_chart y - 2)) := by
  have h : nodeU_chart y ≠ -(-2 : ℂ) / 1 := by rw [neg_neg, div_one]; exact h2
  rw [p1crsT, nodeSaMfd_mobD_apply, nodeSaMfd_mob_of hy h, nodeSaMfd_F]
  congr 1
  ring

/-- `ε(c) = κ(c)/(κ(c) - 2)`, the coordinate `w` of the fourth marked point of `S_a`. -/
def p1crsEps (c : ℂ) : ℂ := nodeSa_kappa c / (nodeSa_kappa c - 2)

/-- The coordinates `w` of the marked points `e₀, -e₂, e₂, χ⁻¹(κ)` of `S_a`. -/
def p1crsNPos (ε : ℂ) : Fin 4 → ℂ := ![-1, 1, 0, ε]

/-- **The marked points of `S_a` in the coordinate `w`**, for `|κ(c(a))| < 2`. -/
theorem p1crsT_marked (a : ℂ) (hk : ‖nodeSa_kappa (nodeSa_c a)‖ < 2) (i : Fin 4) :
    p1crsT (nodeSa_marked a i) = nodeU_chart.symm (p1crsNPos (p1crsEps (nodeSa_c a)) i) := by
  fin_cases i
  · change p1crsT (pt 0) = nodeU_chart.symm (-1)
    rw [p1crsT_of (pt_ne_neg 0) (by rw [nodeU_chart_pt0]; norm_num), nodeU_chart_pt0]
    norm_num
  · change p1crsT (-pt 2) = nodeU_chart.symm 1
    rw [p1crsT, nodeSaMfd_mobD_apply, nodeSaMfd_mob_neg, div_one]
  · change p1crsT (pt 2) = nodeU_chart.symm 0
    rw [p1crsT_of nodeSa_pt2_ne_neg (by rw [p1cd_chi_pt2]; norm_num), p1cd_chi_pt2]
    norm_num
  · change p1crsT (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      nodeU_chart.symm (p1crsEps (nodeSa_c a))
    have h2 : nodeSa_kappa (nodeSa_c a) ≠ 2 := fun e => by rw [e] at hk; norm_num at hk
    rw [p1crsT_of (nodeSa_chi_symm_ne _) (by rw [nodeSa_chi_chi_symm]; exact h2),
      nodeSa_chi_chi_symm]
    rfl

lemma p1crsTIso_symm (a : ℂ) (hk : ‖nodeSa_kappa (nodeSa_c a)‖ < 2) (i : Fin 4) :
    p1crsTIso.φ.symm (nodeU_chart.symm (p1crsNPos (p1crsEps (nodeSa_c a)) i)) =
      nodeSa_marked a i := by
  change p1crsT.symm _ = _
  rw [← p1crsT_marked a hk i]
  exact p1crsT.symm_apply_apply _

/-! ## 3. The bounds on `κ` and `ε` -/

/-- `|κ(c)| ≤ 1/8` for `|c| ≤ 1/32`. -/
lemma p1crs_norm_kappa_le {c : ℂ} (hc : ‖c‖ ≤ 1 / 32) : ‖nodeSa_kappa c‖ ≤ 1 / 8 := by
  unfold nodeSa_kappa
  have hc2 : ‖c ^ 2‖ ≤ 1 / 1024 := by
    rw [norm_pow]
    have := pow_le_pow_left₀ (norm_nonneg c) hc 2
    linarith [show ((1 : ℝ) / 32) ^ 2 = 1 / 1024 by norm_num]
  have hden : 1023 / 1024 ≤ ‖1 - c ^ 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (c ^ 2)
    rw [norm_one] at h
    linarith
  have hnum : ‖-2 * Complex.I * c‖ ≤ 1 / 16 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one]
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  exact (p1crs_norm_div_lt (t := 1 / 8) hnum hden (by norm_num) (by norm_num)).le

/-- `|ε(c)| ≤ 1/15` and `ε(c) ≠ 0` for `0 < |c| ≤ 1/32`. -/
lemma p1crs_norm_eps_le {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ ≤ 1 / 32) :
    ‖p1crsEps c‖ ≤ 1 / 15 ∧ p1crsEps c ≠ 0 := by
  have hk := p1crs_norm_kappa_le hc
  have hden : 15 / 8 ≤ ‖nodeSa_kappa c - 2‖ := by
    have h := norm_sub_norm_le (2 : ℂ) (nodeSa_kappa c)
    rw [show ‖(2 : ℂ)‖ = 2 by simp, norm_sub_rev] at h
    linarith
  have hden0 : nodeSa_kappa c - 2 ≠ 0 := fun h => by rw [h, norm_zero] at hden; norm_num at hden
  refine ⟨?_, ?_⟩
  · unfold p1crsEps
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  · unfold p1crsEps
    refine div_ne_zero ?_ hden0
    unfold nodeSa_kappa
    have h1 : (1 : ℂ) - c ^ 2 ≠ 0 := fun h => by
      have : ‖c ^ 2‖ = 1 := by rw [← (sub_eq_zero.1 h), norm_one]
      rw [norm_pow] at this
      nlinarith [norm_nonneg c]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc0) h1

/-! ## 4. The cross-ratio on the glued surface of `N_s` -/

/-- **The cross-ratio of the three labels and `σ` on `S_a`**, read in `w`: the labels at
`p1crsNPos ε (p1NLab s l)`, `σ` at `1`. -/
def p1crsKN (s : Fin 3) (ε : ℂ) : ℂ :=
  p1cco_cr (p1crsNPos ε (p1NLab s 0)) (p1crsNPos ε (p1NLab s 1)) (p1crsNPos ε (p1NLab s 2)) 1

lemma p1crsKN_zero (ε : ℂ) : p1crsKN 0 ε = p1cco_cr 0 ε (-1) 1 := rfl

lemma p1crsKN_one (ε : ℂ) : p1crsKN 1 ε = p1cco_cr 0 (-1) ε 1 := rfl

lemma p1crsKN_two (ε : ℂ) : p1crsKN 2 ε = p1cco_cr (-1) 0 ε 1 := rfl

section KN

variable {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 15) (hε0 : ε ≠ 0)
include hε hε0

omit hε0 in
lemma p1crs_eps_ne_one : ε ≠ 1 := fun h => by rw [h, norm_one] at hε; norm_num at hε

omit hε0 in
lemma p1crs_eps_ne_neg_one : ε ≠ -1 := fun h => by
  rw [h, norm_neg, norm_one] at hε; norm_num at hε

omit hε0 in
lemma p1crs_one_sub_eps : 14 / 15 ≤ ‖1 - ε‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ε
  rw [norm_one] at h
  linarith

omit hε0 in
lemma p1crs_one_add_eps : 14 / 15 ≤ ‖1 + ε‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-ε)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  linarith

/-- **The positions of the labels are distinct**, and `1` is not the second one. -/
lemma p1crsNPos_ne (s : Fin 3) :
    p1crsNPos ε (p1NLab s 0) ≠ p1crsNPos ε (p1NLab s 1) ∧
      p1crsNPos ε (p1NLab s 0) ≠ p1crsNPos ε (p1NLab s 2) ∧
      p1crsNPos ε (p1NLab s 1) ≠ p1crsNPos ε (p1NLab s 2) ∧
      (1 : ℂ) ≠ p1crsNPos ε (p1NLab s 1) := by
  have e1 := p1crs_eps_ne_one hε
  have e2 := p1crs_eps_ne_neg_one hε
  fin_cases s
  · change (0 : ℂ) ≠ ε ∧ (0 : ℂ) ≠ -1 ∧ ε ≠ -1 ∧ (1 : ℂ) ≠ ε
    exact ⟨fun h => hε0 h.symm, by norm_num, fun h => e2 h, fun h => e1 h.symm⟩
  · change (0 : ℂ) ≠ -1 ∧ (0 : ℂ) ≠ ε ∧ (-1 : ℂ) ≠ ε ∧ (1 : ℂ) ≠ -1
    exact ⟨by norm_num, fun h => hε0 h.symm, fun h => e2 h.symm, by norm_num⟩
  · change (-1 : ℂ) ≠ 0 ∧ (-1 : ℂ) ≠ ε ∧ (0 : ℂ) ≠ ε ∧ (1 : ℂ) ≠ 0
    exact ⟨by norm_num, fun h => e2 h.symm, fun h => hε0 h.symm, by norm_num⟩

/-- **The cross-ratio on `S_a` lies in the region of the main label** `p1NMain s`: for
`0 < |ε| ≤ 1/15`, `(0, ε, -1; 1) = -2ε/(1 - ε)` (`s = 0`, main label `2`),
`(0, -1, ε; 1) = (1 - ε)/(-2ε)` (`s = 1`, main label `1`), `(-1, 0, ε; 1) = (1 - ε)/(1 + ε)`
(`s = 2`, main label `0`). -/
theorem p1crsKN_reg (s : Fin 3) : p1crsReg (p1NMain s) (p1crsKN s ε) := by
  have e1 := p1crs_eps_ne_one hε
  have e2 := p1crs_eps_ne_neg_one hε
  have h1e := p1crs_one_sub_eps hε
  have h1e' := p1crs_one_add_eps hε
  have h1 : (1 : ℂ) - ε ≠ 0 := sub_ne_zero.2 (Ne.symm e1)
  have h2 : (1 : ℂ) + ε ≠ 0 := fun h => e2 (by linear_combination h)
  have h2n : -1 - ε ≠ 0 := fun h => e2 (by linear_combination -h)
  fin_cases s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    have e : p1crsKN 0 ε = -2 * ε / (1 - ε) := by
      rw [p1crsKN_zero, p1cco_cr]; field_simp; ring
    change ‖p1crsKN 0 ε‖ < 1 / 4
    rw [e]
    refine p1crs_norm_div_lt (x := 2 / 15) (y := 14 / 15) ?_ h1e (by norm_num) (by norm_num)
    rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
    have e : p1crsKN 1 ε = (1 - ε) / (-2 * ε) := by
      rw [p1crsKN_one, p1cco_cr]; field_simp; ring
    change 4 < ‖p1crsKN 1 ε‖
    rw [e]
    refine p1crs_lt_norm_div (x := 14 / 15) (y := 2 / 15) h1e ?_
      (mul_ne_zero (by norm_num) hε0) (by norm_num) (by norm_num)
    rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    have e : p1crsKN 2 ε - 1 = -2 * ε / (1 + ε) := by
      rw [p1crsKN_two, p1cco_cr]; field_simp; ring
    change ‖p1crsKN 2 ε - 1‖ < 1 / 4
    rw [e]
    refine p1crs_norm_div_lt (x := 2 / 15) (y := 14 / 15) ?_ h1e' (by norm_num) (by norm_num)
    rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by simp]
    linarith

end KN

/-! ## 5. The components on the domains of `N_s` -/

lemma p1crs_ghost_of_ne (s l : Fin 3) (h : l ≠ p1NMain s) :
    l = p1NGhost s 0 ∨ l = p1NGhost s 1 := by
  revert s l; decide

lemma p1crs_N0_inr (s l : Fin 3) (h : l ≠ p1NMain s) :
    ∃ p : S2, (p1NDom0 s).marked l = Sum.inr p := by
  rcases p1crs_ghost_of_ne s l h with rfl | rfl
  · exact ⟨_, p1NDom0_marked_ghost0 s⟩
  · exact ⟨_, p1NDom0_marked_ghost1 s⟩

/-- On `N_s` over `a = 0`, two labels other than the main label lie on the ghost. -/
lemma p1crs_N0_same (s : Fin 3) {l l' : Fin 3} (h : l ≠ p1NMain s) (h' : l' ≠ p1NMain s) :
    P1crsSame (p1NDom0 s) l l' := by
  obtain ⟨p, hp⟩ := p1crs_N0_inr s l h
  obtain ⟨p', hp'⟩ := p1crs_N0_inr s l' h'
  unfold P1crsSame
  rw [hp, hp']
  change (Sum.inr p : S22) ∈ connectedComponent (Sum.inr p' : S22)
  rw [connectedComponent_inr]
  exact ⟨p, rfl⟩

/-- On `N_s` over `a = 0`, the main label is not on the component of another label. -/
lemma p1crs_N0_not_same (s : Fin 3) {l : Fin 3} (h : l ≠ p1NMain s) :
    ¬ P1crsSame (p1NDom0 s) (p1NMain s) l := by
  obtain ⟨p, hp⟩ := p1crs_N0_inr s l h
  unfold P1crsSame
  rw [hp, p1NDom0_marked_main]
  change (Sum.inl (pt 0) : S22) ∉ connectedComponent (Sum.inr p : S22)
  rw [connectedComponent_inr]
  rintro ⟨y, hy⟩
  exact Sum.inr_ne_inl hy

/-- On `N_s` over `a ≠ 0`, all labels lie on one component (the sphere). -/
lemma p1crs_NSa_same (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (l l' : Fin 3) :
    P1crsSame (p1NDomSa s a ha0 ha) l l' :=
  isPreconnected_univ.subset_connectedComponent (x := (nodeSa_marked a (p1NLab s l') : S2))
    (mem_univ _) (mem_univ (nodeSa_marked a (p1NLab s l) : S2))

lemma p1crs_NSa_ncard (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (p1NDomSa s a ha0 ha).nodes.ncard = 0 := Set.ncard_empty _

/-! ## 6. The components on the corner objects -/

/-- `z_k` lies on the component of `z_i` and of `z_j`. -/
def P1crsConn (X : NodalSurface 5) : Prop := P1crsSame X 3 2 ∧ P1crsSame X 4 2

lemma p1crs_conn_01 {c : ℂ} (hc : P1cdPar c) : P1crsConn (p1CDom01c c hc) := by
  refine ⟨?_, ?_⟩ <;>
  · change (Sum.inr _ : S22) ∈ connectedComponent (Sum.inr _ : S22)
    rw [connectedComponent_inr]
    exact ⟨_, rfl⟩

lemma p1crs_conn_11 {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) :
    P1crsConn (p1CDom11c c₁ c₂ h₁ h₂) :=
  ⟨isPreconnected_univ.subset_connectedComponent (x := (p1cdW c₁ c₂ 2 : S2)) (mem_univ _)
    (mem_univ (p1cdW c₁ c₂ 3 : S2)),
    isPreconnected_univ.subset_connectedComponent (x := (p1cdW c₁ c₂ 2 : S2)) (mem_univ _)
    (mem_univ (p1cdW c₁ c₂ 4 : S2))⟩

/-- **Over `a₂ ≠ 0` (types `01`, `11`) the three labels lie on one component.** -/
theorem p1crs_objConn {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
    {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r) (h₂ : q.1.1.2 ≠ 0) :
    P1crsConn (p1CObj hR hβ q).dom := by
  by_cases h₁ : q.1.1.1 = 0
  · rw [p1CObj_dom_01 hR hβ q h₁ h₂]; exact p1crs_conn_01 _
  · rw [p1CObj_dom_11 hR hβ q h₁ h₂]; exact p1crs_conn_11 _ _

lemma p1crs_C_not_same {Y : NodalSurface 5} (hY : P1crsN2 Y) {s' v : Fin 3} (hv : v ≠ s') :
    ¬ P1crsSame (Y.forgetMarked (p1cdLab (p1cdTau s'))) s' v := fun h2 => by
  change P1crsSame Y (p1crsLab s' s') (p1crsLab s' v) at h2
  rw [(p1crsLab_eq_two_iff s' s').2 rfl] at h2
  rcases p1crsLab_34 hv with b | b <;> rw [b] at h2
  · exact hY.1 h2
  · exact hY.2 h2

lemma p1crs_C_same {Y : NodalSurface 5} (hY : P1crsConn Y) {s' v : Fin 3} (hv : v ≠ s') :
    P1crsSame (Y.forgetMarked (p1cdLab (p1cdTau s'))) v s' := by
  change P1crsSame Y (p1crsLab s' v) (p1crsLab s' s')
  rw [(p1crsLab_eq_two_iff s' s').2 rfl]
  rcases p1crsLab_34 hv with b | b <;> rw [b]
  · exact hY.1
  · exact hY.2

/-! ## 7. The glued surface of `N_s` and type `11` -/

/-- **`N_s` over `a ≠ 0` and type `11` at the corner `τ_{s'}`, `p1NMain s ≠ s'`, with the image
of `σ = -e₂` near `-e₂`, are not isomorphic**: the cross-ratio of the three labels and `σ` is in
the region of `p1NMain s` on `S_a` (in `w`) and in the region of `s'` at the corner (in `σ`). -/
theorem p1crs_coreN11 {s s' : Fin 3} (hm : p1NMain s ≠ s') {a : ℂ} {ha0 : a ≠ 0}
    {ha : ‖a‖ < 1 / 2} {a₁' a₂' : ℂ} {k01 : a₁' ≠ 0} {k1 : ‖a₁'‖ < 1 / 2} {k02 : a₂' ≠ 0}
    {k2 : ‖a₂'‖ < 1 / 2}
    (f : (p1NDomSa s a ha0 ha).Iso
      ((p1CDom11 a₁' a₂' k01 k1 k02 k2).forgetMarked (p1cdLab (p1cdTau s'))))
    (hQ : (f.φ (-pt 2) : S2) = -pt 2 ∨ 8 < ‖nodeU_chart (f.φ (-pt 2) : S2)‖) : False := by
  have hc₂' := p1cdPar_c k02 k2
  have hcle := p1crs_norm_c_le ha0 ha
  obtain ⟨hε, hε0⟩ := p1crs_norm_eps_le (nodeSa_c_ne_zero a) hcle
  have hk : ‖nodeSa_kappa (nodeSa_c a)‖ < 2 := (p1crs_norm_kappa_le hcle).trans_lt (by norm_num)
  set ε := p1crsEps (nodeSa_c a) with hεdef
  set Q : S2 := f.φ (-pt 2) with hQdef
  obtain ⟨d, hd, hQd⟩ : ∃ d : ℂ, ‖d‖ ≤ 1 / 8 ∧ Q = p1crsPt d := by
    by_cases hQn : Q = -pt 2
    · exact ⟨0, by rw [norm_zero]; norm_num, by rw [hQn, p1crsPt_zero]⟩
    · have e := hQ.resolve_left hQn
      have h0 : nodeU_chart Q ≠ 0 := fun h => by rw [h, norm_zero] at e; linarith
      refine ⟨(nodeU_chart Q)⁻¹, ?_, p1crs_eq_pt hQn h0⟩
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
  have hm' : ∀ l : Fin 3, f.φ (p1crsTIso.φ.symm (nodeU_chart.symm (p1crsNPos ε (p1NLab s l)))) =
      p1crsRIso.φ.symm (nodeU_chart.symm (p1crsPos (nodeSa_c a₂') (p1crsLab s' l))) :=
    fun l => by
      rw [p1crsTIso_symm a hk, p1crsRIso_symm,
        ← p1crs_w11 (nodeSa_c a₁') hc₂'.ne0 (p1crsLab_mem s' l)]
      exact f.marked l
  have hσ : f.φ (p1crsTIso.φ.symm (nodeU_chart.symm 1)) =
      p1crsRIso.φ.symm (nodeU_chart.symm d) := by
    have e1 : (1 : ℂ) = p1crsNPos ε 1 := rfl
    rw [e1, p1crsTIso_symm a hk, p1crsRIso_symm, ← hQd]
    rfl
  obtain ⟨n01, n02, n12, n1⟩ := p1crsNPos_ne hε hε0 s
  have hX := p1crs_cr_eq_conj p1crsTIso p1crsRIso (ψ := f.φ) f.holo n01 n02 n12 n1
    (p1crsPos_lab_ne hc₂' s' (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc₂' s' (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc₂' s' (by decide : (1 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne_small hc₂' (p1crs_norm_c_le k02 k2) s' 1 hd)
    (hm' 0) (hm' 1) (hm' 2) hσ
  change p1crsKN s ε = p1crsK s' (nodeSa_c a₂') d at hX
  have r1 := p1crsKN_reg hε hε0 s
  have r2 := p1crsK_reg hc₂'.ne0 (p1crs_norm_c_le k02 k2) hd s'
  rw [hX] at r1
  exact p1crsReg_disjoint hm r1 r2

/-! ## 8. The objects -/

section NC

variable (C : NTChart chain3 ntCentre3) {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ : p1Conf3}
  {r' : ℝ} (hR : P1coRad C κ r') (hDC : P1csgRad C r')
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
  (hδ0 : 0 < C.δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA C.δ C.h0 C.hmono hD c r)
  (hF : P1crsFarV (p1Pt c 1) κ)

include hDC hF

/-- **No object of `N_s` is isomorphic to an object of the corner chart `C_{s'}`**, for
`p1NMain s ≠ s'`: the ghost-bubble chart at the centre `c` with the weights `C.δ` of the corner
chart, the corner chart for `M_κ` with a radius of detection, and `P1crsFarV c₁ κ`. -/
theorem p1crs_N_C_obj {s' : Fin 3} (hm : p1NMain s ≠ s')
    (x : p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ r) (q : p1coO C r')
    (f : (p1nfObj s h x).Iso (p1CObjF hR hβ' q (p1cdTau s'))) : False := by
  by_cases ha : x.1.1 = 0
  · have eN := (p1nfObj_zero_dom_u s h x ha).1
    have key : ∀ X : NodalSurface 3, X = p1NDom0 s →
        X.Iso ((p1CObj hR hβ' q).dom.forgetMarked (p1cdLab (p1cdTau s'))) → False := by
      intro X eX g
      subst eX
      by_cases h₂ : q.1.1.2 = 0
      · obtain ⟨v, hvm, hvs'⟩ := p1crs_exists_third hm
        have h1 := P1crsSame.iso g (p1crs_N0_same s (Ne.symm hm) hvm)
        exact p1crs_C_not_same (p1crs_objN2 hR hβ' q h₂) hvs' h1
      · have h1 := P1crsSame.iso g.symm (p1crs_C_same (p1crs_objConn hR hβ' q h₂) hm)
        exact p1crs_N0_not_same s (Ne.symm hm) h1
    exact key _ eN f.φ
  · have ha' := saA1_half hG ((mem_p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ).1 x.2).1
    have eN := (p1nfObj_ne_dom_u s h x ha).1
    by_cases h₂ : q.1.1.2 = 0
    · have key : ∀ X : NodalSurface 3, X = p1NDomSa s x.1.1 ha ha' →
          X.Iso ((p1CObj hR hβ' q).dom.forgetMarked (p1cdLab (p1cdTau s'))) → False := by
        intro X eX g
        subst eX
        exact p1crs_C_not_same (p1crs_objN2 hR hβ' q h₂) hm
          (P1crsSame.iso g (p1crs_NSa_same s _ ha ha' s' (p1NMain s)))
      exact key _ eN f.φ
    by_cases h₁ : q.1.1.1 = 0
    · have e := p1cd_nodes_ncard f.φ
      change (p1nfObj s h x).dom.nodes.ncard = (p1CObj hR hβ' q).dom.nodes.ncard at e
      rw [eN, p1CObj_dom_01 hR hβ' q h₁ h₂, p1crs_NSa_ncard] at e
      have b : (p1CDom01 _ h₂ (p1co_half₂ q)).nodes.ncard = 1 := p1cd01c_nodes_ncard _
      rw [b] at e
      exact absurd e (by decide)
    · -- the glued surface against type `11`
      have hw : p1NMapSa p1NLoc c β x.1.1 (p1NEta hA C.δ C.h0 C.hmono hD x.1.2) (-pt 2) =
          p1Pt c 1 :=
        (p1np_mapSa_sigma p1NLoc hβ c ha ha' _).trans
          (p1NMap0_eta p1NLoc hA C.δ C.h0 C.hmono hD c x.1.2).1
      have hi := hDC.2 _ (p1co_lt q)
      have hread := (hR.adm _ (p1co_lt q)).small.read
      have hc := p1crs_norm_c_le h₁ (p1co_half₁ q)
      have hloc : ∀ y, p1CMap11 C.L κ β' q.1.1.1 q.1.1.2 (ntocEta C q.1.2) y = p1Pt c 1 →
          y = -pt 2 ∨ 8 < ‖nodeU_chart y‖ := fun y hy => by
        rcases p1crs_map11_loc hread hi hβ' hF h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) hy with
          e | e
        · exact Or.inl e
        · right
          nlinarith [norm_nonneg (nodeU_chart y), norm_nonneg (nodeSa_c q.1.1.1)]
      revert f
      rw [p1nfObj_of_ne s h x ha]
      unfold p1CObjF
      generalize p1CObj_forget hR hβ' q (p1cdTau s') = hα'
      revert hα'
      rw [p1CObj_of_11 hR hβ' q h₁ h₂]
      intro hα' f
      have hcomm := f.comm (-pt 2)
      exact p1crs_coreN11 hm (ha0 := ha) (ha := ha') (k01 := h₁) (k1 := p1co_half₁ q) (k02 := h₂)
        (k2 := p1co_half₂ q) f.φ (hloc _ (hcomm.trans hw))

variable (hC1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (h1 : ∀ j, A.s0 j = 1)
  (hS : P1NPSig hA C.δ C.h0 C.hmono hD r)

/-- **`N_s ∩ C_{s'} = ∅`** for `p1NMain s ≠ s'`, on the uniformizers. -/
theorem p1crs_N_C_isEmpty {s' : Fin 3} (hm : p1NMain s ≠ s')
    (z : (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1CornerUnif C hC1 hL hβ' hR hDC (p1cdTau s')).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1CornerUnif C hC1 hL hβ' hR hDC (p1cdTau s')).obj z').1) :=
  ⟨fun f => p1crs_N_C_obj C hβ' hR hDC hA hD hG hσ hδ0 hβ s h hF hm z.down (p1cuPt z'.down) f⟩

/-- **The local transition property for `(N_s, C_{s'})` and `(C_{s'}, N_s)`**, `p1NMain s ≠ s'`,
on every family `t4gCat Ob haut` containing the objects of both charts. -/
theorem p1crs_N_C_localTrans {s' : Fin 3} (hm : p1NMain s ≠ s') {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1cuOb C hβ' hR (p1cdTau s') ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1CornerUnif C hC1 hL hβ' hR hDC (p1cdTau s'))) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1CornerUnif C hC1 hL hβ' hR hDC (p1cdTau s')))
        (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1crs_N_C_isEmpty C hβ' hR hDC hA hD hG hσ hδ0 hβ s h hF hC1 hL h1 hS hm z z'

end NC

/-- **Witness**: the corner chart of `p1corner_exists_chart` at `κ = p1Std` and the ghost-bubble
chart with the weights `C.δ` at the centre `c = p1Std` (as in `p1es_N_C_witness`);
`P1crsFarV c₁ κ` holds, and for every `s` and `s' ≠ p1NMain s` the charts `N_s` and `C_{s'}` have
no isomorphic objects. -/
theorem p1crs_N_C_witness :
    ∃ (C : NTChart chain3 ntCentre3) (hC1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (r' : ℝ)
      (hR : P1coRad C p1Std r') (hDC : P1csgRad C r')
      (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
      (hδ0 : 0 < C.δ 0) (h1 : ∀ j, A.s0 j = 1) (r : ℝ)
      (h : P1NFRad hA C.δ C.h0 C.hmono hD p1Std r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r),
      P1crsFarV (p1Pt p1Std 1) p1Std ∧
      ∀ (s s' : Fin 3), p1NMain s ≠ s' → ∀ z z',
        IsEmpty (StableMap.Iso
          ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 Neck.isCutoff_stdCutoff s h hS h1).obj z).1
          ((p1CornerUnif C hC1 hL Neck.isCutoff_stdCutoff hR hDC (p1cdTau s')).obj z').1) := by
  obtain ⟨C, hC1, hL, -, -, hδ, -, -, -, H⟩ := p1corner_exists_chart
  obtain ⟨r', -, hR, hDC, -⟩ := H p1Std Neck.isCutoff_stdCutoff
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hδ2 : ∀ m, C.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  have hδ0 : 0 < C.δ 0 := by rw [hδ]; exact nodeWeights_spec.1
  have hD : P1NDense hA C.δ C.h0 C.hmono := p1n_dense hA C.δ C.h0 C.hmono hG hδ2 hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA C.δ C.h0 C.hmono hD hs1 hδ0 (hδ2 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA C.δ C.h0 C.hmono hD hs0
  have hr : 0 < min r₀ r₂ := lt_min hR₀.pos hr₂
  have h := hR₀.mono hr (min_le_left _ _)
  have hS := hS₂.mono (min_le_right _ _ : min r₀ r₂ ≤ r₂)
  have hF : P1crsFarV (p1Pt p1Std 1) p1Std := by
    rw [← p1Mob_eval]; exact p1crs_farV_self p1Std (Or.inr rfl)
  exact ⟨C, hC1, hL, r', hR, hDC, A, hA, hD, hG, hσ, hδ0, h1, min r₀ r₂, h, hS, hF,
    fun s s' hm z z' => p1crs_N_C_isEmpty C Neck.isCutoff_stdCutoff hR hDC hA hD hG hσ hδ0
      Neck.isCutoff_stdCutoff s h hF hC1 hL h1 hS hm z z'⟩

end GWMemoir
