import GWMemoir.P1Mob1
import GWMemoir.P1Cls8C

/-!
# Holomorphic glued maps of the one-node charts over every gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), §2.4
(the exponential gluing profile) and §3.1 (Definition 3.9, p. 70), for genus `0`, three marked
points, `Q = S² = ℙ¹`, `J = jStd`.

Over a gluing parameter `0 < |a| < 1/2` the gluing length is `R(a) = e^{1/|a|} - e > 4`
(`four_lt_glLength`), so the neck of the glued sphere lies in the disc `‖φ_{e₂}‖ ≤ 2 e^{-4π}`
of the chart at `e₂`, for every such `a`, not only for small `|a|`.  For a section `η` of small
`C⁰` size the glued map `G = ⊕_a exp_{u₀}(η)` is then within `1` of the identity on all of `S²`
(`p1mob3_gl_closeF`): off the neck `G = exp_{u₀}(η)`; in the neck both glued values lie near `e₂`,
and so does their cut-off interpolation in the chart at `e₂`, which is controlled by
`‖φ_{e₂}(p)‖ ≤ 2 d(p, e₂)` (`p1mob3_phi_le`).  At the three points `e₀, e₁` (off the neck) and
`e₂` (the centre of the neck) `G` is as close to the identity as `η` is.

A holomorphic map within `1` of the identity whose values at `e₀, e₁, e₂` are close to `e₀, e₁,
e₂` is a Möbius map (**`p1mob3_mob_near`**): composed with `M_q⁻¹`, `q = (h(e₀), h(e₁),
h(e₂))`, it fixes `e₀, e₁, e₂` and lies in the hemisphere of the identity, and Lemma B
(`p1mob_hol_eq_id`) applies.  This replaces the smallness of the gluing parameter in
`p1c8_gl_mob`.

## Main results

* **`p1mob3_mob_near`**: Lemma B with the hemisphere condition replaced by `d(h(y), y) < 1` and
  the fixed points by `d(h(eᵢ), eᵢ) < ε`;
* `p1mob3_phi_le`: `‖φ_{e₂}(p)‖ ≤ 2 d(p, e₂)` for `d(p, e₂) ≤ 1`;
* **`p1mob3_gl_closeF`**: `d(⊕_a W (y), F(y)) < 2ε' + 1/100` for every `0 < |a| < 1/2`;
* `p1mob3_gl_pt`: `d(⊕_a W (eᵢ), eᵢ) < ε` for `W` close enough to `u₀`;
* **`p1mob3_gl_mob`**: the holomorphic chart maps over `0 < |a| < 1/2` whose glued map
  satisfies these two bounds are holomorphic automorphisms;
* witnesses: `p1mob3_mob_near_hyps`, `p1mob3_gl_closeF_hyps`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Lemma B with approximate fixed points -/

section LemmaB

/-- `⟪y, z⟫ = 1 - ‖z - y‖² / 2` on `S²`. -/
lemma p1mob3_inner_eq (y z : S2) :
    inner ℝ (y : E3) (z : E3) = 1 - ‖(z : E3) - (y : E3)‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real (z : E3) (y : E3)
  rw [norm_eq_of_mem_sphere z, norm_eq_of_mem_sphere y, real_inner_comm] at h
  linarith

/-- **Lemma B with approximate fixed points**: there is `ε > 0` such that every `h : S² → S²`,
differentiable at every point, with `∂̄_{jStd} h = 0`, `d(h(y), y) < 1` for all `y` and
`d(h(eᵢ), eᵢ) < ε` for `i = 0, 1, 2`, has `p = (h(e₀), h(e₁), h(e₂)) ∈ Conf₃` and `h = M_p`.
`M_p⁻¹ ∘ h` fixes `e₀, e₁, e₂` and stays within `5/4 < √2` of the identity, so it lies in the
hemisphere of the identity (`p1mob_hol_eq_id`). -/
theorem p1mob3_mob_near : ∃ ε > 0, ∀ h : S2 → S2,
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y) → sphere3.dbar jStd h = 0 →
    (∀ y, dist (h y) y < 1) → (∀ i, dist (h (pt i)) (pt i) < ε) →
      ∃ hp : p1clsTrip h ∈ p1Conf3, h = p1Mob ⟨p1clsTrip h, hp⟩ := by
  obtain ⟨r, hr, hclose⟩ := p1cls_mobInv_close (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), fun h hd hcr hcl hpt => ?_⟩
  have hpt' : ∀ i, dist (h (pt i)) (pt i) < 1 / 2 := fun i => (hpt i).trans_le (min_le_right _ _)
  have hp : p1clsTrip h ∈ p1Conf3 := p1cls_conf_of_close (hpt' 0) (hpt' 1) (hpt' 2)
  refine ⟨hp, ?_⟩
  set p : p1Conf3 := ⟨p1clsTrip h, hp⟩
  have hpd : dist p p1Std < r := by
    have e : dist p p1Std = dist (p1clsTrip h) (pt 0, pt 1, pt 2) := rfl
    rw [e, Prod.dist_eq, Prod.dist_eq]
    exact max_lt ((hpt 0).trans_le (min_le_left _ _))
      (max_lt ((hpt 1).trans_le (min_le_left _ _)) ((hpt 2).trans_le (min_le_left _ _)))
  set Φ := (p1MobAut p).symm
  set g : S2 → S2 := p1MobInv p ∘ h with hg
  have hdg : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y := fun y =>
    ((contMDiff_p1MobInv_left p _).mdifferentiableAt (by simp)).comp y (hd y)
  have hcrg : sphere3.dbar jStd g = 0 := by
    funext x
    have e := Φ.dbar_aut h x
    rw [hcr] at e
    exact e.trans (ContinuousLinearMap.comp_zero _)
  have hhem : ∀ y : S2, 0 < inner ℝ (y : E3) (g y : E3) := by
    intro y
    have h1 := hclose p hpd (h y)
    have h2 := hcl y
    have hd' : dist (g y) y < 5 / 4 := by
      calc dist (g y) y ≤ dist (g y) (h y) + dist (h y) y := dist_triangle _ _ _
        _ < 1 / 4 + 1 := add_lt_add h1 h2
        _ = 5 / 4 := by norm_num
    rw [Subtype.dist_eq, dist_eq_norm] at hd'
    rw [p1mob3_inner_eq]
    have h0 := norm_nonneg ((g y : E3) - (y : E3))
    nlinarith
  have hfix : ∀ i, g (pt i) = pt i := by
    intro i
    have e : h (pt i) = p1Pt p i := by fin_cases i <;> rfl
    rw [hg, comp_apply, e, p1MobInv_eval]
  have hid := p1mob_hol_eq_id hdg hcrg hhem hfix
  funext y
  have e := congrFun hid y
  rw [hg, comp_apply] at e
  have := congrArg (p1Mob p) e
  rwa [p1Mob_p1MobInv] at this

/-- **The hypotheses of `p1mob3_mob_near` are met** by the identity, for every `ε > 0`. -/
theorem p1mob3_mob_near_hyps {ε : ℝ} (hε : 0 < ε) :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y) ∧
      sphere3.dbar jStd (id : S2 → S2) = 0 ∧ (∀ y : S2, dist (id y) y < 1) ∧
        ∀ i, dist ((id : S2 → S2) (pt i)) (pt i) < ε := by
  obtain ⟨h1, h2, -, -⟩ := p1mob_hol_eq_id_hyps
  exact ⟨h1, h2, fun y => by rw [id, dist_self]; norm_num,
    fun i => by rw [id, dist_self]; exact hε⟩

end LemmaB

/-! ## 2. The glued map over every gluing parameter -/

section Close

/-- `e^{-πR} ≤ 1/4096` for `R ≥ 4`. -/
lemma p1mob3_exp_le {R : ℝ} (hR : 4 ≤ R) : Real.exp (-Real.pi * R) ≤ 1 / 4096 := by
  have hpi := Real.pi_gt_three
  have h12 : Real.exp (-Real.pi * R) ≤ Real.exp (-12) := Real.exp_le_exp.2 (by nlinarith)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4096 : (4096 : ℝ) ≤ Real.exp 12 := by
    have e : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (4096 : ℝ) = 2 ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he 12
  rw [Real.exp_neg] at h12
  refine h12.trans ?_
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- **The neck is thin for every gluing parameter**: `2 e^{-π R(a)} ≤ 1/2000` for
`0 < |a| < 1/2`. -/
lemma p1mob3_neck_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    2 * Real.exp (-Real.pi * glLength a) ≤ 1 / 2000 := by
  have := p1mob3_exp_le (Neck.four_lt_glLength ha0 ha).le
  linarith

/-- **`‖φ_{e₂}(p)‖ ≤ 2 d(p, e₂)`** for `d(p, e₂) ≤ 1`. -/
lemma p1mob3_phi_le {p : S2} (hp : dist p (pt 2) ≤ 1) : ‖φe p‖ ≤ 2 * dist p (pt 2) := by
  have hne : p ≠ -pt 2 := by
    rintro rfl
    rw [p1c7_dist_neg] at hp
    norm_num at hp
  rw [p1ng_norm_phi hne, Subtype.dist_eq, dist_eq_norm]
  have hc := nb_norm_chi_sq hne
  have hs := nb_norm_sub_pt2_sq p
  have hsq := S2_sq p
  have hp' : ‖(p : E3) - ((pt 2 : S2) : E3)‖ ≤ 1 := by
    rw [Subtype.dist_eq, dist_eq_norm] at hp; exact hp
  have h2 : 1 / 2 ≤ (p : E3) 2 := by
    have := mul_le_mul hp' hp' (norm_nonneg _) zero_le_one
    nlinarith
  have key : ‖nodeU_chart p‖ ^ 2 ≤ ‖(p : E3) - ((pt 2 : S2) : E3)‖ ^ 2 := by
    rw [hs]
    have h3 : ‖nodeU_chart p‖ ^ 2 ≤ ‖nodeU_chart p‖ ^ 2 * (1 + (p : E3) 2) ^ 2 := by
      have : (1 : ℝ) ≤ (1 + (p : E3) 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖nodeU_chart p‖]
    rw [hc] at h3
    nlinarith
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key
  linarith

/-- `d(p, e₂) ≤ ‖φ_{e₂}(p)‖` for `p ≠ -e₂`. -/
lemma p1mob3_dist_le_phi {p : S2} (hp : p ≠ -pt 2) : dist p (pt 2) ≤ ‖φe p‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact nb_norm_sub_le_phi hp

/-- **The glued map is close to a map contracting the neck, for every gluing parameter**: for
every cut-off `β`, `0 < |a| < 1/2`, `ε' ≤ 1/4`, every map `F` of `S²` sending the points
`y ≠ -e₂` with `‖φ_{e₂}(y)‖ ≤ 1/2000` into the closed ball `B̄(e₂, 1/2000)`, and every `W` with
`d(W(y, main), F(y)) < ε'` and `d(W(z, ghost), e₂) < ε'`, `d(⊕_a W (y), F(y)) < 2ε' + 1/100`
for all `y`. -/
theorem p1mob3_gl_closeF {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {ε' : ℝ} (hε' : ε' ≤ 1 / 4) (F : S2 → S2) (W : twoSpheres.S → S2)
    (hF : ∀ y, y ≠ -pt 2 → ‖φe y‖ ≤ 1 / 2000 → dist (F y) (pt 2) ≤ 1 / 2000)
    (hW1 : ∀ y, dist (W (Sum.inl y)) (F y) < ε') (hW2 : ∀ z, dist (W (Sum.inr z)) (pt 2) < ε')
    (y : S2) : dist (p1NGl β a W y) (F y) < 2 * ε' + 1 / 100 := by
  have ht := p1mob3_neck_le ha0 ha
  by_cases hf : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φe y‖
  · rw [p1NGl_of_far hβ a W hf]
    have := hW1 y
    have h0 : 0 ≤ ε' := le_trans dist_nonneg this.le
    linarith
  · have hy : y ≠ -pt 2 := fun e => hf (Or.inl e)
    have hφ : ‖φe y‖ ≤ 1 / 2000 := (not_lt.1 fun h => hf (Or.inr h)).trans ht
    have hFy := hF y hy hφ
    set ρ := 2 * ε' + 1 / 1000 with hρ
    have hball : ∀ p : S2, dist p (pt 2) < ε' + 1 / 2000 →
        p ∈ (φe).source ∧ φe p ∈ ball (0 : E2) ρ := fun p hp => by
      have hp1 : dist p (pt 2) ≤ 1 := by linarith
      have hne : p ≠ -pt 2 := by
        rintro rfl
        rw [p1c7_dist_neg] at hp1
        norm_num at hp1
      refine ⟨p1ng_mem_source hne, mem_ball_zero_iff.2 ?_⟩
      have := p1mob3_phi_le hp1
      linarith
    have h1 := hball (W (Sum.inl y)) (by
      calc dist (W (Sum.inl y)) (pt 2) ≤ dist (W (Sum.inl y)) (F y) + dist (F y) (pt 2) :=
            dist_triangle _ _ _
        _ < ε' + 1 / 2000 := add_lt_add_of_lt_of_le (hW1 y) hFy)
    have h2 : ∀ z, W (Sum.inr z) ∈ (φe).source ∧ φe (W (Sum.inr z)) ∈ ball (0 : E2) ρ :=
      fun z => hball _ ((hW2 z).trans_le (by linarith))
    obtain ⟨hs, hb⟩ := p1c8_gl_ball_at hβ a hy h1 h2
    have hne : p1NGl β a W y ≠ -pt 2 := by rw [p1ng_source] at hs; exact hs
    have hG : dist (p1NGl β a W y) (pt 2) < ρ :=
      (p1mob3_dist_le_phi hne).trans_lt (mem_ball_zero_iff.1 hb)
    calc dist (p1NGl β a W y) (F y) ≤ dist (p1NGl β a W y) (pt 2) + dist (F y) (pt 2) :=
          dist_triangle_right _ _ _
      _ < ρ + 1 / 2000 := add_lt_add_of_lt_of_le hG hFy
      _ ≤ 2 * ε' + 1 / 100 := by rw [hρ]; linarith

/-- The identity sends the neck into `B̄(e₂, 1/2000)`. -/
lemma p1mob3_id_neck (y : S2) (hy : y ≠ -pt 2) (h : ‖φe y‖ ≤ 1 / 2000) :
    dist y (pt 2) ≤ 1 / 2000 :=
  (p1mob3_dist_le_phi hy).trans h

/-- **The hypotheses of `p1mob3_gl_closeF` are met** by `F = id` and the centre `u₀ = p1NFold`,
for every `0 < ε' ≤ 1/4`. -/
theorem p1mob3_gl_closeF_hyps {ε' : ℝ} (hε' : 0 < ε') :
    (∀ y : S2, y ≠ -pt 2 → ‖φe y‖ ≤ 1 / 2000 → dist (id y) (pt 2) ≤ 1 / 2000) ∧
      (∀ y, dist (p1NFold (Sum.inl y)) (id y) < ε') ∧
      ∀ z, dist (p1NFold (Sum.inr z)) (pt 2) < ε' :=
  ⟨fun y hy h => p1mob3_id_neck y hy h, fun y => by rw [p1NFold_inl, id, dist_self]; exact hε',
    fun z => by rw [p1NFold_inr, dist_self]; exact hε'⟩

/-- `d(e_i, e₂) ≥ 1`, so `e₀, e₁` lie off the neck. -/
lemma p1mob3_far_pt {i : Fin 3} (hi : i ≠ 2) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    pt i = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φe (pt i)‖ := by
  by_cases hne : (pt i : S2) = -pt 2
  · exact Or.inl hne
  right
  have h1 := (p1mob3_dist_le_phi hne)
  have h2 := p1cls_dist_pt hi
  linarith [p1mob3_neck_le ha0 ha]

/-- **The glued map at `e₀, e₁, e₂`**: for every `ε > 0` there is `ε' > 0` such that for every
cut-off `β`, `0 < |a| < 1/2` and `W` with `d(W(y, main), y) < ε'` and `d(W(z, ghost), e₂) < ε'`,
`d(⊕_a W (eᵢ), eᵢ) < ε` for `i = 0, 1, 2`. -/
theorem p1mob3_gl_pt {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 →
      ∀ W : twoSpheres.S → S2, (∀ y, dist (W (Sum.inl y)) y < ε') →
        (∀ z, dist (W (Sum.inr z)) (pt 2) < ε') → ∀ i, dist (p1NGl β a W (pt i)) (pt i) < ε := by
  obtain ⟨ρ, hρ, ε₁, hε₁, hin, hout⟩ := p1c7_ball_rad hε
  refine ⟨min ε ε₁, lt_min hε hε₁, fun {β} hβ a ha0 ha W hW1 hW2 i => ?_⟩
  by_cases hi : i = 2
  · subst hi
    have h1 := hin _ ((hW1 (pt 2)).trans_le (min_le_right _ _))
    have h2 := fun z => hin _ ((hW2 z).trans_le (min_le_right _ _))
    obtain ⟨hs, hb⟩ := p1c8_gl_ball_at hβ a (pt_ne_neg 2) h1 h2
    exact hout _ hs hb
  · rw [p1NGl_of_far hβ a W (p1mob3_far_pt hi ha0 ha)]
    exact (hW1 _).trans_le (min_le_left _ _)

end Close

/-! ## 3. The glued map is a Möbius map -/

section Mob

/-- **A holomorphic chart map over `0 < |a| < 1/2` whose glued map is within `1` of the identity
and close to it at `e₀, e₁, e₂` is a holomorphic automorphism of `S²`**: there is `ε > 0` such
that for every local addition `L`, centre `c`, cut-off `β`, `0 < |a| < 1/2` and section `η`, if
`u = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` is `C¹` with `∂̄_{jStd} u = 0`,
`d(⊕_a exp_{u₀}(η) (y), y) < 1` for all `y` and `d(⊕_a exp_{u₀}(η) (eᵢ), eᵢ) < ε`, then
`u = Ψ.φ` for a holomorphic automorphism `Ψ` (`p1c8_gl_mob` with `p1mob3_mob_near`). -/
theorem p1mob3_gl_mob : ∃ ε > 0, ∀ {L : LocalAddition E2 S2} {c : p1Conf3} {β : ℝ → ℝ} {a : ℂ}
    {η : Section E2 twoSpheres}, a ≠ 0 → ‖a‖ < 1 / 2 →
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1NMapSa L c β a η) →
    sphere3.dbar jStd (p1NMapSa L c β a η) = 0 →
    (∀ y, dist (p1NGl β a (p1NPre L η) y) y < 1) →
    (∀ i, dist (p1NGl β a (p1NPre L η) (pt i)) (pt i) < ε) →
    ∃ Ψ : HolAutS2, ∀ y, Ψ.φ y = p1NMapSa L c β a η y := by
  obtain ⟨ε, hε, H⟩ := p1mob3_mob_near
  refine ⟨ε, hε, fun {L c β a η} ha0 ha hC1 hcr hcl hpt => ?_⟩
  set G := p1NGl β a (p1NPre L η) with hG
  set M := p1cfMcAut (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) with hM
  have hMψ : ∀ y, M.ψ y = nodeSa_mobInv (nodeSa_c a) y := fun y => p1ngMobInv_apply ha0 ha y
  have hGe : ∀ y, G y = p1MobInv c (p1NMapSa L c β a η (M.φ y)) := fun y => by
    have e : nodeSa_mobInv (nodeSa_c a) (M.φ y) = y := (hMψ _).symm.trans (M.left y)
    simp only [p1NMapSa, Function.comp_apply, e, p1MobInv_p1Mob, hG]
  have hGd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y := fun y => by
    have e : G = fun y => p1MobInv c (p1NMapSa L c β a η (M.φ y)) := funext hGe
    rw [e]
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M.φ y :=
      (M.smooth_φ y).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NMapSa L c β a η) (M.φ y) :=
      (hC1 (M.φ y)).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobInv c)
        (p1NMapSa L c β a η (M.φ y)) :=
      ((contMDiff_p1MobInv_left c) _).mdifferentiableAt (by simp)
    exact h3.comp y (h2.comp y h1)
  have hcr' : sphere3.dbar jStd (G ∘ nodeSa_mobInv (nodeSa_c a)) = 0 :=
    (p1nc_dbar_zero_iff sphere3 c (G ∘ nodeSa_mobInv (nodeSa_c a))).1 hcr
  have hGh : sphere3.dbar jStd G = 0 := (p1ng2_dbar_mob_iff ha0 ha hGd).1 hcr'
  obtain ⟨hq, eq⟩ := H G hGd hGh hcl hpt
  refine ⟨p1MAutComp M.symm (p1MAutComp (p1MobAut ⟨p1clsTrip G, hq⟩) (p1MobAut c)),
    fun y => ?_⟩
  change p1Mob c (p1Mob ⟨p1clsTrip G, hq⟩ (M.ψ y)) =
    p1Mob c (G (nodeSa_mobInv (nodeSa_c a) y))
  rw [hMψ]
  exact (congrArg (p1Mob c) (congrFun eq _)).symm

end Mob

/-! ## 4. The objects of the ghost-bubble charts and of the charts at `D₁₂₃` over `a ≠ 0` -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The glued maps of small sections, over every gluing parameter**: for every `ε > 0` there
is `r > 0` such that for every cut-off `β`, `0 < |a| < 1/2` and `x ∈ E_{u₀}` with `‖x‖ < r`,
`G = ⊕_a exp_{u₀}(η_x)` has `d(G(y), y) < 1` for all `y` and `d(G(eᵢ), eᵢ) < ε`. -/
theorem p1mob3_eta_gl {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 →
      ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
        (∀ y, dist (p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) y) y < 1) ∧
        ∀ i, dist (p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) (pt i)) (pt i) < ε := by
  obtain ⟨ε', hε', Hpt⟩ := p1mob3_gl_pt hε
  have hε'' : 0 < min ε' (1 / 4) := lt_min hε' (by norm_num)
  obtain ⟨r, hr, hcl⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc hε''
  refine ⟨r, hr, fun {β} hβ a ha0 ha x hx => ?_⟩
  have hW1 : ∀ y, dist (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl y)) y < min ε' (1 / 4) :=
    fun y => by have := hcl x hx (Sum.inl y); rwa [p1NFold_inl] at this
  have hW2 : ∀ z, dist (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr z)) (pt 2) <
      min ε' (1 / 4) :=
    fun z => by have := hcl x hx (Sum.inr z); rwa [p1NFold_inr] at this
  refine ⟨fun y => ?_, Hpt hβ a ha0 ha _ (fun y => (hW1 y).trans_le (min_le_left _ _))
    (fun z => (hW2 z).trans_le (min_le_left _ _))⟩
  have h := p1mob3_gl_closeF hβ ha0 ha (min_le_right ε' (1 / 4)) id _ p1mob3_id_neck hW1 hW2 y
  have : min ε' (1 / 4) ≤ 1 / 4 := min_le_right _ _
  change dist _ y < 2 * min ε' (1 / 4) + 1 / 100 at h
  linarith

/-- **The map of a holomorphic object over `a ≠ 0` with small section is a holomorphic
automorphism, for every gluing parameter of the chart** (`p1c8_obj_aut` with no bound on `|a|`
beyond the chart). -/
theorem p1mob3_obj_aut : ∃ r > 0, ∀ {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}, P1NFRad hA δ h0 hmono hD c rc →
    ∀ x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc, x.1.1 ≠ 0 → ‖x.1.2‖ < r →
      sphere3.dbar jStd (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) = 0 →
      ∃ Ψ : HolAutS2, ∀ y,
        Ψ.φ y = p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) y := by
  obtain ⟨ε, hε, Hmob⟩ := p1mob3_gl_mob
  obtain ⟨r, hr, Hcl⟩ := p1mob3_eta_gl hA δ h0 hmono hD hε
  refine ⟨r, hr, fun {c hG hσ hδ0 β hβ rc} h x ha0 hx hcr => ?_⟩
  have hh := p1to_half x
  have hadm := h.glu x.1.2 (p1to_lt x)
  obtain ⟨ζ, hN⟩ := hadm.neck
  have hC1 := p1NGlu_contMDiff hβ p1NLoc_affine c ha0 hh (p1ng_small_of p1nf_small ha0 hh) hN
    hadm.main
  obtain ⟨h1, h2⟩ := Hcl hβ x.1.1 ha0 hh x.1.2 hx
  exact Hmob ha0 hh hC1 hcr h1 h2

/-- **The holomorphic objects over `a ≠ 0` of the ghost-bubble charts with small section are
smooth Möbius maps, for every gluing parameter of the chart**: there is `r > 0` such that for
every stratum `s`, centre `c` and radius `h`, every `jStd`-holomorphic object `p1nfObj s h x`
with `a ≠ 0` and `‖η‖ < r`, `x = (a, η)`, is in the smooth normal form `P1ClsSmNF`. -/
theorem p1mob3_N_nf : ∃ r > 0, ∀ (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    x.1.1 ≠ 0 → ‖x.1.2‖ < r → (p1nfObj s h x).IsHolomorphic jStd →
      ∃ p, P1ClsSmNF (p1nfObj s h x) p := by
  obtain ⟨r, hr, H⟩ := p1mob3_obj_aut hA δ h0 hmono hD
  refine ⟨r, hr, fun s {c hG hσ hδ0 β hβ rc} h x ha0 hx hhol => ?_⟩
  have hd := p1nst_obj_ne s h x ha0
  obtain ⟨Ψ, hΨ⟩ := H h x ha0 hx (p1c8_dbar_of_sph hd.1 hd.2 hhol)
  exact p1c8_smNF_of_aut hd.1 hd.2 Ψ hΨ

/-- **The holomorphic objects over `a ≠ 0` of the charts at `D₁₂₃` with small section are smooth
Möbius maps, for every gluing parameter of the chart.** -/
theorem p1mob3_T_nf : ∃ r > 0, ∀ {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    x.1.1 ≠ 0 → ‖x.1.2‖ < r → (p1TripObjF h hR x).IsHolomorphic jStd →
      ∃ p, P1ClsSmNF (p1TripObjF h hR x) p := by
  obtain ⟨r, hr, H⟩ := p1mob3_obj_aut hA δ h0 hmono hD
  refine ⟨r, hr, fun {c hG hσ hδ0 β hβ l κ} h {rc} hR x ha0 hx hhol => ?_⟩
  have hd1 : (p1TripObjF h hR x).dom = _ :=
    (p1TripObjF_dom_ne h hR x ha0).trans (p1TripDomSaF_eq_sph _ _ h)
  have hd2 : HEq (p1TripObjF h hR x).u
      (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) :=
    (p1TripObj_ne_dom_u h hR x ha0).2
  obtain ⟨Ψ, hΨ⟩ := H hR x ha0 hx (p1c8_dbar_of_sph hd1 hd2 hhol)
  exact p1c8_smNF_of_aut hd1 hd2 Ψ hΨ

/-- **Every holomorphic object of a ghost-bubble chart with small section is in normal form**:
for every stratum `s` and centre `c` there is `r > 0` such that every `jStd`-holomorphic object
`p1nfObj s h x`, `x = (a, η)` with `‖η‖ < r` and any gluing parameter `a` of the chart,
satisfies `P1ClsNF ∨ P1ClsDNF` (`p1c8_N_nf_all` with no bound on `|a|`). -/
theorem p1mob3_N_nf_all (s : Fin 3) (c : p1Conf3) : ∃ r > 0, ∀ {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.2‖ < r → (p1nfObj s h x).IsHolomorphic jStd →
      P1ClsNF (p1nfObj s h x) ∨ P1ClsDNF (p1nfObj s h x) := by
  obtain ⟨r₁, hr₁, H0⟩ := p1c7_N0_nf hA δ h0 hmono hD s c
  obtain ⟨r₂, hr₂, H1⟩ := p1mob3_N_nf hA δ h0 hmono hD
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {hG hσ hδ0 β hβ rc} h x hx hhol => ?_⟩
  by_cases ha0 : x.1.1 = 0
  · obtain ⟨c', hc'⟩ := H0 h x ha0 (hx.trans_le (min_le_left _ _)) hhol
    exact Or.inl (Or.inr ⟨s, c', hc'⟩)
  · obtain ⟨p, hp⟩ := H1 s h x ha0 (hx.trans_le (min_le_right _ _)) hhol
    exact Or.inl (Or.inl ⟨p, hp⟩)

/-- **The hypotheses of `p1mob3_N_nf_all` are met** at the centre `(0, 0)` of every chart, for
every `r > 0`. -/
theorem p1mob3_N_nf_all_hyps (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ} (h : P1NFRad hA δ h0 hmono hD c rc)
    (hd : δ 0 < 2 * Real.pi) {r : ℝ} (hr : 0 < r) :
    ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos).1.2‖ < r ∧
      (p1nfObj s h (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)).IsHolomorphic jStd :=
  (p1c8_N_nf_all_hyps hA δ h0 hmono hD s h hd hr).2

/-- **Every holomorphic object of a chart at `D₁₂₃` with small section is in normal form**: for
every centre `c` there is `r > 0` such that every `jStd`-holomorphic object `p1TripObjF h hR x`,
`x = (a, η)` with `‖η‖ < r` and any gluing parameter `a` of the chart, satisfies
`P1ClsNF ∨ P1ClsDNF` (`p1c8_T_nf_all` with no bound on `|a|`). -/
theorem p1mob3_T_nf_all (c : p1Conf3) : ∃ r > 0, ∀ {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.2‖ < r → (p1TripObjF h hR x).IsHolomorphic jStd →
      P1ClsNF (p1TripObjF h hR x) ∨ P1ClsDNF (p1TripObjF h hR x) := by
  obtain ⟨r₁, hr₁, H0⟩ := p1c7_TripObjF_nf hA δ h0 hmono hD c
  obtain ⟨r₂, hr₂, H1⟩ := p1mob3_T_nf hA δ h0 hmono hD
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {hG hσ hδ0 β hβ l κ} h {rc} hR x hx hhol => ?_⟩
  by_cases ha0 : x.1.1 = 0
  · obtain ⟨c', hc'⟩ := H0 h hR x ha0 (hx.trans_le (min_le_left _ _)) hhol
    exact Or.inr (Or.inl ⟨l, κ, h, c', hc'⟩)
  · obtain ⟨p, hp⟩ := H1 h hR x ha0 (hx.trans_le (min_le_right _ _)) hhol
    exact Or.inl (Or.inl ⟨p, hp⟩)

/-- **The hypotheses of `p1mob3_T_nf_all` are met** at the centre `(0, 0)` of every chart, for
every `r > 0`. -/
theorem p1mob3_T_nf_all_hyps {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) {r : ℝ} (hr : 0 < r) :
    ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos).1.2‖ < r ∧
      (p1TripObjF h hR (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos)).IsHolomorphic jStd :=
  (p1c8_T_nf_all_hyps hA δ h0 hmono hD h hR hr).2

end Obj

/-! ## 5. The corner charts over every pair of gluing parameters -/

section Corner

variable (C : NTChart chain3 ntCentre3)

/-- `S_a` sends the neck into `B̄(e₂, 1/2000)`. -/
lemma p1mob3_Sc_neck (a : ℂ) (y : S2) (hy : y ≠ -pt 2) (h : ‖φe y‖ ≤ 1 / 2000)
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : dist (p1cgSc a y) (pt 2) ≤ 1 / 2000 := by
  have hS := p1cgSc_ne a hy
  refine (p1mob3_dist_le_phi hS).trans (le_trans ?_ h)
  rw [p1ng_norm_phi hS, p1ng_norm_phi hy, p1cgSc_chi_apply a hy, norm_mul]
  have hc := nodeSa_norm_c_lt ha0 ha
  have hn := norm_nonneg (nodeU_chart y)
  nlinarith

/-- **`S_a⁻¹(eᵢ)`, `i = 0, 1`, lies off every neck**: `‖φ_{e₂}(S_a⁻¹(eᵢ))‖ > 2 e^{-π R(b)}` for
`0 < |a|, |b| < 1/2`. -/
lemma p1mob3_Sc_far {i : Fin 3} (hi : i ≠ 2) {a b : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2) :
    (p1c8ScAut a).ψ (pt i) = -pt 2 ∨
      2 * Real.exp (-Real.pi * glLength b) < ‖φe ((p1c8ScAut a).ψ (pt i))‖ := by
  set z := (p1c8ScAut a).ψ (pt i) with hz
  by_cases hz2 : z = -pt 2
  · exact Or.inl hz2
  right
  have hSz : p1cgSc a z = pt i := (p1c8ScAut a).right (pt i)
  have hne : (pt i : S2) ≠ -pt 2 := by rw [← hSz]; exact p1cgSc_ne a hz2
  have h1 : (1 : ℝ) ≤ ‖φe (pt i)‖ :=
    (p1cls_dist_pt hi).trans (p1mob3_dist_le_phi hne)
  rw [p1ng_norm_phi hne, ← hSz, p1cgSc_chi_apply a hz2, norm_mul] at h1
  rw [p1ng_norm_phi hz2]
  have hc := nodeSa_norm_c_lt ha0 ha
  have hn := norm_nonneg (nodeU_chart z)
  have hc0 := norm_nonneg (nodeSa_c a)
  have := p1mob3_neck_le hb0 hb
  nlinarith

/-- **The glued map of type `11` of a small section, over every pair of gluing parameters**: for
every `ε > 0` there is `r > 0` such that for every cut-off `β`, `0 < |a₁|, |a₂| < 1/2` and
`x ∈ E_c` with `‖x‖ < r`, `G₁₁ = ⊕_{a₂}(⊕_{a₁}(exp(η_x)))` has `d(G₁₁(y), S_{a₁}(y)) < 1` for
all `y` and `d(G₁₁(S_{a₁}⁻¹(eᵢ)), eᵢ) < ε`. -/
theorem p1mob3_corner_gl {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → a₂ ≠ 0 →
      ‖a₂‖ < 1 / 2 → ∀ x : (ntEuSc C) 0, ‖x‖ < r →
        (∀ y, dist (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x)) β a₁ a₂ y) (p1cgSc a₁ y) < 1) ∧
        ∀ i, dist (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C x)) β a₁ a₂
          ((p1c8ScAut a₁).ψ (pt i))) (pt i) < ε := by
  obtain ⟨ρ, hρ, ε₁, hε₁, hin, hout⟩ := p1c7_ball_rad hε
  obtain ⟨ε₂, hε₂, Hpt⟩ := p1mob3_gl_pt (lt_min hε hε₁)
  set ε₃ := min (min ε₂ ε₁) (1 / 10) with hε₃
  have hε₃0 : 0 < ε₃ := lt_min (lt_min hε₂ hε₁) (by norm_num)
  have hε₃1 : ε₃ ≤ 1 / 10 := min_le_right _ _
  obtain ⟨r, hr, hcl⟩ := p1c7_corner_close C hε₃0
  refine ⟨r, hr, fun {β} hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ x hx => ?_⟩
  set u := ntExp ntCentre3 C.L (ntocEta C x) with hu
  have hcl' : ∀ z, dist (u z) (ntCentre3.fold z) < ε₃ := hcl x hx
  have hmain : ∀ z, dist (u (NTSph.comp chain3.k 0 z)) z < ε₃ := fun z => by
    have h1 := hcl' (NTSph.comp chain3.k 0 z)
    rwa [p1c7_fold_main] at h1
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z,
      dist (u (NTSph.comp chain3.k v z)) (pt 2) < ε₃ := fun v hv z => by
    have h1 := hcl' (NTSph.comp chain3.k v z)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  have hW1 : ∀ z, dist (p1cgW1 u (Sum.inl z)) (id z) < ε₃ := hmain
  have hW1' : ∀ z, dist (p1cgW1 u (Sum.inr z)) (pt 2) < ε₃ := hgh 1 (by decide)
  have hG1 : ∀ z, dist (p1NGl β a₁ (p1cgW1 u) z) z < 2 * ε₃ + 1 / 100 := fun z =>
    p1mob3_gl_closeF hβ ha0₁ ha₁ (by linarith) id (p1cgW1 u) p1mob3_id_neck hW1 hW1' z
  have hP1 := Hpt hβ a₁ ha0₁ ha₁ (p1cgW1 u) (fun z => (hW1 z).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))) (fun z => (hW1' z).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨fun y => ?_, fun i => ?_⟩
  · have h := p1mob3_gl_closeF hβ ha0₂ ha₂ (ε' := 2 * ε₃ + 1 / 100) (by linarith) (p1cgSc a₁)
      (p1cgGl10 u β a₁) (fun z hz h => p1mob3_Sc_neck a₁ z hz h ha0₁ ha₁)
      (fun z => hG1 (p1cgSc a₁ z))
      (fun z => (hgh 2 (by decide) z).trans_le (by linarith)) y
    change dist (p1NGl β a₂ (p1cgGl10 u β a₁) y) (p1cgSc a₁ y) < 1
    linarith
  · by_cases hi : i = 2
    · subst hi
      have e2 : (p1c8ScAut a₁).ψ (pt 2) = pt 2 := by
        have := (p1c8ScAut a₁).left (pt 2)
        rwa [(p1c8ScAut_hyps a₁).1] at this
      rw [e2]
      have h1 : p1cgGl10 u β a₁ (Sum.inl (pt 2)) ∈ (φe).source ∧
          φe (p1cgGl10 u β a₁ (Sum.inl (pt 2))) ∈ ball (φe (pt 2)) ρ := by
        refine hin _ ?_
        rw [p1cgGl10_inl, p1cgSc_pt2]
        exact (hP1 2).trans_le (min_le_right _ _)
      have h2 : ∀ z, p1cgGl10 u β a₁ (Sum.inr z) ∈ (φe).source ∧
          φe (p1cgGl10 u β a₁ (Sum.inr z)) ∈ ball (φe (pt 2)) ρ := fun z =>
        hin _ ((hgh 2 (by decide) z).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      obtain ⟨hs, hb⟩ := p1c8_gl_ball_at hβ a₂ (pt_ne_neg 2) h1 h2
      exact hout _ hs hb
    · change dist (p1NGl β a₂ (p1cgGl10 u β a₁) ((p1c8ScAut a₁).ψ (pt i))) (pt i) < ε
      rw [p1NGl_of_far hβ a₂ _ (p1mob3_Sc_far hi ha0₁ ha₁ ha0₂ ha₂), p1cgGl10_inl]
      have hSz : p1cgSc a₁ ((p1c8ScAut a₁).ψ (pt i)) = pt i := (p1c8ScAut a₁).right (pt i)
      rw [hSz]
      exact (hP1 i).trans_le (min_le_left _ _)

/-- **The holomorphic objects of a corner chart over `a₁, a₂ ≠ 0` with small section are smooth
Möbius maps, for every pair of gluing parameters of the chart** (`p1c8_C11_nf` with no bound on
`|a₁|, |a₂|`). -/
theorem p1mob3_C11_nf : ∃ r > 0, ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc)
    (τ : Equiv.Perm (Fin 3)), q.1.1.1 ≠ 0 → q.1.1.2 ≠ 0 →
      ‖q.1.2‖ < r → (p1CObjF hR hβ q τ).IsHolomorphic jStd →
        ∃ p, P1ClsSmNF (p1CObjF hR hβ q τ) p := by
  obtain ⟨ε, hε, Hid⟩ := p1mob3_mob_near
  obtain ⟨r, hr, Hcl⟩ := p1mob3_corner_gl C hε
  refine ⟨r, hr, fun {κ rc} hR {β} hβ q τ h₁ h₂ hx hhol => ?_⟩
  have hd := p1cst_obj_ne hR hβ τ q h₁ h₂
  have hcr := p1c8_dbar_of_sph hd.1 hd.2 hhol
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  set G := p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C q.1.2)) β q.1.1.1 q.1.1.2 with hG
  have hGh : sphere3.dbar jStd G = 0 := (p1nc_dbar_zero_iff sphere3 κ G).1 hcr
  have hGd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y := fun y =>
    (p1cr_loc11 hη hβ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) y).contMDiffAt.mdifferentiableAt
      (by simp)
  set S := p1c8ScAut q.1.1.1 with hS
  set h : S2 → S2 := G ∘ S.ψ with hh
  have hhd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y := fun y =>
    (hGd _).comp y ((S.smooth_ψ y).mdifferentiableAt (by simp))
  have hhh : sphere3.dbar jStd h = 0 := p1c8_dbar_comp_aut S.symm hGd hGh
  obtain ⟨Hc, Hp⟩ := Hcl hβ q.1.1.1 q.1.1.2 h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) q.1.2 hx
  have hhc : ∀ y, dist (h y) y < 1 := fun y => by
    have e := Hc (S.ψ y)
    have e2 : p1cgSc q.1.1.1 (S.ψ y) = y := S.right y
    rwa [e2] at e
  obtain ⟨hq, eq⟩ := Hid h hhd hhh hhc Hp
  refine p1c8_smNF_of_aut hd.1 hd.2
    (p1MAutComp S (p1MAutComp (p1MobAut ⟨p1clsTrip h, hq⟩) (p1MobAut κ))) fun y => ?_
  change p1Mob κ (p1Mob ⟨p1clsTrip h, hq⟩ (S.φ y)) = p1Mob κ (G y)
  have e1 := congrFun eq (S.φ y)
  have e2 : h (S.φ y) = G y := by
    change G (S.ψ (S.φ y)) = G y
    rw [S.left]
  rw [← e1, e2]

end Corner

/-! ## 6. The corner objects of type `10`, and every corner object with small section -/

section Corner10

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3}

/-- **The holomorphic objects of a corner chart over `a₁ ≠ 0`, `a₂ = 0` with small section are
ghost-bubble normal forms, for every gluing parameter `a₁` of the chart** (`p1c8_C10_nf` with no
bound on `|a₁|`). -/
theorem p1mob3_C10_nf (C : NTChart chain3 ntCentre3) : ∃ r > 0, ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3),
      q.1.1.1 ≠ 0 → q.1.1.2 = 0 → ‖q.1.2‖ < r →
      (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
        ∃ c, P1ClsNNF (p1CObjF hR hβ q (p1cdTau m)) (p1NMain m) c := by
  obtain ⟨ε, hε, Hid⟩ := p1mob3_mob_near
  obtain ⟨ε', hε', Hpt⟩ := p1mob3_gl_pt hε
  set ε₃ := min ε' (1 / 4) with hε₃
  have hε₃0 : 0 < ε₃ := lt_min hε' (by norm_num)
  have hε₃1 : ε₃ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r, hr, hcl⟩ := p1c7_corner_close C hε₃0
  refine ⟨r, hr, fun {κ rc} hR {β} hβ q m h₁ h₂ hx hhol => ?_⟩
  obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_10 hR hβ q h₁ h₂)
    (p1CObj_forget hR hβ q (p1cdTau m))
  have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
  rw [e'] at hhol ⊢
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  set u := ntExp ntCentre3 C.L (ntocEta C q.1.2) with hudef
  set a₁ := q.1.1.1 with ha₁def
  have hah : ‖a₁‖ < 1 / 2 := p1co_half₁ q
  obtain ⟨⟨hGh, hGd⟩, ⟨hCh, hCd⟩⟩ :=
    p1c8_corner_mdiff10 (κ := κ) hβ h₁ (p1co_half₁ q) hη (fun z => hhol z)
  -- closeness
  have hcl' : ∀ z, dist (u z) (ntCentre3.fold z) < ε₃ := hcl q.1.2 hx
  have hmain : ∀ z, dist (u (NTSph.comp chain3.k 0 z)) z < ε₃ := fun z => by
    have h1 := hcl' (NTSph.comp chain3.k 0 z)
    rwa [p1c7_fold_main] at h1
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z,
      dist (u (NTSph.comp chain3.k v z)) (pt 2) < ε₃ := fun v hv z => by
    have h1 := hcl' (NTSph.comp chain3.k v z)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  have hW1 : ∀ z, dist (p1cgW1 u (Sum.inl z)) (id z) < ε₃ := hmain
  have hW1' : ∀ z, dist (p1cgW1 u (Sum.inr z)) (pt 2) < ε₃ := hgh 1 (by decide)
  -- the main sphere
  set G := p1cgGl10 u β a₁ ∘ Sum.inl with hG
  set S := p1c8ScAut a₁ with hS
  set h : S2 → S2 := G ∘ S.ψ with hh
  have hhe : ∀ y, h y = p1NGl β a₁ (p1cgW1 u) y := fun y => by
    change p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ (S.ψ y)) = _
    rw [show p1cgSc a₁ (S.ψ y) = y from S.right y]
  have hhd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y := fun y =>
    (hGd _).comp y ((S.smooth_ψ y).mdifferentiableAt (by simp))
  have hhh : sphere3.dbar jStd h = 0 := p1c8_dbar_comp_aut S.symm hGd hGh
  have hhc : ∀ y, dist (h y) y < 1 := fun y => by
    rw [hhe]
    have := p1mob3_gl_closeF hβ h₁ hah hε₃1 id (p1cgW1 u) p1mob3_id_neck hW1 hW1' y
    change dist _ y < _ at this
    linarith
  have hhp : ∀ i, dist (h (pt i)) (pt i) < ε := fun i => by
    rw [hhe]
    exact Hpt hβ a₁ h₁ hah (p1cgW1 u) (fun z => (hW1 z).trans_le (min_le_left _ _))
      (fun z => (hW1' z).trans_le (min_le_left _ _)) i
  obtain ⟨hq, eq⟩ := Hid h hhd hhh hhc hhp
  set Ψ := p1MAutComp S (p1MAutComp (p1MobAut ⟨p1clsTrip h, hq⟩) (p1MobAut κ)) with hΨ
  have hΨG : ∀ y, Ψ.φ y = p1Mob κ (G y) := fun y => by
    change p1Mob κ (p1Mob ⟨p1clsTrip h, hq⟩ (S.φ y)) = p1Mob κ (G y)
    have e1 := congrFun eq (S.φ y)
    have e2 : h (S.φ y) = G y := by
      change G (S.ψ (S.φ y)) = G y
      rw [S.left]
    rw [← e1, e2]
  have hinj : Injective Ψ.φ := Function.LeftInverse.injective Ψ.left
  have hne : ∀ {i j : Fin 3}, i ≠ j → Ψ.φ (pt i) ≠ Ψ.φ (pt j) := fun hij e =>
    hij (pt_injective (hinj e))
  let c : p1Conf3 := ⟨(Ψ.φ (pt 0), Ψ.φ (pt 1), Ψ.φ (pt 2)), hne (by decide), hne (by decide),
    hne (by decide)⟩
  have hc : Ψ.φ = p1Mob c := p1Mob_unique c Ψ fun i => by fin_cases i <;> rfl
  -- the ghost sphere
  have hmiss : ∀ z, (p1cgGl10 u β a₁ ∘ Sum.inr) z ≠ -pt 2 := fun z e => by
    have h1 : dist (p1cgGl10 u β a₁ (Sum.inr z)) (pt 2) < 1 :=
      (hgh 2 (by decide) z).trans_le (by linarith)
    change p1cgGl10 u β a₁ (Sum.inr z) = -pt 2 at e
    rw [e, p1c7_dist_neg] at h1
    norm_num at h1
  have hconst := p1cls_const_of_ne hCd hCh hmiss
  -- the node
  have hm := (p1CObj10F (hR.adm _ (p1co_lt q)) hβ κ (p1cdTau m) h₁ (p1co_half₁ q)).matching
    (Sum.inl (pt 2)) (Sum.inr (pt 2)) (Set.mem_singleton _)
  change p1Mob κ (p1cgGl10 u β a₁ (Sum.inl (pt 2))) =
    p1Mob κ (p1cgGl10 u β a₁ (Sum.inr (pt 2))) at hm
  refine ⟨c, p1c8Iso10 m h₁ (p1co_half₁ q), fun x => ?_⟩
  rcases x with y | y
  · change p1Mob c y = p1Mob κ (G y)
    rw [← hc, hΨG]
  · change p1NCentreU c (Sum.inr (p1Mob (p1c8P m) y)) = p1Mob κ (p1cgGl10 u β a₁ (Sum.inr y))
    rw [p1NCentreU_inr]
    change Ψ.φ (pt 2) = _
    rw [hΨG]
    exact hm.trans (congrArg (p1Mob κ) (hconst (pt 2) y))

/-- **Every holomorphic object of a corner chart with small section is in normal form**: for
every chart `C` on the chain and Möbius map `M_κ` there is `r > 0` such that every
`jStd`-holomorphic object `p1CObjF hR hβ q τ_m`, `q = ((a₁, a₂), x)` with `‖x‖ < r` and any
gluing parameters `a₁, a₂` of the chart, satisfies `P1ClsNF ∨ P1ClsDNF` (`p1c8_C_nf_all` with no
bound on `|a₁|, |a₂|`). -/
theorem p1mob3_C_nf_all (C : NTChart chain3 ntCentre3) (κ : p1Conf3) : ∃ r > 0, ∀ {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3),
      ‖q.1.2‖ < r → (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
        P1ClsNF (p1CObjF hR hβ q (p1cdTau m)) ∨ P1ClsDNF (p1CObjF hR hβ q (p1cdTau m)) := by
  obtain ⟨r₀, hr₀, H0⟩ := p1c7_CObjF_nf C κ
  obtain ⟨r₁, hr₁, H10⟩ := p1mob3_C10_nf C
  obtain ⟨r₂, hr₂, H11⟩ := p1mob3_C11_nf C
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂),
    fun {rc} hR {β} hβ q m hx hhol => ?_⟩
  have hx₀ : ‖q.1.2‖ < r₀ := hx.trans_le (min_le_left _ _)
  have hx₁ : ‖q.1.2‖ < r₁ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx₂ : ‖q.1.2‖ < r₂ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases h₁ : q.1.1.1 = 0
  · obtain ⟨c', hc'⟩ := H0 hR hβ q m h₁ hx₀ hhol
    rcases hc' with ⟨-, hC⟩ | ⟨h0, ha, hC⟩
    · exact Or.inr (Or.inr ⟨m, c', hC⟩)
    · obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 ha
      exact Or.inr (Or.inl ⟨l, _, hl, c', p1cls_C01_T hl hC⟩)
  · by_cases h₂ : q.1.1.2 = 0
    · obtain ⟨c, hc⟩ := H10 hR hβ q m h₁ h₂ hx₁ hhol
      exact Or.inl (Or.inr ⟨_, c, hc⟩)
    · obtain ⟨p, hp⟩ := H11 hR hβ q (p1cdTau m) h₁ h₂ hx₂ hhol
      exact Or.inl (Or.inl ⟨p, hp⟩)

/-- **The hypotheses of `p1mob3_C_nf_all` are met** at the centre `q = 0` of every chart with a
radius, for every `r > 0`. -/
theorem p1mob3_C_nf_all_hyps {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (m : Fin 3) {r : ℝ} (hr : 0 < r) :
    ‖(p1coO0 (C := C) hR.pos).1.2‖ < r ∧
      (p1CObjF hR hβ (p1coO0 (C := C) hR.pos) (p1cdTau m)).IsHolomorphic jStd :=
  (p1c8_C_nf_all_hyps hR hβ m hr).2.2

end Corner10

end GWMemoir
