import GWMemoir.P1Hg4
import GWMemoir.P1Hf7

/-!
# The charts at a twisted triple point: small radii and slice points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.

* `P1hgRad.mono`: the radius conditions pass to smaller radii.
* **`p1hg_ok_small`**: they hold for small radii, for every twist whose centre has the areas `∫ ω`
  and `0` and an injective differential at the slice points `e₀`, `e₁`, and every closed disc of
  moduli in `Λ_l`.
* `p1hgSl T c`: the twist reparametrised on the main sphere by a Möbius map `M_c` with
  `M_c(e₂) = e₂`: the slice points `e₀`, `e₁` become `c₀`, `c₁`; `p1hgDom`: the automorphism
  `M_c ⊔ id` of the nodal domain; `p1hgV_sl`.
* **`p1hg_exists_slice`**: every twisted centre of area `∫ ω` on the main sphere has two different
  slice points `q₀, q₁ ≠ e₂` with injective differential.
* **`p1hg_ok_of_slice`**, **`p1hg_exists_chart_at`**: every twisted centre of areas `∫ ω` and `0` on
  the nodal domain with the marked points `χ⁻¹(l), -e₂, χ⁻¹(lκ₀)`, for every `κ₀ ∈ Λ_l`, is up to an
  automorphism of the domain the centre of a chart, with arbitrarily small radii.
* **`p1hg_exists_unif_at`**: the same with the tree chart and the uniformizer.
* **`p1hg_exists_ok`**: a witness for all hypotheses, for every modulus `κ₀ ∉ {0, 1}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. The radius conditions for small radii -/

section Small

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **The radius conditions pass to smaller radii.** -/
theorem P1hgRad.mono {D : P1hgDat} {κ e ε : ℝ} (h : P1hgRad hA δ h0 hmono hD D κ e ε) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ D.r) (hs' : s ≤ D.s) :
    P1hgRad hA δ h0 hmono hD { D with r := r, pos := hr, s := s, spos := hs } κ e ε where
  rad := h.rad.mono hr hr'
  wt := h.wt
  cls_main := h.cls_main
  cls_ghost := h.cls_ghost
  inj := h.inj
  len := h.len
  flat := h.flat
  thin a ha0 ha := h.thin a ha0 (ha.trans_le hs')
  κpos := h.κpos
  κle := h.κle
  mod := h.mod
  clo0 x hx := h.clo0 x (hx.trans_le hr')
  clo hβ a ha0 ha x hx := h.clo hβ a ha0 (ha.trans_le hs') x (hx.trans_le hr')
  εpos := h.εpos
  far := h.far
  sig q hq x hx := h.sig q hq x (hx.trans_le hr')
  sep0 := h.sep0
  sep a a' ha0 ha ha0' ha' := h.sep a a' ha0 (ha.trans_le hs') ha0' (ha'.trans_le hs')
  lam := h.lam

theorem P1hgOK.mono {D : P1hgDat} (h : P1hgOK hA δ h0 hmono hD D) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hr' : r ≤ D.r) (hs' : s ≤ D.s) :
    P1hgOK hA δ h0 hmono hD { D with r := r, pos := hr, s := s, spos := hs } :=
  let ⟨κ, e, ε, h⟩ := h
  ⟨κ, e, ε, h.mono hr hs hr' hs'⟩

variable (hA δ h0 hmono hD) in
/-- **The radius conditions hold for small radii**, for every twist `T` for which the twisted centre
`V` has area `∫ ω` on the main sphere and `0` on the ghost sphere and `dV` is injective at `e₀` and
`e₁`, and for every closed disc of moduli in `Λ_l`. -/
theorem p1hg_ok_small (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (T : P1hdTw twoSpheres) {l κ₀ : ℂ} {t : ℝ} (ht : 0 < t)
    (hlam : ∀ k ∈ closedBall κ₀ t, P1TripLam l k)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0)
    (hinj : ∀ q, P1hgSl q →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q)) :
    ∃ (s₁ : ℝ) (r₀ : ℝ) (_ : 0 < r₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ r₀ →
      P1hgOK hA δ h0 hmono hD
        { A := T, l := l, κ₀ := κ₀, t := t, tpos := ht, r := r, pos := hr, s := s, spos := hs,
          s₁ := s₁ } := by
  have hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z : S2 => p1hfV T (Sum.inl z) := p1hfV_inl_smooth T
  have hA1 : (𝕊).area omS2 (fun z : S2 => p1hfV T (Sum.inl z)) (pt 0) = p1soA :=
    (p1hf_area_main T (pt 0)).symm.trans hm
  have hs0' : ∀ j, 0 ≤ A.s0 j := fun j => zero_le_one.trans (hs0 j)
  obtain ⟨r₁, h₁⟩ := p1nf_exists_rad hA δ h0 hmono hD hs0 hδ0 hδ p1Std
  -- the discs at the slice points
  obtain ⟨ε₀, hε₀, ρ₀, hρ₀, hsig0⟩ := p1hg_exists_sig (T := T) pt0_ne_pt2 hA δ h0 hmono hD
    p1hg_norm_psi_pt0 hs0' (hinj _ (Or.inl rfl))
  obtain ⟨ε₁, hε₁, ρ₁, hρ₁, hsig1⟩ := p1hg_exists_sig (T := T) p1np_pt1_ne_pt2 hA δ h0 hmono hD
    p1np_norm_psi_pt1.le hs0' (hinj _ (Or.inr rfl))
  obtain ⟨c₀, hc₀, hfar0⟩ := p1hf_far_nhds pt0_ne_pt2
  obtain ⟨c₁, hc₁, hfar1⟩ := p1hf_far_nhds p1np_pt1_ne_pt2
  obtain ⟨ε₂, hε₂, hfar0'⟩ := Metric.eventually_nhds_iff.1 hfar0
  obtain ⟨ε₃, hε₃, hfar1'⟩ := Metric.eventually_nhds_iff.1 hfar1
  obtain ⟨ε, hε, le0, le1, le2, le3⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by
    refine ⟨min (min ε₀ ε₁) (min ε₂ ε₃) / 2,
      half_pos (lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃)), ?_⟩
    have a0 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have a1 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    have a2 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
    have a3 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨τ₀, hτ₀, hsep0⟩ := p1hg_exists_sep0 hv hA1 hε
  obtain ⟨τ₁, hτ₁, hsep1⟩ := p1hg_exists_sep (A := T) hA1 hlam hε
  obtain ⟨ρ, hρ⟩ := p1hf_exists_flat T
  -- the length `s₁`
  obtain ⟨ρ₂, hρ₂0, f1, f2, f3⟩ : ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ρ₂ ≤ c₀ ∧ ρ₂ ≤ c₁ :=
    ⟨min ρ (min c₀ c₁), lt_min hρ.pos (lt_min hc₀ hc₁), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨s₁, hs₁, hs₁ρ⟩ : ∃ s₁, 0 ≤ s₁ ∧ p1hfRho s₁ ≤ ρ₂ := by
    refine ⟨max 0 (-Real.log ρ₂), le_max_left _ _, ?_⟩
    rw [p1hfRho, ← Real.le_log_iff_exp_le hρ₂0]
    have h1 := le_max_right 0 (-Real.log ρ₂)
    have h2 := le_max_left 0 (-Real.log ρ₂)
    nlinarith [Real.pi_gt_three]
  obtain ⟨κ, hκ, k0, k1, k2⟩ : ∃ κ > 0, κ ≤ τ₀ ∧ κ ≤ τ₁ ∧ κ ≤ 1 :=
    ⟨min τ₀ (min τ₁ 1), lt_min hτ₀ (lt_min hτ₁ one_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨e, he, hmod⟩ := p1hf_exists_mod T hκ
  obtain ⟨r₃, hr₃, hclo0⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc he
  obtain ⟨r₄, hr₄, hclo⟩ := p1c8_eta_gl_close hA δ h0 hmono hD (half_pos he)
  obtain ⟨s₃, hs₃, hlen⟩ := Neck.Trans257.germ257_len_ge (2 * (s₁ + 1))
  obtain ⟨R, hR, b1, b2, b3, b4, b5, b6, b7⟩ : ∃ R > 0, R ≤ r₁ ∧ R ≤ ρ₀ ∧ R ≤ ρ₁ ∧ R ≤ r₃ ∧
      R ≤ r₄ ∧ R ≤ s₃ ∧ R ≤ τ₁ := by
    refine ⟨min r₁ (min ρ₀ (min ρ₁ (min r₃ (min r₄ (min s₃ τ₁))))), ?_, ?_⟩
    · exact lt_min h₁.pos (lt_min hρ₀ (lt_min hρ₁ (lt_min hr₃ (lt_min hr₄ (lt_min hs₃ hτ₁)))))
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨s₁, R, hR, fun r s hr hs hrr hss => ⟨κ, e, ε, ?_⟩⟩
  exact
    { rad := h₁.mono hr (hrr.trans b1)
      wt := hδ
      cls_main := hm
      cls_ghost := hg
      inj := hinj
      len := hs₁
      flat := hρ.mono (p1hfRho_pos s₁) (hs₁ρ.trans f1)
      thin := fun a ha0 ha => by
        have := hlen a ha0 (ha.trans_le (hss.trans b6))
        linarith
      κpos := hκ
      κle := k2
      mod := hmod
      clo0 := fun x hx y => hclo0 x (hx.trans_le (hrr.trans b4)) y
      clo := fun hβ a ha0 ha x hx y =>
        hclo hβ a ha0 (ha.trans_le (hss.trans b5)) x (hx.trans_le (hrr.trans b5)) y
      εpos := hε.le
      far := by
        rintro q (rfl | rfl) z hz
        · exact (hfar0' (hz.trans_lt le2)).mono (hs₁ρ.trans f2)
        · exact (hfar1' (hz.trans_lt le3)).mono (hs₁ρ.trans f3)
      sig := by
        rintro q (rfl | rfl) x hx hη z hz hval
        · exact hsig0 x (hx.trans_le (hrr.trans b2)) hη z (hz.trans le0) hval
        · exact hsig1 x (hx.trans_le (hrr.trans b3)) hη z (hz.trans le1) hval
      sep0 := fun m m2 hm' => by
        obtain ⟨z, hz⟩ := hsep0 m m2 hm'
        exact ⟨z, (mul_le_mul_of_nonneg_left k0 zero_le_two).trans hz⟩
      sep := fun a a' ha0 ha ha0' ha' k hk k' hk' m m2 m3 m4 hm' => by
        obtain ⟨z, hz⟩ := hsep1 a a' ha0 (ha.trans_le (hss.trans b7)) ha0'
          (ha'.trans_le (hss.trans b7)) k (ball_subset_closedBall hk) k'
          (ball_subset_closedBall hk') m m2 m3 m4 hm'
        exact ⟨z, (mul_le_mul_of_nonneg_left k1 zero_le_two).trans hz⟩
      lam := fun k hk => hlam k (ball_subset_closedBall hk) }

end Small

/-! ## 2. The reparametrised twist -/

/-- **The twist reparametrised by `M_c` on the main sphere**, `M_c(e₂) = e₂`. -/
def p1hgSl (T : P1hdTw twoSpheres) (c : p1Conf3) (hc : p1Mob c (pt 2) = pt 2) :
    P1hdTw twoSpheres where
  c := Sum.elim (p1hdRep (fun y => T.c (Sum.inl y)) c) fun y => p1hdMul (T.c (Sum.inr y)) c
  smooth := by
    rintro (y | y)
    · exact contMDiffAt_inl_iff.2 (contMDiff_p1hdRep (p1hf_smooth_inl T) _ y)
    · exact contMDiffAt_inr_iff.2 (p1hdMul_smoothAt (p1hf_smooth_inr T y) contMDiffAt_const)
  const p hp := by
    obtain ⟨c₀, hc₀⟩ := T.const p hp
    have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
    subst hp'
    have h1 := hc₀ (Sum.inl (pt 2) : S22) (Sym2.mem_mk_left _ _)
    have h2' := hc₀ (Sum.inr (pt 2) : S22) (Sym2.mem_mk_right _ _)
    refine ⟨p1hdMul c₀ c, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · have h3 : ∀ᶠ y in 𝓝 (p1Mob c (pt 2)), T.c (Sum.inl y) = c₀ := by
        rw [hc]
        exact (continuous_inl.tendsto (pt 2)).eventually h1
      exact p1hf_ev_inl (p1hdRep_near (c := fun y => T.c (Sum.inl y)) h3)
    · have h3 := (continuous_inr.tendsto (pt 2)).eventually h2'
      refine p1hf_ev_inr ?_
      filter_upwards [h3] with y hy
      exact congrArg (fun c' => p1hdMul c' c) hy

section Slice

variable {T : P1hdTw twoSpheres} {c : p1Conf3} {hc : p1Mob c (pt 2) = pt 2}

lemma p1hgV_sl_inl (y : S2) :
    p1hfV (p1hgSl T c hc) (Sum.inl y) = p1hfV T (Sum.inl (p1Mob c y)) :=
  p1hdRep_apply (fun y => T.c (Sum.inl y)) c y y

lemma p1hgV_sl_inr (y : S2) : p1hfV (p1hgSl T c hc) (Sum.inr y) = p1hfV T (Sum.inr y) :=
  (p1Mob_p1hdMul (T.c (Sum.inr y)) c (pt 2)).trans (congrArg (p1Mob (T.c (Sum.inr y))) hc)

/-- **The automorphism `M_c ⊔ id` of the nodal domain**, for `M_c(e₂) = e₂`. -/
def p1hgDom {l k : ℂ} (hl : P1TripLam l k) (c : p1Conf3) (hc : p1Mob c (pt 2) = pt 2) :
    (p1TripDom0F l k hl).Iso (p1TripDom0F l k hl) where
  φ := Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c)) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c))
          (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap (p1Mob c x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c))
            (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]
      exact ContinuousLinearMap.ext fun v => (p1Mob_holo c x v).symm
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c))
          (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap x).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c))
            (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr, p1nn_mfderiv_refl]
      rfl
  marked i := by
    change Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c)) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
      (p1TripMarked l k (p1TripLab i)) = p1TripMarked l k (p1TripLab i)
    rw [p1TripMarked_lab]
    rfl
  nodes := by
    change Sym2.map _ '' {s((Sum.inl (pt 2) : S22), Sum.inr (pt 2))} =
      {s((Sum.inl (pt 2) : S22), Sum.inr (pt 2))}
    rw [image_singleton]
    have e : Diffeomorph.sumCongr (p1MAutDiffeo (p1MobAut c)) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
        (Sum.inl (pt 2) : S22) = (Sum.inl (pt 2) : S22) := congrArg Sum.inl hc
    exact congrArg (fun x : S22 => ({s(x, (Sum.inr (pt 2) : S22))} : Set (Sym2 S22))) e

/-- **The reparametrised centre** is `V ∘ (M_c ⊔ id)`. -/
theorem p1hgV_sl {l k : ℂ} (hl : P1TripLam l k) (y : S22) :
    p1hfV (p1hgSl T c hc) y = p1hfV T ((p1hgDom hl c hc).φ y) := by
  rcases y with y | y
  · exact p1hgV_sl_inl y
  · exact p1hgV_sl_inr y

/-- **The reparametrised centre has the same areas.** -/
theorem p1hg_slice_data (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) :
    twoSpheres.area omS2 (p1hfV (p1hgSl T c hc)) (Sum.inl (pt 0)) = p1soA ∧
      twoSpheres.area omS2 (p1hfV (p1hgSl T c hc)) (Sum.inr (pt 0)) = 0 := by
  have hvs := p1hfV_inl_smooth T
  have e1 : (fun z : S2 => p1hfV (p1hgSl T c hc) (Sum.inl z)) =
      fun z => p1hfV T (Sum.inl ((p1MobAut c).φ z)) := funext p1hgV_sl_inl
  have hm' := (p1hf_area_main T (pt 0)).symm.trans hm
  refine ⟨?_, ?_⟩
  · rw [p1hf_area_main, e1]
    refine (p1hc_area_comp (p1hfIso (p1MobAut c)) le_rfl one_pos
      (by nlinarith [Real.pi_gt_three]) (p1hf_sm_reg hvs hm') (pt 0)).trans ?_
    exact Eq.trans (p1so_area_congr_comp ((p1hf_conn _).trans (p1hf_conn _).symm)) hm'
  · rw [p1hf_area_inr fun y => (p1hfV_smooth _ y).of_le (by simp)]
    rw [p1hf_area_inr fun y => (p1hfV_smooth _ y).of_le (by simp)] at hg
    have e2 : (fun z : S2 => p1hfV (p1hgSl T c hc) (Sum.inr z)) =
        fun z => p1hfV T (Sum.inr z) := funext p1hgV_sl_inr
    rw [e2]; exact hg

lemma p1hg_surj_of_inj (L : E2 →L[ℝ] E2) (h : Injective L) : Surjective L :=
  LinearMap.surjective_of_injective (f := (L : E2 →ₗ[ℝ] E2)) h

lemma p1hg_slice_deriv (p : S2) : ∃ L : E2 →L[ℝ] E2, Bijective L ∧
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV (p1hgSl T c hc) (Sum.inl z)) p =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (p1Mob c p)).comp L := by
  have e1 : (fun z : S2 => p1hfV (p1hgSl T c hc) (Sum.inl z)) =
      (fun z : S2 => p1hfV T (Sum.inl z)) ∘ (p1MobAut c).φ := funext p1hgV_sl_inl
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z))
      ((p1MobAut c).φ p) := (p1hfV_inl_smooth T _).mdifferentiableAt (by simp)
  have e := mfderiv_comp p h3 (((p1MobAut c).smooth_φ _).mdifferentiableAt (by simp))
  have hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).φ p : E2 →L[ℝ] E2) :=
    p1hf_mob_dinj (p1MobAut c) p
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).φ p, ⟨hi, ?_⟩, ?_⟩
  · exact p1hg_surj_of_inj _ hi
  · rw [e1]; exact e

/-- The differential of the reparametrised centre is injective at `p` if and only if the one of the
centre is injective at `M_c(p)`. -/
theorem p1hg_slice_inj (p : S2) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV (p1hgSl T c hc) (Sum.inl z)) p) ↔
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) (p1Mob c p)) := by
  obtain ⟨L, hL, e⟩ := p1hg_slice_deriv (T := T) (c := c) (hc := hc) p
  rw [e]
  refine ⟨fun h a b hab => ?_, fun h => h.comp hL.1⟩
  obtain ⟨a', rfl⟩ := hL.2 a
  obtain ⟨b', rfl⟩ := hL.2 b
  exact congrArg L (h hab)

end Slice

/-! ## 3. The slice points -/

/-- The triple `(q₀, q₁, e₂)`. -/
def p1hgConf (q₀ q₁ : S2) (h : q₀ ≠ q₁) (h0 : q₀ ≠ pt 2) (h1 : q₁ ≠ pt 2) : p1Conf3 :=
  ⟨(q₀, q₁, pt 2), h, h0, h1⟩

lemma p1hgConf_mob {q₀ q₁ : S2} (h : q₀ ≠ q₁) (h0 : q₀ ≠ pt 2) (h1 : q₁ ≠ pt 2) :
    p1Mob (p1hgConf q₀ q₁ h h0 h1) (pt 0) = q₀ ∧ p1Mob (p1hgConf q₀ q₁ h h0 h1) (pt 1) = q₁ ∧
      p1Mob (p1hgConf q₀ q₁ h h0 h1) (pt 2) = pt 2 :=
  ⟨p1Mob_eval _ 0, p1Mob_eval _ 1, p1Mob_eval _ 2⟩

/-- **Every twisted centre of area `∫ ω` on the main sphere has two different slice points.** -/
theorem p1hg_exists_slice {T : P1hdTw twoSpheres}
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) :
    ∃ q₀ q₁ : S2, q₀ ≠ q₁ ∧ q₀ ≠ pt 2 ∧ q₁ ≠ pt 2 ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q₀) ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q₁) := by
  obtain ⟨q, h0, h2, hi, -, -⟩ := p1hf_exists_slice hm
  obtain ⟨m0, -, m2⟩ := p1hgConf_mob h0 h2 pt0_ne_pt2
  set c := p1hgConf q (pt 0) h0 h2 pt0_ne_pt2
  obtain ⟨q', h0', h2', hi', -, -⟩ :=
    p1hf_exists_slice (p1hg_slice_data (c := c) (hc := m2) hm hg).1
  refine ⟨q, p1Mob c q', fun e => h0' ?_, h2, fun e => h2' ?_, hi, (p1hg_slice_inj q').1 hi'⟩
  · exact p1Mob_injective c (e.symm.trans m0.symm)
  · exact p1Mob_injective c (e.trans m2.symm)

/-! ## 4. Charts at every twisted centre -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0' : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0' hmono)

/-- A point of `Λ_l` is the centre of a closed disc in `Λ_l`. -/
theorem p1hg_exists_disc {l κ₀ : ℂ} (h : P1TripLam l κ₀) :
    ∃ t : ℝ, 0 < t ∧ ∀ k ∈ closedBall κ₀ t, P1TripLam l k := by
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 (p1tco_isOpen_lam_slice l) κ₀ h
  exact ⟨e / 2, half_pos he, fun k hk => hb (closedBall_subset_ball (half_lt_self he) hk)⟩

/-- **The radius conditions hold for small radii at every pair of slice points** with injective
differential. -/
theorem p1hg_ok_of_slice (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (T : P1hdTw twoSpheres) {l κ₀ : ℂ} {t : ℝ} (ht : 0 < t)
    (hlam : ∀ k ∈ closedBall κ₀ t, P1TripLam l k)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) {q₀ q₁ : S2} (h : q₀ ≠ q₁)
    (h0 : q₀ ≠ pt 2) (h1 : q₁ ≠ pt 2)
    (hi0 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q₀))
    (hi1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q₁)) :
    ∃ (s₁ : ℝ) (r₀ : ℝ) (_ : 0 < r₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ r₀ →
      P1hgOK hA δ h0' hmono hD
        { A := p1hgSl T (p1hgConf q₀ q₁ h h0 h1) (p1hgConf_mob h h0 h1).2.2, l := l, κ₀ := κ₀,
          t := t, tpos := ht, r := r, pos := hr, s := s, spos := hs, s₁ := s₁ } := by
  obtain ⟨m0, m1, m2⟩ := p1hgConf_mob h h0 h1
  obtain ⟨a1, a2⟩ := p1hg_slice_data (hc := m2) hm hg
  refine p1hg_ok_small hA δ h0' hmono hD hs0 hδ0 hδ _ ht hlam a1 a2 ?_
  rintro q (rfl | rfl)
  · exact (p1hg_slice_inj _).2 (by rw [m0]; exact hi0)
  · exact (p1hg_slice_inj _).2 (by rw [m1]; exact hi1)

/-- **Every twisted centre of areas `∫ ω` and `0` is the centre of a chart**, up to an automorphism
of the nodal domain, for every position `χ⁻¹(l), -e₂, χ⁻¹(lκ₀)` of the marked points with
`κ₀ ∈ Λ_l`, with arbitrarily small radii. -/
theorem p1hg_exists_chart_at (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (T : P1hdTw twoSpheres) {l κ₀ : ℂ} (hl : P1TripLam l κ₀)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hgDat) (f : (p1TripDom0F l κ₀ hl).Iso (p1TripDom0F l κ₀ hl)),
      P1hgOK hA δ h0' hmono hD D ∧ D.l = l ∧ D.κ₀ = κ₀ ∧ D.r ≤ b ∧ D.s ≤ b ∧
      ∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y) := by
  obtain ⟨q₀, q₁, h, h0, h1, hi0, hi1⟩ := p1hg_exists_slice hm hg
  obtain ⟨t, ht, hlam⟩ := p1hg_exists_disc hl
  obtain ⟨s₁, r₀, hr₀, H⟩ :=
    p1hg_ok_of_slice hA δ h0' hmono hD hs0 hδ0 hδ T ht hlam hm hg h h0 h1 hi0 hi1
  exact ⟨_, p1hgDom hl _ (p1hgConf_mob h h0 h1).2.2, H (min r₀ b) (min r₀ b) (lt_min hr₀ hb)
    (lt_min hr₀ hb) (min_le_left _ _) (min_le_left _ _), rfl, rfl, min_le_right _ _,
    min_le_right _ _, p1hgV_sl hl⟩

end Chart

/-- A twist of the tree of two spheres as a twist of `twoSpheres`: the spheres and the node are the
same. -/
def p1hgOfTree (T : P1hdTw sphTree2.X) : P1hdTw twoSpheres :=
  ⟨T.c, T.smooth, fun p hp => T.const p (by
    have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
    rw [hp']
    exact ⟨p1nbJ, rfl⟩)⟩

/-- The centre of a twist of the tree is the action of the twist on `u₀`. -/
lemma p1hgOfTree_V (T : P1hdTw sphTree2.X) (y : S22) :
    p1hfV (p1hgOfTree T) y = T.act p1NFold y := rfl

/-- **Charts with the uniformizer at every twisted centre**, on one tree chart `C` which does not
depend on the centre: `s₀ = 1`, the weights `nodeWeights`, and the slice points `σ = (e₀, e₁)`.  For
every twist `T` with the areas `∫ ω` and `0` and every `κ₀ ∈ Λ_l` there is a chart whose object over
the centre is isomorphic to the nodal domain with the marked points `χ⁻¹(l), -e₂, χ⁻¹(lκ₀)` and the
map `V_T`, and whose set `O` lies in the domain of the Cauchy–Riemann conclusions. -/
theorem p1hg_exists_unif_at :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (_ : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C), C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) (T : P1hdTw twoSpheres) {l κ₀ : ℂ} (hl : P1TripLam l κ₀),
        twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA →
        twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0 → ∀ {b : ℝ}, 0 < b →
        ∃ (D : P1hgDat) (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D),
          D.l = l ∧ D.κ₀ = κ₀ ∧ D.r ≤ b ∧ D.s ≤ b ∧
          (p1hgO C hβ D ⊆ p1trcDom (ball D.κ₀ D.t) D.κ₀ (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C)
            (ntA0 C) {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})) ∧
          ∃ f : (p1hgObj h (p1hgParC hle hE (p1hgO0 C hβ D))).dom.Iso (p1TripDom0F l κ₀ hl),
            ∀ y, (p1hgObj h (p1hgParC hle hE (p1hgO0 C hβ D))).u y = p1hfV T (f.φ y) := by
  obtain ⟨C, hle, h1, hE, -, -, -, hδ, hσ, -, -⟩ := p1t1_exists_chart
  refine ⟨C, hle, h1, hE, hδ, hσ, fun {β} hβ T {l κ₀} hl hm hg {b} hb => ?_⟩
  obtain ⟨D, f, hO, rfl, rfl, hr, hs, hV⟩ := p1hg_exists_chart_at (p1nb_isStdNeck C) C.δ C.h0
    C.hmono (p1nb_dense C) (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) T hl hm hg
    (lt_min hb (lt_min (ntIdxRad_pos C ntNodeDiscs_centre2) (ntA0_pos C)))
  refine ⟨D, hO, rfl, rfl, hr.trans (min_le_left _ _), hs.trans (min_le_left _ _),
    p1hgO_sub_cr C hβ D (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hs.trans ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
  obtain ⟨g1, g2⟩ := p1hgUnif_centre C hle hE h1 hβ hO hl
  have key : ∀ (α : StableMap omS2 3 3 (C.δ 0)), α.dom = p1TripDom0F D.l D.κ₀ hl →
      HEq α.u (p1hfV D.A) → ∃ f : α.dom.Iso (p1TripDom0F D.l D.κ₀ hl),
        ∀ y, α.u y = p1hfV T (f.φ y) := by
    rintro ⟨dom, u⟩ e1 e2
    change dom = _ at e1
    subst e1
    exact ⟨f, fun y => (congrFun (eq_of_heq e2) y).trans (hV y)⟩
  exact key _ g1 g2

/-! ## 5. Witness -/

/-- **Witness**: an atlas with the standard neck charts, gluing charts and the slice point in a
disc, and for every modulus `κ₀ ∉ {0, 1}` a chart with the radius conditions for the weights
`nodeWeights`. -/
theorem p1hg_exists_ok :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      ∀ {κ₀ : ℂ}, κ₀ ≠ 0 → κ₀ ≠ 1 → ∃ D : P1hgDat, D.κ₀ = κ₀ ∧
        P1hgOK hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D := by
  obtain ⟨A, hA, hG, hσ, h1, -⟩ := p1nf_exists_chart
  refine ⟨A, hA, hG, hσ, h1, fun {κ₀} k0 k1 => ?_⟩
  obtain ⟨l, t, ht, hlam⟩ := p1hg_exists_lam k0 k1
  obtain ⟨D, -, hD, -, hk, -⟩ := p1hg_exists_chart_at hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => (h1 j).ge) nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
    (P1hdTw.of twoSpheres p1Std) (hlam κ₀ (mem_closedBall_self ht.le)) p1hf_std_area.1
    p1hf_std_area.2 one_pos
  exact ⟨D, hk, hD⟩

end GWMemoir
