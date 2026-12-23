import GWMemoir.P1Hi5
import GWMemoir.P1Hd6
import GWMemoir.P1Hc4
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Every stable map with one node lies in a chart at a twisted centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13, for the maps to `ℙ¹` of degree one with one node.  The main sphere carries the node `e₂` and at
most one marked point `e₀`; the slice point is moved to `e₁` by an automorphism of the domain.

* **`p1hi_approx`**: a continuous map of the sphere is approximated by smooth maps with prescribed
  germs at finitely many points;
* `p1hi_exists_img`, **`p1hi_near_img`**: maps near `B · u₀` are in the image of the local addition,
  uniformly for twists `B` with values in a compact set;
* **`p1hi_exists_near_two`**, **`p1hi_exists_twist_two`**: a map of class `(3, δ₀)` of areas `∫ ω`,
  `0` is `B · ex_{u₀}(η_x)` for some twist `B` and some `x`;
* **`p1hi_exists_slice`**: the slice point of a map of class `(3, δ₀)`, from a regular value;
  `p1hi_exists_lower`: the lower bound for the distance of the values;
* **`p1hi_mem_chart`**: every stable map with one node is, up to an automorphism of the domain, a
  point `(0, η_y)` of a chart at a twisted centre with the radius conditions `P1hfOK`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))
local notation "𝕊" => p1jcSph jStd

/-! ## 1. Smooth approximation with prescribed germs -/

section Approx

/-- **Smooth approximation of a map of the sphere** with prescribed germs at finitely many points. -/
theorem p1hi_approx {f R : S2 → S2} (hf : Continuous f) (P : Finset S2)
    (hR : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ R y) (hRp : ∀ p ∈ P, R p = f p)
    {ε : ℝ} (hε : 0 < ε) : ∃ v : S2 → S2, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v ∧
      (∀ y, dist (v y) (f y) < ε) ∧ ∀ p ∈ P, ∀ᶠ y in 𝓝 p, v y = R y := by
  set e := min (ε / 4) (1 / 4) with he
  have he0 : 0 < e := lt_min (by positivity) (by norm_num)
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ 1 / 4 := min_le_right _ _
  -- the open set where `R` is smooth and near `f`
  set O : Set S2 := interior {y | ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ R y ∧ dist (R y) (f y) < e} with hO
  have hPO : ∀ p ∈ P, p ∈ O := fun p hp => by
    refine mem_interior_iff_mem_nhds.2 ((hR p hp).and ?_)
    have h1 : ContinuousAt (fun y => dist (R y) (f y)) p :=
      ((hR p hp).self_of_nhds.continuousAt).dist hf.continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    change dist (R p) (f p) < e
    rw [hRp p hp, dist_self]; exact he0
  obtain ⟨χ, hχ, hχ1, hχO, hχ01⟩ := p1na_exists_cutoff sphere3 (K := (P : Set S2)) (O := O)
    P.finite_toSet.isClosed isOpen_interior fun p hp => hPO p hp
  have hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ := hχ
  let g : S2 → E3 := fun y => (f y : E3) + χ y • ((R y : E3) - f y)
  have hRc : ∀ y ∈ O, ContinuousAt (fun y => (R y : E3)) y := fun y hy =>
    continuous_subtype_val.continuousAt.comp (interior_subset hy).1.continuousAt
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · exact (continuous_subtype_val.comp hf).continuousAt.add (hχs.continuous.continuousAt.smul
        ((hRc y (hχO hy)).sub (continuous_subtype_val.comp hf).continuousAt))
    · refine (continuous_subtype_val.comp hf).continuousAt.congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      have : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [g, this, zero_smul, add_zero, Function.comp_apply]
  have hgf : ∀ y, ‖g y - f y‖ ≤ e := fun y => by
    simp only [g, add_sub_cancel_left, norm_smul]
    by_cases hy : y ∈ tsupport χ
    · have h1 : ‖((R y : S2) : E3) - f y‖ < e := by
        have := (interior_subset (hχO hy)).2
        rwa [Subtype.dist_eq, dist_eq_norm] at this
      have h2 := hχ01 y
      rw [Real.norm_of_nonneg h2.1]
      nlinarith [h2.2, norm_nonneg (((R y : S2) : E3) - f y)]
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul]; exact he0.le
  -- the closed neighbourhood of `P`
  have hN : {y : S2 | χ y = 1 ∧ y ∈ O} ∈ 𝓝ˢ (P : Set S2) := mem_nhdsSet_iff_forall.2
    fun p hp => (hχ1 p hp).and (isOpen_interior.mem_nhds (hPO p hp))
  obtain ⟨U, hUo, hPU, hU⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨V, hVo, hPV, hVU⟩ := normal_exists_closure_subset P.finite_toSet.isClosed hUo hPU
  have hgR : ∀ y ∈ U, g y = (R y : E3) := fun y hy => by
    simp only [g, (hU hy).1, one_smul, add_sub_cancel]
  have hgs : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E3) (⊤ : ℕ∞) g U := fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun y => (R y : E3)) y :=
      (contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3)).contMDiffAt.comp y
        (interior_subset (hU hy).2).1
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hUo.mem_nhds hy] with z hz
    exact hgR z hz
  obtain ⟨G, hG1, hG2, -⟩ := hgc.exists_contMDiff_approx_and_eqOn 𝓘(ℝ, E2) (⊤ : ℕ∞)
    (ε := fun _ => e) continuous_const (fun _ => he0) isClosed_closure
    (hUo.mem_nhdsSet.2 hVU) hgs
  have hGf : ∀ y, ‖G y - f y‖ < 2 * e := fun y => by
    have h1 := hG1 y
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (G y) (g y) ((f y : S2) : E3)
    linarith [hgf y]
  have hGn : ∀ y, |‖G y‖ - 1| < 2 * e := fun y => by
    have h1 := abs_norm_sub_norm_le (G y) ((f y : S2) : E3)
    rw [norm_eq_of_mem_sphere] at h1
    exact h1.trans_lt (hGf y)
  have hG0 : ∀ y, G y ≠ 0 := fun y h => by
    have := hGn y
    rw [h, norm_zero, zero_sub, abs_neg, abs_one] at this
    linarith
  refine ⟨fun y => retr (G y), fun y => ?_, fun y => ?_, fun p hp => ?_⟩
  · exact (ncM_contMDiffAt_retr (hG0 y)).comp y G.contMDiff.contMDiffAt
  · rw [Subtype.dist_eq, dist_eq_norm, ncM_retr_coe (hG0 y)]
    have h1 : ‖‖G y‖⁻¹ • G y - G y‖ = |‖G y‖ - 1| := by
      have h2 : ‖G y‖⁻¹ • G y - G y = (‖G y‖⁻¹ - 1) • G y := by rw [sub_smul, one_smul]
      have h3 : 0 < ‖G y‖ := norm_pos_iff.2 (hG0 y)
      rw [h2, norm_smul, Real.norm_eq_abs, ← abs_of_pos h3, ← abs_mul, abs_of_pos h3, sub_mul,
        inv_mul_cancel₀ h3.ne', one_mul, abs_sub_comm]
    have h2 := norm_sub_le_norm_sub_add_norm_sub (‖G y‖⁻¹ • G y) (G y) ((f y : S2) : E3)
    linarith [hGf y, hGn y]
  · filter_upwards [hVo.mem_nhds (hPV hp)] with y hy
    apply Subtype.ext
    have h1 : G y = (R y : E3) := (hG2 (subset_closure hy)).trans (hgR y (hVU (subset_closure hy)))
    rw [ncM_retr_coe (hG0 y), h1, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- **Maps near the centre are in the image of the local addition.** -/
theorem p1hi_exists_img : ∃ e > 0, ∀ q w : S2, dist w q < e → w ∈ p1NLocImg q := by
  have hc : Continuous fun q : S2 => p1lCen q := continuous_iff_continuousAt.2 fun q =>
    (contDiffAt_p1lCen q).continuousAt.comp continuous_subtype_val.continuousAt
  let F : S2 × S2 → E3 × E3 := fun p => (p1lCen p.1, (p.2 : E3))
  have hF : Continuous F := (hc.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hO3 : IsOpen {p : E3 × E3 | 1 + inner ℝ p.1 p.2 ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_fst.inner continuous_snd)) continuous_const
  obtain ⟨O, hO, hOF⟩ : ∃ O : Set (S2 × S2), IsOpen O ∧ ∀ p, p ∈ O ↔ p.2 ∈ p1NLocImg p.1 :=
    ⟨_, hO3.preimage hF, fun p => Iff.rfl⟩
  have hdc : IsCompact (range fun q : S2 => (q, q)) :=
    isCompact_range (continuous_id.prodMk continuous_id)
  obtain ⟨e, he, hsub⟩ := hdc.exists_thickening_subset_open hO (by
    rintro _ ⟨q, rfl⟩; exact (hOF _).2 (p1lCen_ne q))
  refine ⟨e, he, fun q w hd => (hOF (q, w)).1 (hsub (Metric.mem_thickening_iff.2
    ⟨(q, q), ⟨q, rfl⟩, ?_⟩))⟩
  rw [Prod.dist_eq, dist_self]; exact max_lt he hd

lemma p1hi_inv_cont : Continuous p1hdInv := by
  have h : ContMDiff p1I3 p1I3 ∞ p1hdInv := fun c => p1hdInv_smoothAt contMDiffAt_id
  exact h.continuous

/-- **Twists in a compact set**: if the twist `B` has values in the compact set `K` and `u` is near
`B · u₀`, then `B⁻¹ · u` is in the image of the local addition at `u₀`. -/
theorem p1hi_near_img {K : Set p1Conf3} (hK : IsCompact K) : ∃ e > 0, ∀ {m : ℕ} {X : NodalSurface m}
    (B : P1hdTw X) (u₀ u : X.S → S2), (∀ y, B.c y ∈ K) → (∀ y, dist (u y) (B.act u₀ y) < e) →
      ∀ y, B.inv.act u y ∈ p1NLocImg (u₀ y) := by
  obtain ⟨e₁, he₁, h1⟩ := p1hi_exists_img
  obtain ⟨e, he, h2⟩ := p1hi_mod (hK.image p1hi_inv_cont) he₁
  refine ⟨e, he, fun B u₀ u hB hd y => h1 _ _ ?_⟩
  have h3 := h2 _ ⟨_, hB y, rfl⟩ _ _ (hd y)
  have h4 : p1Mob (p1hdInv (B.c y)) (B.act u₀ y) = u₀ y := congrFun (B.inv_act_act u₀) y
  rwa [h4] at h3

end Approx

/-! ## 2. Stable maps with one node are in the image of a twist -/

section Two

variable {u : S22 → S2} {d : ℝ}

lemma p1hi_reg_of {d : ℝ} (hreg : P1jcReg twoSpheres 3 d u)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2))) : P1NReg0 d u where
  continuous := hreg.continuous
  nodal x hx := by obtain ⟨p, hp, h⟩ := hx; exact hreg.nodal p hp x h
  regular x hx := hreg.regular x fun p hp h => hx ⟨p, hp, h⟩
  matching := hm

lemma p1hi_ne12 : (pt 1 : S2) ≠ pt 2 := p1hd_pt_ne (by decide)

/-- **The approximating twists**: a map of class `(3, δ₀)` on two spheres of areas `∫ ω` and `0` is
near `B · u₀` for a twist `B` with values in a compact set which does not depend on how near, with the
same value at `e₁`. -/
theorem p1hi_exists_near_two (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d) (hd' : d ≤ 2 * Real.pi)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)
    (hghost : twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0) :
    ∃ K : Set p1Conf3, IsCompact K ∧ ∀ e > 0, ∃ B : P1hdTw twoSpheres, (∀ y, B.c y ∈ K) ∧
      (∀ y, dist (u y) (B.act p1NFold y) < e) ∧
      B.act p1NFold (Sum.inl (pt 1)) = u (Sum.inl (pt 1)) := by
  classical
  obtain ⟨c₀, -, hc₀⟩ := p1hd_exists_rot (pt 2) (u (Sum.inl (pt 2)))
  refine ⟨_, p1hd_isCompact_mul c₀, fun e he => ?_⟩
  set e' := min e 1 with he'
  have he'0 : 0 < e' := lt_min he one_pos
  -- the main sphere
  let R : S2 → S2 := fun y => if dist y (pt 2) < dist (pt 1 : S2) (pt 2) / 2 then p1Mob c₀ y else
    u (Sum.inl (pt 1))
  have hd12 : 0 < dist (pt 1 : S2) (pt 2) := dist_pos.2 p1hi_ne12
  have hR2 : ∀ᶠ y in 𝓝 (pt 2 : S2), R y = p1Mob c₀ y := by
    filter_upwards [ball_mem_nhds (pt 2 : S2) (half_pos hd12)] with y hy
    exact if_pos hy
  have hR1 : ∀ᶠ y in 𝓝 (pt 1 : S2), R y = u (Sum.inl (pt 1)) := by
    filter_upwards [ball_mem_nhds (pt 1 : S2) (half_pos hd12)] with y hy
    refine if_neg fun h => ?_
    rw [mem_ball, dist_comm] at hy
    linarith [dist_triangle (pt 1 : S2) y (pt 2)]
  obtain ⟨v₁, hv₁, hv₁d, hv₁e⟩ := p1hi_approx (f := fun y => u (Sum.inl y)) (R := R)
    (hreg.continuous.comp continuous_inl) {pt 1, pt 2} (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · filter_upwards [hR1.eventually_nhds] with y hy
        exact contMDiffAt_const.congr_of_eventuallyEq hy
      · rw [Finset.mem_singleton.1 hp]
        filter_upwards [hR2.eventually_nhds] with y hy
        exact ((p1MobAut c₀).smooth_φ y).congr_of_eventuallyEq hy)
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hR1.self_of_nhds
      · rw [Finset.mem_singleton.1 hp]
        exact hR2.self_of_nhds.trans hc₀) he'0
  -- the ghost sphere
  obtain ⟨v₂, hv₂, hv₂d, hv₂e⟩ := p1hi_approx (f := fun y => u (Sum.inr y))
    (R := fun _ => u (Sum.inl (pt 2))) (hreg.continuous.comp continuous_inr) {pt 2}
    (fun p _ => Eventually.of_forall fun y => contMDiffAt_const)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hm) he'0
  let v : S22 → S2 := Sum.elim v₁ v₂
  have hvd : ∀ y, dist (u y) (v y) < e' := by
    rintro (y | y)
    · rw [dist_comm]; exact hv₁d y
    · rw [dist_comm]; exact hv₂d y
  have hvs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ v := ContMDiff.sumElim hv₁ hv₂
  have hv1 : ∀ y : S22, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y := fun y => (hvs y).of_le (by simp)
  have harea : ∀ z : twoSpheres.S, twoSpheres.area omS2 u z = twoSpheres.area omS2 v z :=
    fun z => p1hf_area_near hreg hd hd' z hv1 (fun y _ => (hvd y).trans_le (min_le_right _ _))
      fun y hy z' hz' => p1hf_nodal_eq _ z y z' hy hz'
  obtain ⟨B, hB, -, hB1, hB2⟩ := p1hd_twist_two (u := v) hv₁ hv₂
    ((p1hf_area_inl hv1 (pt 0)).symm.trans ((harea _).symm.trans hmain))
    ((p1hf_area_inr hv1 (pt 0)).symm.trans ((harea _).symm.trans hghost)) (c₀ := c₀)
    (((hv₁e (pt 2) (by simp)).and hR2).mono fun y hy => hy.1.trans hy.2)
    ((hv₂e (pt 2) (by simp)).mono fun y hy => hy.trans hc₀.symm)
  refine ⟨B, fun y => ?_, fun y => ?_, ?_⟩
  · rcases y with y | y
    · obtain ⟨ρ, hρ, h⟩ := hB1 y; exact ⟨ρ, hρ, Or.inl h⟩
    · obtain ⟨ρ, hρ, h⟩ := hB2 y; exact ⟨ρ, hρ, Or.inr h⟩
  · rw [hB]; exact (hvd y).trans_le (min_le_left _ _)
  · rw [hB]; exact (hv₁e (pt 1) (by simp)).self_of_nhds.trans hR1.self_of_nhds

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A)

include hG in
/-- **Every map of class `(3, δ₀)` on two spheres of areas `∫ ω` and `0` is `B · ex_{u₀}(η_x)`** for a
twist `B` and a point `x` of `E_{u₀}`. -/
theorem p1hi_exists_twist_two (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (hreg : P1jcReg twoSpheres 3 (δ 0) u) (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)
    (hghost : twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0) :
    ∃ (B : P1hdTw twoSpheres) (x : (p1NEuSc hA δ h0 hmono hD) 0),
      p1hfMap0 B (p1NEta hA δ h0 hmono hD x) = u := by
  obtain ⟨K, hK, h1⟩ := p1hi_exists_near_two hreg hδ0 hδ.le hm hmain hghost
  obtain ⟨e, he, h2⟩ := p1hi_near_img hK
  obtain ⟨B, hB, hd, hv⟩ := h1 e he
  have hW := p1hf_reg0 B.inv h0 (p1hi_reg_of hreg hm)
  have hW1 : B.inv.act u (Sum.inl (pt 1)) = pt 1 := by
    have h3 := congrFun (B.inv_act_act p1NFold) (Sum.inl (pt 1))
    change p1Mob _ (B.act p1NFold (Sum.inl (pt 1))) = _ at h3
    rw [hv] at h3
    exact h3
  obtain ⟨x, hx⟩ := p1hi_two hA hG δ h0 hmono hD hδ hW (h2 B p1NFold u hB hd) hW1
  refine ⟨B, x, ?_⟩
  have h4 : p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) = B.inv.act u := funext hx
  change B.act (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) = u
  exact (congrArg B.act h4).trans (B.act_inv_act u)

end Two

/-! ## 3. The slice point of a stable map with one node -/

section SliceTwo

variable {u : S22 → S2} {d : ℝ}

/-- **Every map of class `(3, δ₀)` of area `∫ ω` on the main sphere has a slice point**: a point `q ≠
e₀, e₂` where `du` is injective and with `u(q) ≠ u(e₀), u(e₂)`. -/
theorem p1hi_exists_slice (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d) (hd' : d ≤ 2 * Real.pi)
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA) :
    ∃ q : S2, q ≠ pt 0 ∧ q ≠ pt 2 ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z : S2 => u (Sum.inl z)) q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z)) q) ∧
      u (Sum.inl q) ≠ u (Sum.inl (pt 0)) ∧ u (Sum.inl q) ≠ u (Sum.inl (pt 2)) := by
  classical
  obtain ⟨w, hw, hwZ, -, hr⟩ := p1hc_exists_regular (X := twoSpheres) (u := u)
    twoSpheres.finite_nodalPts (fun y hy => p1hc_reg_C1 le_rfl hreg y hy)
    (Z := {u (Sum.inl (pt 0)), u (Sum.inl (pt 2))}) (by simp)
  have hCo : IsOpen (range (Sum.inl : S2 → S22)) := isOpen_range_inl
  have hCc : IsClosed (range (Sum.inl : S2 → S22)) := isClosed_range_inl
  have hf := p1hc_fib_finite (X := twoSpheres) hreg.continuous hCc hw (hr _)
  have hdeg := p1hc_degree (X := twoSpheres) (hreg.adm le_rfl hd hd') hreg.continuous hCo hCc hw (hr _)
    (F := hf.toFinset) (fun z => hf.mem_toFinset)
  have e1 : (range (Sum.inl : S2 → S22)) = connectedComponent (Sum.inl (pt 0) : twoSpheres.S) :=
    (connectedComponent_inl _).symm
  have e2 : p1jcT twoSpheres (range (Sum.inl : S2 → S22)) u (fun _ => 1) = p1soA :=
    (congrArg (fun C => p1jcT twoSpheres C u fun _ => 1) e1).trans
      ((p1jc_T_one twoSpheres u (Sum.inl (pt 0))).trans hmain)
  have hdeg' := e2.symm.trans hdeg
  have hne : hf.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty, Int.cast_zero, zero_mul] at hdeg'
    exact p1soA_pos.ne' hdeg'
  obtain ⟨y, hy⟩ := hne
  obtain ⟨⟨q, rfl⟩, hq⟩ := hf.mem_toFinset.1 hy
  have h1 : u (Sum.inl q) ≠ u (Sum.inl (pt 0)) := fun e => hwZ (by rw [← hq, e]; simp)
  have h2 : u (Sum.inl q) ≠ u (Sum.inl (pt 2)) := fun e => hwZ (by rw [← hq, e]; simp)
  obtain ⟨h3, h4⟩ := hr (range (Sum.inl : S2 → S22)) (Sum.inl q : S22) (mem_range_self q) hq
  refine ⟨q, fun e => h1 (by rw [e]), fun e => h2 (by rw [e]),
    contMDiffAt_inl_iff.1 h3.self_of_nhds, ?_, h1, h2⟩
  have h5 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) u q
  intro a b hab
  have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) h5
  have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) h5
  exact h4 ((k1.trans hab).trans k2.symm)

/-- **The lower bound at a point where the derivative is injective.** -/
theorem p1hi_exists_lower {g : S2 → S2} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (pt 1))
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (pt 1))) :
    ∃ c > 0, ∃ t > 0, ∀ p ∈ ball (ψm (pt 1 : S2)) t, c * ‖p - ψm (pt 1 : S2)‖ ≤
      ‖((g ((ψm).symm p) : S2) : E3) - (g (pt 1) : S2)‖ := by
  set x₁ : E2 := ψm (pt 1 : S2) with hx₁
  have hx1 : (ψm).symm x₁ = pt 1 := p1hi_x1
  have hψ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁ :=
    (p1ngA_contMDiffAt_symm x₁).mdifferentiableAt (by simp)
  have hψ1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁) := by
    rw [hx1]; exact (p1ngA_contMDiffAt_psi p1np_pt1_ne_pt2).mdifferentiableAt (by simp)
  have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm).symm x₁) := by
    have e := mfderiv_comp x₁ hψ1 hψ
    have e' : (ψm) ∘ (ψm).symm = (id : E2 → E2) := funext p1ngA_psi_symm
    rw [e', mfderiv_id] at e
    intro a b hab
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ψm) ((ψm).symm x₁)) hab).trans h2.symm)
  have hg1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g ((ψm).symm x₁) := by rw [hx1]; exact hg
  have hco : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) ((g ∘ (ψm).symm) x₁) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have i2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g ((ψm).symm x₁)) := by rw [hx1]; exact hinj
  have e1 := mfderiv_comp x₁ hg1 hψ
  have e2 := mfderiv_comp x₁ hco (hg1.comp x₁ hψ)
  have hG : HasFDerivAt (fun p : E2 => ((g ((ψm).symm p) : S2) : E3))
      (fderiv ℝ (fun p : E2 => ((g ((ψm).symm p) : S2) : E3)) x₁) x₁ :=
    (mdifferentiableAt_iff_differentiableAt.1 (hco.comp x₁ (hg1.comp x₁ hψ))).hasFDerivAt
  have e3 : (Subtype.val : S2 → E3) ∘ (g ∘ (ψm).symm) =
      fun p : E2 => ((g ((ψm).symm p) : S2) : E3) := rfl
  rw [e3, mfderiv_eq_fderiv] at e2
  have hL : Injective (fderiv ℝ (fun p : E2 => ((g ((ψm).symm p) : S2) : E3)) x₁) := by
    intro a b hab
    have h1 := congrArg (fun L : E2 →L[ℝ] E3 => L a) e2
    have h2 := congrArg (fun L : E2 →L[ℝ] E3 => L b) e2
    have h3 := (h1.symm.trans hab).trans h2
    have h4 := injective_mvfderiv_subtypeVal_sphere (n := 2) _ h3
    have h5 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e1
    have h6 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e1
    exact i1 (i2 ((h5.symm.trans h4).trans h6))
  obtain ⟨c, hc, h⟩ := p1hf_lower hG hL
  obtain ⟨t, ht, h'⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨c, hc, t, ht, fun p hp => ?_⟩
  have h1 := h' p hp
  rwa [hx1] at h1

end SliceTwo

/-! ## 4. Every stable map with one node lies in a chart -/

section Main

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A)

include hG in
/-- **Every stable map with one node lies in a chart at a twisted centre.**  Let `u` be a map of class
`(3, δ₀)` on the nodal domain with the position `lab` of the marked points, with matching values at the
node, of area `∫ ω` on the main sphere and `0` on the other.  For every `b > 0` there are a chart `D`
with the radius conditions `P1hfOK`, `D.lab = lab`, radii `≤ b`, a point `y ∈ E_{u₀}`, `‖y‖ < r_D`, and
an automorphism `f` of the nodal domain with `D.A · ex_{u₀}(η_y) = u ∘ f`. -/
theorem p1hi_mem_chart (hS : P1NSigDisc A) (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0)
    (hδ : δ 0 < 2 * Real.pi) (lab : Fin 3) {u : S22 → S2} (hreg : P1jcReg (p1NDom0 lab) 3 (δ 0) u)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : (p1NDom0 lab).area omS2 u (Sum.inl (pt 0) : S22) = p1soA)
    (hghost : (p1NDom0 lab).area omS2 u (Sum.inr (pt 0) : S22) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hfDat) (y : (p1NEuSc hA δ h0 hmono hD) 0) (f : (p1NDom0 lab).Iso (p1NDom0 lab)),
      P1hfOK hA δ h0 hmono hD D ∧ D.lab = lab ∧ D.r ≤ b ∧ D.s ≤ b ∧ ‖y‖ < D.r ∧
      ∀ z : S22, p1hfMap0 D.A (p1NEta hA δ h0 hmono hD y) z = u (f.φ z) := by
  have hreg2 : P1jcReg twoSpheres 3 (δ 0) u := ⟨hreg.1, hreg.2, hreg.3⟩
  obtain ⟨q, hq0, hq2, hC, hinj, hv0, hv2⟩ := p1hi_exists_slice hreg2 hδ0 hδ.le hmain
  set f := p1nnDom lab q hq0 hq2 with hf
  set u' : S22 → S2 := fun z => u (f.φ z) with hu'
  have hfl : ∀ z : S2, u' (Sum.inl z) = u (Sum.inl (p1nnMu q hq0 hq2 z)) := fun z => rfl
  have hfr : ∀ z : S2, u' (Sum.inr z) = u (Sum.inr z) := fun z => rfl
  have hr1 := p1hc_reg_comp f hreg
  have hr' : P1jcReg twoSpheres 3 (δ 0) u' := ⟨hr1.1, hr1.2, hr1.3⟩
  have hm' : twoSpheres.area omS2 u' (Sum.inl (pt 0)) = p1soA := by
    refine (p1hc_area_comp f le_rfl hδ0 hδ.le hreg (Sum.inl (pt 0) : S22)).trans ?_
    change (p1NDom0 lab).area omS2 u (Sum.inl (p1nnMu q hq0 hq2 (pt 0)) : S22) = _
    rw [p1nnMu_e0]; exact hmain
  have hg' : twoSpheres.area omS2 u' (Sum.inr (pt 0)) = 0 :=
    (p1hc_area_comp f le_rfl hδ0 hδ.le hreg (Sum.inr (pt 0) : S22)).trans hghost
  have hmt : u' (Sum.inl (pt 2)) = u' (Sum.inr (pt 2)) := by rw [hfl, hfr, p1nnMu_e2]; exact hm
  -- the derivative at the slice point
  have hq1 : (p1MobAut (p1nnConf q hq0 hq2)).φ (pt 1) = q := p1nnMu_e1
  have hμ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut (p1nnConf q hq0 hq2)).φ (pt 1) :=
    ((p1MobAut (p1nnConf q hq0 hq2)).smooth_φ _).mdifferentiableAt (by simp)
  have hu1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z))
      ((p1MobAut (p1nnConf q hq0 hq2)).φ (pt 1)) := by
    rw [hq1]; exact hC.mdifferentiableAt one_ne_zero
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u' (Sum.inl z)) (pt 1) :=
    hu1.comp (pt 1) hμ
  have hi1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u' (Sum.inl z)) (pt 1)) := by
    have e := mfderiv_comp (pt 1) hu1 hμ
    have hinj' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z))
        ((p1MobAut (p1nnConf q hq0 hq2)).φ (pt 1))) := by rw [hq1]; exact hinj
    intro a b hab
    have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact p1hf_mob_dinj _ _ (hinj' ((k1.symm.trans hab).trans k2))
  obtain ⟨c, hc, t, ht, hlow⟩ := p1hi_exists_lower hd1 hi1
  obtain ⟨B, x, hB⟩ := p1hi_exists_twist_two hA δ h0 hmono hD hG hδ0 hδ hr' hmt hm' hg'
  obtain ⟨D, y, h1, h2, h3, h4, h5, h6⟩ := p1hi_in_chart hA δ h0 hmono hD hG hS hs0 hδ0 hδ hr' hm' hg'
    hc ht hlow (by rw [hfl, hfl, p1nnMu_e1, p1nnMu_e0]; exact hv0)
    (by rw [hfl, hfl, p1nnMu_e1, p1nnMu_e2]; exact hv2) B x hB lab hb
  exact ⟨D, y, f, h1, h2, h3, h4, h5, fun z => congrFun h6 z⟩

end Main

end GWMemoir
