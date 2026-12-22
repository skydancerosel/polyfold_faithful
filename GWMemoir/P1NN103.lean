import GWMemoir.P1NN102
import GWMemoir.P1NN95
import GWMemoir.P1NN94

/-!
# Preparations for the assembled lift between two ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

* `p1ng1_exists_neck`: for small `x ∈ E_{u₀}` the reading of `η_x` at the node is `≤ 1/4`;
* `p1ng1_exists_height`: a continuous map of `S²` taking the value `e₂` at most at `e₂` maps
  `{ht ≤ H'}` below a height `H < 1`;
* **`p1ng1_dom_neck`**: the domain map `M_{p(κ)}` is the inverse neck map on the neck, also over
  `a′ = 0`;
* `p1ng1_sec_main`, `p1ng1_sec_ghost`: `exp_{u₀}` of the section of the far part where `χ = 1`;
* `p1ng1_mob_eq_pt2`: Möbius maps `M_{p(κ)}`, `M_{p′(κ)}` take the value `e₂` only at `e₂`,
  over `a′ = 0`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Small readings at the node -/

section Small

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA in
/-- `C⁰`-closeness of `exp_{u₀}(η)` to `u₀` in the chart at `e₂`, with any bound `ε`. -/
theorem p1ng1_exists_close (hs0 : ∀ j, 1 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ (η : Section E2 twoSpheres)
    (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
    ∀ z ∈ p1nfC, p1NPre p1NLoc η z ∈ (φp).source ∧
      ‖φp (p1NPre p1NLoc η z) - φp (p1NFold z)‖ < ε := by
  obtain ⟨r₁, hr₁, h1⟩ := p1nf_exists_close_disc hA δ h0 hmono (fun k => A.center k) (pt 2)
    isClosed_p1nfC (fun k p _ => discPt_mem_source twoSpheres_target _ _ p)
    (fun z hz => p1nfC_fold hz) hε
  have hc0 : 0 < ε⁻¹ := inv_pos.2 hε
  have hn : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E2 twoSpheres)
      (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ y : twoSpheres.S,
        (y = A.node j ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = twoSpheres.polar (A.hol j) p) →
        p1NFold y ≠ -pt 2 → ‖φp (p1NFold y)‖ < 1 →
        p1NPre p1NLoc η y ∈ (φp).source ∧ ‖φp (p1NPre p1NLoc η y) - φp (p1NFold y)‖ < ε := by
    intro j
    obtain ⟨r, hr, h⟩ := p1nz_exists_close_neck p1NLoc (A := p1NAtlas A hA) contMDiff_p1NFold δ h0
      hmono (M := fun q : S2 => q) contMDiff_id j (pt 2)
      ((p1NFold_node (A := A) j).symm ▸ mem_extChartAt_source _)
      (fun p _ => p1NFold_polar hA j p)
    refine ⟨ε * r, mul_pos hε hr, fun η v hc hrep hv y hy hy1 hy2 => ?_⟩
    have hv' : ‖ε⁻¹ • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, inv_mul_lt_iff₀ hε]
      exact hv
    obtain ⟨-, h2⟩ := h (ε⁻¹ • η) (ε⁻¹ • v) (hc.smul _) (hrep.smul _) hv' y hy
    have e1 := p1nf_chart_sub hy1 hy2 (ε⁻¹ • (η y : E2))
    have e2 := p1nf_chart_sub hy1 hy2 (η y)
    refine ⟨?_, ?_⟩
    · have := p1NLoc_chart (p1ng_mem_source hy1) (p1lCen_of_chart_lt (p1ng_mem_source hy1) hy2)
        (η y)
      change p1NLoc.ex ⟨p1NFold y, η y⟩ ∈ _
      rw [this]
      exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
    · have h2' : ‖φp (p1NLoc.ex ⟨p1NFold y, ε⁻¹ • (η y : E2)⟩) - φp (p1NFold y)‖ < 1 := h2
      rw [e1, map_smul, norm_smul, Real.norm_of_nonneg hc0.le, inv_mul_lt_iff₀ hε, mul_one] at h2'
      change ‖φp (p1NLoc.ex ⟨p1NFold y, η y⟩) - φp (p1NFold y)‖ < ε
      rwa [e2]
  choose rn hrn hn' using hn
  obtain ⟨h2, h2'⟩ := p1nz_inv_sum rn hrn
  refine ⟨min r₁ (1 + ∑ j, (rn j)⁻¹)⁻¹, lt_min hr₁ h2, fun η v hc hrep hv z hz => ?_⟩
  rcases A.cover z with ⟨k, p, hp, rfl⟩ | ⟨j, hj⟩
  · obtain ⟨a, b, -⟩ := h1 η v hc hrep (hv.trans_le (min_le_left _ _)) k p hp hz
    exact ⟨a, b⟩
  · have hv' := lt_of_lt_of_le hv ((min_le_right _ _).trans (h2' j))
    have h02 : ‖φp (pt 2 : S2)‖ < 1 := by rw [p1ng_phi_pt2, norm_zero]; exact one_pos
    have hz2 : p1NFold z ≠ -pt 2 ∧ ‖φp (p1NFold z)‖ < 1 := by
      rcases hj with rfl | ⟨p, hp, rfl⟩
      · rw [p1NFold_node j]; exact ⟨pt_ne_neg 2, h02⟩
      · rcases A.node_cases j with hn | hn
        · have hh : A.hol j = holChartInl := by rw [hA j, hn]; rfl
          have e3 : twoSpheres.polar (A.hol j) p = (Sum.inl (p1ng1Pt (p.1 - 1) p.2) : S22) := by
            rw [hh, p1ng1Pt, sub_add_cancel]; exact nodeSec_holChartInl_symm (expPolar p)
          rw [e3]
          exact ⟨p1ng1_pt_ne _ _, by
            exact lt_of_le_of_lt (p1ng1_norm_phi_pt (s := p.1 - 1) (by linarith [hs0 j]) p.2)
              (by norm_num)⟩
        · have hh : A.hol j = holChartInr := by rw [hA j, hn]; rfl
          have e3 : twoSpheres.polar (A.hol j) p =
              (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
            rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
          rw [e3]
          exact ⟨pt_ne_neg 2, h02⟩
    exact hn' j η v hc hrep hv' z hj hz2.1 hz2.2

/-- **For small `x` the reading of `η_x` at the node is at most `1/4`.** -/
theorem p1ng1_exists_neck (hD : P1NDense hA δ h0 hmono) (hs0 : ∀ j, 1 ≤ A.s0 j) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4 := by
  obtain ⟨r₁, hr₁, hsm⟩ := p1nz_exists_small p1NLoc (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  obtain ⟨r₂, hr₂, hcl⟩ := p1ng1_exists_close hA δ h0 hmono hs0 (ε := 1 / 4) (by norm_num)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hs := hsm _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hclo := hcl _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  have hyp : P1NFNeckHyp (p1NEta hA δ h0 hmono hD x) :=
    ⟨p1ng1_continuous_pre hc, fun z hz => ⟨(hclo z hz).1, (hclo z hz).2.trans (by norm_num)⟩,
      fun x' hx' hq => p1nz_sobInvHloc_chart hA p1NLoc (M := fun q : S2 => q) contMDiff_id hc hrep
        hs hx' (pt 2) hq⟩
  refine ⟨_, p1nf_gluNeck hA hs0 hrep hyp, fun z => ?_⟩
  by_cases hz : z ∈ p1nfC
  · rw [p1nfZeta, norm_smul, Real.norm_of_nonneg (p1nfTheta_mem z).1]
    have h1 := (p1nfTheta_mem z).2
    have h2 := (hclo z hz).2.le
    have h3 := norm_nonneg (φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) z) - φp (p1NFold z))
    nlinarith [(p1nfTheta_mem z).1]
  · rw [p1nfZeta_of_not_mem _ hz, norm_zero]; norm_num

end Small

/-! ## 2. Heights -/

lemma p1ng1_eq_pt2_of_ht {q : S2} (h : 1 ≤ p1nsHt q) : q = pt 2 := by
  by_contra hq
  exact absurd (p1ng1_ht_lt_one hq) (not_lt.2 h)

/-- A continuous map of `S²` with the value `e₂` at most at `e₂` maps `{ht ≤ H'}`, `H' < 1`,
below a height `H < 1`. -/
theorem p1ng1_exists_height {f : S2 → S2} (hf : Continuous f) (h2 : ∀ y, f y = pt 2 → y = pt 2)
    {H' : ℝ} (hH' : H' < 1) : ∃ H < 1, ∀ y, p1nsHt y ≤ H' → p1nsHt (f y) < H := by
  have hht : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hK : IsCompact {y : S2 | p1nsHt y ≤ H'} := (isClosed_le hht continuous_const).isCompact
  rcases ({y : S2 | p1nsHt y ≤ H'}).eq_empty_or_nonempty with he | hne
  · exact ⟨0, one_pos, fun y hy => absurd hy (by
      have : y ∉ {y : S2 | p1nsHt y ≤ H'} := by rw [he]; exact notMem_empty y
      exact this)⟩
  · obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne (hht.comp hf).continuousOn
    have hlt : p1nsHt (f y₀) < 1 := by
      refine p1ng1_ht_lt_one fun h => ?_
      have hy₀' : p1nsHt y₀ ≤ H' := hy₀
      rw [h2 y₀ h, p1nsHt_pt2] at hy₀'
      linarith
    refine ⟨(1 + p1nsHt (f y₀)) / 2, by linarith, fun y hy => ?_⟩
    have : p1nsHt (f y) ≤ p1nsHt (f y₀) := hmax hy
    linarith

/-! ## 3. The domain map on the neck -/

section Dom

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ} {Z : W → ℂ} {ε : ℝ} {V : Set W} {h₁ : ℝ} {M : ℝ}

/-- `κ ↦ M_{p(κ)}(y)` is continuous on the parameter set. -/
lemma p1ng1_continuousAt_mob {Λ : Set (ℂ × W)} {cf : ℂ × W → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, ℂ × W) p1I3 ∞ cf κ) {κ : ℂ × W} (hκ : κ ∈ Λ) (y : S2) :
    ContinuousAt (fun κ => p1Mob (cf κ) y) κ := by
  have hι : ContinuousAt (fun κ : ℂ × W => (κ, y)) κ :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ContinuousAt.comp (g := fun q : (ℂ × W) × S2 => p1Mob (cf q.1) q.2)
    (f := fun κ : ℂ × W => (κ, y)) (contMDiffAt_p1nf4Mu hcf hκ y).continuousAt hι

/-- **The domain map is the inverse neck map on the neck**: for `κ = (a′, v)` in the domain of the
neck data and in the parameter set, and `0 < s` (`s < R(α_h(a′))` if `a′ ≠ 0`),
`M_{p(κ)}(y(s + h, t)) = y(N₊(κ, s + it + h))`. -/
theorem p1ng1_dom_neck (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (hh : ∀ x ∈ Metric.ball ((0 : ℂ), z₀) ρ, ContDiffAt ℝ ∞ h x) (hZ : ContDiff ℝ ∞ Z)
    (Hy : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
      (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M)
    {p : ℂ × W} (hp : p ∈ tr257_dom ε V) (h1 : ‖sdnl_cZ p.1‖ < ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) (hκ : p ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ))
    {s : ℝ} (hs : 0 < s) (hsR : p.1 = 0 ∨ s < glLength (h257_α h₁ p.1)) (t : ℝ) :
    p1Mob (p1nf4Cf h Z p) (p1ng1Pt (s + h₁) t) =
      p1ng1Pt (p1neyRe (fun z => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) p (z + h₁)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) p (z + h₁)) (s, t)).2 := by
  set N : ℂ × W → ℂ → ℂ := fun q z => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
    (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) q z with hNdef
  set w : ℂ := (s : ℂ) + t * Complex.I + h₁ with hw
  have hwre : w.re = s + h₁ := by simp [hw]
  have eL : p1ng1Pt (s + h₁) t = nodeU_chart.symm (p1ncLfEp w) := by
    rw [p1ng1Pt, p1nez_ep_eq]
    congr 2
    rw [hw]; push_cast; ring
  have eR : p1ng1Pt (p1neyRe (fun z => N p (z + h₁)) (s, t)).1
      (p1neyRe (fun z => N p (z + h₁)) (s, t)).2 = nodeU_chart.symm (p1ncLfEp (N p w)) := by
    rw [p1ng1Pt, p1nez_ep_eq]
    congr 2
    exact Complex.re_add_im _
  change _ = p1ng1Pt (p1neyRe (fun z => N p (z + h₁)) (s, t)).1
      (p1neyRe (fun z => N p (z + h₁)) (s, t)).2
  rw [eL, eR]
  obtain ⟨hΛo, hcf⟩ := p1nf4_cf_hcf (h := h) (Z := Z) Metric.isOpen_ball hh hZ
  by_cases ha : p.1 = 0
  · -- the limit of the relations over `a′ ≠ 0`
    have hpe : ((0 : ℂ), p.2) = p := Prod.ext ha.symm rfl
    have hι : Continuous fun a : ℂ => (a, p.2) := continuous_id.prodMk continuous_const
    have hιt : Tendsto (fun a : ℂ => (a, p.2)) (𝓝[≠] 0) (𝓝 p) := by
      have := (hι.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [hpe] at this
    have t1 : Tendsto (fun a : ℂ => p1Mob (p1nf4Cf h Z (a, p.2)) (nodeU_chart.symm (p1ncLfEp w)))
        (𝓝[≠] 0) (𝓝 (p1Mob (p1nf4Cf h Z p) (nodeU_chart.symm (p1ncLfEp w)))) :=
      (p1ng1_continuousAt_mob hcf hκ _).tendsto.comp hιt
    have hEc : Continuous p1ncLfEp := by unfold p1ncLfEp; fun_prop
    have hNc : Continuous fun q : ℂ × W => N q w :=
      (p1nc_lf_contDiff_Np Hy.k1_smooth Hy.k2_smooth Hy.dp_smooth).continuous.comp
        (continuous_id.prodMk continuous_const)
    have t2 : Tendsto (fun a : ℂ => nodeU_chart.symm (p1ncLfEp (N (a, p.2) w)))
        (𝓝[≠] 0) (𝓝 (nodeU_chart.symm (p1ncLfEp (N p w)))) :=
      ((nodeU_continuous_chart_symm.comp (hEc.comp hNc)).tendsto p).comp hιt
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    have e1 : ∀ᶠ a : ℂ in 𝓝[≠] 0, a ≠ 0 := eventually_mem_nhdsWithin
    have e2 : ∀ᶠ a : ℂ in 𝓝[≠] 0, ‖a‖ < ε := by
      refine nhdsWithin_le_nhds ?_
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds Hy.ε_pos)
    have e3 : ∀ᶠ a : ℂ in 𝓝[≠] 0, (a, p.2) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) :=
      hιt.eventually (hΛo.mem_nhds hκ)
    have e4 : ∀ᶠ a : ℂ in 𝓝[≠] 0, ‖sdnl_cZ a‖ < ρ / 4 := by
      refine nhdsWithin_le_nhds ?_
      have := (continuous_norm.comp sdnl_contDiff_cZ.continuous).tendsto (0 : ℂ)
      refine this.eventually (gt_mem_nhds ?_)
      rw [ha] at h1; exact h1
    have e5 : ∀ᶠ a : ℂ in 𝓝[≠] 0, s + h₁ + h₁ + 1 ≤ glLength a := by
      have hsub : Tendsto (fun a : {a : ℂ // a ≠ 0} => glLength a.1) (comap Subtype.val (𝓝 0))
          atTop := p1ng1_glLength_atTop (fun a => a.2) tendsto_comap
      have h5 := hsub.eventually_ge_atTop (s + h₁ + h₁ + 1)
      rw [eventually_comap] at h5
      filter_upwards [nhdsWithin_le_nhds h5, e1] with a ha5 hane using ha5 ⟨a, hane⟩ rfl
    filter_upwards [e1, e2, e3, e4, e5] with a f1 f2 f3 f4 f5
    refine p1nf4_cf_Np hρ hIB Hy (p := (a, p.2)) ⟨f2, hp.2⟩ f1 f4.le h2 ⟨?_, Or.inr ?_⟩ f3.2.1
      f3.2.2.1 f3.2.2.2.2.1 f3.2.2.2.2.2
    · rw [hwre]; linarith
    · rw [hwre]; linarith
  · have hst : w ∈ h257_stripP h₁ p.1 :=
      p1ney_mem_strip (x := (s, t)) Hy hp ha ⟨hs, hsR.resolve_left ha⟩
    exact p1nf4_cf_Np hρ hIB Hy hp ha h1.le h2 hst hκ.2.1 hκ.2.2.1 hκ.2.2.2.2.1 hκ.2.2.2.2.2

end Dom

/-! ## 4. The far part where the cut-off is `1` -/

lemma p1ng1_inr_source (η : Section E2 twoSpheres) (y : S2) :
    p1NPre p1NLoc η (Sum.inr y) ∈ (φp).source := by
  have := p1NLoc_chart (x := (pt 2 : S2)) (mem_extChartAt_source _)
    (p1lCen_of_chart_lt (mem_extChartAt_source _)
      (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)) (η (Sum.inr y))
  change p1NLoc.ex ⟨pt 2, _⟩ ∈ _
  rw [this]
  exact (φp).map_target (by rw [S2_target]; exact mem_univ _)

section Sec

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
variable {cf cg : Pa → p1Conf3} {gf : S2 → S2}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

lemma p1ng1_sec_main {χ : S2 → ℝ} {κ : Pa} {x T : EU 0} {Gf : E2 → E2}
    (hT : ηe T = p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ κ x) {y : S2} (h1 : χ y = 1)
    (hy : p1ng1T hA δ h0 hmono hD cf gf κ x y ∈ p1NLocImg y) :
    p1NPre p1NLoc (ηe T) (Sum.inl y) =
      gf (p1NPre p1NLoc (ηe x) (Sum.inl (p1Mob (cf κ) y))) := by
  have e : ηe T (Sum.inl y) = p1NLocInv y (p1ng1T hA δ h0 hmono hD cf gf κ x y) := by
    rw [hT]
    change χ y • _ = _
    rw [h1, one_smul]
  exact (congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans (p1NLoc_ex_inv hy)

lemma p1ng1_sec_ghost {Ge : E2 → E2} {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (gf ((φp).symm v)))
    (hOs : ∀ v ∈ O, gf ((φp).symm v) ∈ (φp).source) {χ : S2 → ℝ} {κ : Pa} {x T : EU 0}
    (hT : ηe T = p1ng1Sec hA δ h0 hmono hD cf cg gf Ge χ κ x) {y : S2} (h1 : χ y = 1)
    (hy : φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))) ∈ O) :
    p1NPre p1NLoc (ηe T) (Sum.inr y) =
      gf (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))) := by
  set y' := p1Mob (cg κ) y with hy'
  have r1 : p1NPre p1NLoc (ηe x) (Sum.inr y') ∈ (φp).source := p1ng1_inr_source _ _
  have e : ηe T (Sum.inr y) = φp (gf (p1NPre p1NLoc (ηe x) (Sum.inr y'))) := by
    rw [hT]
    change χ y • Ge (ηe x (Sum.inr y')) = _
    have e0 : (ηe x (Sum.inr y') : E2) = φp (p1NPre p1NLoc (ηe x) (Sum.inr y')) :=
      (p1ng1_loc_inr _ _).symm
    rw [h1, one_smul]
    exact (congrArg Ge e0).trans ((hO _ hy).trans
      (congrArg (fun q => φp (gf q)) ((φp).left_inv r1)))
  have hs := hOs _ hy
  rw [(φp).left_inv r1] at hs
  refine (φp).injOn (p1ng1_inr_source _ _) hs ?_
  rw [p1ng1_loc_inr, e]

end Sec

end GWMemoir
