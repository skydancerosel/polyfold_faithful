import GWMemoir.P1GlGl15

/-!
# The one-node chart into the model at a smooth centre: the forward half

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl15`.

Let `x₀ = (a₀, η₀)` be a point of `ℂ ⊕ E_{u₀}` with `0 < |a₀| < 1/2` and let `u` be a smooth
centre such that the glued point `T_{x₀}(y)` lies in the open hemisphere of `u(y)` for every `y`.
Then `⟪u(y), T_{x₀}(y)⟫ ≥ 2m₀` for some `m₀ > 0` (compactness of `S²`), and the argument of
`p1nst_V_mem_nhds` (`GWMemoir.P1NSmTo16`) gives `⟪u(y), T_x(y)⟫ ≥ m₀` for `x` near `x₀`: the
inputs `A_x`, `Z_x` are uniformly close to `A_{x₀}`, `Z_{x₀}` (`p1ns_cst_sup_sub`), and the
inner product is uniformly continuous on a neighbourhood of the compact set of the data at `x₀`.

* `p1g14IP`: `(a, y, A, Z) ↦ ⟪u(y), T⟫`, continuous where `0 < |a| < 1/2` and `p1nsKE ≠ 0`
  (`continuousAt_p1g14IP`);
* `p1g14_exists_margin`: the margin `2m₀` at `x₀`;
* **`p1g14_fwd_raw`**: an open `B ∋ a₀` in `{0 < |a| < 1/2}`, a map `F` into the model at the
  centre `p1g14C`, sc-smooth on `{x : x.1 ∈ B}`, and an open `U ∋ x₀` in that set such that for
  every `x ∈ U` the glued point `T_x(y)` lies in the hemisphere of `u(y)` and `F x` represents the
  continuous section `ex_u⁻¹ ∘ T_x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The inner product with the centre -/

section IP

variable (s : Fin 3) (c : p1Conf3) (u : sphere3.S → S2)

/-- The inner product `⟪u(y), T⟫` at `w = (a, y, A, Z)`, `T = p1g14Tg w`. -/
def p1g14IP (w : ℂ × S2 × E3 × E2) : ℝ :=
  inner ℝ ((u w.2.1 : S2) : E3) ((p1g14Tg s c w : S2) : E3)

theorem continuousAt_p1g14IP (hu : Continuous u) {w : ℂ × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hK : p1g14KE s w ≠ 0) : ContinuousAt (p1g14IP s c u) w := by
  have hy : Continuous fun w : ℂ × S2 × E3 × E2 => ((u w.2.1 : S2) : E3) :=
    continuous_subtype_val.comp (hu.comp (continuous_fst.comp continuous_snd))
  have hT : ContinuousAt (fun w : ℂ × S2 × E3 × E2 => ((p1g14Tg s c w : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp (contMDiffAt_p1g14Tg s c ha hK).continuousAt
  exact hy.continuousAt.inner hT

end IP

/-! ## 2. The forward half near a glued point -/

section Fwd

variable {c : p1Conf3}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A}

/-- **The margin at a point**: if `T_x(y)` lies in the hemisphere of `u(y)` for every `y`, then
`⟪u(y), T_x(y)⟫ ≥ 2m` for some `m > 0`. -/
theorem p1g14_exists_margin (s : Fin 3) {u : sphere3.S → S2} (hu : Continuous u)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (hΛ : x.1 ∈ t4kΛ)
    (hh : ∀ y, p1g14Tx c hA δ h0 hmono hD s x y ∈ ncM_hemi (u y)) :
    ∃ m > 0, ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g14Tx c hA δ h0 hmono hD s x y : S2) : E3) := by
  have hc : Continuous fun y : S2 =>
      inner ℝ ((u y : S2) : E3) ((p1g14Tx c hA δ h0 hmono hD s x y : S2) : E3) :=
    (continuous_subtype_val.comp hu).inner
      (continuous_subtype_val.comp (p1g14_continuous_Tx s hΛ))
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have h0 : 0 < inner ℝ ((u y₀ : S2) : E3) ((p1g14Tx c hA δ h0 hmono hD s x y₀ : S2) : E3) :=
    hh y₀
  refine ⟨_ / 2, half_pos h0, fun y => ?_⟩
  have := hy₀ (mem_univ y)
  simp only [mem_ofPred_eq] at this
  linarith

variable (hA δ h0 hmono hD hG) in
include hG in
/-- **The forward half near a glued point**: for `x₀ = (a₀, η₀)` with `0 < |a₀| < 1/2` and a
smooth centre `u` with `T_{x₀}(y)` in the hemisphere of `u(y)` for all `y`, there are an open
`B ∋ a₀` in `{0 < |a| < 1/2}`, a map `F` into the model at `p1g14C`, sc-smooth on
`{x : x.1 ∈ B}`, and an open `U ∋ x₀` in that set on which `T_x` stays in the hemispheres of `u`
and `F x` represents `ex_u⁻¹ ∘ T_x`. -/
theorem p1g14_fwd_raw (s : Fin 3) (h1 : ∀ j, A.s0 j = 1) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {As : SectionAtlas (E := E2) sphere3 ncMU}
    (hDu : DiscsInChartsAt u As) (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')
    {x₀ : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (ha₀ : x₀.1 ∈ t4kΛ)
    (hh₀ : ∀ y, p1g14Tx c hA δ h0 hmono hD s x₀ y ∈ ncM_hemi (u y)) :
    ∃ (B : Set ℂ) (F : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
        (p1g14C hu As hDu δ' h0' hmono').W 0)
      (U : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0)),
      IsOpen B ∧ B ⊆ t4kΛ ∧ IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) B) F ∧
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ famDom (p1NEuSc hA δ h0 hmono hD) B ∧
      ∀ x ∈ U, (∀ y, p1g14Tx c hA δ h0 hmono hD s x y ∈ ncM_hemi (u y)) ∧
        IsContSection (X := sphere3) u (p1g6Eta u (p1g14Tx c hA δ h0 hmono hD s x)) ∧
        IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g14Tx c hA δ h0 hmono hD s x)) (F x).1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨B, hBo, ha₀B, hBΛ, X, hXs, hXp⟩ :=
    p1ns_exists_inputs hA δ h0 hmono hD hG h1 As δ' h0' hmono' s ha₀
  obtain ⟨m₀, hm₀, hmar₀⟩ := p1g14_exists_margin s hu.continuous ha₀ hh₀
  -- the bump of the parameters
  set l₀ := p1nsLamL hA δ h0 hmono hD s x₀ with hl₀def
  have hl₀ : l₀ ∈ p1g14LamU := by
    change (p1nsEnc.symm l₀).1 ∈ t4kΛ
    rw [hl₀def, p1nsEnc_symm_lam]; exact ha₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 isOpen_p1g14LamU l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 8 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 8 → ℝ) → ℝ) ⊆ p1g14LamU := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hm' : 0 < m₀ / 2 := half_pos hm₀
  set g := p1g14Coef s c hu As hDu hρ hρs hm'
  set F := fun x => p1g14F hu hDu GB δ' h0' hmono' g (X x) with hFdef
  have hd := isScDomain_famDom (X := (p1NEuSc hA δ h0 hmono hD)) hBo
  have hFs : IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) B) F :=
    (isScSmooth_p1g14F hu hDu GB δ' h0' hmono' g).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hXc : ContinuousOn X (famDom (p1NEuSc hA δ h0 hmono hD) B) := (hXs 0).continuousOn_base
  have hdo : IsOpen (famDom (p1NEuSc hA δ h0 hmono hD) B) := hBo.preimage continuous_fst
  -- uniform continuity on the compact set of the data at `x₀`
  set f₀ : S2 → ℂ × S2 × E3 × E2 := fun y => (x₀.1, y,
      p1nsAq hA δ h0 hmono hD s x₀ y, p1nsZq hA δ h0 hmono hD s x₀ y) with hf₀def
  have hA₀c := p1ns_continuous_Aq hA δ h0 hmono hD s x₀
  have hZ₀c := p1ns_continuous_Zq hA δ h0 hmono hD s x₀ ha₀
  have hf₀ : Continuous f₀ :=
    continuous_const.prodMk (continuous_id.prodMk (hA₀c.prodMk hZ₀c))
  have hK₀ : IsCompact (range f₀) := isCompact_range hf₀
  have hcK : ∀ k ∈ range f₀, ContinuousAt (p1g14IP s c u) k := by
    rintro _ ⟨y, rfl⟩
    exact continuousAt_p1g14IP s c u hu.continuous ha₀ (p1nsKE_x_ne_zero s ha₀ y)
  have hU := hK₀.uniformContinuousAt_of_continuousAt (p1g14IP s c u) hcK
    (Metric.dist_mem_uniformity hm₀)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set C : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have hC : 0 < C := by positivity
  have hKC : ncLocK E3 ≤ C := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ C := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  obtain ⟨hXl₀, hX1₀, hX2₀, -⟩ := hXp x₀ ha₀B
  -- the open set
  set U : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
    (famDom (p1NEuSc hA δ h0 hmono hD) B ∩ X ⁻¹' Metric.ball (X x₀) (δu / C)) ∩
      ({x | dist (p1nsLamL hA δ h0 hmono hD s x) l₀ < R₁ / 4} ∩
        {x | dist x.1 x₀.1 < δu}) with hUdef
  have hUo : IsOpen U :=
    (hXc.isOpen_inter_preimage hdo Metric.isOpen_ball).inter
      ((isOpen_lt ((p1nsLamL hA δ h0 hmono hD s).continuous.dist continuous_const)
        continuous_const).inter
      (isOpen_lt (continuous_fst.dist continuous_const) continuous_const))
  have hx₀U : x₀ ∈ U :=
    ⟨⟨ha₀B, Metric.mem_ball_self (by positivity)⟩, by rw [mem_ofPred_eq, dist_self]; positivity,
      by rw [mem_ofPred_eq, dist_self]; exact hδu⟩
  refine ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, fun x hx => hx.1.1, fun x hx => ?_⟩
  obtain ⟨⟨hxB, hxX⟩, hxl, hxa⟩ := hx
  have hΛ : x.1 ∈ t4kΛ := hBΛ hxB
  obtain ⟨hXl, hX1, hX2, -⟩ := hXp x hxB
  have hρ1 : (ρb : (Fin 8 → ℝ) → ℝ) (p1nsLamL hA δ h0 hmono hD s x) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (le_of_lt hxl))
  -- uniform closeness of the inputs
  have hΔ : ‖X x₀ - X x‖ < δu / C := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hxX
  have hAc := p1ns_continuous_Aq hA δ h0 hmono hD s x
  have hZc := p1ns_continuous_Zq hA δ h0 hmono hD s x hΛ
  have hCΔ : C * ‖X x₀ - X x‖ < δu := by
    rw [lt_div_iff₀ hC] at hΔ
    linarith
  have hAcl : ∀ y : S2,
      ‖p1nsAq hA δ h0 hmono hD s x₀ y - p1nsAq hA δ h0 hmono hD s x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y
    have e2 : ‖(X x₀).2.1 - (X x).2.1‖ ≤ ‖X x₀ - X x‖ :=
      (norm_fst_le (X x₀ - X x).2).trans (norm_snd_le (X x₀ - X x))
    calc _ ≤ ncLocK E3 * ‖(X x₀).2.1 - (X x).2.1‖ := e1
      _ ≤ C * ‖X x₀ - X x‖ := mul_le_mul hKC e2 (norm_nonneg _) hC.le
      _ < δu := hCΔ
  have hZcl : ∀ y : S2,
      ‖p1nsZq hA δ h0 hmono hD s x₀ y - p1nsZq hA δ h0 hmono hD s x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
      hX2₀ hX2 y
    have e2 : ‖(X x₀).2.2.1 - (X x).2.2.1‖ ≤ ‖X x₀ - X x‖ :=
      ((norm_fst_le (X x₀ - X x).2.2).trans (norm_snd_le (X x₀ - X x).2)).trans
        (norm_snd_le (X x₀ - X x))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1nsZq hA δ h0 hmono hD s x₀ y) -
          p1nsI23 (p1nsZq hA δ h0 hmono hD s x y)‖ := p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X x₀).2.2.1 - (X x).2.2.1‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X x₀ - X x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X x₀ - X x‖ := by ring
      _ ≤ C * ‖X x₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  -- the margin at `x`
  have hmar : ∀ y : S2, 2 * (m₀ / 2) ≤
      inner ℝ ((u y : S2) : E3) ((p1g14Tx c hA δ h0 hmono hD s x y : S2) : E3) := by
    intro y
    have hdist : dist (f₀ y) (x.1, y, p1nsAq hA δ h0 hmono hD s x y,
        p1nsZq hA δ h0 hmono hD s x y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
      · rw [dist_comm]; exact hxa
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (p1nsAq hA δ h0 hmono hD s x₀ y) (p1nsAq hA δ h0 hmono hD s x y) < δu
        rw [dist_eq_norm]; exact hAcl y
      · change dist (p1nsZq hA δ h0 hmono hD s x₀ y) (p1nsZq hA δ h0 hmono hD s x y) < δu
        rw [dist_eq_norm]; exact hZcl y
    have hu' := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (p1g14IP s c u (f₀ y)) (p1g14IP s c u (x.1, y, p1nsAq hA δ h0 hmono hD s x y,
        p1nsZq hA δ h0 hmono hD s x y)) < m₀ at hu'
    rw [Real.dist_eq] at hu'
    have hlt := (abs_lt.1 hu').2
    change 2 * (m₀ / 2) ≤ p1g14IP s c u (x.1, y, p1nsAq hA δ h0 hmono hD s x y,
        p1nsZq hA δ h0 hmono hD s x y)
    change 2 * m₀ ≤ p1g14IP s c u (f₀ y) at h0y
    linarith
  have hhemi : ∀ y, p1g14Tx c hA δ h0 hmono hD s x y ∈ ncM_hemi (u y) := fun y =>
    lt_of_lt_of_le (by positivity) (hmar y)
  obtain ⟨hc, hr⟩ := p1g14F_isRep s GB hu hDu hρ hρs hm' hΛ hXl hX1 hX2 hρ1 hmar
  exact ⟨hhemi, hc, hr⟩

end Fwd

end GWMemoir
