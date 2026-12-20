import GWMemoir.P1GlGl49

/-!
# The corner charts into the model at a smooth centre: the forward half near a glued point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl49`.

Let `x₀ = ((a₁⁰, a₂⁰), x₀')` be a point of the domain of a corner chart with
`0 < |a₁⁰|, |a₂⁰| < 1/2` and let `u` be a smooth centre such that `T_{x₀}(y)` lies in the open
hemisphere of `u(y)` for every `y`.  As in `GWMemoir.P1GlGl37`, `⟪u(y), T_{x₀}(y)⟫ ≥ 2m₀` for
some `m₀ > 0`, and `⟪u(y), T_x(y)⟫ ≥ m₀` for `x` near `x₀`: the inputs `A_x`, `Z₁`, `Z₂` are
uniformly close to those at `x₀` (`p1ns_cst_sup_sub`), and the inner product is uniformly
continuous on a neighbourhood of the compact set of the data at `x₀`.

* `p1g50IP`: `(a₁, a₂, y, A, Z₁, Z₂) ↦ ⟪u(y), T⟫`, continuous where `0 < |a₁|, |a₂| < 1/2` and
  `p1csKE ≠ 0` (`continuousAt_p1g50IP`);
* `p1g50_exists_margin`: the margin `2m₀` at `x₀`;
* **`p1g50_fwd_raw`**: an open `B ⊆ t4kΛ × t4kΛ`, a map `F` into the model at the centre
  `p1g14C`, sc-smooth on `famDom (ntEuSc C) B`, and an open `U ∋ x₀` in that set such that for
  every `x ∈ U` the glued point `T_x(y)` lies in the hemisphere of `u(y)` and `F x` represents
  the continuous section `ex_u⁻¹ ∘ T_x`.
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

variable (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3) (u : sphere3.S → S2)

/-- The inner product `⟪u(y), T⟫` at `w = (a₁, a₂, y, A, Z₁, Z₂)`, `T = p1g48Tg w`. -/
def p1g50IP (w : P1g48D) : ℝ :=
  inner ℝ ((u w.2.2.1 : S2) : E3) ((p1g48Tg τ κ w : S2) : E3)

theorem continuousAt_p1g50IP (hu : Continuous u) {w : P1g48D} (ha₁ : w.1 ∈ t4kΛ)
    (ha₂ : w.2.1 ∈ t4kΛ) (hK : p1g48KE τ w ≠ 0) : ContinuousAt (p1g50IP τ κ u) w := by
  have hy : Continuous fun w : P1g48D => ((u w.2.2.1 : S2) : E3) :=
    continuous_subtype_val.comp
      (hu.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hT : ContinuousAt (fun w : P1g48D => ((p1g48Tg τ κ w : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp (contMDiffAt_p1g48Tg τ κ ha₁ ha₂ hK).continuousAt
  exact hy.continuousAt.inner hT

end IP

/-! ## 2. The forward half near a glued point -/

section Fwd

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The margin at a point**: if `T_x(y)` lies in the hemisphere of `u(y)` for every `y`, then
`⟪u(y), T_x(y)⟫ ≥ 2m` for some `m > 0`. -/
theorem p1g50_exists_margin {u : sphere3.S → S2} (hu : Continuous u) {x : DC 0}
    (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (hh : ∀ y, p1g49Tx C τ κ x y ∈ ncM_hemi (u y)) :
    ∃ m > 0, ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g49Tx C τ κ x y : S2) : E3) := by
  have hc : Continuous fun y : S2 =>
      inner ℝ ((u y : S2) : E3) ((p1g49Tx C τ κ x y : S2) : E3) :=
    (continuous_subtype_val.comp hu).inner
      (continuous_subtype_val.comp (p1g49_continuous_Tx C τ κ ha))
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have h0 : 0 < inner ℝ ((u y₀ : S2) : E3) ((p1g49Tx C τ κ x y₀ : S2) : E3) := hh y₀
  refine ⟨_ / 2, half_pos h0, fun y => ?_⟩
  have := hy₀ (mem_univ y)
  simp only [mem_ofPred_eq] at this
  linarith

/-- **The forward half near a glued point**: for `x₀` with `0 < |a₁⁰|, |a₂⁰| < 1/2` and a smooth
centre `u` with `T_{x₀}(y)` in the hemisphere of `u(y)` for all `y`, an open `B ⊆ t4kΛ × t4kΛ`,
a map `F` into the model at `p1g14C`, sc-smooth on `famDom (ntEuSc C) B`, and an open `U ∋ x₀`
in that set on which `T_x` stays in the hemispheres of `u` and `F x` represents
`ex_u⁻¹ ∘ T_x`. -/
theorem p1g50_fwd_raw {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
    (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')
    {x₀ : DC 0} (ha₀ : x₀.1 ∈ t4kΛ ×ˢ t4kΛ)
    (hh₀ : ∀ y, p1g49Tx C τ κ x₀ y ∈ ncM_hemi (u y)) :
    ∃ (B : Set (ℂ × ℂ)) (F : DC 0 → (p1g14C hu As hDu δ' h0' hmono').W 0) (U : Set (DC 0)),
      IsOpen B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      IsScSmooth (famDom (ntEuSc C) B) F ∧
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ famDom (ntEuSc C) B ∧
      ∀ x ∈ U, (∀ y, p1g49Tx C τ κ x y ∈ ncM_hemi (u y)) ∧
        IsContSection (X := sphere3) u (p1g6Eta u (p1g49Tx C τ κ x)) ∧
        IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g49Tx C τ κ x)) (F x).1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨B, hBo, h₀B, hBΛ, X, hXs, hXp⟩ :=
    p1cs_exists_inputs C τ As δ' h0' hmono' ha₀.1 ha₀.2
  obtain ⟨m₀, hm₀, hmar₀⟩ := p1g50_exists_margin C τ κ hu.continuous ha₀ hh₀
  set DX := famDom (ntEuSc C) B with hDXdef
  have hx₀D : x₀ ∈ DX := h₀B
  -- the bump of the parameters
  set l₀ := p1csLam C τ x₀ with hl₀def
  have hl₀ : l₀ ∈ p1g48LamU := by
    refine ⟨?_, ?_⟩
    · rw [hl₀def, p1csEnc_symm_lam]; exact ha₀.1
    · rw [hl₀def, p1csEnc_symm_lam]; exact ha₀.2
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 isOpen_p1g48LamU l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1g48LamU := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hm' : 0 < m₀ / 2 := half_pos hm₀
  set g := p1g48Coef τ κ hu As hDu hρ hρs hm'
  set F := fun x => p1g36F hu hDu GB δ' h0' hmono' g (X x) with hFdef
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  have hFs : IsScSmooth DX F :=
    (isScSmooth_p1g36F hu hDu GB δ' h0' hmono' g).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hXc : ContinuousOn X DX := (hXs 0).continuousOn_base
  have hdo : IsOpen DX := hBo.preimage continuous_fst
  have hlc : Continuous (p1csLam C τ) := (p1csLam C τ).continuous
  -- uniform continuity on the compact set of the data at `x₀`
  set f₀ : S2 → P1g48D := p1g49Dz C τ x₀ with hf₀def
  have hA₀c := p1cs_continuous_Az C τ x₀
  have hZ₀c := p1cs_continuous_Z1z C τ ha₀.1
  have hW₀c := p1cs_continuous_Z2z C τ ha₀.2
  have hf₀ : Continuous f₀ := p1g49_continuous_Dz C τ ha₀
  have hK₀ : IsCompact (range f₀) := isCompact_range hf₀
  have hcK : ∀ k ∈ range f₀, ContinuousAt (p1g50IP τ κ u) k := by
    rintro _ ⟨y, rfl⟩
    exact continuousAt_p1g50IP τ κ u hu.continuous ha₀.1 ha₀.2 (p1g49_KE_ne C τ ha₀ y)
  have hU := hK₀.uniformContinuousAt_of_continuousAt (p1g50IP τ κ u) hcK
    (Metric.dist_mem_uniformity hm₀)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set K : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hKdef
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have hKp : 0 < K := by positivity
  have hKC : ncLocK E3 ≤ K := by
    rw [hKdef]
    nlinarith [norm_nonneg p1nsP32]
  have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ K := by
    rw [hKdef]
    nlinarith [norm_nonneg p1nsP32]
  obtain ⟨hXl₀, hX1₀, hX2₀, hX3₀⟩ := hXp x₀ hx₀D
  -- the open set
  have hc1 : Continuous fun x : DC 0 => x.1.1 := continuous_fst.comp continuous_fst
  have hc2 : Continuous fun x : DC 0 => x.1.2 := continuous_snd.comp continuous_fst
  set U : Set (DC 0) :=
    ((DX ∩ X ⁻¹' Metric.ball (X x₀) (δu / K)) ∩ p1csLam C τ ⁻¹' Metric.ball l₀ (R₁ / 4)) ∩
      ({x | dist x.1.1 x₀.1.1 < δu} ∩ {x | dist x.1.2 x₀.1.2 < δu}) with hUdef
  have hUo : IsOpen U := by
    have h1 : IsOpen (DX ∩ X ⁻¹' Metric.ball (X x₀) (δu / K)) :=
      hXc.isOpen_inter_preimage hdo Metric.isOpen_ball
    have h2 := h1.inter ((Metric.isOpen_ball (x := l₀) (ε := R₁ / 4)).preimage hlc)
    exact h2.inter ((isOpen_lt (hc1.dist continuous_const) continuous_const).inter
      (isOpen_lt (hc2.dist continuous_const) continuous_const))
  have hx₀U : x₀ ∈ U :=
    ⟨⟨⟨hx₀D, Metric.mem_ball_self (by positivity)⟩, Metric.mem_ball_self (by positivity)⟩,
      by rw [mem_ofPred_eq, dist_self]; exact hδu, by rw [mem_ofPred_eq, dist_self]; exact hδu⟩
  refine ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, fun x hx => hx.1.1.1, fun x hx => ?_⟩
  obtain ⟨⟨⟨hxD, hxX⟩, hxl⟩, hx1, hx2⟩ := hx
  have ha : x.1 ∈ t4kΛ ×ˢ t4kΛ := hBΛ hxD
  obtain ⟨hXl, hX1, hX2, hX3⟩ := hXp x hxD
  have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1csLam C τ x) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (le_of_lt hxl))
  -- uniform closeness of the inputs
  have hΔ : ‖X x₀ - X x‖ < δu / K := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hxX
  have hAc := p1cs_continuous_Az C τ x
  have hZc := p1cs_continuous_Z1z C τ ha.1
  have hWc := p1cs_continuous_Z2z C τ ha.2
  have hCΔ : K * ‖X x₀ - X x‖ < δu := by
    rw [lt_div_iff₀ hKp] at hΔ
    linarith
  have hAcl : ∀ y : S2, ‖p1csAz C τ x₀ y - p1csAz C τ x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y
    have e2 : ‖(X x₀).2.1 - (X x).2.1‖ ≤ ‖X x₀ - X x‖ :=
      (norm_fst_le (X x₀ - X x).2).trans (norm_snd_le (X x₀ - X x))
    calc _ ≤ ncLocK E3 * ‖(X x₀).2.1 - (X x).2.1‖ := e1
      _ ≤ K * ‖X x₀ - X x‖ := mul_le_mul hKC e2 (norm_nonneg _) hKp.le
      _ < δu := hCΔ
  have hZcl : ∀ y : S2, ‖p1csZ1z C τ x₀ y - p1csZ1z C τ x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
      hX2₀ hX2 y
    have e2 : ‖(X x₀).2.2.1 - (X x).2.2.1‖ ≤ ‖X x₀ - X x‖ :=
      ((norm_fst_le (X x₀ - X x).2.2).trans (norm_snd_le (X x₀ - X x).2)).trans
        (norm_snd_le (X x₀ - X x))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1csZ1z C τ x₀ y) - p1nsI23 (p1csZ1z C τ x y)‖ :=
          p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X x₀).2.2.1 - (X x).2.2.1‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X x₀ - X x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X x₀ - X x‖ := by ring
      _ ≤ K * ‖X x₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  have hWcl : ∀ y : S2, ‖p1csZ2z C τ x₀ y - p1csZ2z C τ x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hW₀c) (p1nsI23.continuous.comp hWc)
      hX3₀ hX3 y
    have e2 : ‖(X x₀).2.2.2 - (X x).2.2.2‖ ≤ ‖X x₀ - X x‖ :=
      ((norm_snd_le (X x₀ - X x).2.2).trans (norm_snd_le (X x₀ - X x).2)).trans
        (norm_snd_le (X x₀ - X x))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1csZ2z C τ x₀ y) - p1nsI23 (p1csZ2z C τ x y)‖ :=
          p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X x₀).2.2.2 - (X x).2.2.2‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X x₀ - X x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X x₀ - X x‖ := by ring
      _ ≤ K * ‖X x₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  -- the margin at `x`
  have hmar : ∀ y : S2, 2 * (m₀ / 2) ≤
      inner ℝ ((u y : S2) : E3) ((p1g49Tx C τ κ x y : S2) : E3) := by
    intro y
    have hdist : dist (f₀ y) (p1g49Dz C τ x y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))))
      · rw [dist_comm]; exact hx1
      · rw [dist_comm]; exact hx2
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (p1csAz C τ x₀ y) (p1csAz C τ x y) < δu
        rw [dist_eq_norm]; exact hAcl y
      · change dist (p1csZ1z C τ x₀ y) (p1csZ1z C τ x y) < δu
        rw [dist_eq_norm]; exact hZcl y
      · change dist (p1csZ2z C τ x₀ y) (p1csZ2z C τ x y) < δu
        rw [dist_eq_norm]; exact hWcl y
    have hu' := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (p1g50IP τ κ u (f₀ y)) (p1g50IP τ κ u (p1g49Dz C τ x y)) < m₀ at hu'
    rw [Real.dist_eq] at hu'
    have hlt := (abs_lt.1 hu').2
    change 2 * (m₀ / 2) ≤ p1g50IP τ κ u (p1g49Dz C τ x y)
    change 2 * m₀ ≤ p1g50IP τ κ u (f₀ y) at h0y
    linarith
  have hhemi : ∀ y, p1g49Tx C τ κ x y ∈ ncM_hemi (u y) := fun y =>
    lt_of_lt_of_le (by positivity) (hmar y)
  obtain ⟨hc, hr⟩ := p1g49F_isRep C τ κ GB hu hDu hρ hρs hm' ha hXl hX1 hX2 hX3 hρ1 hmar
  exact ⟨hhemi, hc, hr⟩

end Fwd

end GWMemoir
