import GWMemoir.P1GlGl36

/-!
# The chart at `D₁₂₃` into the model at a smooth centre: the forward half near a glued point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl36`.

Let `z₀ = (λ₀, a₀, η₀)` be a point of the domain of a chart at `D₁₂₃` with `0 < |a₀| < 1/2` and
let `u` be a smooth centre such that the glued point `T_{z₀}(y)` lies in the open hemisphere of
`u(y)` for every `y`.  Then `⟪u(y), T_{z₀}(y)⟫ ≥ 2m₀` for some `m₀ > 0` (compactness of `S²`),
and, as in `GWMemoir.P1GlGl16`, `⟪u(y), T_z(y)⟫ ≥ m₀` for `z` near `z₀`: the inputs `A_z`, `Z_z`
are uniformly close to `A_{z₀}`, `Z_{z₀}` (`p1ns_cst_sup_sub`), the parameters `(a, κ)` are close
to `(a₀, κ₀ + λ₀)`, and the inner product is uniformly continuous on a neighbourhood of the
compact set of the data at `z₀`.

* `p1g37IP`: `(a, κ, y, A, Z) ↦ ⟪u(y), T⟫`, continuous where `0 < |a| < 1/2`,
  `P1TripLam l κ` and `p1nsKE ≠ 0` (`continuousAt_p1g37IP`);
* `p1g37_exists_margin`: the margin `2m₀` at `z₀`;
* **`p1g37_fwd_raw`**: an open `B` of parameters, a map `F` into the model at the centre
  `p1g14C`, sc-smooth on the domain `p1tsXDom` of the inputs (`GWMemoir.P1TSmTo7`), and an open
  `U ∋ z₀` in that domain such that for every `z ∈ U` the glued point `T_z(y)` lies in the
  hemisphere of `u(y)` and `F z` represents the continuous section `ex_u⁻¹ ∘ T_z`.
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

variable (l : ℂ) (c : p1Conf3) (u : sphere3.S → S2)

/-- The inner product `⟪u(y), T⟫` at `w = (a, κ, y, A, Z)`, `T = p1g35Tg w`. -/
def p1g37IP (w : ℂ × ℂ × S2 × E3 × E2) : ℝ :=
  inner ℝ ((u w.2.2.1 : S2) : E3) ((p1g35Tg l c w : S2) : E3)

theorem continuousAt_p1g37IP (hu : Continuous u) {w : ℂ × ℂ × S2 × E3 × E2} (ha : w.1 ∈ t4kΛ)
    (hκ : P1TripLam l w.2.1) (hK : p1g35KE l w ≠ 0) : ContinuousAt (p1g37IP l c u) w := by
  have hy : Continuous fun w : ℂ × ℂ × S2 × E3 × E2 => ((u w.2.2.1 : S2) : E3) :=
    continuous_subtype_val.comp
      (hu.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hT : ContinuousAt (fun w : ℂ × ℂ × S2 × E3 × E2 => ((p1g35Tg l c w : S2) : E3)) w :=
    continuous_subtype_val.continuousAt.comp (contMDiffAt_p1g35Tg l c ha hκ hK).continuousAt
  exact hy.continuousAt.inner hT

end IP

/-! ## 2. The forward half near a glued point -/

section Fwd

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The margin at a point**: if `T_z(y)` lies in the hemisphere of `u(y)` for every `y`, then
`⟪u(y), T_z(y)⟫ ≥ 2m` for some `m > 0`. -/
theorem p1g37_exists_margin (l κ₀ : ℂ) (c : p1Conf3) {u : sphere3.S → S2} (hu : Continuous u)
    {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) (hκ : P1TripLam l (κ₀ + z.1.1))
    (hh : ∀ y, p1g36Tx C hle l κ₀ c z y ∈ ncM_hemi (u y)) :
    ∃ m > 0, ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g36Tx C hle l κ₀ c z y : S2) : E3) := by
  have hc : Continuous fun y : S2 =>
      inner ℝ ((u y : S2) : E3) ((p1g36Tx C hle l κ₀ c z y : S2) : E3) :=
    (continuous_subtype_val.comp hu).inner
      (continuous_subtype_val.comp (p1g36_continuous_Tx C hle l κ₀ c hΛ hκ))
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have h0 : 0 < inner ℝ ((u y₀ : S2) : E3) ((p1g36Tx C hle l κ₀ c z y₀ : S2) : E3) := hh y₀
  refine ⟨_ / 2, half_pos h0, fun y => ?_⟩
  have := hy₀ (mem_univ y)
  simp only [mem_ofPred_eq] at this
  linarith

/-- **The forward half near a glued point**: for `z₀` in the domain of the inputs with
`0 < |a₀| < 1/2` and a smooth centre `u` with `T_{z₀}(y)` in the hemisphere of `u(y)` for all
`y`, an open `B` of parameters, a map `F` into the model at `p1g14C`, sc-smooth on
`p1tsXDom C Λ₀ κ₀ U₀ B`, and an open `U ∋ z₀` in that set on which `T_z` stays in the
hemispheres of `u` and `F z` represents `ex_u⁻¹ ∘ T_z`; the parameters of `B` have
`0 < |a| < 1/2` and `P1TripLam l κ`. -/
theorem p1g37_fwd_raw (h1 : ∀ j, (ntA2 C).s0 j = 1) (l κ₀ : ℂ) (c : p1Conf3) {Λ₀ : Set ℂ}
    (hΛo : IsOpen Λ₀) (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ})
    {U₀ : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0)} (hU₀ : IsOpen U₀)
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
    (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')
    {z₀ : DT 0} (hz₀ : z₀ ∈ p1trcDom Λ₀ κ₀ U₀) (ha₀ : z₀.1.2 p1nbJ ∈ t4kΛ)
    (hh₀ : ∀ y, p1g36Tx C hle l κ₀ c z₀ y ∈ ncM_hemi (u y)) :
    ∃ (B : Set (ℂ × ℂ)) (F : DT 0 → (p1g14C hu As hDu δ' h0' hmono').W 0) (U : Set (DT 0)),
      IsOpen B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      IsScSmooth (p1tsXDom C Λ₀ κ₀ U₀ B) F ∧
      IsOpen U ∧ z₀ ∈ U ∧ U ⊆ p1tsXDom C Λ₀ κ₀ U₀ B ∧
      ∀ z ∈ U, (∀ y, p1g36Tx C hle l κ₀ c z y ∈ ncM_hemi (u y)) ∧
        IsContSection (X := sphere3) u (p1g6Eta u (p1g36Tx C hle l κ₀ c z)) ∧
        IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g36Tx C hle l κ₀ c z)) (F z).1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hκ₁ : P1TripLam l (κ₀ + z₀.1.1) := hΛl hz₀.1
  obtain ⟨B, hBo, h₀B, hBΛ, X, hXs, hXp⟩ :=
    p1ts_exists_inputs C hle h1 As δ' h0' hmono' l hΛo hΛl κ₀ hU₀ ha₀ hκ₁
  obtain ⟨m₀, hm₀, hmar₀⟩ := p1g37_exists_margin C hle l κ₀ c hu.continuous ha₀ hκ₁ hh₀
  set DX := p1tsXDom C Λ₀ κ₀ U₀ B with hDXdef
  have hz₀D : z₀ ∈ DX := ⟨hz₀, h₀B⟩
  -- the bump of the parameters
  set l₀ := p1tsLam C l κ₀ z₀ with hl₀def
  have hl₀ : l₀ ∈ p1g35LamU l κ₀ := by
    refine ⟨?_, ?_⟩
    · rw [hl₀def, p1tsEnc_symm_lam]; exact ha₀
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hκ₁
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1g35LamU l κ₀) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1g35LamU l κ₀ := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hm' : 0 < m₀ / 2 := half_pos hm₀
  set g := p1g35Coef l κ₀ c hu As hDu hρ hρs hm'
  set F := fun z => p1g36F hu hDu GB δ' h0' hmono' g (X z) with hFdef
  have hd := isScDomain_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hFs : IsScSmooth DX F :=
    (isScSmooth_p1g36F hu hDu GB δ' h0' hmono' g).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hXc : ContinuousOn X DX := (hXs 0).continuousOn_base
  have hdo : IsOpen DX := isOpen_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hlc : ContinuousOn (p1tsLam C l κ₀) DX :=
    (continuousOn_p1tsLam C l hΛo hΛl κ₀ hU₀).mono inter_subset_left
  -- uniform continuity on the compact set of the data at `z₀`
  set f₀ : S2 → ℂ × ℂ × S2 × E3 × E2 := p1g36Dz C hle l κ₀ z₀ with hf₀def
  have hA₀c := p1ts_continuous_Az C hle l κ₀ z₀
  have hZ₀c := p1ts_continuous_Zz C hle l κ₀ z₀ ha₀
  have hf₀ : Continuous f₀ := p1g36_continuous_Dz C hle l κ₀ ha₀
  have hK₀ : IsCompact (range f₀) := isCompact_range hf₀
  have hcK : ∀ k ∈ range f₀, ContinuousAt (p1g37IP l c u) k := by
    rintro _ ⟨y, rfl⟩
    exact continuousAt_p1g37IP l c u hu.continuous ha₀ hκ₁ (p1g36_KE_ne C hle l κ₀ ha₀ y)
  have hU := hK₀.uniformContinuousAt_of_continuousAt (p1g37IP l c u) hcK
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
  obtain ⟨hXl₀, hX1₀, hX2₀, -⟩ := hXp z₀ hz₀D
  -- the open set
  have hca : Continuous fun z : DT 0 => z.1.2 p1nbJ :=
    (continuous_apply p1nbJ).comp (continuous_snd.comp continuous_fst)
  have hcl : Continuous fun z : DT 0 => z.1.1 := continuous_fst.comp continuous_fst
  set U : Set (DT 0) :=
    ((DX ∩ X ⁻¹' Metric.ball (X z₀) (δu / K)) ∩ p1tsLam C l κ₀ ⁻¹' Metric.ball l₀ (R₁ / 4)) ∩
      ({z | dist (z.1.2 p1nbJ) (z₀.1.2 p1nbJ) < δu} ∩ {z | dist z.1.1 z₀.1.1 < δu}) with hUdef
  have hUo : IsOpen U := by
    have h1 : IsOpen (DX ∩ X ⁻¹' Metric.ball (X z₀) (δu / K)) :=
      hXc.isOpen_inter_preimage hdo Metric.isOpen_ball
    have h2 := (hlc.mono inter_subset_left).isOpen_inter_preimage h1
      (Metric.isOpen_ball (x := l₀) (ε := R₁ / 4))
    exact h2.inter ((isOpen_lt (hca.dist continuous_const) continuous_const).inter
      (isOpen_lt (hcl.dist continuous_const) continuous_const))
  have hz₀U : z₀ ∈ U :=
    ⟨⟨⟨hz₀D, Metric.mem_ball_self (by positivity)⟩, Metric.mem_ball_self (by positivity)⟩,
      by rw [mem_ofPred_eq, dist_self]; exact hδu, by rw [mem_ofPred_eq, dist_self]; exact hδu⟩
  refine ⟨B, F, U, hBo, hBΛ, hFs, hUo, hz₀U, fun z hz => hz.1.1.1, fun z hz => ?_⟩
  obtain ⟨⟨⟨hzD, hzX⟩, hzl⟩, hza, hzk⟩ := hz
  have hzB := hBΛ hzD.2
  have hΛ : z.1.2 p1nbJ ∈ t4kΛ := hzB.1
  have hκ : P1TripLam l (κ₀ + z.1.1) := hzB.2
  obtain ⟨hXl, hX1, hX2, -⟩ := hXp z hzD
  have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1tsLam C l κ₀ z) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (le_of_lt hzl))
  -- uniform closeness of the inputs
  have hΔ : ‖X z₀ - X z‖ < δu / K := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hzX
  have hAc := p1ts_continuous_Az C hle l κ₀ z
  have hZc := p1ts_continuous_Zz C hle l κ₀ z hΛ
  have hCΔ : K * ‖X z₀ - X z‖ < δu := by
    rw [lt_div_iff₀ hKp] at hΔ
    linarith
  have hAcl : ∀ y : S2, ‖p1tsAz C hle l κ₀ z₀ y - p1tsAz C hle l κ₀ z y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y
    have e2 : ‖(X z₀).2.1 - (X z).2.1‖ ≤ ‖X z₀ - X z‖ :=
      (norm_fst_le (X z₀ - X z).2).trans (norm_snd_le (X z₀ - X z))
    calc _ ≤ ncLocK E3 * ‖(X z₀).2.1 - (X z).2.1‖ := e1
      _ ≤ K * ‖X z₀ - X z‖ := mul_le_mul hKC e2 (norm_nonneg _) hKp.le
      _ < δu := hCΔ
  have hZcl : ∀ y : S2, ‖p1tsZz C hle l κ₀ z₀ y - p1tsZz C hle l κ₀ z y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
      hX2₀ hX2 y
    have e2 : ‖(X z₀).2.2.1 - (X z).2.2.1‖ ≤ ‖X z₀ - X z‖ :=
      ((norm_fst_le (X z₀ - X z).2.2).trans (norm_snd_le (X z₀ - X z).2)).trans
        (norm_snd_le (X z₀ - X z))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1tsZz C hle l κ₀ z₀ y) -
          p1nsI23 (p1tsZz C hle l κ₀ z y)‖ := p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X z₀).2.2.1 - (X z).2.2.1‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X z₀ - X z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X z₀ - X z‖ := by ring
      _ ≤ K * ‖X z₀ - X z‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  -- the margin at `z`
  have hmar : ∀ y : S2, 2 * (m₀ / 2) ≤
      inner ℝ ((u y : S2) : E3) ((p1g36Tx C hle l κ₀ c z y : S2) : E3) := by
    intro y
    have hdist : dist (f₀ y) (p1g36Dz C hle l κ₀ z y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_)))
      · rw [dist_comm]; exact hza
      · change dist (κ₀ + z₀.1.1) (κ₀ + z.1.1) < δu
        rw [dist_add_left, dist_comm]; exact hzk
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (p1tsAz C hle l κ₀ z₀ y) (p1tsAz C hle l κ₀ z y) < δu
        rw [dist_eq_norm]; exact hAcl y
      · change dist (p1tsZz C hle l κ₀ z₀ y) (p1tsZz C hle l κ₀ z y) < δu
        rw [dist_eq_norm]; exact hZcl y
    have hu' := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (p1g37IP l c u (f₀ y)) (p1g37IP l c u (p1g36Dz C hle l κ₀ z y)) < m₀ at hu'
    rw [Real.dist_eq] at hu'
    have hlt := (abs_lt.1 hu').2
    change 2 * (m₀ / 2) ≤ p1g37IP l c u (p1g36Dz C hle l κ₀ z y)
    change 2 * m₀ ≤ p1g37IP l c u (f₀ y) at h0y
    linarith
  have hhemi : ∀ y, p1g36Tx C hle l κ₀ c z y ∈ ncM_hemi (u y) := fun y =>
    lt_of_lt_of_le (by positivity) (hmar y)
  obtain ⟨hc, hr⟩ := p1g36F_isRep C hle l κ₀ c GB hu hDu hρ hρs hm' hΛ hκ hXl hX1 hX2 hρ1 hmar
  exact ⟨hhemi, hc, hr⟩

end Fwd

end GWMemoir
