import GWMemoir.P1CptCorner

/-!
# Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the configuration maps of the four families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Remark 4.10; §3.1 and §3.2 (the charts of the strata).  The holomorphic objects of the four kinds
of charts are parametrized, with the Möbius main map `M_Q` fixed by its values at three points,
by

* the smooth stratum: `p ∈ Conf₃` (the marked values);
* the ghost-bubble stratum `N_s` with anchor `e_m`: `(k, q, a)`, `Q = (k, e_m, q) ∈ Conf₃`,
  `|a| < 1/2`, with configuration `(k, M_Q(χ⁻¹ c(a)), M_Q(χ⁻¹(-i c(a))))` in the order
  `p1cptNP s` (`p1cmNTrip`);
* the stratum `D₁₂₃` with anchors `(e_i, e_j)` and scale `λ`: `(q, a, κ)`, `Q = (e_i, e_j, q)`,
  `|a| < 1/2`, `κ ∈ Λ_λ`, with configuration
  `(M_Q(χ⁻¹(c(a)/λ)), q, M_Q(χ⁻¹(c(a)/(λκ))))` (`p1cmTCfg`);
* the corner `τ_m` with anchors `(e_i, e_j)`: `(q, a₁, a₂)`, `Q = (e_i, e_j, q)`,
  `|a₁|, |a₂| < 1/2`, with configuration `(M_Q(χ⁻¹ c₁), M_Q(χ⁻¹(c₁c₂)), M_Q(χ⁻¹(-i c₁c₂)))`
  in the order `p1cptCP m` (`p1cmCTrip`),

with `c(a) = nodeDef212_cc a` (`c(0) = 0`).  These are the marked values of the chart objects
(`p1ce_ev`, `p1cet_T_ev`, `p1cec_ev`).

## What is formalized

* `P1cmDiag`: the small diagonal `p₀ = p₁ = p₂`; the orders `p1cptNP s` and `p1cptCP m` are
  injective and continuous (`p1cm_NP_injective`, `p1cm_continuous_NP`, `p1cm_CP_injective`,
  `p1cm_continuous_CP`).
* `p1cm_N_cfg`, `p1cm_T_cfg`, `p1cm_C_cfg`: on the domains of the inversions, the inverted
  parameters lie in the parameter domains and the configuration map gives back the configuration.
* `p1cm_cfQ_diag`, `p1cm_CQ_diag`, `p1cm_continuousAt_CQ_diag`: at the small diagonal the node
  value of the corner inversion is the common value, and it is continuous there.
* **`p1cm_diag_cases_at`**: the case split near the small diagonal of `p1cpt_diag_cases`, for
  every pair of anchors `s` at once: on `P1ccnPre s δ`, the `T` clause with anchors `s`, a corner
  clause with anchors `s`, or the small diagonal.
* `p1cm_N_nbhd`: at a configuration with exactly two equal values, a stratum `s`, an anchor `e_m`
  and a closed ball on which the `N_s` inversion applies, off the small diagonal.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The small diagonal and the orders of the values -/

/-- **The small diagonal** `p₀ = p₁ = p₂` of `(S²)³`. -/
def P1cmDiag (p : S2 × S2 × S2) : Prop := p.2.1 = p.1 ∧ p.2.2 = p.1

lemma p1cm_not_diag_of_conf {p : S2 × S2 × S2} (hp : p ∈ p1Conf3) : ¬ P1cmDiag p :=
  fun h => hp.1 h.1.symm

lemma p1cm_diag_eq {p : S2 × S2 × S2} (hp : P1cmDiag p) : p = (p.1, p.1, p.1) :=
  Prod.ext rfl (Prod.ext hp.1 hp.2)

/-- The three orders `p1cptNP s`. -/
lemma p1cm_NP_cases (s : Fin 3) :
    (∀ p : S2 × S2 × S2, p1cptNP s p = (p.2.2, p.1, p.2.1)) ∨
      (∀ p : S2 × S2 × S2, p1cptNP s p = (p.2.1, p.1, p.2.2)) ∨
      (∀ p : S2 × S2 × S2, p1cptNP s p = p) := by
  fin_cases s
  · exact Or.inl fun p => rfl
  · exact Or.inr (Or.inl fun p => rfl)
  · exact Or.inr (Or.inr fun p => rfl)

lemma p1cm_NP_injective (s : Fin 3) : Injective (p1cptNP s) := by
  rcases p1cm_NP_cases s with h | h | h <;> intro p p' e <;> rw [h, h] at e
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext e.2.1 (Prod.ext e.2.2 e.1)
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext e.2.1 (Prod.ext e.1 e.2.2)
  · exact e

lemma p1cm_continuous_NP (s : Fin 3) : Continuous (p1cptNP s) := by
  rcases p1cm_NP_cases s with h | h | h <;> rw [funext h]
  · exact (continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · exact continuous_id

/-- On the small diagonal the main value and the first ghost value of `p1cptNP s` agree. -/
lemma p1cm_NP_diag (s : Fin 3) {p : S2 × S2 × S2} (hp : P1cmDiag p) :
    (p1cptNP s p).1 = (p1cptNP s p).2.1 := by
  obtain ⟨h1, h2⟩ := hp
  rcases p1cm_NP_cases s with h | h | h <;> rw [h]
  · exact h2
  · exact h1
  · exact h1.symm

/-- The three orders `p1cptCP m`. -/
lemma p1cm_CP_cases (m : Fin 3) :
    (∀ p : S2 × S2 × S2, p1cptCP m p = (p.1, p.2.2, p.2.1)) ∨
      (∀ p : S2 × S2 × S2, p1cptCP m p = (p.2.1, p.1, p.2.2)) ∨
      (∀ p : S2 × S2 × S2, p1cptCP m p = (p.2.2, p.1, p.2.1)) := by
  fin_cases m
  · exact Or.inl fun p => rfl
  · exact Or.inr (Or.inl fun p => rfl)
  · exact Or.inr (Or.inr fun p => rfl)

lemma p1cm_CP_injective (m : Fin 3) : Injective (p1cptCP m) := by
  rcases p1cm_CP_cases m with h | h | h <;> intro p p' e <;> rw [h, h] at e <;>
    simp only [Prod.mk.injEq] at e
  · exact Prod.ext e.1 (Prod.ext e.2.2 e.2.1)
  · exact Prod.ext e.2.1 (Prod.ext e.1 e.2.2)
  · exact Prod.ext e.2.1 (Prod.ext e.2.2 e.1)

lemma p1cm_continuous_CP (m : Fin 3) : Continuous (p1cptCP m) := by
  rcases p1cm_CP_cases m with h | h | h <;> rw [funext h]
  · exact continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  · exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · exact (continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

lemma p1cm_CP_diag (m : Fin 3) (q : S2) : p1cptCP m (q, q, q) = (q, q, q) := by
  rcases p1cm_CP_cases m with h | h | h <;> rw [h]

/-! ## 2. The configuration maps -/

/-- **The configuration of `N_s` with anchor `e_m`** in the order `p1cptNP s`:
`(k, M_Q(χ⁻¹ c(a)), M_Q(χ⁻¹(-i c(a))))`, `Q = (k, e_m, q)`. -/
def p1cmNTrip (m : Fin 3) (z : S2 × S2 × ℂ) : S2 × S2 × S2 :=
  (z.1, p1cfMob (z.1, pt m, z.2.1) (nodeU_chart.symm (nodeDef212_cc z.2.2)),
    p1cfMob (z.1, pt m, z.2.1) (nodeU_chart.symm (-Complex.I * nodeDef212_cc z.2.2)))

/-- **The parameter domain of `N_s` with anchor `e_m`**: `(k, e_m, q) ∈ Conf₃`, `|a| < 1/2`. -/
def P1cmNDom (m : Fin 3) (z : S2 × S2 × ℂ) : Prop :=
  (z.1, pt m, z.2.1) ∈ p1Conf3 ∧ ‖z.2.2‖ < 1 / 2

/-- **The configuration of `T_λ` with anchors `(e_i, e_j)`**:
`(M_Q(χ⁻¹(c(a)/λ)), q, M_Q(χ⁻¹(c(a)/(λκ))))`, `Q = (e_i, e_j, q)`. -/
def p1cmTCfg (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ) : S2 × S2 × S2 :=
  (p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (nodeDef212_cc z.2.1 / l)), z.1,
    p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (nodeDef212_cc z.2.1 / (l * z.2.2))))

/-- **The parameter domain of `T_λ` with anchors `(e_i, e_j)`**: `(e_i, e_j, q) ∈ Conf₃`,
`|a| < 1/2`, `κ ∈ Λ_λ`. -/
def P1cmTDom (i j : Fin 3) (l : ℂ) (z : S2 × ℂ × ℂ) : Prop :=
  (pt i, pt j, z.1) ∈ p1Conf3 ∧ ‖z.2.1‖ < 1 / 2 ∧ P1TripLam l z.2.2

/-- **The configuration of a corner with anchors `(e_i, e_j)`** in the order `p1cptCP m`:
`(M_Q(χ⁻¹ c₁), M_Q(χ⁻¹(c₁c₂)), M_Q(χ⁻¹(-i c₁c₂)))`, `Q = (e_i, e_j, q)`. -/
def p1cmCTrip (i j : Fin 3) (z : S2 × ℂ × ℂ) : S2 × S2 × S2 :=
  (p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (nodeDef212_cc z.2.1)),
    p1cfMob (pt i, pt j, z.1) (nodeU_chart.symm (nodeDef212_cc z.2.1 * nodeDef212_cc z.2.2)),
    p1cfMob (pt i, pt j, z.1)
      (nodeU_chart.symm (-Complex.I * (nodeDef212_cc z.2.1 * nodeDef212_cc z.2.2))))

/-- **The parameter domain of a corner with anchors `(e_i, e_j)`**: `(e_i, e_j, q) ∈ Conf₃`,
`|a₁|, |a₂| < 1/2`. -/
def P1cmCDom (i j : Fin 3) (z : S2 × ℂ × ℂ) : Prop :=
  (pt i, pt j, z.1) ∈ p1Conf3 ∧ ‖z.2.1‖ < 1 / 2 ∧ ‖z.2.2‖ < 1 / 2

/-- At `a = 0` the configuration of `T_λ` is `(q, q, q)`. -/
lemma p1cm_TCfg_zero (i j : Fin 3) (l : ℂ) {q : S2} (hq : (pt i, pt j, q) ∈ p1Conf3) (κ : ℂ) :
    p1cmTCfg i j l (q, 0, κ) = (q, q, q) := by
  have h2 := (p1cpt_mob_pt _ hq).2.2
  simp only [p1cmTCfg, nodeDef212_cc_zero, zero_div, nodeSa_chi_symm_zero]
  rw [h2]

/-- At `a₁ = 0` the configuration of a corner is `(q, q, q)`. -/
lemma p1cm_CTrip_zero (i j : Fin 3) {q : S2} (hq : (pt i, pt j, q) ∈ p1Conf3) (a₂ : ℂ) :
    p1cmCTrip i j (q, 0, a₂) = (q, q, q) := by
  have h2 := (p1cpt_mob_pt _ hq).2.2
  simp only [p1cmCTrip, nodeDef212_cc_zero, zero_mul, mul_zero, nodeSa_chi_symm_zero]
  rw [h2]

/-- **Witness**: the parameter domains are nonempty: `(e₀, e₂, 0) ∈ P1cmNDom 1`,
`(e₂, 0, -1) ∈ P1cmTDom 0 1 1`, `(e₂, 0, 0) ∈ P1cmCDom 0 1`. -/
lemma p1cm_NDom_witness : P1cmNDom 1 ((pt 0 : S2), (pt 2 : S2), (0 : ℂ)) := by
  refine ⟨⟨fun e => absurd (pt_injective e) (by decide), fun e => absurd (pt_injective e)
    (by decide), fun e => absurd (pt_injective e) (by decide)⟩, ?_⟩
  rw [norm_zero]; norm_num

lemma p1cm_conf012 : ((pt 0 : S2), (pt 1 : S2), (pt 2 : S2)) ∈ p1Conf3 :=
  ⟨fun e => absurd (pt_injective e) (by decide), fun e => absurd (pt_injective e) (by decide),
    fun e => absurd (pt_injective e) (by decide)⟩

lemma p1cm_TDom_witness : P1cmTDom 0 1 1 ((pt 2 : S2), (0 : ℂ), (-1 : ℂ)) :=
  ⟨p1cm_conf012, by rw [norm_zero]; norm_num, p1tco_lam_one_neg_one⟩

lemma p1cm_CDom_witness : P1cmCDom 0 1 ((pt 2 : S2), (0 : ℂ), (0 : ℂ)) :=
  ⟨p1cm_conf012, by rw [norm_zero]; norm_num, by rw [norm_zero]; norm_num⟩

/-! ## 3. The inversions land in the parameter domains -/

/-- **`N_s`**: on `P1cptNGood e_m (p1cptNP s p)` the inverted parameters
`(p_k, q, a)` lie in the domain and give back `p1cptNP s p`. -/
theorem p1cm_N_cfg (m : Fin 3) {p : S2 × S2 × S2} (hp : P1cptNGood (pt m) p) :
    P1cmNDom m (p.1, p1cptNQ (pt m) p, p1cptNA (pt m) p) ∧
      p1cmNTrip m (p.1, p1cptNQ (pt m) p, p1cptNA (pt m) p) = p := by
  obtain ⟨ha, hQ, -, -, e1, e2, -, -⟩ := p1cpt_N_invert hp
  exact ⟨⟨hQ, ha⟩, Prod.ext rfl (Prod.ext e1 e2)⟩

/-- **`T_λ`**: on `P1cptTGood (e_i, e_j) λ`, `λ ≠ 0`, the inverted parameters `(p₁, a, κ)`
give back `p`, and `p` is off the small diagonal. -/
theorem p1cm_T_cfg {i j : Fin 3} {l : ℂ} (hl : l ≠ 0) {p : S2 × S2 × S2}
    (hp : P1cptTGood (pt i, pt j) l p) :
    p1cmTCfg i j l (p.2.1, p1cptTA (pt i, pt j) l p, p1cptTK (pt i, pt j) p) = p ∧
      ¬ P1cmDiag p := by
  obtain ⟨hA0, -, -, -, e0, -, e2, -⟩ := p1cpt_T_invert hl hp
  have hcc := nodeDef212_cc_of_ne hA0
  refine ⟨Prod.ext ?_ (Prod.ext rfl ?_), fun h => hp.2.1 h.1.symm⟩
  · change p1cfMob (pt i, pt j, p.2.1)
      (nodeU_chart.symm (nodeDef212_cc (p1cptTA (pt i, pt j) l p) / l)) = p.1
    rw [hcc]; exact e0
  · change p1cfMob (pt i, pt j, p.2.1) (nodeU_chart.symm
      (nodeDef212_cc (p1cptTA (pt i, pt j) l p) / (l * p1cptTK (pt i, pt j) p))) = p.2.2
    rw [hcc]; exact e2

/-- **Corners**: on `P1cptCGood (e_i, e_j) p'` the inverted parameters `(q, a₁, a₂)` lie in the
domain and give back `p'`. -/
theorem p1cm_C_cfg {i j : Fin 3} {p : S2 × S2 × S2} (hp : P1cptCGood (pt i, pt j) p) :
    P1cmCDom i j (p1cptCQ (pt i, pt j) p, (p1cptCA (pt i, pt j) p).1,
        (p1cptCA (pt i, pt j) p).2) ∧
      p1cmCTrip i j (p1cptCQ (pt i, pt j) p, (p1cptCA (pt i, pt j) p).1,
        (p1cptCA (pt i, pt j) p).2) = p := by
  obtain ⟨-, h1, h2, hQ, e0, e1, e2, -, -⟩ := p1cpt_C_invert hp
  exact ⟨⟨hQ, h1, h2⟩, Prod.ext e0 (Prod.ext e1 e2)⟩

/-- **A corner configuration is off the small diagonal**: on `P1cptCGood s p`, `p₀ ≠ p₁`. -/
theorem p1cm_C_not_diag {s : S2 × S2} {p : S2 × S2 × S2} (hp : P1cptCGood s p) : p.1 ≠ p.2.1 := by
  obtain ⟨hA0, h1, h2, hQ, e0, e1, -, -, -⟩ := p1cpt_C_invert hp
  intro e
  have hM := p1cpt_mob_injective hQ (e0.trans (e.trans e1.symm))
  have hc := congrArg nodeU_chart hM
  rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at hc
  have hc1 : nodeDef212_cc (p1cptCA s p).1 ≠ 0 := nodeDef212_cc_ne_zero hA0
  have hc2 : nodeDef212_cc (p1cptCA s p).2 = 1 := by
    have := hc.symm
    rw [mul_eq_left₀ hc1] at this
    exact this
  have := p1cpt_norm_cc_lt h2
  rw [hc2, norm_one] at this
  norm_num at this

/-! ## 4. The node value of the corner inversion at the small diagonal -/

/-- `Q(x, x₂) = x₂` for `x ∈ Conf₃`. -/
lemma p1cm_cfQ_diag {x : S2 × S2 × S2} (hx : x ∈ p1Conf3) : p1cfQ x x.2.2 = x.2.2 := by
  have hT : p1cfT x x.2.2 = pt 2 := (p1cfT_eq_pt2_iff hx).2 rfl
  have hC : p1cfC x x.2.2 = 0 := by
    rw [p1cfC, p1cfK, hT, p1cf_chi_pt2, p1cf_kInv_zero]
  rw [p1cfQ, hC]
  have hm : p1tco_m 0 = 0 := by simp [p1tco_m]
  rw [hm, nodeSa_chi_symm_zero, p1cfG_pt2 hx]

/-- The pair solver applies at `((e_i, e_j, q), q)` for `e_i, e_j, q` distinct. -/
lemma p1cm_cfGood_diag {s : S2 × S2} {q : S2} (hx : (s.1, s.2, q) ∈ p1Conf3) {ρ : ℝ}
    (hρ : 0 < ρ) : p1cfGood ρ (s.1, s.2, q) q := by
  have hT : p1cfT (s.1, s.2, q) q = pt 2 := (p1cfT_eq_pt2_iff hx).2 rfl
  refine ⟨hx, hx.2.2.symm, ?_⟩
  rw [p1cfK, hT, p1cf_chi_pt2, norm_zero]; exact hρ

/-- **At the small diagonal the node value of the corner inversion is the common value.** -/
lemma p1cm_CQ_diag {s : S2 × S2} {q : S2} (hx : (s.1, s.2, q) ∈ p1Conf3) :
    p1cptCQ s (q, q, q) = q :=
  p1cm_cfQ_diag (x := (s.1, s.2, q)) hx

/-- **The node value of the corner inversion is continuous at the small diagonal.** -/
lemma p1cm_continuousAt_CQ_diag {s : S2 × S2} {q : S2} (hx : (s.1, s.2, q) ∈ p1Conf3) :
    ContinuousAt (p1cptCQ s) (q, q, q) :=
  p1cpt_C_continuousAt_Q (p1cm_cfGood_diag hx (by norm_num))

/-! ## 5. The case split near the small diagonal, for given anchors -/

/-- **The case split near the small diagonal for every pair of anchors**
(`p1cm_diag_cases_at`; the uniform part of `p1cpt_diag_cases`): for `r_T, r_C, ρ₀ > 0` there are
`0 < ρ ≤ min(ρ₀, 1/2)` and `δ > 0` such that for all anchors `s` and every `p` with
`P1ccnPre s δ p`: `p` lies in `P1cptTGood s ρ⁻¹` with `|a| < r_T` and `κ` in the compact region
`P1cptKRegion ρ`, or in a corner domain with anchors `s` and `|a₁|, |a₂| < r_C`, or on the small
diagonal. -/
theorem p1cm_diag_cases_at {rT rC ρ₀ : ℝ} (hrT : 0 < rT) (hrC : 0 < rC) (hρ₀ : 0 < ρ₀) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ 1 / 2 ∧ ∃ δ > 0, ∀ (s : S2 × S2) (p : S2 × S2 × S2),
      P1ccnPre s δ p →
      (P1cptTGood s ((ρ : ℂ))⁻¹ p ∧ ‖p1cptTA s ((ρ : ℂ))⁻¹ p‖ < rT ∧
          P1cptKRegion ρ (p1cptTK s p)) ∨
        (∃ m : Fin 3, P1cptCCov s rC m p) ∨ P1cmDiag p := by
  obtain ⟨ρu, hρu, δc, hδc, H⟩ := p1ccn_corner_u hrC
  obtain ⟨ηT, hηT, hηTr0, hηTr⟩ := p1ccn_ccInv_small hrT
  set ρ := min (min (ρu / 2) (1 / 2)) ρ₀ with hρ_def
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by norm_num)) hρ₀
  have hρ1 : ρ ≤ ρu / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ ρ₀ := min_le_right _ _
  set δ := min δc (ρ * ηT)
  have hδ : 0 < δ := lt_min hδc (mul_pos hρ hηT)
  refine ⟨ρ, hρ, hρ3, hρ2, δ, hδ, fun s p hp => ?_⟩
  obtain ⟨H2, H0, H1⟩ := H _ p (p1ccn_pre_mono (min_le_left _ _) hp)
  set u₀ := p1cptTu s p p.1 with hu₀
  set u₂ := p1cptTu s p p.2.2 with hu₂
  have n0 := norm_nonneg u₀
  have n2 := norm_nonneg u₂
  by_cases h0 : u₀ = 0
  · by_cases h2 : u₂ = 0
    · have e0 := (p1ccn_u0_eq_zero_iff hp).1 h0
      have e2 := (p1ccn_u2_eq_zero_iff hp).1 h2
      exact Or.inr (Or.inr ⟨e0.symm, e2.trans e0.symm⟩)
    · refine Or.inr (Or.inl ⟨2, H2 h2 ?_⟩)
      rw [h0, norm_zero]; positivity
  · by_cases h2 : u₂ = 0
    · refine Or.inr (Or.inl ⟨0, H0 h0 ?_⟩)
      rw [h2, norm_zero]; positivity
    have hK : p1cptTK s p = u₀ / u₂ := rfl
    rcases p1cpt_kappa_cases ρ (u₀ / u₂) with hreg | hk | hk | hk
    · refine Or.inl ⟨⟨hp.1.1, fun e => h0 ((p1ccn_u0_eq_zero_iff hp).2 e),
        fun e => h2 ((p1ccn_u2_eq_zero_iff hp).2 e), hp.1.2, hp.2.1.2, ?_⟩, ?_, ?_⟩
      · change ‖((ρ : ℂ))⁻¹ * u₀‖ < nodeDef212_r0
        exact (p1cpt_diag_cases.p1ccn_lam_small hρ hp.2.2.1).trans_le hηTr0
      · exact hηTr _ (p1cpt_diag_cases.p1ccn_lam_small hρ hp.2.2.1)
      · rw [hK]; exact hreg
    · refine Or.inr (Or.inl ⟨2, H2 h2 ?_⟩)
      have := p1ccn_kappa_zero h2 hk
      nlinarith
    · refine Or.inr (Or.inl ⟨0, H0 h0 ?_⟩)
      have := p1ccn_kappa_inf h2 hρ hk
      nlinarith
    · refine Or.inr (Or.inl ⟨1, H1 h0 ?_⟩)
      have := p1ccn_kappa_one h2 hρ2 hk
      nlinarith

/-- `P1ccnPre s δ` is a neighbourhood of `(q, q, q)` when `s.1, s.2, q` are distinct. -/
lemma p1cm_pre_nhds {s : S2 × S2} {q : S2} (hx : (s.1, s.2, q) ∈ p1Conf3) {δ : ℝ} (hδ : 0 < δ) :
    {p : S2 × S2 × S2 | P1ccnPre s δ p} ∈ 𝓝 ((q, q, q) : S2 × S2 × S2) :=
  (p1ccn_pre_isOpen s δ).mem_nhds (p1ccn_pre_diag hδ hx)

/-! ## 6. Configurations with exactly two equal values -/

/-- **A stratum for two equal values**: if `p ∉ Conf₃` is off the small diagonal, there is `s`
with `p1cptNP s p = (k, q, q)`, `k ≠ q`. -/
lemma p1cm_exists_stratum {p : S2 × S2 × S2} (h1 : p ∉ p1Conf3) (h2 : ¬ P1cmDiag p) :
    ∃ s : Fin 3, (p1cptNP s p).2.2 = (p1cptNP s p).2.1 ∧
      (p1cptNP s p).1 ≠ (p1cptNP s p).2.1 := by
  have hc : ¬ (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) := h1
  unfold P1cmDiag at h2
  by_cases e12 : p.2.1 = p.2.2
  · refine ⟨2, e12.symm, fun e => h2 ⟨e.symm, ?_⟩⟩
    change p.1 = p.2.1 at e
    rw [← e12, e]
  by_cases e02 : p.1 = p.2.2
  · exact ⟨1, e02.symm, fun e => h2 ⟨e, e02.symm⟩⟩
  · refine ⟨0, ?_, fun e => e02 e.symm⟩
    by_contra e01
    exact hc ⟨fun e => e01 e.symm, e02, e12⟩

/-- **The `N_s` inversion near a configuration with exactly two equal values**: for such `b`
there are `s`, an anchor `e_m` and `ε > 0` such that on the closed ball `B̄(b, ε)` the
configuration `p1cptNP s p` lies in `P1cptNGood e_m` and `p` is off the small diagonal. -/
theorem p1cm_N_nbhd {b : S2 × S2 × S2} (h1 : b ∉ p1Conf3) (h2 : ¬ P1cmDiag b) :
    ∃ (s m : Fin 3) (ε : ℝ), 0 < ε ∧ ∀ p ∈ closedBall b ε,
      P1cptNGood (pt m) (p1cptNP s p) ∧ ¬ P1cmDiag p := by
  obtain ⟨s, hq, hk⟩ := p1cm_exists_stratum h1 h2
  set k := (p1cptNP s b).1
  set q := (p1cptNP s b).2.1
  obtain ⟨m, hm1, hm2⟩ := p1cpt_anchor_exists k q
  have hC : (k, pt m, q) ∈ p1Conf3 := ⟨Ne.symm hm1, hk, hm2⟩
  have hb : p1cptNP s b = (k, q, q) := Prod.ext rfl (Prod.ext rfl hq)
  have hG : P1cptNGood (pt m) (p1cptNP s b) := by
    rw [hb]; exact (p1cpt_N_centre hC).1
  set O : Set (S2 × S2 × S2) :=
    {p | P1cptNGood (pt m) (p1cptNP s p)} ∩ {p | (p1cptNP s p).1 ≠ (p1cptNP s p).2.1}
  have hO : IsOpen O :=
    ((p1cpt_N_isOpen (pt m)).preimage (p1cm_continuous_NP s)).inter
      (isOpen_ne_fun (continuous_fst.comp (p1cm_continuous_NP s))
        ((continuous_fst.comp continuous_snd).comp (p1cm_continuous_NP s)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO b ⟨hG, hk⟩
  refine ⟨s, m, ε / 2, half_pos hε, fun p hp => ?_⟩
  have hpO := hball (closedBall_subset_ball (half_lt_self hε) hp)
  exact ⟨hpO.1, fun hd => hpO.2 (p1cm_NP_diag s hd)⟩

/-- `N_s` at `a = 0` is off the small diagonal: `(k, M_Q(e₂), M_Q(e₂)) = (k, q, q)`, `k ≠ q`. -/
lemma p1cm_NTrip_zero (m : Fin 3) {k q : S2} (hq : (k, pt m, q) ∈ p1Conf3) :
    p1cmNTrip m (k, q, 0) = (k, q, q) := by
  have h2 := (p1cpt_mob_pt _ hq).2.2
  simp only [p1cmNTrip, nodeDef212_cc_zero, mul_zero, nodeSa_chi_symm_zero]
  rw [h2]

end GWMemoir
