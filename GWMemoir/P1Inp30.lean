import GWMemoir.P1Inp29

/-!
# The parameter `(κ'(z), w(z), a'(z))` of a configuration of `T_λ` on a chart at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`),
Lemmas 3.14–3.17, for Theorem 1.12 (three marked points, degree 1: compactness).

A parameter `z = (q, a, κ)` of `T_λ` with anchors `(e_i, e_j)` has the configuration
`p(z) = (M_Q(χ⁻¹ t₁), q, M_Q(χ⁻¹ t₃))`, `Q = (e_i, e_j, q)`, `t₁ = c(a)/λ`, `t₃ = c(a)/(λκ)`
(`GWMemoir.p1cmTCfg`).  A chart `T_j` at the centre `c` with the constant `λ_j` produces the
configurations `(M_G(χ⁻¹(c(a')/λ_j)), q, M_G(χ⁻¹(c(a')/(λ_j κ'))))`, `G = (c₀, c₁, q)`.  The map
`K = M_G⁻¹ ∘ M_Q` fixes `e₂`, so in the chart `χ` it is fractional linear:
`K(χ⁻¹ t) = χ⁻¹(μ t/(1 - s t))` with `s = σ(K⁻¹(-e₂))` (**`p1iny_frac`**, from the uniqueness of
Möbius maps through three points).  Hence `p(z)` is produced by the chart at
`a' = c⁻¹(λ_j μ t₁/(1 - s t₁))` (`GWMemoir.p1cptTA`) and `κ' = κ (1 - s t₃)/(1 - s t₁)`
(`p1inyK`), with `w = p1intHit c (c₀, q)`, and these depend continuously on `z` near every
`(q₀, 0, κ₀)` with `q₀` reached by the chart (**`continuousAt_p1inyPar`**,
**`p1iny_par_values`**).  At `a = 0`: `a' = 0` and `κ' = κ`.

## Main results

* `p1iny_holAut_eq`: two holomorphic automorphisms agreeing at three distinct points are equal;
* **`p1iny_frac`**: an automorphism fixing `e₂` is `t ↦ μ t/(1 - s t)` in `χ`;
* `p1inyS`, `p1inyK`, `p1inyPar`, `p1iny_par_zero`, **`continuousAt_p1inyPar`**;
* **`p1iny_par_values`**: near `(q₀, 0, κ₀)` the chart at the parameter produces `p(z)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Möbius maps fixing `e₂` in the chart `χ` -/

/-- **Two holomorphic automorphisms agreeing at three distinct points are equal.** -/
theorem p1iny_holAut_eq (Φ₁ Φ₂ : HolAutS2) (y : p1Conf3)
    (h : ∀ i, Φ₁.φ (p1Pt y i) = Φ₂.φ (p1Pt y i)) : Φ₁.φ = Φ₂.φ := by
  have hinj : Injective Φ₁.φ := fun a b e => by rw [← Φ₁.left a, e, Φ₁.left b]
  set p : p1Conf3 := ⟨(Φ₁.φ y.1.1, Φ₁.φ y.1.2.1, Φ₁.φ y.1.2.2),
    hinj.ne y.2.1, hinj.ne y.2.2.1, hinj.ne y.2.2.2⟩
  have hp : ∀ i, Φ₁.φ (p1Pt y i) = p1Pt p i := fun i => by fin_cases i <;> rfl
  rw [p1MobOf_unique y p Φ₁ hp, p1MobOf_unique y p Φ₂ fun i => (h i).symm.trans (hp i)]

/-- The scaling `t ↦ l t` fixes `-e₂`. -/
lemma p1iny_scale_neg {l : ℂ} (hl : l ≠ 0) : sdlJ_scale l hl (-pt 2) = -pt 2 := by
  change nodeSaMfd_mob 0 l 1 0 (nodeSaMfd_mob 0 1 1 0 (-pt 2)) = -pt 2
  rw [nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]
  exact nodeSaMfd_mob_pole nodeSa_pt2_ne_neg
    (by rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm]; simp)

/-- **A holomorphic automorphism fixing `e₂` is fractional linear in `χ`**: with
`s = σ(Φ⁻¹(-e₂))` there is `μ ≠ 0` with `Φ(χ⁻¹ t) = χ⁻¹(μ t/(1 - s t))` whenever `1 - s t ≠ 0`. -/
theorem p1iny_frac (Φ : HolAutS2) (h2 : Φ.φ (pt 2) = pt 2) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ t : ℂ, 1 - sig (Φ.ψ (-pt 2)) * t ≠ 0 →
      Φ.φ (nodeU_chart.symm t) = nodeU_chart.symm (μ * t / (1 - sig (Φ.ψ (-pt 2)) * t)) := by
  have hinj : Injective Φ.φ := fun a b e => by rw [← Φ.left a, e, Φ.left b]
  set P := Φ.ψ (-pt 2) with hP
  have hΦP : Φ.φ P = -pt 2 := Φ.right _
  have hP2 : P ≠ pt 2 := by
    intro e
    have h := hΦP
    rw [e, h2] at h
    exact nodeSa_pt2_ne_neg h
  by_cases hPn : P = -pt 2
  · have hΦn : Φ.φ (-pt 2) = -pt 2 := by
      have h := hΦP
      rw [hPn] at h
      exact h
    set m := nodeU_chart (Φ.φ (nodeU_chart.symm 1)) with hm
    have h1n : Φ.φ (nodeU_chart.symm 1) ≠ -pt 2 := fun e =>
      nodeSa_chi_symm_ne 1 (hinj (e.trans hΦn.symm))
    have h12 : Φ.φ (nodeU_chart.symm 1) ≠ pt 2 := fun e =>
      sdlJ_chi_symm_ne_pt2 one_ne_zero (hinj (e.trans h2.symm))
    have hm0 : m ≠ 0 := fun e => h12 ((nodeSa_chi_eq_zero_iff h1n).1 e)
    refine ⟨m, hm0, fun t _ => ?_⟩
    rw [hPn, nodeSa_sig_neg_pt2, zero_mul, sub_zero, div_one]
    have hS : Φ.φ = (p1propScAut m hm0).φ := by
      refine p1iny_holAut_eq Φ (p1propScAut m hm0)
        ⟨(nodeU_chart.symm 1, -pt 2, pt 2), nodeSa_chi_symm_ne 1,
          sdlJ_chi_symm_ne_pt2 one_ne_zero, nodeSa_pt2_ne_neg.symm⟩ ?_
      intro i
      fin_cases i
      · change Φ.φ (nodeU_chart.symm 1) = sdlJ_scale m hm0 (nodeU_chart.symm 1)
        rw [sdlJ_scale_chi, mul_one, hm, nodeSa_chi_symm_chi h1n]
      · change Φ.φ (-pt 2) = sdlJ_scale m hm0 (-pt 2)
        rw [hΦn, p1iny_scale_neg]
      · change Φ.φ (pt 2) = sdlJ_scale m hm0 (pt 2)
        rw [h2, ← nodeSa_chi_symm_zero, sdlJ_scale_chi, mul_zero]
    rw [hS]
    exact sdlJ_scale_chi hm0 t
  · have hPchi : nodeU_chart P ≠ 0 := fun e => hP2 ((nodeSa_chi_eq_zero_iff hPn).1 e)
    set s := sig P with hs
    have hsP : s = (nodeU_chart P)⁻¹ := nodeSa_sig_eq_inv hPn hP2
    have hs0 : s ≠ 0 := by rw [hsP]; exact inv_ne_zero hPchi
    set N := Φ.φ (-pt 2) with hN
    have hNn : N ≠ -pt 2 := fun e => hPn (hinj (hΦP.trans e.symm))
    have hN2 : N ≠ pt 2 := fun e => nodeSa_pt2_ne_neg.symm (hinj (e.trans h2.symm))
    set F := nodeU_chart N with hF
    have hF0 : F ≠ 0 := fun e => hN2 ((nodeSa_chi_eq_zero_iff hNn).1 e)
    set μ := -s * F with hμd
    have hμ : μ ≠ 0 := mul_ne_zero (neg_ne_zero.2 hs0) hF0
    have hr : -s ≠ 0 := neg_ne_zero.2 hs0
    have hd : μ * 1 - 0 * -s ≠ 0 := by rw [mul_one, zero_mul, sub_zero]; exact hμ
    have hpole : -(1 : ℂ) / -s = nodeU_chart P := by
      rw [neg_div_neg_eq, hsP, one_div, inv_inv]
    have hS : Φ.φ = (p1tsMobAut hr hd).φ := by
      refine p1iny_holAut_eq Φ (p1tsMobAut hr hd)
        ⟨(P, -pt 2, pt 2), hPn, hP2, nodeSa_pt2_ne_neg.symm⟩ ?_
      intro i
      fin_cases i
      · change Φ.φ P = nodeSaMfd_mob μ 0 (-s) 1 P
        rw [hΦP, nodeSaMfd_mob_pole hPn hpole.symm]
      · change Φ.φ (-pt 2) = nodeSaMfd_mob μ 0 (-s) 1 (-pt 2)
        rw [nodeSaMfd_mob_neg]
        have e : μ / -s = F := by rw [hμd]; field_simp
        rw [e, hF, nodeSa_chi_symm_chi hNn]
      · change Φ.φ (pt 2) = nodeSaMfd_mob μ 0 (-s) 1 (pt 2)
        rw [h2, nodeSaMfd_mob_of nodeSa_pt2_ne_neg
          (by rw [p1ce_chi_pt2, hpole]; exact hPchi.symm), p1ce_chi_pt2]
        simp only [nodeSaMfd_F, mul_zero, add_zero, zero_add, zero_div, nodeSa_chi_symm_zero]
    refine ⟨μ, hμ, fun t ht => ?_⟩
    rw [hS]
    change nodeSaMfd_mob μ 0 (-s) 1 (nodeU_chart.symm t) = _
    have hne : nodeU_chart (nodeU_chart.symm t) ≠ -1 / -s := by
      rw [nodeSa_chi_chi_symm]
      intro e
      apply ht
      rw [e, neg_div_neg_eq, mul_one_div_cancel hs0, sub_self]
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne t) hne, nodeSa_chi_chi_symm]
    congr 1
    simp only [nodeSaMfd_F]
    rw [add_zero, show -s * t + 1 = 1 - s * t by ring]

/-! ## 2. The parameter of a configuration -/

section Par

variable (c : p1Conf3) (lj : ℂ) (i j : Fin 3) (l : ℂ)

/-- The triple `G = (c₀, c₁, q)` of the chart at the centre `c`. -/
def p1inyGc (q : S2) : S2 × S2 × S2 := (p1Pt c 0, p1Pt c 1, q)

/-- **The pole parameter** `s(q) = σ(M_Q⁻¹ M_G(-e₂))`, `Q = (e_i, e_j, q)`, `G = (c₀, c₁, q)`. -/
def p1inyS (q : S2) : ℂ := sig (p1cfMobInv (pt i, pt j, q) (p1cfMob (p1inyGc c q) (-pt 2)))

/-- **The cross-ratio on the chart** `κ' = κ (1 - s t₃)/(1 - s t₁)`, `t₁ = c(a)/λ`,
`t₃ = c(a)/(λκ)`. -/
def p1inyK (z : S2 × ℂ × ℂ) : ℂ :=
  z.2.2 * (1 - p1inyS c i j z.1 * (nodeDef212_cc z.2.1 / (l * z.2.2))) /
    (1 - p1inyS c i j z.1 * (nodeDef212_cc z.2.1 / l))

/-- **The parameter `(κ'(z), w(z), a'(z))` of `z = (q, a, κ)`** on the chart at the centre `c`
with the constant `λ_j`. -/
def p1inyPar (z : S2 × ℂ × ℂ) : ℂ × (Fin 4 → ℝ) × ℂ :=
  (p1inyK c i j l z, p1intHit c (p1Pt c 0, z.1),
    p1cptTA (p1Pt c 0, p1Pt c 1) lj (p1cmTCfg i j l z))

variable {c lj i j l}

/-- The pairs `(c₀, q)` with `q` reached by the chart lie in the chart domains of `p1intHit c`. -/
theorem p1iny_hitDom_of_mem {C : NTChart sphTree2 ntCentre2} {r : ℝ} {q : S2}
    (h : q ∈ p1inuUT C c r) : P1inxHitDom c (p1Pt c 0, q) := by
  obtain ⟨-, -, e2⟩ := h
  have h2 : p1MobInv c q = p1intP2 (p1intHit c (p1Pt c 0, q)) :=
    (congrArg (p1MobInv c) e2).symm.trans (p1MobInv_p1Mob c _)
  have h0 : p1MobInv c (p1Pt c 0) = pt 0 := p1MobInv_eval c 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; exact mem_extChartAt_source (pt 0 : S2)
  · rw [p1int_chart_inv c 0]; rw [norm_zero]; exact p1intRho_pos
  · change p1MobInv c q ∈ (p1intφ 2).source
    rw [h2]; exact (p1intφ 2).map_target (s2_mem_target _ _)
  · change ‖p1intφ 2 (p1MobInv c q)‖ < p1intRho
    rw [h2, p1intP2, (p1intφ 2).right_inv (s2_mem_target _ _)]; exact norm_rho_sq_lt _

/-- On the chart domains, `M_c ∘ P'(w(q)) = M_{(c₀, c₁, q)}`. -/
lemma p1iny_intQ {q : S2} (hd : P1inxHitDom c (p1Pt c 0, q)) :
    (p1intQ c (p1inuPT (p1intHit c (p1Pt c 0, q)))).1 = p1inyGc c q := by
  change (p1Mob c (pt 0), p1Mob c (pt 1), p1Mob c (p1intP2 (p1intHit c (p1Pt c 0, q)))) = _
  rw [p1Mob_eval, p1Mob_eval, (p1inx_hit_spec hd).2]
  rfl

lemma p1iny_G_mem {q : S2} (hd : P1inxHitDom c (p1Pt c 0, q)) : p1inyGc c q ∈ p1Conf3 := by
  rw [← p1iny_intQ hd]; exact (p1intQ c _).2

lemma p1iny_G_two {q : S2} (hG : p1inyGc c q ∈ p1Conf3) : p1cfMob (p1inyGc c q) (pt 2) = q :=
  (p1cpt_mob_pt _ hG).2.2

lemma p1iny_Ginv_q {q : S2} (hG : p1inyGc c q ∈ p1Conf3) :
    p1cfMobInv (p1inyGc c q) q = pt 2 := by
  have h := p1cpt_mobInv_eq hG (pt 2)
  rwa [p1iny_G_two hG] at h

lemma p1iny_mob_intQ {q : S2} (hd : P1inxHitDom c (p1Pt c 0, q)) (y : S2) :
    p1Mob (p1intQ c (p1inuPT (p1intHit c (p1Pt c 0, q)))) y = p1cfMob (p1inyGc c q) y := by
  rw [p1cfMob_of (p1iny_G_mem hd)]
  congr 1
  exact Subtype.ext (p1iny_intQ hd)

/-- **At `a = 0` the parameter is `(κ, w(q), 0)`.** -/
theorem p1iny_par_zero {q : S2} (hQ : (pt i, pt j, q) ∈ p1Conf3)
    (hG : p1inyGc c q ∈ p1Conf3) (κ : ℂ) :
    p1inyPar c lj i j l (q, 0, κ) = (κ, p1intHit c (p1Pt c 0, q), 0) := by
  have hT := p1cm_TCfg_zero i j l hQ κ
  have hu : p1cfMobInv (p1inyGc c q) q = pt 2 := p1iny_Ginv_q hG
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change κ * (1 - _ * (nodeDef212_cc 0 / (l * κ))) / (1 - _ * (nodeDef212_cc 0 / l)) = κ
    rw [nodeDef212_cc_zero, zero_div, zero_div, mul_zero, sub_zero, mul_one, div_one]
  · change nodeDef212_ccInv (lj * nodeU_chart (p1cfMobInv (p1inyGc c _) _)) = 0
    rw [hT]
    change nodeDef212_ccInv (lj * nodeU_chart (p1cfMobInv (p1inyGc c q) q)) = 0
    rw [hu, p1ce_chi_pt2, mul_zero, nodeDef212_ccInv, if_pos rfl]

/-- `M_Q⁻¹ M_G(-e₂) ≠ e₂`. -/
lemma p1iny_pole_ne {q : S2} (hQ : (pt i, pt j, q) ∈ p1Conf3) (hG : p1inyGc c q ∈ p1Conf3) :
    p1cfMobInv (pt i, pt j, q) (p1cfMob (p1inyGc c q) (-pt 2)) ≠ pt 2 := by
  intro e
  have e' := congrArg (p1cfMob (pt i, pt j, q)) e
  rw [p1cpt_mob_eq hQ, (p1cpt_mob_pt _ hQ).2.2] at e'
  have e'' : p1cfMob (p1inyGc c q) (-pt 2) = p1cfMob (p1inyGc c q) (pt 2) := by
    rw [e', (p1cpt_mob_pt _ hG).2.2]; rfl
  rw [p1cfMob_of hG, p1cfMob_of hG] at e''
  exact nodeSa_pt2_ne_neg ((p1Mob_injective _ e'').symm)

/-- **`s(q)` is continuous** on the triples `(e_i, e_j, q)`, `(c₀, c₁, q)` in `Conf₃`. -/
theorem continuousAt_p1inyS {q₀ : S2} (hQ : (pt i, pt j, q₀) ∈ p1Conf3)
    (hG : p1inyGc c q₀ ∈ p1Conf3) : ContinuousAt (p1inyS c i j) q₀ := by
  have hGc : Continuous (p1inyGc c) := continuous_const.prodMk (continuous_const.prodMk
    continuous_id)
  have hQc : Continuous fun q : S2 => ((pt i : S2), (pt j : S2), q) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h1 : ContinuousAt (fun q => p1cfMob (p1inyGc c q) (-pt 2)) q₀ :=
    ContinuousAt.comp (g := fun x : (S2 × S2 × S2) × S2 => p1cfMob x.1 x.2)
      (f := fun q => (p1inyGc c q, -pt 2)) (p1cf_continuousAt_mob hG _)
      (hGc.prodMk continuous_const).continuousAt
  have h2 : ContinuousAt (fun q => p1cfMobInv (pt i, pt j, q) (p1cfMob (p1inyGc c q) (-pt 2)))
      q₀ :=
    ContinuousAt.comp (g := fun x : (S2 × S2 × S2) × S2 => p1cfMobInv x.1 x.2)
      (f := fun q => (((pt i : S2), (pt j : S2), q), p1cfMob (p1inyGc c q) (-pt 2)))
      (p1cf_continuousAt_mobInv hQ _) (hQc.continuousAt.prodMk h1)
  have hs : ContinuousAt sig
      (p1cfMobInv (pt i, pt j, q₀) (p1cfMob (p1inyGc c q₀) (-pt 2))) :=
    sig.continuousAt ((mem_sig_source_iff _).2 (p1iny_pole_ne hQ hG))
  exact ContinuousAt.comp (g := sig) hs h2

/-- **The parameter is continuous at `(q₀, 0, κ₀)`**, `q₀` reached by the chart,
`(e_i, e_j, q₀) ∈ Conf₃`, `λ κ₀ ≠ 0`; its value there is `(κ₀, w(q₀), 0)`. -/
theorem continuousAt_p1inyPar {C : NTChart sphTree2 ntCentre2} {r : ℝ} {q₀ : S2} {κ₀ : ℂ}
    (hj : q₀ ∈ p1inuUT C c r) (hQ : (pt i, pt j, q₀) ∈ p1Conf3) (hl : l ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    ContinuousAt (p1inyPar c lj i j l) (q₀, 0, κ₀) ∧
      p1inyPar c lj i j l (q₀, 0, κ₀) = (κ₀, p1intHit c (p1Pt c 0, q₀), 0) := by
  have hd := p1iny_hitDom_of_mem hj
  have hG := p1iny_G_mem hd
  refine ⟨?_, p1iny_par_zero hQ hG κ₀⟩
  have hS : ContinuousAt (fun z : S2 × ℂ × ℂ => p1inyS c i j z.1) (q₀, 0, κ₀) :=
    ContinuousAt.comp (g := p1inyS c i j) (f := Prod.fst) (continuousAt_p1inyS hQ hG)
      continuousAt_fst
  have hcc : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 :=
    nodeDef212_continuous_cc.comp (continuous_fst.comp continuous_snd)
  have hk : Continuous fun z : S2 × ℂ × ℂ => z.2.2 := continuous_snd.comp continuous_snd
  have hK : ContinuousAt (p1inyK c i j l) (q₀, 0, κ₀) := by
    have hlk : l * κ₀ ≠ 0 := mul_ne_zero hl hκ₀
    have h3 : ContinuousAt (fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 / (l * z.2.2))
        (q₀, 0, κ₀) := hcc.continuousAt.div (continuousAt_const.mul hk.continuousAt) hlk
    have h1 : ContinuousAt (fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 / l) (q₀, 0, κ₀) :=
      hcc.continuousAt.div continuousAt_const hl
    have hden : 1 - p1inyS c i j q₀ * (nodeDef212_cc 0 / l) ≠ 0 := by
      rw [nodeDef212_cc_zero, zero_div, mul_zero, sub_zero]; exact one_ne_zero
    exact (hk.continuousAt.mul (continuousAt_const.sub (hS.mul h3))).div
      (continuousAt_const.sub (hS.mul h1)) hden
  have hW : ContinuousAt (fun z : S2 × ℂ × ℂ => p1intHit c (p1Pt c 0, z.1)) (q₀, 0, κ₀) :=
    ContinuousAt.comp (g := p1intHit c) (f := fun z : S2 × ℂ × ℂ => (p1Pt c 0, z.1))
      (continuousAt_p1inxHit hd) (continuousAt_const.prodMk continuousAt_fst)
  have hA : ContinuousAt (fun z => p1cptTA (p1Pt c 0, p1Pt c 1) lj (p1cmTCfg i j l z))
      (q₀, 0, κ₀) := by
    have hT0 := p1cm_TCfg_zero i j l hQ κ₀
    have hTc : ContinuousAt (p1cmTCfg i j l) (q₀, 0, κ₀) :=
      p1ins_continuousAt_TCfg hQ (mul_ne_zero hl hκ₀)
    have hx : p1cptTx (p1Pt c 0, p1Pt c 1) (q₀, q₀, q₀) ∈ p1Conf3 := hG
    have hn : (q₀, q₀, q₀).1 ≠ p1cfMob (p1cptTx (p1Pt c 0, p1Pt c 1) (q₀, q₀, q₀)) (-pt 2) := by
      intro e
      have e2 : p1cfMob (p1inyGc c q₀) (pt 2) = q₀ := (p1cpt_mob_pt _ hG).2.2
      have e' : p1cfMob (p1inyGc c q₀) (-pt 2) = p1cfMob (p1inyGc c q₀) (pt 2) :=
        e.symm.trans e2.symm
      rw [p1cfMob_of hG, p1cfMob_of hG] at e'
      exact nodeSa_pt2_ne_neg ((p1Mob_injective _ e').symm)
    have hu : ContinuousAt (p1cptTc (p1Pt c 0, p1Pt c 1) lj) (q₀, q₀, q₀) :=
      continuousAt_const.mul (p1cpt_T_continuousAt_u hx continuous_fst hn)
    have hc0 : p1cptTc (p1Pt c 0, p1Pt c 1) lj (q₀, q₀, q₀) = 0 := by
      change lj * nodeU_chart (p1cfMobInv (p1inyGc c q₀) q₀) = 0
      rw [p1iny_Ginv_q hG, p1ce_chi_pt2, mul_zero]
    have hTA : ContinuousAt (p1cptTA (p1Pt c 0, p1Pt c 1) lj) (q₀, q₀, q₀) :=
      ContinuousAt.comp (g := nodeDef212_ccInv) (f := p1cptTc (p1Pt c 0, p1Pt c 1) lj)
        (by rw [hc0]; exact p1cpt_continuousAt_ccInv (by
          rw [norm_zero]; exact nodeDef212_r0_pos)) hu
    exact ContinuousAt.comp (g := p1cptTA (p1Pt c 0, p1Pt c 1) lj) (f := p1cmTCfg i j l)
      (by rw [hT0]; exact hTA) hTc
  exact hK.prodMk (hW.prodMk hA)

/-- **Near `(q₀, 0, κ₀)` the chart at the parameter produces the configuration**: for
`q₀` reached by the chart, `(e_i, e_j, q₀) ∈ Conf₃`, `λ, λ_j, κ₀ ≠ 0`, eventually `(c₀, q)` is in
the chart domains of `p1intHit c`, and for `a ≠ 0` with `|a| < 1/2` and `κ ≠ 0`: `a' ≠ 0`,
`M_G(χ⁻¹(c(a')/λ_j)) = p(z)₀` and `M_G(χ⁻¹(c(a')/(λ_j κ'))) = p(z)₂`, `G = (c₀, c₁, q)`. -/
theorem p1iny_par_values {C : NTChart sphTree2 ntCentre2} {r : ℝ} {q₀ : S2} {κ₀ : ℂ}
    (hj : q₀ ∈ p1inuUT C c r) (hQ : (pt i, pt j, q₀) ∈ p1Conf3) (hl : l ≠ 0) (hlj : lj ≠ 0)
    (hκ₀ : κ₀ ≠ 0) :
    ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), P1inxHitDom c (p1Pt c 0, z.1) ∧
      (pt i, pt j, z.1) ∈ p1Conf3 ∧
      (z.2.1 ≠ 0 → ‖z.2.1‖ < 1 / 2 → z.2.2 ≠ 0 → (p1inyPar c lj i j l z).2.2 ≠ 0 ∧
        p1cfMob (p1inyGc c z.1)
            (nodeU_chart.symm (nodeSa_c (p1inyPar c lj i j l z).2.2 / lj)) =
          (p1cmTCfg i j l z).1 ∧
        p1cfMob (p1inyGc c z.1) (nodeU_chart.symm (nodeSa_c (p1inyPar c lj i j l z).2.2 /
            (lj * (p1inyPar c lj i j l z).1))) = (p1cmTCfg i j l z).2.2) := by
  have hd := p1iny_hitDom_of_mem hj
  have hG := p1iny_G_mem hd
  have hS : ContinuousAt (fun z : S2 × ℂ × ℂ => p1inyS c i j z.1) (q₀, 0, κ₀) :=
    ContinuousAt.comp (g := p1inyS c i j) (f := Prod.fst) (continuousAt_p1inyS hQ hG)
      continuousAt_fst
  have hcc : Continuous fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 :=
    nodeDef212_continuous_cc.comp (continuous_fst.comp continuous_snd)
  have hk : Continuous fun z : S2 × ℂ × ℂ => z.2.2 := continuous_snd.comp continuous_snd
  have hlk : l * κ₀ ≠ 0 := mul_ne_zero hl hκ₀
  have h3 : ContinuousAt (fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 / (l * z.2.2))
      (q₀, 0, κ₀) := hcc.continuousAt.div (continuousAt_const.mul hk.continuousAt) hlk
  have h1 : ContinuousAt (fun z : S2 × ℂ × ℂ => nodeDef212_cc z.2.1 / l) (q₀, 0, κ₀) :=
    hcc.continuousAt.div continuousAt_const hl
  have hD1 : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀),
      1 - p1inyS c i j z.1 * (nodeDef212_cc z.2.1 / l) ≠ 0 :=
    (continuousAt_const.sub (hS.mul h1)).eventually_ne (by
      change 1 - p1inyS c i j q₀ * (nodeDef212_cc 0 / l) ≠ 0
      rw [nodeDef212_cc_zero, zero_div, mul_zero, sub_zero]; exact one_ne_zero)
  have hD3 : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀),
      1 - p1inyS c i j z.1 * (nodeDef212_cc z.2.1 / (l * z.2.2)) ≠ 0 :=
    (continuousAt_const.sub (hS.mul h3)).eventually_ne (by
      change 1 - p1inyS c i j q₀ * (nodeDef212_cc 0 / (l * κ₀)) ≠ 0
      rw [nodeDef212_cc_zero, zero_div, mul_zero, sub_zero]; exact one_ne_zero)
  have hQev : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), ((pt i : S2), (pt j : S2), z.1) ∈ p1Conf3 :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst)).continuousAt
      |>.preimage_mem_nhds (p1Conf3.isOpen.mem_nhds hQ)
  have hdev : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀), P1inxHitDom c (p1Pt c 0, z.1) :=
    (continuousAt_const.prodMk continuousAt_fst).eventually (p1inx_eventually_hitDom hd)
  -- the smallness of `λ_j χ(G⁻¹ p(z)₀)`
  have hcont := (continuousAt_p1inyPar (lj := lj) hj hQ hl hκ₀)
  have hTc : ContinuousAt (p1cmTCfg i j l) (q₀, 0, κ₀) := p1ins_continuousAt_TCfg hQ hlk
  have hT0 := p1cm_TCfg_zero i j l hQ κ₀
  have hx : p1cptTx (p1Pt c 0, p1Pt c 1) (q₀, q₀, q₀) ∈ p1Conf3 := hG
  have hn : (q₀, q₀, q₀).1 ≠ p1cfMob (p1cptTx (p1Pt c 0, p1Pt c 1) (q₀, q₀, q₀)) (-pt 2) := by
    intro e
    have e2 : p1cfMob (p1inyGc c q₀) (pt 2) = q₀ := (p1cpt_mob_pt _ hG).2.2
    have e' : p1cfMob (p1inyGc c q₀) (-pt 2) = p1cfMob (p1inyGc c q₀) (pt 2) :=
      e.symm.trans e2.symm
    rw [p1cfMob_of hG, p1cfMob_of hG] at e'
    exact nodeSa_pt2_ne_neg ((p1Mob_injective _ e').symm)
  have hu : ContinuousAt (p1cptTc (p1Pt c 0, p1Pt c 1) lj) (q₀, q₀, q₀) :=
    continuousAt_const.mul (p1cpt_T_continuousAt_u hx continuous_fst hn)
  have hc0 : p1cptTc (p1Pt c 0, p1Pt c 1) lj (q₀, q₀, q₀) = 0 := by
    change lj * nodeU_chart (p1cfMobInv (p1inyGc c q₀) q₀) = 0
    rw [p1iny_Ginv_q hG, p1ce_chi_pt2, mul_zero]
  have hsmall : ∀ᶠ z in 𝓝 (q₀, (0 : ℂ), κ₀),
      ‖p1cptTc (p1Pt c 0, p1Pt c 1) lj (p1cmTCfg i j l z)‖ < nodeDef212_r0 := by
    have hc : ContinuousAt (fun z => p1cptTc (p1Pt c 0, p1Pt c 1) lj (p1cmTCfg i j l z))
        (q₀, 0, κ₀) :=
      ContinuousAt.comp (g := p1cptTc (p1Pt c 0, p1Pt c 1) lj) (f := p1cmTCfg i j l)
        (by rw [hT0]; exact hu) hTc
    exact (continuous_norm.continuousAt.comp hc).eventually_lt continuousAt_const
      (by simp only [Function.comp_apply]; rw [hT0, hc0, norm_zero]; exact nodeDef212_r0_pos)
  filter_upwards [hD1, hD3, hQev, hdev, hsmall] with z hz1 hz3 hzQ hzd hzs
  refine ⟨hzd, hzQ, fun ha0 _ hκ0 => ?_⟩
  obtain ⟨q, a, κ⟩ := z
  simp only at hz1 hz3 hzQ hzd hzs ha0 hκ0 ⊢
  have hGq := p1iny_G_mem hzd
  -- the map `K = M_G⁻¹ ∘ M_Q`
  set Φ := p1MAutComp (p1MobAut ⟨_, hzQ⟩) (p1MobAut ⟨_, hGq⟩).symm with hΦ
  have hΦφ : ∀ y, Φ.φ y = p1cfMobInv (p1inyGc c q) (p1cfMob (pt i, pt j, q) y) := fun y => by
    rw [p1cfMobInv_of hGq, p1cfMob_of hzQ]; rfl
  have hΦψ : Φ.ψ (-pt 2) = p1cfMobInv (pt i, pt j, q) (p1cfMob (p1inyGc c q) (-pt 2)) := by
    rw [p1cfMobInv_of hzQ, p1cfMob_of hGq]; rfl
  have hΦ2 : Φ.φ (pt 2) = pt 2 := by
    rw [hΦφ, (p1cpt_mob_pt _ hzQ).2.2]
    have := p1cpt_mobInv_eq hGq (pt 2)
    rw [(p1cpt_mob_pt _ hGq).2.2] at this
    exact this
  obtain ⟨μ, hμ, hfr⟩ := p1iny_frac Φ hΦ2
  have hsΦ : sig (Φ.ψ (-pt 2)) = p1inyS c i j q := by rw [hΦψ]; rfl
  rw [hsΦ] at hfr
  set S := p1inyS c i j q with hSd
  set C := nodeDef212_cc a with hC
  have hC0 : C ≠ 0 := by rw [hC, nodeDef212_cc_of_ne ha0]; exact nodeSa_c_ne_zero a
  -- the value `u₁ = χ(G⁻¹ p(z)₀) = μ t₁/(1 - s t₁)`
  have hcfg1 : (p1cmTCfg i j l (q, a, κ)).1 = p1cfMob (pt i, pt j, q) (nodeU_chart.symm (C / l)) :=
    rfl
  have hcfg3 : (p1cmTCfg i j l (q, a, κ)).2.2 =
      p1cfMob (pt i, pt j, q) (nodeU_chart.symm (C / (l * κ))) := rfl
  have hK1 := hfr (C / l) hz1
  have hK3 := hfr (C / (l * κ)) hz3
  rw [hΦφ] at hK1 hK3
  have hu1 : p1cptTc (p1Pt c 0, p1Pt c 1) lj (p1cmTCfg i j l (q, a, κ)) =
      lj * (μ * (C / l) / (1 - S * (C / l))) := by
    change lj * nodeU_chart (p1cfMobInv (p1inyGc c q) (p1cmTCfg i j l (q, a, κ)).1) = _
    rw [hcfg1, hK1, nodeSa_chi_chi_symm]
  have hA : nodeDef212_cc (p1inyPar c lj i j l (q, a, κ)).2.2 =
      lj * (μ * (C / l) / (1 - S * (C / l))) := by
    change nodeDef212_cc (nodeDef212_ccInv _) = _
    rw [nodeDef212_cc_ccInv hzs, hu1]
  have hne : lj * (μ * (C / l) / (1 - S * (C / l))) ≠ 0 :=
    mul_ne_zero hlj (div_ne_zero (mul_ne_zero hμ (div_ne_zero hC0 hl)) hz1)
  have hA0 : (p1inyPar c lj i j l (q, a, κ)).2.2 ≠ 0 := by
    intro e; rw [e, nodeDef212_cc_zero] at hA; exact hne hA.symm
  have hcA : nodeSa_c (p1inyPar c lj i j l (q, a, κ)).2.2 =
      lj * (μ * (C / l) / (1 - S * (C / l))) := by
    rw [← nodeDef212_cc_of_ne hA0, hA]
  have hKd : (p1inyPar c lj i j l (q, a, κ)).1 =
      κ * (1 - S * (C / (l * κ))) / (1 - S * (C / l)) := rfl
  have hGmob : ∀ y, p1cfMob (p1inyGc c q) (p1cfMobInv (p1inyGc c q) y) = y :=
    fun y => p1cpt_mob_eq hGq y
  refine ⟨hA0, ?_, ?_⟩
  · rw [hcA, mul_div_cancel_left₀ _ hlj, ← hK1, hGmob]
    rfl
  · have e : lj * (μ * (C / l) / (1 - S * (C / l))) /
        (lj * (κ * (1 - S * (C / (l * κ))) / (1 - S * (C / l)))) =
        μ * (C / (l * κ)) / (1 - S * (C / (l * κ))) := by
      have e1 : l - C * S ≠ 0 := by
        intro h
        apply hz1
        rw [show S * (C / l) = C * S / l by ring, show C * S = l by linear_combination -h,
          div_self hl]
        try exact sub_self 1
      field_simp
    rw [hcA, hKd, e, ← hK3, hGmob]
    rfl

end Par

end GWMemoir
