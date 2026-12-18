import GWMemoir.P1CptCover
import GWMemoir.P1CptCornerAlg
import GWMemoir.P1CornerDom

/-!
# Holomorphic families toward compactness: the ends of `κ` reach the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
solution set is compact) and Proposition 3.12 (p. 69), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  For values
`p = (p₀, p₁, p₂)` near the small diagonal, the charts `T_λ` at `D₁₂₃` read `p` through the
Möbius map `G = M_{(s, s', p₁)}` with anchors `s, s'`: `p₀ = G(χ⁻¹ u₀)`, `p₁ = G(e₂)`,
`p₂ = G(χ⁻¹ u₂)`, `κ = u₀/u₂` (`p1cptTu`, `p1cptTK`).  The corner chart `τ_m` (the label `m` at
`z_k`, `p1cdTau m`) reads the values `p1cptCP m p = (p_m, p_{τ_m 0}, p_{τ_m 1})` through a Möbius
map with the same anchors (`p1cpt_C_invert`).

**The two readings in one frame.**  Both Möbius maps send `e₀, e₁` to the anchors, so the
corner quantities of `p1cptCP m p` are those of the points `χ⁻¹(z_k), χ⁻¹(z_i), χ⁻¹(z_j)` in the frame of `G`,
with `z ∈ {u₀, 0, u₂}` (`p1ccn_T_eq`: the pair solver's normalization is `M_{z_i}` there).  With
the rescaled formulas of `GWMemoir.P1CptCornerAlg` (`z = t v`), `p1ccn_C_good` gives the corner
inversion domain and the gluing parameters `(c⁻¹(t c̃₁), c⁻¹(w̃/c̃₁))` explicitly.

* `τ₂` (`κ → 0`): `p1cptCP 2 p = (p₂, p₀, p₁)`, `t = u₂`, `v = (1, κ, 0)`;
* `τ₀` (`κ → ∞`): `p1cptCP 0 p = (p₀, p₂, p₁)`, `t = u₀`, `v = (1, 1/κ, 0)`;
* `τ₁` (`κ → 1`): `p1cptCP 1 p = (p₁, p₀, p₂)`, `t = u₀`, `v = (0, 1, 1/κ)`.

## Main results

* **`p1ccn_corner_u`**: for `r > 0` there are `ρ, δ > 0` such that, when `|u₀|, |u₂| < δ`, the
  configuration `p1cptCP m p` lies in the corner domain `P1cptCGood s` with both gluing
  parameters of norm `< r` (`P1cptCCov s r m p`) for `m = 2` if `|u₀| ≤ ρ|u₂|`, `u₂ ≠ 0`; for
  `m = 0` if `|u₂| ≤ ρ|u₀|`, `u₀ ≠ 0`; for `m = 1` if `|u₀ - u₂| ≤ ρ|u₀|`, `u₀ ≠ 0`.
* **`p1ccn_pre_cover`**: for `δ > 0` there is `ε > 0` such that all `p` with pairwise distances
  `< ε` have `|u₀|, |u₂| < δ` for anchors `e_i, e_j`, `i ≠ j` (compactness of the diagonal).
* **`p1cpt_corner_cover`**: for `r > 0` there are `ρ, ε > 0` such that every `p` with
  `d(p₀, p₁), d(p₀, p₂) < ε` and `p₀, p₂ ≠ p₁` has anchors `e_i, e_j` with: `|κ| < ρ` gives
  `P1cptCCov (e_i, e_j) r 2 p`, `|κ| > ρ⁻¹` gives `… 0 p`, `|κ - 1| < ρ` gives `… 1 p`.
* **`p1cpt_diag_cases`**: near the small diagonal, `p` lies in a domain `P1cptTGood _ ρ⁻¹` with
  `|a| < r_T` and `κ` in the compact region `ρ ≤ |κ| ≤ ρ⁻¹`, `|κ - 1| ≥ ρ`
  (`⊆ Λ_{ρ⁻¹}`, `p1cpt_kappa_region_lam_inv`), or in a corner domain with `|a₁|, |a₂| < r_C`,
  or `p₀ = p₁ = p₂`.
* **`p1cpt_cover_all`**: every `p ∈ (S²)³` lies in the smooth region (all distances `≥ ε`), in a
  domain `P1cptNGood` with `|a| < r_N`, in a domain `P1cptTGood _ ρ⁻¹` with `|a| < r_T` and `κ`
  in the compact region, in a corner domain with `|a₁|, |a₂| < r_C`, or on the small diagonal;
  the radii `r_N, r_T, r_C` and a bound `ρ₀` for `ρ` are parameters, `ε` and `ρ` are produced.

On the small diagonal `p₀ = p₁ = p₂` none of the inversions applies: the values do not determine
the gluing parameters and `κ` there (`a = 0` on `T_λ`, `a₁ = 0` on the corner charts).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Topology Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphic automorphisms agreeing at three points -/

/-- **Two holomorphic automorphisms of `S²` agreeing at three distinct points are equal.** -/
theorem p1ccn_aut_ext (Φ Ψ : HolAutS2) (m : p1Conf3)
    (h : ∀ i, Φ.φ (p1Pt m i) = Ψ.φ (p1Pt m i)) : Φ.φ = Ψ.φ := by
  have hinj : Injective Φ.φ := Function.LeftInverse.injective Φ.left
  obtain ⟨m1, m2, m3⟩ := m.2
  have hn : (Φ.φ m.1.1, Φ.φ m.1.2.1, Φ.φ m.1.2.2) ∈ p1Conf3 :=
    ⟨fun e => m1 (hinj e), fun e => m2 (hinj e), fun e => m3 (hinj e)⟩
  set n : p1Conf3 := ⟨_, hn⟩
  have hΦ : (p1MAutComp (p1MobAut m) Φ).φ = p1Mob n := p1Mob_unique n _ fun i => by
    change Φ.φ (p1Mob m (pt i)) = p1Pt n i
    rw [p1Mob_eval]
    fin_cases i <;> rfl
  have hΨ : (p1MAutComp (p1MobAut m) Ψ).φ = p1Mob n := p1Mob_unique n _ fun i => by
    change Ψ.φ (p1Mob m (pt i)) = p1Pt n i
    rw [p1Mob_eval, ← h i]
    fin_cases i <;> rfl
  funext y
  have e1 := congrFun hΦ (p1MobInv m y)
  have e2 := congrFun hΨ (p1MobInv m y)
  change Φ.φ (p1Mob m (p1MobInv m y)) = _ at e1
  change Ψ.φ (p1Mob m (p1MobInv m y)) = _ at e2
  rw [p1Mob_p1MobInv] at e1 e2
  rw [e1, e2]

/-! ## 2. The pair solver in the frame of a Möbius map with the given anchors -/

lemma p1ccn_chi_symm_ne_pt0 {z : ℂ} (hz : z ≠ 1) : nodeU_chart.symm z ≠ pt 0 := fun h =>
  hz (by rw [← nodeSa_chi_chi_symm z, h, nodeU_chart_pt0])

lemma p1ccn_chi_symm_ne_pt1 {z : ℂ} (hz : z ≠ Complex.I) : nodeU_chart.symm z ≠ pt 1 := fun h =>
  hz (by rw [← nodeSa_chi_chi_symm z, h, nodeU_chart_pt1])

/-- The values `(G(χ⁻¹(t v_k)), G(χ⁻¹(t v_i)), G(χ⁻¹(t v_j)))`, `G = M_x`. -/
def p1ccnP (x : S2 × S2 × S2) (t : ℂ) (v : ℂ × ℂ × ℂ) : S2 × S2 × S2 :=
  (p1cfMob x (nodeU_chart.symm (t * v.1)), p1cfMob x (nodeU_chart.symm (t * v.2.1)),
    p1cfMob x (nodeU_chart.symm (t * v.2.2)))

section Frame

variable {x : S2 × S2 × S2} (hx : x ∈ p1Conf3)
include hx

/-- The pair solver's data `(x₀, x₁, G(χ⁻¹ z_i))` is a triple of distinct points. -/
lemma p1ccn_conf {zi : ℂ} (h1 : zi ≠ 1) (hI : zi ≠ Complex.I) :
    (x.1, x.2.1, p1cfMob x (nodeU_chart.symm zi)) ∈ p1Conf3 := by
  have hinj := p1cpt_mob_injective hx
  obtain ⟨e0, e1, -⟩ := p1cpt_mob_pt x hx
  obtain ⟨n01, -, -⟩ := hx
  refine ⟨n01, fun e => ?_, fun e => ?_⟩
  · rw [← e0] at e; exact p1ccn_chi_symm_ne_pt0 h1 (hinj e).symm
  · rw [← e1] at e; exact p1ccn_chi_symm_ne_pt1 hI (hinj e).symm

/-- **The normalization of the pair solver in the frame of `G = M_x`**: for
`x' = (x₀, x₁, G(χ⁻¹ z_i))`, `Ĝ⁻¹ ∘ G = M_{z_i}` (`nodeSa_mob`), where `Ĝ = p1cfG x'`. -/
theorem p1ccn_T_eq {zi : ℂ} (h1 : zi ≠ 1) (hI : zi ≠ Complex.I) (y : S2) :
    p1cfT (x.1, x.2.1, p1cfMob x (nodeU_chart.symm zi)) (p1cfMob x y) = nodeSa_mob zi y := by
  have hx' := p1ccn_conf hx h1 hI
  set x' : S2 × S2 × S2 := (x.1, x.2.1, p1cfMob x (nodeU_chart.symm zi))
  set Φ := p1MAutComp (p1MobAut ⟨x, hx⟩) (p1MAutComp (p1MobAut ⟨x', hx'⟩).symm (p1MobAut p1cfZ))
  have hm : ((pt 0, pt 1, nodeU_chart.symm zi) : S2 × S2 × S2) ∈ p1Conf3 :=
    ⟨p1cf_pt0_ne_pt1, (p1ccn_chi_symm_ne_pt0 h1).symm, (p1ccn_chi_symm_ne_pt1 hI).symm⟩
  have hΦ : ∀ y, Φ.φ y = p1Mob p1cfZ (p1MobInv ⟨x', hx'⟩ (p1Mob ⟨x, hx⟩ y)) := fun _ => rfl
  have v0 : p1Mob ⟨x, hx⟩ (pt 0) = p1Pt ⟨x', hx'⟩ 0 := (p1Mob_eval _ 0).trans rfl
  have v1 : p1Mob ⟨x, hx⟩ (pt 1) = p1Pt ⟨x', hx'⟩ 1 := (p1Mob_eval _ 1).trans rfl
  have v2 : p1Mob ⟨x, hx⟩ (nodeU_chart.symm zi) = p1Pt ⟨x', hx'⟩ 2 :=
    (p1cfMob_of hx _).symm
  have key := p1ccn_aut_ext Φ (p1cfMcAut h1 hI) ⟨_, hm⟩ fun i => by
    fin_cases i
    · change Φ.φ (pt 0) = (p1cfMcAut h1 hI).φ (pt 0)
      rw [hΦ, v0, p1MobInv_eval, p1Mob_eval, p1cfMcAut_φ, p1cf_mob_pt0 h1]; rfl
    · change Φ.φ (pt 1) = (p1cfMcAut h1 hI).φ (pt 1)
      rw [hΦ, v1, p1MobInv_eval, p1Mob_eval, p1cfMcAut_φ, nodeSa_mob_pt1]; rfl
    · change Φ.φ (nodeU_chart.symm zi) = (p1cfMcAut h1 hI).φ (nodeU_chart.symm zi)
      rw [hΦ, v2, p1MobInv_eval, p1Mob_eval, p1cfMcAut_φ, p1cf_mob_c h1 hI]; rfl
  have := congrFun key y
  rw [hΦ, p1cfMcAut_φ] at this
  rw [p1cfT, p1cfMobInv_of hx', p1cfMob_of hx]
  exact this

/-- `Ĝ⁻¹(G(χ⁻¹ z)) = χ⁻¹(M_{z_i}(z))` for `z ≠ i`. -/
lemma p1ccn_T_chi {zi : ℂ} (h1 : zi ≠ 1) (hI : zi ≠ Complex.I) {z : ℂ} (hz : z ≠ Complex.I) :
    p1cfT (x.1, x.2.1, p1cfMob x (nodeU_chart.symm zi)) (p1cfMob x (nodeU_chart.symm z)) =
      nodeU_chart.symm (nodeSa_M zi z) := by
  rw [p1ccn_T_eq hx h1 hI, nodeSa_mob_of (nodeSa_chi_symm_ne z) (p1ccn_chi_symm_ne_pt1 hz),
    nodeSa_chi_chi_symm]

/-- **The corner inversion in the frame of `G = M_x`** (`p1ccn_C_good`): for `t ≠ 0` and
`P1ccnOK η t v`, `η ≤ r₀`, the values `p1ccnP x t v` lie in the corner domain
`P1cptCGood (x₀, x₁)`, with gluing parameters `(c⁻¹(t c̃₁), c⁻¹(w̃/c̃₁))`. -/
theorem p1ccn_C_good {η : ℝ} (hη : η ≤ nodeDef212_r0) {t : ℂ} (ht : t ≠ 0)
    {v : ℂ × ℂ × ℂ} (h : P1ccnOK η t v) :
    P1cptCGood (x.1, x.2.1) (p1ccnP x t v) ∧
      p1cptCA (x.1, x.2.1) (p1ccnP x t v) =
        (nodeDef212_ccInv (t * p1ccnC t v), nodeDef212_ccInv (p1ccnW t v / p1ccnC t v)) := by
  have hx' := p1ccn_conf hx h.i1 h.iI
  set P := p1ccnP x t v with hP
  set x' : S2 × S2 × S2 := (x.1, x.2.1, p1cfMob x (nodeU_chart.symm (t * v.2.1)))
  have hxe : p1cptCx (x.1, x.2.1) P = x' := rfl
  have hinj := p1cpt_mob_injective hx
  obtain ⟨-, e1, -⟩ := p1cpt_mob_pt x hx
  have hK : p1cfK x' P.2.2 = t * p1ccnK t v := by
    change nodeU_chart (p1cfT x' (p1cfMob x (nodeU_chart.symm (t * v.2.2)))) = _
    rw [p1ccn_T_chi hx h.i1 h.iI h.jI, nodeSa_chi_chi_symm, p1ccn_M_K]
  have hy : P.2.2 ≠ x'.2.1 := by
    change p1cfMob x (nodeU_chart.symm (t * v.2.2)) ≠ x.2.1
    rw [← e1]; exact fun e => p1ccn_chi_symm_ne_pt1 h.jI (hinj e)
  have hgood : p1cfGood (1 / 4) x' P.2.2 := ⟨hx', hy, by rw [hK]; exact h.K⟩
  have hC : p1cfC x' P.2.2 = t * p1ccnW t v := by
    change p1cfKInv (p1cfK x' P.2.2) = _
    rw [hK, p1ccn_kInv]
  set w := t * p1ccnW t v with hw_def
  have hw : ‖w‖ < 1 / 4 := by
    rw [← hC]
    change ‖p1cfKInv (p1cfK x' P.2.2)‖ < 1 / 4
    rw [hK]
    exact (p1cf_norm_kInv_le (by linarith [h.K])).trans_lt h.K
  obtain ⟨hw1, hwI, -⟩ := p1cf_ne_of_norm (c := w) (by linarith)
  set GA := p1cfGA hx' hw1 hwI
  have hφ := p1cfGA_φ hx' hw1 hwI
  obtain ⟨-, hQ, -, -, -⟩ := p1cf_pair_spec le_rfl hgood
  have g0 : GA.φ (pt 0) = x'.1 := by rw [hφ, p1cf_mob_pt0 hw1, p1cfG_pt0 hx']
  have g1 : GA.φ (pt 1) = x'.2.1 := by rw [hφ, nodeSa_mob_pt1, p1cfG_neg hx']
  have g2 : GA.φ (pt 2) = p1cfQ x' P.2.2 := by
    rw [hφ, p1cf_mob_pt2 hw1]; unfold p1cfQ; rw [hC]
  have hG : GA.φ = p1Mob ⟨_, hQ⟩ := p1Mob_unique ⟨_, hQ⟩ GA fun i => by
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  have hm : p1cptCm (x.1, x.2.1) P ∈ p1Conf3 := hQ
  have hM : ∀ y, p1cfMob (p1cptCm (x.1, x.2.1) P) y = GA.φ y := fun y => by
    rw [p1cfMob_of hm, hG]; rfl
  have hGinj : Injective GA.φ := Function.LeftInverse.injective GA.left
  set c₁ := t * p1ccnC t v with hc₁
  have hL : p1cfT x' P.1 = nodeU_chart.symm (t * p1ccnL t v) := by
    change p1cfT x' (p1cfMob x (nodeU_chart.symm (t * v.1))) = _
    rw [p1ccn_T_chi hx h.i1 h.iI h.kI, p1ccn_M_L]
  have hMinf : t * p1ccnL t v ≠ nodeSa_Minf w := by
    intro e
    apply h.den
    have h1w : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
    rw [e, nodeSa_Minf, div_mul_cancel₀ _ h1w, sub_self]
  have hc1M : nodeSa_M w c₁ = t * p1ccnL t v := by
    rw [hc₁, ← p1ccn_Minv]; exact nodeSa_M_Minv hw1 hwI hMinf
  have hc1I : c₁ ≠ Complex.I := by
    rw [hc₁, ← p1ccn_Minv]; exact nodeSa_Minv_ne_I hw1 hwI _
  have hGc1 : GA.φ (nodeU_chart.symm c₁) = P.1 := by
    rw [hφ, nodeSa_mob_of (nodeSa_chi_symm_ne _) (p1ccn_chi_symm_ne_pt1 hc1I),
      nodeSa_chi_chi_symm, hc1M, ← hL, p1cfG_T hx']
  have hC1 : p1cptC1 (x.1, x.2.1) P = c₁ :=
    p1cpt_chi_of_mob hm (by rw [hM]; exact hGc1)
  have hCw : p1cptCw (x.1, x.2.1) P = w := hC
  have hc10 : c₁ ≠ 0 := mul_ne_zero ht h.C0
  have hdiv : w / c₁ = p1ccnW t v / p1ccnC t v := mul_div_mul_left _ _ ht
  refine ⟨⟨hgood, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change P.1 ≠ p1cfQ x' P.2.2
    rw [← hGc1, ← g2]
    exact fun e => sdlJ_chi_symm_ne_pt2 hc10 (hGinj e)
  · rw [hM, ← hGc1]
    exact fun e => nodeSa_chi_symm_ne c₁ (hGinj e)
  · rw [hC1]; exact h.C.trans_le hη
  · rw [hC1, hCw, hdiv]; exact h.WC.trans_le hη
  · change (nodeDef212_ccInv (p1cptC1 (x.1, x.2.1) P),
      nodeDef212_ccInv (p1cptCw (x.1, x.2.1) P / p1cptC1 (x.1, x.2.1) P)) = _
    rw [hC1, hCw, hdiv]

end Frame

/-! ## 3. The values near the small diagonal in the frame of `T_λ` -/

/-- The open set where the frame of `T_λ` applies to `p₀, p₂`, with `|u₀|, |u₂| < δ`. -/
def P1ccnPre (s : S2 × S2) (δ : ℝ) (p : S2 × S2 × S2) : Prop :=
  (p1cptTx s p ∈ p1Conf3 ∧ p.1 ≠ p1cfMob (p1cptTx s p) (-pt 2)) ∧
    (p1cptTx s p ∈ p1Conf3 ∧ p.2.2 ≠ p1cfMob (p1cptTx s p) (-pt 2)) ∧
    ‖p1cptTu s p p.1‖ < δ ∧ ‖p1cptTu s p p.2.2‖ < δ

lemma p1ccn_pre_mono {s : S2 × S2} {δ δ' : ℝ} (h : δ ≤ δ') {p : S2 × S2 × S2}
    (hp : P1ccnPre s δ p) : P1ccnPre s δ' p :=
  ⟨hp.1, hp.2.1, hp.2.2.1.trans_le h, hp.2.2.2.trans_le h⟩

lemma p1ccn_pre_isOpen (s : S2 × S2) (δ : ℝ) : IsOpen {p : S2 × S2 × S2 | P1ccnPre s δ p} := by
  have hA := (p1cpt_isOpen_ne_neg s continuous_fst).inter
    (p1cpt_isOpen_ne_neg s (continuous_snd.comp continuous_snd))
  have hcont : ContinuousOn (fun p : S2 × S2 × S2 => (p1cptTu s p p.1, p1cptTu s p p.2.2))
      ({p : S2 × S2 × S2 | p1cptTx s p ∈ p1Conf3 ∧ p.1 ≠ p1cfMob (p1cptTx s p) (-pt 2)} ∩
        {p | p1cptTx s p ∈ p1Conf3 ∧ p.2.2 ≠ p1cfMob (p1cptTx s p) (-pt 2)}) := fun p hp =>
    ((p1cpt_T_continuousAt_u hp.1.1 continuous_fst hp.1.2).prodMk
      (p1cpt_T_continuousAt_u hp.2.1 (continuous_snd.comp continuous_snd)
        hp.2.2)).continuousWithinAt
  have hB : IsOpen {w : ℂ × ℂ | ‖w.1‖ < δ ∧ ‖w.2‖ < δ} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hC := hcont.isOpen_inter_preimage hA hB
  convert hC using 1
  exact Set.ext fun p => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

/-- On the diagonal, with anchors off the common value, `u₀ = u₂ = 0`. -/
lemma p1ccn_pre_diag {s : S2 × S2} {δ : ℝ} (hδ : 0 < δ) {q : S2}
    (hx : (s.1, s.2, q) ∈ p1Conf3) : P1ccnPre s δ (q, q, q) := by
  have hx' : p1cptTx s (q, q, q) ∈ p1Conf3 := hx
  have h2 := (p1cpt_mob_pt _ hx').2.2
  have hn : q ≠ p1cfMob (p1cptTx s (q, q, q)) (-pt 2) := by
    intro e
    exact pt_ne_neg 2 (p1cpt_mob_injective hx' (h2.trans e))
  have hu : p1cptTu s (q, q, q) q = 0 := by
    have : p1cfMobInv (p1cptTx s (q, q, q)) q = pt 2 := by
      rw [← p1cpt_mobInv_eq hx' (pt 2), h2]; rfl
    rw [p1cptTu, this, p1cf_chi_pt2]
  refine ⟨⟨hx', hn⟩, ⟨hx', hn⟩, ?_, ?_⟩
  · change ‖p1cptTu s (q, q, q) q‖ < δ
    rw [hu, norm_zero]; exact hδ
  · change ‖p1cptTu s (q, q, q) q‖ < δ
    rw [hu, norm_zero]; exact hδ

/-- **`p1ccn_pre_cover`**: for `δ > 0` there is `ε > 0` such that every `p` with
`d(p₀, p₁), d(p₀, p₂) < ε` satisfies `P1ccnPre (e_i, e_j) δ` for anchors `i ≠ j`. -/
theorem p1ccn_pre_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ p : S2 × S2 × S2, dist p.1 p.2.1 < ε → dist p.1 p.2.2 < ε →
      ∃ i j : Fin 3, i ≠ j ∧ P1ccnPre (pt i, pt j) δ p := by
  set K : Set (S2 × S2 × S2) := {p | p.2.1 = p.1 ∧ p.2.2 = p.1}
  have hKc : IsClosed K :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_fst).inter
      (isClosed_eq (continuous_snd.comp continuous_snd) continuous_fst)
  set W : Set (S2 × S2 × S2) :=
    ⋃ ij : {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}, {p | P1ccnPre (pt ij.1.1, pt ij.1.2) δ p}
  have hWo : IsOpen W := isOpen_iUnion fun ij => p1ccn_pre_isOpen _ δ
  have hKW : K ⊆ W := by
    intro p ⟨h1, h2⟩
    have hp : p = (p.1, p.1, p.1) := Prod.ext rfl (Prod.ext h1 h2)
    rw [hp]
    obtain ⟨i, j, hij, hi, hj⟩ := p1cpt_anchor2_exists p.1
    have hx : ((pt i, pt j).1, (pt i, pt j).2, p.1) ∈ p1Conf3 :=
      ⟨fun e => hij (pt_injective e), hi, hj⟩
    exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, p1ccn_pre_diag hδ hx⟩
  obtain ⟨ε, hε, hth⟩ := hKc.isCompact.exists_thickening_subset_open hWo hKW
  refine ⟨ε, hε, fun p h1 h2 => ?_⟩
  have hpK : ((p.1, p.1, p.1) : S2 × S2 × S2) ∈ K := ⟨rfl, rfl⟩
  have hd : dist p (p.1, p.1, p.1) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_comm p.2.1, dist_comm p.2.2]
    simp only [max_lt_iff]
    exact ⟨hε, h1, h2⟩
  obtain ⟨⟨⟨i, j⟩, hij⟩, hp⟩ := mem_iUnion.1 (hth (Metric.mem_thickening_iff.2 ⟨_, hpK, hd⟩))
  exact ⟨i, j, hij, hp⟩

section Vals

variable {s : S2 × S2} {δ : ℝ} {p : S2 × S2 × S2} (hp : P1ccnPre s δ p)
include hp

/-- `p₀ = G(χ⁻¹ u₀)`. -/
lemma p1ccn_val0 : p1cfMob (p1cptTx s p) (nodeU_chart.symm (p1cptTu s p p.1)) = p.1 :=
  p1cpt_mob_chi hp.1.1 hp.1.2

/-- `p₂ = G(χ⁻¹ u₂)`. -/
lemma p1ccn_val2 : p1cfMob (p1cptTx s p) (nodeU_chart.symm (p1cptTu s p p.2.2)) = p.2.2 :=
  p1cpt_mob_chi hp.1.1 hp.2.1.2

/-- `p₁ = G(χ⁻¹ 0)`. -/
lemma p1ccn_val1 : p1cfMob (p1cptTx s p) (nodeU_chart.symm 0) = p.2.1 := by
  rw [nodeSa_chi_symm_zero]; exact (p1cpt_mob_pt _ hp.1.1).2.2

/-- `u₀ = 0` iff `p₀ = p₁`. -/
lemma p1ccn_u0_eq_zero_iff : p1cptTu s p p.1 = 0 ↔ p.1 = p.2.1 := by
  constructor
  · intro h; rw [← p1ccn_val0 hp, h, p1ccn_val1 hp]
  · intro h
    exact p1cpt_chi_of_mob hp.1.1 ((p1ccn_val1 hp).trans h.symm)

/-- `u₂ = 0` iff `p₂ = p₁`. -/
lemma p1ccn_u2_eq_zero_iff : p1cptTu s p p.2.2 = 0 ↔ p.2.2 = p.2.1 := by
  constructor
  · intro h; rw [← p1ccn_val2 hp, h, p1ccn_val1 hp]
  · intro h
    exact p1cpt_chi_of_mob hp.1.1 ((p1ccn_val1 hp).trans h.symm)

end Vals

/-! ## 4. The corner configurations and the corner cover -/

/-- **The values at the corner `τ_m`**: `(p_m, p_{τ_m 0}, p_{τ_m 1})`, the values at
`z_k, z_i, z_j` (`p1cdLab (p1cdTau m)`). -/
def p1cptCP (m : Fin 3) (p : S2 × S2 × S2) : S2 × S2 × S2 :=
  (p1cptV p m, p1cptV p (p1cdTau m 0), p1cptV p (p1cdTau m 1))

lemma p1cptCP_zero (p : S2 × S2 × S2) : p1cptCP 0 p = (p.1, p.2.2, p.2.1) := rfl

lemma p1cptCP_one (p : S2 × S2 × S2) : p1cptCP 1 p = (p.2.1, p.1, p.2.2) := rfl

lemma p1cptCP_two (p : S2 × S2 × S2) : p1cptCP 2 p = (p.2.2, p.1, p.2.1) := rfl

/-- **The corner chart `τ_m` with anchors `s` covers `p` with radius `r`**: `p1cptCP m p` lies in
`P1cptCGood s` and both gluing parameters have norm `< r`. -/
def P1cptCCov (s : S2 × S2) (r : ℝ) (m : Fin 3) (p : S2 × S2 × S2) : Prop :=
  P1cptCGood s (p1cptCP m p) ∧ ‖(p1cptCA s (p1cptCP m p)).1‖ < r ∧
    ‖(p1cptCA s (p1cptCP m p)).2‖ < r

/-- `c⁻¹` is small near `0`. -/
lemma p1ccn_ccInv_small {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, η ≤ nodeDef212_r0 ∧ ∀ y : ℂ, ‖y‖ < η → ‖nodeDef212_ccInv y‖ < r := by
  have hc := p1cpt_continuousAt_ccInv (w := 0) (by simpa using nodeDef212_r0_pos)
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc r hr
  refine ⟨min η nodeDef212_r0, lt_min hη nodeDef212_r0_pos, min_le_right _ _, fun y hy => ?_⟩
  have := h (x := y) (by rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
  rwa [p1cpt_ccInv_zero, dist_zero_right] at this

/-- From `P1ccnOK` in the frame of `T_λ` to the corner cover. -/
lemma p1ccn_cov_of_ok {s : S2 × S2} {p : S2 × S2 × S2} (hx : p1cptTx s p ∈ p1Conf3) {r η : ℝ}
    (hηr0 : η ≤ nodeDef212_r0) (hηr : ∀ y : ℂ, ‖y‖ < η → ‖nodeDef212_ccInv y‖ < r) {m : Fin 3}
    {t : ℂ} (ht : t ≠ 0) {v : ℂ × ℂ × ℂ} (h : P1ccnOK η t v)
    (hP : p1ccnP (p1cptTx s p) t v = p1cptCP m p) : P1cptCCov s r m p := by
  obtain ⟨hg, hA⟩ := p1ccn_C_good hx hηr0 ht h
  rw [hP] at hg hA
  change P1cptCGood s (p1cptCP m p) at hg
  change p1cptCA s (p1cptCP m p) = _ at hA
  exact ⟨hg, by rw [hA]; exact hηr _ h.C, by rw [hA]; exact hηr _ h.WC⟩

/-- **`p1ccn_corner_u`**: for `r > 0` there are `ρ, δ > 0` such that for `P1ccnPre s δ p`:
`u₂ ≠ 0`, `|u₀| ≤ ρ|u₂|` give the corner `τ₂`; `u₀ ≠ 0`, `|u₂| ≤ ρ|u₀|` the corner `τ₀`;
`u₀ ≠ 0`, `|u₀ - u₂| ≤ ρ|u₀|` the corner `τ₁`; each with both gluing parameters `< r`. -/
theorem p1ccn_corner_u {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∃ δ > 0, ∀ (s : S2 × S2) (p : S2 × S2 × S2), P1ccnPre s δ p →
      (p1cptTu s p p.2.2 ≠ 0 → ‖p1cptTu s p p.1‖ ≤ ρ * ‖p1cptTu s p p.2.2‖ →
          P1cptCCov s r 2 p) ∧
      (p1cptTu s p p.1 ≠ 0 → ‖p1cptTu s p p.2.2‖ ≤ ρ * ‖p1cptTu s p p.1‖ →
          P1cptCCov s r 0 p) ∧
      (p1cptTu s p p.1 ≠ 0 → ‖p1cptTu s p p.1 - p1cptTu s p p.2.2‖ ≤ ρ * ‖p1cptTu s p p.1‖ →
          P1cptCCov s r 1 p) := by
  obtain ⟨η, hη, hηr0, hηr⟩ := p1ccn_ccInv_small hr
  obtain ⟨δ₁, hδ₁, H₁⟩ := p1ccn_exists_delta (vk := 1) (a := 0) one_ne_zero hη
  obtain ⟨δ₂, hδ₂, H₂⟩ := p1ccn_exists_delta (vk := 0) (a := 1) zero_ne_one hη
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂ / 2, by positivity, min δ₁ δ₂, hδ, fun s p hp => ?_⟩
  have hx := hp.1.1
  set u₀ := p1cptTu s p p.1 with hu₀
  set u₂ := p1cptTu s p p.2.2 with hu₂
  have v0 := p1ccn_val0 hp
  have v1 := p1ccn_val1 hp
  have v2 := p1ccn_val2 hp
  have n0 : ‖u₀‖ < min δ₁ δ₂ := hp.2.2.1
  have n2 : ‖u₂‖ < min δ₁ δ₂ := hp.2.2.2
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  have hratio : ∀ {a b : ℂ}, b ≠ 0 → ‖a‖ ≤ min δ₁ δ₂ / 2 * ‖b‖ → ‖a / b‖ < min δ₁ δ₂ := by
    intro a b hb hab
    have hb' := norm_pos_iff.2 hb
    rw [norm_div, div_lt_iff₀ hb']
    nlinarith
  refine ⟨fun h2 hle => ?_, fun h0 hle => ?_, fun h0 hle => ?_⟩
  · have hq := hratio h2 hle
    refine p1ccn_cov_of_ok hx hηr0 hηr h2
      (H₁ u₂ (1, u₀ / u₂, 0) (n2.trans_le m1) (by simpa using hδ₁)
        (by simpa using hq.trans_le m1) (by simpa using hδ₁)) ?_
    rw [p1cptCP_two, p1ccnP]
    simp only [mul_one, mul_zero, mul_div_cancel₀ _ h2]
    rw [v0, v1, v2]
  · have hq := hratio h0 hle
    refine p1ccn_cov_of_ok hx hηr0 hηr h0
      (H₁ u₀ (1, u₂ / u₀, 0) (n0.trans_le m1) (by simpa using hδ₁)
        (by simpa using hq.trans_le m1) (by simpa using hδ₁)) ?_
    rw [p1cptCP_zero, p1ccnP]
    simp only [mul_one, mul_zero, mul_div_cancel₀ _ h0]
    rw [v0, v1, v2]
  · have hle' : ‖u₂ - u₀‖ ≤ min δ₁ δ₂ / 2 * ‖u₀‖ := by rwa [norm_sub_rev]
    have hq := hratio h0 hle'
    have hq' : ‖u₂ / u₀ - 1‖ < δ₂ := by
      rw [div_sub_one h0]; exact hq.trans_le m2
    refine p1ccn_cov_of_ok hx hηr0 hηr h0
      (H₂ u₀ (0, 1, u₂ / u₀) (n0.trans_le m2) (by simpa using hδ₂) (by simpa using hδ₂) hq') ?_
    rw [p1cptCP_one, p1ccnP]
    simp only [mul_one, mul_zero, mul_div_cancel₀ _ h0]
    rw [v0, v1, v2]

/-- `|u₀/u₂| < ρ` gives `|u₀| ≤ ρ|u₂|`. -/
lemma p1ccn_kappa_zero {u₀ u₂ : ℂ} (h2 : u₂ ≠ 0) {ρ : ℝ} (hk : ‖u₀ / u₂‖ < ρ) :
    ‖u₀‖ ≤ ρ * ‖u₂‖ := by
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 h2)] at hk; exact hk.le

/-- `|u₀/u₂| > ρ⁻¹` gives `|u₂| ≤ ρ|u₀|`. -/
lemma p1ccn_kappa_inf {u₀ u₂ : ℂ} (h2 : u₂ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hk : ρ⁻¹ < ‖u₀ / u₂‖) :
    ‖u₂‖ ≤ ρ * ‖u₀‖ := by
  rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 h2)] at hk
  have := mul_lt_mul_of_pos_left hk hρ
  rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at this
  exact this.le

/-- `|u₀/u₂ - 1| < ρ ≤ 1/2` gives `|u₀ - u₂| ≤ 2ρ|u₀|`. -/
lemma p1ccn_kappa_one {u₀ u₂ : ℂ} (h2 : u₂ ≠ 0) {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hk : ‖u₀ / u₂ - 1‖ < ρ) : ‖u₀ - u₂‖ ≤ 2 * ρ * ‖u₀‖ := by
  rw [div_sub_one h2, norm_div, div_lt_iff₀ (norm_pos_iff.2 h2)] at hk
  have ht : ‖u₂‖ ≤ ‖u₀‖ + ‖u₀ - u₂‖ := by
    have := norm_sub_le u₀ (u₀ - u₂)
    rwa [sub_sub_cancel] at this
  have hn := norm_nonneg (u₀ - u₂)
  have hu2 := norm_pos_iff.2 h2
  have hρ0 : 0 < ρ := by nlinarith
  have h4 : ρ * ‖u₂‖ ≤ 1 / 2 * ‖u₂‖ := mul_le_mul_of_nonneg_right hρ hu2.le
  have h3 : ‖u₂‖ ≤ 2 * ‖u₀‖ := by linarith
  calc ‖u₀ - u₂‖ ≤ ρ * ‖u₂‖ := hk.le
    _ ≤ ρ * (2 * ‖u₀‖) := mul_le_mul_of_nonneg_left h3 hρ0.le
    _ = 2 * ρ * ‖u₀‖ := by ring

/-- **`p1cpt_corner_cover`**: for `r > 0` there are `0 < ρ ≤ 1/2` and `ε > 0` such that every
`p` with `d(p₀, p₁), d(p₀, p₂) < ε` and `p₀, p₂ ≠ p₁` has anchors `e_i, e_j`, `i ≠ j`, for which
the ghost cross-ratio `κ = p1cptTK (e_i, e_j) p` of `T_λ` satisfies: `|κ| < ρ` gives the corner
`τ₂`, `|κ| > ρ⁻¹` the corner `τ₀`, `|κ - 1| < ρ` the corner `τ₁`, each with anchors
`(e_i, e_j)` and both gluing parameters of norm `< r`. -/
theorem p1cpt_corner_cover {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ∃ ε > 0, ∀ p : S2 × S2 × S2, dist p.1 p.2.1 < ε → dist p.1 p.2.2 < ε →
      p.1 ≠ p.2.1 → p.2.2 ≠ p.2.1 → ∃ i j : Fin 3, i ≠ j ∧
        (‖p1cptTK (pt i, pt j) p‖ < ρ → P1cptCCov (pt i, pt j) r 2 p) ∧
        (ρ⁻¹ < ‖p1cptTK (pt i, pt j) p‖ → P1cptCCov (pt i, pt j) r 0 p) ∧
        (‖p1cptTK (pt i, pt j) p - 1‖ < ρ → P1cptCCov (pt i, pt j) r 1 p) := by
  obtain ⟨ρu, hρu, δ, hδ, H⟩ := p1ccn_corner_u hr
  obtain ⟨ε, hε, Hε⟩ := p1ccn_pre_cover hδ
  set ρ := min (ρu / 2) (1 / 2) with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ ρu / 2 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
  refine ⟨ρ, hρ, hρ2, ε, hε, fun p d1 d2 h01 h21 => ?_⟩
  obtain ⟨i, j, hij, hp⟩ := Hε p d1 d2
  obtain ⟨H2, H0, H1⟩ := H _ p hp
  have hu0 : p1cptTu (pt i, pt j) p p.1 ≠ 0 := fun e => h01 ((p1ccn_u0_eq_zero_iff hp).1 e)
  have hu2 : p1cptTu (pt i, pt j) p p.2.2 ≠ 0 := fun e => h21 ((p1ccn_u2_eq_zero_iff hp).1 e)
  have n0 := norm_nonneg (p1cptTu (pt i, pt j) p p.1)
  have n2 := norm_nonneg (p1cptTu (pt i, pt j) p p.2.2)
  refine ⟨i, j, hij, fun hk => H2 hu2 ?_, fun hk => H0 hu0 ?_, fun hk => H1 hu0 ?_⟩
  · have := p1ccn_kappa_zero hu2 hk
    nlinarith
  · have := p1ccn_kappa_inf hu2 hρ hk
    nlinarith
  · have := p1ccn_kappa_one hu2 hρ2 hk
    nlinarith

/-! ## 5. The case split near the small diagonal, and of `(S²)³` -/

/-- The compact region of `κ` (`p1cpt_kappa_region_compact`). -/
def P1cptKRegion (ρ : ℝ) (κ : ℂ) : Prop := ρ ≤ ‖κ‖ ∧ ‖κ‖ ≤ ρ⁻¹ ∧ ρ ≤ ‖κ - 1‖

/-- **The region lies in `Λ_{ρ⁻¹}`** for `0 < ρ < 1`: the chart `T_{ρ⁻¹}` takes every `κ` of it. -/
theorem p1cpt_kappa_region_lam_inv {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {κ : ℂ}
    (hκ : P1cptKRegion ρ κ) : P1TripLam ((ρ : ℂ))⁻¹ κ := by
  obtain ⟨h1, -, h3⟩ := hκ
  have he := p1tco_exp_neg_two_pi_lt_one
  have hn : ‖((ρ : ℂ))⁻¹‖ = ρ⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hinv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).2 hρ1
  refine ⟨fun e => ?_, fun e => ?_, ?_, ?_⟩
  · rw [e, norm_zero] at h1; linarith
  · rw [e, sub_self, norm_zero] at h3; linarith
  · rw [hn]; linarith
  · rw [norm_mul, hn]
    have : 1 ≤ ρ⁻¹ * ‖κ‖ := by
      rw [← inv_mul_cancel₀ hρ.ne']
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hρ.le)
    linarith

/-- **The case split near the small diagonal** (`p1cpt_diag_cases`): for radii `r_T, r_C > 0`
and `ρ₀ > 0` there are `0 < ρ ≤ min(ρ₀, 1/2)` and `ε > 0` such that every `p` with
`d(p₀, p₁), d(p₀, p₂) < ε` lies in a domain `P1cptTGood (e_i, e_j) ρ⁻¹` with `|a| < r_T` and
`κ` in the compact region `P1cptKRegion ρ`, or in a corner domain with anchors `(e_i, e_j)` and
`|a₁|, |a₂| < r_C`, or on the small diagonal. -/
theorem p1cpt_diag_cases {rT rC ρ₀ : ℝ} (hrT : 0 < rT) (hrC : 0 < rC) (hρ₀ : 0 < ρ₀) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ 1 / 2 ∧ ∃ ε > 0, ∀ p : S2 × S2 × S2,
      dist p.1 p.2.1 < ε → dist p.1 p.2.2 < ε →
      (∃ i j : Fin 3, i ≠ j ∧ P1cptTGood (pt i, pt j) ((ρ : ℂ))⁻¹ p ∧
          ‖p1cptTA (pt i, pt j) ((ρ : ℂ))⁻¹ p‖ < rT ∧
          P1cptKRegion ρ (p1cptTK (pt i, pt j) p)) ∨
        (∃ m i j : Fin 3, i ≠ j ∧ P1cptCCov (pt i, pt j) rC m p) ∨
        (p.2.1 = p.1 ∧ p.2.2 = p.1) := by
  obtain ⟨ρu, hρu, δc, hδc, H⟩ := p1ccn_corner_u hrC
  obtain ⟨ηT, hηT, hηTr0, hηTr⟩ := p1ccn_ccInv_small hrT
  set ρ := min (min (ρu / 2) (1 / 2)) ρ₀ with hρ_def
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by norm_num)) hρ₀
  have hρ1 : ρ ≤ ρu / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ ρ₀ := min_le_right _ _
  set δ := min δc (ρ * ηT)
  have hδ : 0 < δ := lt_min hδc (mul_pos hρ hηT)
  obtain ⟨ε, hε, Hε⟩ := p1ccn_pre_cover hδ
  refine ⟨ρ, hρ, hρ3, hρ2, ε, hε, fun p d1 d2 => ?_⟩
  obtain ⟨i, j, hij, hp⟩ := Hε p d1 d2
  obtain ⟨H2, H0, H1⟩ := H _ p (p1ccn_pre_mono (min_le_left _ _) hp)
  set u₀ := p1cptTu (pt i, pt j) p p.1 with hu₀
  set u₂ := p1cptTu (pt i, pt j) p p.2.2 with hu₂
  have n0 := norm_nonneg u₀
  have n2 := norm_nonneg u₂
  by_cases h0 : u₀ = 0
  · by_cases h2 : u₂ = 0
    · have e0 := (p1ccn_u0_eq_zero_iff hp).1 h0
      have e2 := (p1ccn_u2_eq_zero_iff hp).1 h2
      exact Or.inr (Or.inr ⟨e0.symm, e2.trans e0.symm⟩)
    · refine Or.inr (Or.inl ⟨2, i, j, hij, H2 h2 ?_⟩)
      rw [h0, norm_zero]; positivity
  · by_cases h2 : u₂ = 0
    · refine Or.inr (Or.inl ⟨0, i, j, hij, H0 h0 ?_⟩)
      rw [h2, norm_zero]; positivity
    have hK : p1cptTK (pt i, pt j) p = u₀ / u₂ := rfl
    rcases p1cpt_kappa_cases ρ (u₀ / u₂) with hreg | hk | hk | hk
    · refine Or.inl ⟨i, j, hij, ⟨hp.1.1, fun e => h0 ((p1ccn_u0_eq_zero_iff hp).2 e),
        fun e => h2 ((p1ccn_u2_eq_zero_iff hp).2 e), hp.1.2, hp.2.1.2, ?_⟩, ?_, ?_⟩
      · change ‖((ρ : ℂ))⁻¹ * u₀‖ < nodeDef212_r0
        exact (p1ccn_lam_small hρ hp.2.2.1).trans_le hηTr0
      · exact hηTr _ (p1ccn_lam_small hρ hp.2.2.1)
      · rw [hK]; exact hreg
    · refine Or.inr (Or.inl ⟨2, i, j, hij, H2 h2 ?_⟩)
      have := p1ccn_kappa_zero h2 hk
      nlinarith
    · refine Or.inr (Or.inl ⟨0, i, j, hij, H0 h0 ?_⟩)
      have := p1ccn_kappa_inf h2 hρ hk
      nlinarith
    · refine Or.inr (Or.inl ⟨1, i, j, hij, H1 h0 ?_⟩)
      have := p1ccn_kappa_one h2 hρ2 hk
      nlinarith
where
  /-- `|u₀| < min(δ, ρ η)` gives `|ρ⁻¹ u₀| < η`. -/
  p1ccn_lam_small {ρ η δc : ℝ} (hρ : 0 < ρ) {u : ℂ} (hu : ‖u‖ < min δc (ρ * η)) :
      ‖((ρ : ℂ))⁻¹ * u‖ < η := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ]
    exact hu.trans_le (min_le_right _ _)

/-- **The case split of `(S²)³`** (`p1cpt_cover_all`): for radii `r_N, r_T, r_C > 0` and
`ρ₀ > 0` there are `0 < ρ ≤ min(ρ₀, 1/2)` and `ε > 0` such that every `p ∈ (S²)³`
* has all pairwise distances `≥ ε` (the smooth chart), or
* for a stratum `s` and an anchor `e_m`, its configuration `p1cptNP s p` lies in the domain
  `P1cptNGood e_m` of the inversion on `N_s` with `|a| < r_N`, or
* lies in a domain `P1cptTGood (e_i, e_j) ρ⁻¹` of the inversion on `T_{ρ⁻¹}` with `|a| < r_T`
  and `κ` in the compact region `P1cptKRegion ρ ⊆ Λ_{ρ⁻¹}`, or
* for a corner `τ_m`, `p1cptCP m p` lies in the corner domain `P1cptCGood (e_i, e_j)` with
  `|a₁|, |a₂| < r_C`, or
* lies on the small diagonal `p₀ = p₁ = p₂`. -/
theorem p1cpt_cover_all {rN rT rC ρ₀ : ℝ} (hrN : 0 < rN) (hrT : 0 < rT) (hrC : 0 < rC)
    (hρ₀ : 0 < ρ₀) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ 1 / 2 ∧ ∃ ε > 0, ∀ p : S2 × S2 × S2,
      (∀ i j : Fin 3, i ≠ j → ε ≤ dist (p1cptV p i) (p1cptV p j)) ∨
      (∃ s m : Fin 3, P1cptNGood (pt m) (p1cptNP s p) ∧ ‖p1cptNA (pt m) (p1cptNP s p)‖ < rN) ∨
      (∃ i j : Fin 3, i ≠ j ∧ P1cptTGood (pt i, pt j) ((ρ : ℂ))⁻¹ p ∧
          ‖p1cptTA (pt i, pt j) ((ρ : ℂ))⁻¹ p‖ < rT ∧
          P1cptKRegion ρ (p1cptTK (pt i, pt j) p)) ∨
      (∃ m i j : Fin 3, i ≠ j ∧ P1cptCCov (pt i, pt j) rC m p) ∨
      (p.2.1 = p.1 ∧ p.2.2 = p.1) := by
  obtain ⟨ρ, hρ, hρ₀', hρ2, εD, hεD, HD⟩ := p1cpt_diag_cases hrT hrC hρ₀
  obtain ⟨ε, hε, -, HE⟩ := p1cpt_end_cases (half_pos hεD) hrN
  refine ⟨ρ, hρ, hρ₀', hρ2, ε, hε, fun p => ?_⟩
  rcases HE p with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have d1 : dist p.1 p.2.1 < εD := by
      have := h 0 1; change dist p.1 p.2.1 < 2 * (εD / 2) at this; linarith
    have d2 : dist p.1 p.2.2 < εD := by
      have := h 0 2; change dist p.1 p.2.2 < 2 * (εD / 2) at this; linarith
    rcases HD p d1 d2 with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

end GWMemoir
