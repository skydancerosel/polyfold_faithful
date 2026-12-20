import GWMemoir.P1Inp24
import GWMemoir.P1Inp9

/-!
# Continuity of the classes `Θ_N` at the nodal parameters reached by a ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at a ghost
bubble), Proposition 3.12, Lemmas 3.14–3.17, for Theorem 1.12 (three marked points, degree 1:
compactness).

A nodal parameter `z₀ = (k₀, q₀, 0)` of the family `Θ_N` (anchor `e_m`) has the configuration
`(k₀, q₀, q₀)`.  Let `N_{s,j}` be a ghost-bubble chart at the centre `c` with `(k₀, q₀)` in the set
`p1inuU` of the pairs it reaches over `a = 0`.  For `z` near `z₀` the configuration `p(z)` of `z`
is solved on the chart with the anchor `c₁ = M_c(e₁)` of the chart (`p1cpt_N_invert`): a gluing
parameter `b(z)` and a node value `q'(z)` with `M_{(k, c₁, q')}` taking the values `p(z)`.  The
parameter `w(z) = p1intHit c (k, q'(z))` of the Möbius family gives `M_c(P(w(z))) = (k, c₁, q')`.
So the point `x_{w(z)}(b(z))` of `N_{s,j}` is a zero with the configuration `p(z)`
(`p1inx_N_zero`), and by the uniqueness of the classes off the small diagonal (`p1ins_uniq`)
its class is `Θ_N(z)`.  The point depends continuously on `z`, hence so does `Θ_N`.

## Main results

* `p1inx_mem_U_of_dist`, `p1inx_hU`: the points within `1/3` of `e₂` lie in `p1inxU`; so does
  `g_w(e₂)` for every `w`;
* `P1inxHitDom`, `continuousAt_p1inxHit`, `p1inx_hit_spec`, `p1inx_hitDom_of_mem`: the parameter
  `p1intHit c` off the centre, continuous on the chart domains, which contain `p1inuU`;
* `p1inxNPar`, `continuousAt_p1inxNPar`: the parameter `(w(z), b(z))` of a configuration;
* **`p1inx_contN`**: `Θ_N` is continuous within its domain at every nodal parameter `(k₀, q₀, 0)`
  with `(k₀, q₀) ∈ p1inuU NF.C c_{s,j} r_{s,j}` for some `j`;
* **`p1inx_contN_far`**: under `P1InuFar`, `Θ_N` is continuous at every nodal parameter with
  `d(k₀, q₀) ≥ 4 εN`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The region `p1inxU` near `e₂` -/

/-- **The points within `1/3` of `e₂` lie in `p1inxU`.** -/
lemma p1inx_mem_U_of_dist {y : S2} (h : dist y (pt 2) < 1 / 3) : y ∈ p1inxU := by
  have h' : ‖(y : E3) - ((pt 2 : S2) : E3)‖ < 1 / 3 := by
    rw [← dist_eq_norm, ← Subtype.dist_eq]; exact h
  have hsq := nb_norm_sub_pt2_sq y
  have h2 : 17 / 18 < (y : E3) 2 := by nlinarith [norm_nonneg ((y : E3) - ((pt 2 : S2) : E3))]
  have hy : y ≠ -pt 2 := by
    rintro rfl
    have : ((-pt 2 : S2) : E3) 2 = -1 := by simp [pt]
    linarith
  have hc := nb_norm_chi_sq hy
  have hs := S2_sq y
  have hχ : ‖nodeU_chart y‖ ^ 2 * (1 + (y : E3) 2) = 1 - (y : E3) 2 := by
    have hp : 0 < 1 + (y : E3) 2 := by linarith
    have e : ‖nodeU_chart y‖ ^ 2 * (1 + (y : E3) 2) ^ 2 =
        (1 - (y : E3) 2) * (1 + (y : E3) 2) := by rw [hc]; nlinarith
    have e' : (‖nodeU_chart y‖ ^ 2 * (1 + (y : E3) 2) - (1 - (y : E3) 2)) *
        (1 + (y : E3) 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 e' with h0 | h0
    · linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hn := norm_nonneg (nodeU_chart y)
  nlinarith

/-- **`g_w(e₂) ∈ p1inxU`** for every `w`. -/
lemma p1inx_hU (w : Fin 4 → ℝ) : p1Mob (p1intP w) (pt 2) ∈ p1inxU := by
  rw [show p1Mob (p1intP w) (pt 2) = p1intP2 w from p1Mob_eval (p1intP w) 2]
  exact p1inx_mem_U_of_dist (p1intP2_close w)

/-! ## 2. The parameter of a pair off the centre -/

/-- **The chart domains of `p1intHit c`**: `M_c⁻¹ X` and `M_c⁻¹ Y` in the domains of `φ₀`, `φ₂`,
with chart values of norm `< ρ`. -/
def P1inxHitDom (c : p1Conf3) (XY : S2 × S2) : Prop :=
  p1MobInv c XY.1 ∈ (p1intφ 0).source ∧ ‖p1intφ 0 (p1MobInv c XY.1)‖ < p1intRho ∧
    p1MobInv c XY.2 ∈ (p1intφ 2).source ∧ ‖p1intφ 2 (p1MobInv c XY.2)‖ < p1intRho

lemma p1inx_continuousAt_sqInv {u : E2} (hu : ‖u‖ < 1) : ContinuousAt p1intSqInv u := by
  have h : ContinuousAt (fun u : E2 => Real.sqrt (1 - ‖u‖ ^ 2)) u :=
    (continuous_const.sub (continuous_norm.pow 2)).sqrt.continuousAt
  have hne : Real.sqrt (1 - ‖u‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])).ne'
  exact (h.inv₀ hne).smul continuousAt_id

lemma p1inx_continuousAt_chart (c : p1Conf3) (i : Fin 3) {X : S2}
    (hs : p1MobInv c X ∈ (p1intφ i).source) :
    ContinuousAt (fun X => p1intφ i (p1MobInv c X)) X :=
  ContinuousAt.comp (g := p1intφ i) (f := p1MobInv c) (continuousAt_extChartAt' hs)
    (contMDiff_p1MobInv_left c).continuous.continuousAt

lemma p1inx_eventually_chart (c : p1Conf3) (i : Fin 3) {X : S2}
    (hs : p1MobInv c X ∈ (p1intφ i).source) (hn : ‖p1intφ i (p1MobInv c X)‖ < p1intRho) :
    ∀ᶠ X' in 𝓝 X, p1MobInv c X' ∈ (p1intφ i).source ∧
      ‖p1intφ i (p1MobInv c X')‖ < p1intRho := by
  have h1 : ∀ᶠ X' in 𝓝 X, p1MobInv c X' ∈ (p1intφ i).source :=
    (contMDiff_p1MobInv_left c).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds hs)
  have h2 : ∀ᶠ X' in 𝓝 X, ‖p1intφ i (p1MobInv c X')‖ < p1intRho :=
    (continuous_norm.continuousAt.comp (p1inx_continuousAt_chart c i hs)).eventually_lt
      continuousAt_const hn
  exact h1.and h2

lemma p1inx_continuousAt_coord (c : p1Conf3) (i : Fin 3) {X : S2}
    (hs : p1MobInv c X ∈ (p1intφ i).source) (hn : ‖p1intφ i (p1MobInv c X)‖ < p1intRho) :
    ContinuousAt (fun X => p1intSqInv (p1intRho⁻¹ • p1intφ i (p1MobInv c X))) X := by
  have hρ := p1intRho_pos
  have hlt : ‖p1intRho⁻¹ • p1intφ i (p1MobInv c X)‖ < 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_lt_iff₀ hρ, mul_one]
    exact hn
  exact ContinuousAt.comp (g := p1intSqInv)
    (f := fun X => p1intRho⁻¹ • p1intφ i (p1MobInv c X)) (p1inx_continuousAt_sqInv hlt)
    ((continuousAt_const (y := p1intRho⁻¹)).smul (p1inx_continuousAt_chart c i hs))

/-- **`p1intHit c` is continuous on its chart domains.** -/
theorem continuousAt_p1inxHit {c : p1Conf3} {XY : S2 × S2} (h : P1inxHitDom c XY) :
    ContinuousAt (p1intHit c) XY :=
  continuous_p1intW.continuousAt.comp
    (ContinuousAt.prodMk
      (ContinuousAt.comp (x := XY) (f := Prod.fst)
        (g := fun X => p1intSqInv (p1intRho⁻¹ • p1intφ 0 (p1MobInv c X)))
        (p1inx_continuousAt_coord c 0 h.1 h.2.1) continuous_fst.continuousAt)
      (ContinuousAt.comp (x := XY) (f := Prod.snd)
        (g := fun X => p1intSqInv (p1intRho⁻¹ • p1intφ 2 (p1MobInv c X)))
        (p1inx_continuousAt_coord c 2 h.2.2.1 h.2.2.2) continuous_snd.continuousAt))

/-- **The chart domains are open.** -/
theorem p1inx_eventually_hitDom {c : p1Conf3} {XY : S2 × S2} (h : P1inxHitDom c XY) :
    ∀ᶠ XY' in 𝓝 XY, P1inxHitDom c XY' := by
  filter_upwards [continuous_fst.continuousAt.eventually
      (p1inx_eventually_chart c 0 h.1 h.2.1),
    continuous_snd.continuousAt.eventually (p1inx_eventually_chart c 2 h.2.2.1 h.2.2.2)]
    with XY' h0 h2
  exact ⟨h0.1, h0.2, h2.1, h2.2⟩

/-- **`M_c(P₀(w)) = X`, `M_c(P₂(w)) = Y`** at `w = p1intHit c (X, Y)` on the chart domains. -/
theorem p1inx_hit_spec {c : p1Conf3} {XY : S2 × S2} (h : P1inxHitDom c XY) :
    p1Mob c (p1intP0 (p1intHit c XY)) = XY.1 ∧ p1Mob c (p1intP2 (p1intHit c XY)) = XY.2 := by
  obtain ⟨e0, e2⟩ := p1intP_hit h.1 h.2.2.1 h.2.1 h.2.2.2
  exact ⟨by rw [p1intHit, e0, p1Mob_p1MobInv], by rw [p1intHit, e2, p1Mob_p1MobInv]⟩

/-- **The pairs reached at `c` lie in the chart domains of `p1intHit c`.** -/
theorem p1inx_hitDom_of_mem {C : NTChart sphTree2 ntCentre2} {c : p1Conf3} {r : ℝ}
    {XY : S2 × S2} (h : XY ∈ p1inuU C c r) : P1inxHitDom c XY := by
  obtain ⟨-, -, e0, e2⟩ := h
  have h0 : p1MobInv c XY.1 = p1intP0 (p1intHit c XY) := by rw [← e0, p1MobInv_p1Mob]
  have h2 : p1MobInv c XY.2 = p1intP2 (p1intHit c XY) := by rw [← e2, p1MobInv_p1Mob]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; exact (p1intφ 0).map_target (s2_mem_target _ _)
  · rw [h0, p1intP0, (p1intφ 0).right_inv (s2_mem_target _ _)]; exact norm_rho_sq_lt _
  · rw [h2]; exact (p1intφ 2).map_target (s2_mem_target _ _)
  · rw [h2, p1intP2, (p1intφ 2).right_inv (s2_mem_target _ _)]; exact norm_rho_sq_lt _

/-! ## 3. The parameter of a configuration -/

/-- **The parameter `(w(z), b(z))` of `z = (k, q, a)`** on the ghost-bubble chart at the centre
`c`: the configuration `p(z) = p1cmNTrip m z` solved with the anchor `c₁` (`p1cptNA`,
`p1cptNQ`), and `w(z) = p1intHit c (k, q'(z))`. -/
def p1inxNPar (c : p1Conf3) (m : Fin 3) (z : S2 × S2 × ℂ) : (Fin 4 → ℝ) × ℂ :=
  (p1intHit c ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z)),
    p1cptNA (p1Pt c 1) (p1cmNTrip m z))

lemma p1inx_intQ_fst (c : p1Conf3) (w : Fin 4 → ℝ) :
    (p1intQ c (p1intP w)).1 = (p1Mob c (p1intP0 w), p1Pt c 1, p1Mob c (p1intP2 w)) := by
  change (p1Mob c (p1intP0 w), p1Mob c (pt 1), p1Mob c (p1intP2 w)) = _
  rw [p1Mob_eval]

/-- **The data at a nodal parameter**: for `(k₀, q₀) ∈ p1inuU C c r` and `(k₀, e_m, q₀) ∈ Conf₃`,
the configuration `(k₀, q₀, q₀)` is in the domain of the inversion with anchor `c₁`, with
`b = 0`, `q' = q₀`, and the parameter of `(k₀, q₀, 0)` is `(p1intHit c (k₀, q₀), 0)`. -/
theorem p1inx_NPar_zero {C : NTChart sphTree2 ntCentre2} {c : p1Conf3} {r : ℝ} {m : Fin 3}
    {k₀ q₀ : S2} (hj : (k₀, q₀) ∈ p1inuU C c r) (hz : (k₀, pt m, q₀) ∈ p1Conf3) :
    (k₀, p1Pt c 1, q₀) ∈ p1Conf3 ∧ P1cptNGood (p1Pt c 1) (k₀, q₀, q₀) ∧
      p1cptNA (p1Pt c 1) (k₀, q₀, q₀) = 0 ∧ p1cptNQ (p1Pt c 1) (k₀, q₀, q₀) = q₀ ∧
      p1inxNPar c m (k₀, q₀, 0) = (p1intHit c (k₀, q₀), 0) := by
  obtain ⟨e0, e2⟩ := p1inx_hit_spec (p1inx_hitDom_of_mem hj)
  have hconf : (k₀, p1Pt c 1, q₀) ∈ p1Conf3 := by
    have h := (p1intQ c (p1intP (p1intHit c (k₀, q₀)))).2
    rw [p1inx_intQ_fst, e0, e2] at h
    exact h
  obtain ⟨hg0, hA0⟩ := p1cpt_N_centre hconf
  have hQ0 : p1cptNQ (p1Pt c 1) (k₀, q₀, q₀) = q₀ := by
    obtain ⟨-, -, -, -, -, -, -, huniq⟩ := p1cpt_N_invert hg0
    have hm : p1cfMob (k₀, p1Pt c 1, q₀) (nodeU_chart.symm (nodeDef212_cc 0)) = q₀ := by
      rw [nodeDef212_cc_zero, nodeSa_chi_symm_zero]; exact (p1cpt_mob_pt _ hconf).2.2
    have hm' : p1cfMob (k₀, p1Pt c 1, q₀)
        (nodeU_chart.symm (-Complex.I * nodeDef212_cc 0)) = q₀ := by
      rw [nodeDef212_cc_zero, mul_zero, nodeSa_chi_symm_zero]; exact (p1cpt_mob_pt _ hconf).2.2
    exact ((huniq 0 q₀ (by norm_num) hconf hm hm').2).symm
  refine ⟨hconf, hg0, hA0, hQ0, ?_⟩
  rw [p1inxNPar, p1cm_NTrip_zero m hz, hQ0, hA0]

/-- **The parameter of a configuration is continuous at a nodal parameter** reached by the chart. -/
theorem continuousAt_p1inxNPar {C : NTChart sphTree2 ntCentre2} {c : p1Conf3} {r : ℝ}
    {m : Fin 3} {k₀ q₀ : S2} (hj : (k₀, q₀) ∈ p1inuU C c r) (hz : (k₀, pt m, q₀) ∈ p1Conf3) :
    ContinuousAt (p1inxNPar c m) (k₀, q₀, 0) := by
  obtain ⟨-, hg0, -, hQ0, -⟩ := p1inx_NPar_zero hj hz
  have hpz0 := p1cm_NTrip_zero m hz
  have hpzc : ContinuousAt (p1cmNTrip m) (k₀, q₀, 0) := p1ins_continuousAt_NTrip hz
  have hgn : {p | P1cptNGood (p1Pt c 1) p} ∈ 𝓝 (p1cmNTrip m (k₀, q₀, 0)) := by
    rw [hpz0]; exact (p1cpt_N_isOpen _).mem_nhds hg0
  have hNQ : ContinuousAt (fun z => p1cptNQ (p1Pt c 1) (p1cmNTrip m z)) (k₀, q₀, 0) :=
    ContinuousAt.comp (g := p1cptNQ (p1Pt c 1)) (f := p1cmNTrip m)
      ((p1cpt_N_continuousOn_Q _).continuousAt hgn) hpzc
  have hNA : ContinuousAt (fun z => p1cptNA (p1Pt c 1) (p1cmNTrip m z)) (k₀, q₀, 0) :=
    ContinuousAt.comp (g := p1cptNA (p1Pt c 1)) (f := p1cmNTrip m)
      ((p1cpt_N_continuousOn_A _).continuousAt hgn) hpzc
  have hpair : ContinuousAt
      (fun z => ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z))) (k₀, q₀, 0) :=
    (continuous_fst.continuousAt.comp hpzc).prodMk hNQ
  have hpair0 : ((p1cmNTrip m (k₀, q₀, 0)).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m (k₀, q₀, 0))) =
      (k₀, q₀) := by rw [hpz0, hQ0]
  refine ContinuousAt.prodMk ?_ hNA
  exact ContinuousAt.comp (g := p1intHit c)
    (f := fun z => ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z)))
    (by rw [hpair0]; exact continuousAt_p1inxHit (p1inx_hitDom_of_mem hj)) hpair

/-- **Near a nodal parameter reached by the chart**, the configuration is in the domain of the
inversion and its pair `(k, q')` is in the chart domains of `p1intHit c`. -/
theorem p1inx_eventually_NPar {C : NTChart sphTree2 ntCentre2} {c : p1Conf3} {r : ℝ}
    {m : Fin 3} {k₀ q₀ : S2} (hj : (k₀, q₀) ∈ p1inuU C c r) (hz : (k₀, pt m, q₀) ∈ p1Conf3) :
    ∀ᶠ z in 𝓝 (k₀, q₀, (0 : ℂ)), P1cptNGood (p1Pt c 1) (p1cmNTrip m z) ∧
      P1inxHitDom c ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z)) := by
  obtain ⟨-, hg0, -, hQ0, -⟩ := p1inx_NPar_zero hj hz
  have hpz0 := p1cm_NTrip_zero m hz
  have hpzc : ContinuousAt (p1cmNTrip m) (k₀, q₀, 0) := p1ins_continuousAt_NTrip hz
  have hgn : {p | P1cptNGood (p1Pt c 1) p} ∈ 𝓝 (p1cmNTrip m (k₀, q₀, 0)) := by
    rw [hpz0]; exact (p1cpt_N_isOpen _).mem_nhds hg0
  have hNQ : ContinuousAt (fun z => p1cptNQ (p1Pt c 1) (p1cmNTrip m z)) (k₀, q₀, 0) :=
    ContinuousAt.comp (g := p1cptNQ (p1Pt c 1)) (f := p1cmNTrip m)
      ((p1cpt_N_continuousOn_Q _).continuousAt hgn) hpzc
  have hpair : Tendsto
      (fun z => ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z))) (𝓝 (k₀, q₀, 0))
      (𝓝 (k₀, q₀)) := by
    have h : Tendsto
        (fun z => ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z))) (𝓝 (k₀, q₀, 0))
        (𝓝 ((p1cmNTrip m (k₀, q₀, 0)).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m (k₀, q₀, 0)))) :=
      ((continuous_fst.continuousAt.comp hpzc).prodMk hNQ).tendsto
    have e : ((p1cmNTrip m (k₀, q₀, 0)).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m (k₀, q₀, 0))) =
        (k₀, q₀) := by rw [hpz0, hQ0]
    rwa [e] at h
  have h1 : ∀ᶠ z in 𝓝 (k₀, q₀, (0 : ℂ)), P1cptNGood (p1Pt c 1) (p1cmNTrip m z) :=
    hpzc.preimage_mem_nhds hgn
  exact h1.and (hpair.eventually (p1inx_eventually_hitDom (p1inx_hitDom_of_mem hj)))

/-- **The Möbius map of the parameter**: on the domains, `M_c ∘ g_{w(z)} = M_{(k, c₁, q'(z))}`
and it takes the values `p(z)` at `e₀`, `χ⁻¹ c(b(z))`, `χ⁻¹(-i c(b(z)))`. -/
theorem p1inx_NPar_values {c : p1Conf3} {m : Fin 3} {z : S2 × S2 × ℂ}
    (hg : P1cptNGood (p1Pt c 1) (p1cmNTrip m z))
    (hd : P1inxHitDom c ((p1cmNTrip m z).1, p1cptNQ (p1Pt c 1) (p1cmNTrip m z))) :
    (p1Mob (p1intQ c (p1intP (p1inxNPar c m z).1)) (pt 0),
      p1Mob (p1intQ c (p1intP (p1inxNPar c m z).1))
        (nodeU_chart.symm (nodeDef212_cc (p1inxNPar c m z).2)),
      p1Mob (p1intQ c (p1intP (p1inxNPar c m z).1))
        (nodeU_chart.symm (-Complex.I * nodeDef212_cc (p1inxNPar c m z).2))) =
      p1cmNTrip m z := by
  obtain ⟨e0, e2⟩ := p1inx_hit_spec hd
  obtain ⟨-, hconf, hk, -, hi, hj, -, -⟩ := p1cpt_N_invert hg
  have hQe : p1intQ c (p1intP (p1inxNPar c m z).1) = ⟨_, hconf⟩ := by
    apply Subtype.ext
    change (p1intQ c (p1intP (p1intHit c ((p1cmNTrip m z).1,
      p1cptNQ (p1Pt c 1) (p1cmNTrip m z))))).1 = _
    rw [p1inx_intQ_fst, e0, e2]
  rw [hQe, ← p1cfMob_of hconf, ← p1cfMob_of hconf, ← p1cfMob_of hconf]
  change (p1cfMob _ (pt 0), p1cfMob _ (nodeU_chart.symm (nodeDef212_cc
    (p1cptNA (p1Pt c 1) (p1cmNTrip m z)))), p1cfMob _ (nodeU_chart.symm (-Complex.I *
      nodeDef212_cc (p1cptNA (p1Pt c 1) (p1cmNTrip m z))))) = _
  rw [hk, hi, hj]

/-! ## 4. Continuity of `Θ_N` -/

section Cont

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (NF : P1GBNFit D)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **`Θ_N` is continuous at a nodal parameter reached by a ghost-bubble chart**: for
`z₀ = (k₀, q₀, 0)` in the domain of `N_s` with anchor `e_m` and `(k₀, q₀)` in the set
`p1inuU NF.C c_{s,j} r_{s,j}` of a chart `N_{s,j}`, the family `p1insThN s m` is continuous
within its domain at `z₀`. -/
theorem p1inx_contN (hnf : P1InpNF D In h322 N hT k' δ') (s m : Fin 3) (j : Fin nN)
    {z₀ : S2 × S2 × ℂ} (hz : P1cmNDom m z₀) (ha : z₀.2.2 = 0)
    (hj : (z₀.1, z₀.2.1) ∈ p1inuU NF.C (D.cN s j) (D.rN s j)) :
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z₀ := by
  classical
  obtain ⟨m₁, hR⟩ := exists_etaGRad D.hG
  obtain ⟨k₀, q₀, a₀⟩ := z₀
  change a₀ = 0 at ha
  subst ha
  change (k₀, q₀) ∈ p1inuU NF.C (D.cN s j) (D.rN s j) at hj
  obtain ⟨-, -, -, -, hF0⟩ := p1inx_NPar_zero (m := m) hj hz.1
  have hw₀ : ‖p1intHit (D.cN s j) (k₀, q₀)‖ < mmRad NF.C p1intFam := hj.1
  have hr : ‖p1intZ NF.C (p1intHit (D.cN s j) (k₀, q₀))‖ < D.rN s j := hj.2.1
  have hFc := continuousAt_p1inxNPar (m := m) hj hz.1
  have hFt : Tendsto (p1inxNPar (D.cN s j) m) (𝓝 (k₀, q₀, 0))
      (𝓝 (p1intHit (D.cN s j) (k₀, q₀), 0)) := by
    have h := hFc.tendsto; rwa [hF0] at h
  have hZ := hFt.eventually
    (p1inx_N_zero D In h322 N hT k' δ' NF hR s j hw₀ hr (p1inx_hU _))
  have hE := p1inx_eventually_NPar (m := m) hj hz.1
  set O := p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
    (D.rN s j) with hO
  set cls : _ → (SA).X.OrbitSpace := fun v => if h : v ∈ O then
    (SA).X.π ⟨ULift.up (.N s j), ULift.up ⟨v, h⟩⟩
    else p1insThN D In h322 N hT k' δ' s m (k₀, q₀, 0) with hcls
  have hcO : ContinuousOn cls O := by
    rw [continuousOn_iff_continuous_restrict]
    have hup : Continuous fun v : O => (ULift.up v : (p1g2Psi D (.N s j)).O) := by
      exact continuous_uliftUp
    have hmk : Continuous fun v : O =>
        (⟨ULift.up (.N s j), (ULift.up v : (p1g2Psi D (.N s j)).O)⟩ : (SA).Obj) :=
      continuous_sigmaMk.comp hup
    refine ((SA).X.continuous_π.comp hmk).congr ?_
    intro v
    change _ = cls v.1
    rw [hcls]
    dsimp only [Function.comp_apply]
    rw [dif_pos v.2]
    rfl
  have hX0 : p1inxX NF hR (p1inxNPar (D.cN s j) m (k₀, q₀, 0)) ∈ O :=
    hZ.self_of_nhds.1
  have hXc : ContinuousAt (fun z => p1inxX NF hR (p1inxNPar (D.cN s j) m z)) (k₀, q₀, 0) :=
    ContinuousAt.comp (g := p1inxX NF hR) (f := p1inxNPar (D.cN s j) m)
      (by rw [hF0]; exact p1inx_continuousAt_X NF hR hw₀) hFc
  have hcont : ContinuousAt (fun z => cls (p1inxX NF hR (p1inxNPar (D.cN s j) m z)))
      (k₀, q₀, 0) := by
    have h1 : Tendsto (fun z => p1inxX NF hR (p1inxNPar (D.cN s j) m z)) (𝓝 (k₀, q₀, 0))
        (𝓝[O] (p1inxX NF hR (p1inxNPar (D.cN s j) m (k₀, q₀, 0)))) :=
      tendsto_nhdsWithin_iff.2 ⟨hXc.tendsto, by filter_upwards [hZ] with z hz'; exact hz'.1⟩
    exact (hcO _ hX0).tendsto.comp h1
  have heq : ∀ᶠ z in 𝓝 (k₀, q₀, (0 : ℂ)), z ∈ {z | P1cmNDom m z} →
      p1insThN D In h322 N hT k' δ' s m z = cls (p1inxX NF hR (p1inxNPar (D.cN s j) m z)) := by
    filter_upwards [hZ, hE] with z ⟨hX, hzero, hval⟩ ⟨hg, hd⟩ hzD
    have hv : p1cptNP s (EVc ⟨ULift.up (.N s j), p1inxPt D NF hR s j hX⟩) = p1cmNTrip m z := by
      rw [hval]; exact p1inx_NPar_values hg hd
    obtain ⟨x, hx, hπ, hev⟩ := p1ins_thN_spec (D := D) (In := In) (h322 := h322) (N := N)
      (hT := hT) (k' := k') (δ' := δ') (s := s) ⟨_, hzero, hv⟩
    have hc : cls (p1inxX NF hR (p1inxNPar (D.cN s j) m z)) =
        (SA).X.π ⟨ULift.up (.N s j), p1inxPt D NF hR s j hX⟩ := by
      rw [hcls]; exact dif_pos hX
    rw [hc, ← hπ]
    exact p1ins_uniq D In h322 N hT k' δ' hnf x hx _ hzero
      (p1cm_NP_injective s (hev.trans hv.symm)) fun hd' => p1ins_NTrip_not_diag hzD
        (by rw [← hev]; exact (p1ins_NP_diag_iff s _).2 hd')
  exact hcont.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 heq)
    (heq.self_of_nhds hz)

/-- **`Θ_N` is continuous at the nodal parameters far from the diagonal**: under `P1InuFar`, at
every `z₀ = (k₀, q₀, 0)` in the domain with `d(k₀, q₀) ≥ 4 εN`. -/
theorem p1inx_contN_far (hnf : P1InpNF D In h322 N hT k' δ') (hF : P1InuFar D NF)
    (s m : Fin 3) {z₀ : S2 × S2 × ℂ} (hz : P1cmNDom m z₀) (ha : z₀.2.2 = 0)
    (hd : 4 * D.εN ≤ dist z₀.1 z₀.2.1) :
    ContinuousWithinAt (p1insThN D In h322 N hT k' δ' s m) {z | P1cmNDom m z} z₀ := by
  obtain ⟨j, hj⟩ := hF _ _ hd s
  exact p1inx_contN D In h322 N hT k' δ' NF hnf s m j hz ha hj

end Cont

end GWMemoir
