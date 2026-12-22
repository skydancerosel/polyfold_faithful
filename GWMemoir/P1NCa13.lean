import GWMemoir.P1NCa12
import GWMemoir.P1TCa7

/-!
# Parameters near one node from the coefficients of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

The coefficients `(κ₁, κ₂, d₊, d₋)` of the neck are free (`GWMemoir.p1tc1_coef`); the first sphere
is used in the coordinates `y` and `y/c`.

* `p1ncDA p c c′`: the map `D_A = S_c ∘ D_B ∘ S_{c′}⁻¹` of the first sphere (**`p1ncDA_scale`**);
* `P1ncW`, `p1ncL`, `p1ncCA`: the parameters `((κ₁, κ₂, d₊, d₋), (c′, c))`;
* **`p1nc1_pack`**: sc-smooth `P(s)`, `c(s)`, `c′(s)` give parameters `GWMemoir.P1ncPar`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck.Trans257

/-! ## 1. The map of the first sphere -/

/-- **`D_A = S_c ∘ D_B ∘ S_{c′}⁻¹`** as a triple of points. -/
def p1ncDA (p : ℂ × P1tcW) (c c' : ℂ) : p1Conf3 :=
  p1ng1GhT (c * Complex.exp (-2 * Real.pi * p1tcDp p) / c') (p1tcK1 p * sdnl_cZ p.1 * c')
    (p1tcK2 p / c')

lemma p1ncDA_det {p : ℂ × P1tcW} (hp : p ∈ p1ttLa p1tcK1 p1tcK2) {c' : ℂ} (hc' : c' ≠ 0) :
    1 - p1tcK1 p * sdnl_cZ p.1 * c' * (p1tcK2 p / c') ≠ 0 := by
  have h := p1ttLa_f hp
  have e : p1tcK1 p * sdnl_cZ p.1 * c' * (p1tcK2 p / c') =
    p1tcK1 p * sdnl_cZ p.1 * p1tcK2 p := by field_simp
  rwa [e]

/-- **`D_A(S_{c′} y) = S_c(D_B y)`.** -/
theorem p1ncDA_scale {p : ℂ × P1tcW} (hp : p ∈ p1ttLa p1tcK1 p1tcK2) {c c' : ℂ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) (y : S2) :
    p1Mob (p1ncDA p c c') (p1nc1Sc c' y) = p1nc1Sc c (p1tcD p y) := by
  refine p1mx_eq_of_chi ((p1mx_continuous_mob _).comp (p1nc1Sc_continuous c'))
    ((p1nc1Sc_continuous c).comp (p1mx_continuous_mob _))
    (p1mx_finite_lin (p1tcK2 p) one_ne_zero) (fun w hw => ?_) y
  have hw' : 1 + p1tcK2 p * w ≠ 0 := hw
  have hE := Complex.exp_ne_zero (-2 * Real.pi * p1tcDp p)
  simp only [Function.comp_apply]
  have e : p1tcK2 p / c' * (c' * w) = p1tcK2 p * w := by field_simp
  rw [p1nc1Sc_chi hc', p1ncDA, p1ng1_mob_ghT (div_ne_zero (mul_ne_zero hc hE) hc')
    (p1ncDA_det hp hc') (by rw [e]; exact hw'), p1tt_cf_chi hp hw', p1nc1Sc_chi hc, e]
  congr 1
  field_simp

/-- `D_A` is determined by `D_B`, `c`, `c′`. -/
theorem p1ncDA_unique {p : ℂ × P1tcW} (hp : p ∈ p1ttLa p1tcK1 p1tcK2) {c c' : ℂ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) {D : S2 → S2} (hD : ∀ y, D (p1nc1Sc c' y) = p1nc1Sc c (p1tcD p y)) (y : S2) :
    p1Mob (p1ncDA p c c') y = D y := by
  obtain ⟨y', rfl⟩ := p1nc1Sc_surj c' y
  rw [p1ncDA_scale hp hc hc', hD]

/-! ## 2. The parameters `((κ₁, κ₂, d₊, d₋), (c′, c))` -/

/-- The space of the parameters `((κ₁, κ₂, d₊, d₋), (c′, c))`. -/
abbrev P1ncW : Type := P1tcW × (ℂ × ℂ)

/-- The coefficients of the neck. -/
def p1ncJ (q : ℂ × P1ncW) : ℂ × P1tcW := (q.1, q.2.1)

lemma p1ncJ_smooth : ContDiff ℝ ∞ p1ncJ := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)

/-- The map `D_A` as a function of the parameters. -/
def p1ncCA (q : ℂ × P1ncW) : p1Conf3 := p1ncDA (p1ncJ q) q.2.2.2 q.2.2.1

/-- The set of parameters where all maps are defined. -/
def p1ncL : Set (ℂ × P1ncW) :=
  {q | p1ncJ q ∈ p1ttLa p1tcK1 p1tcK2 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0}

lemma p1ncL_isOpen : IsOpen p1ncL := by
  have h1 := (p1tt_families p1tc_smooth.1 p1tc_smooth.2.1 p1tc_smooth.2.2.1
    p1tc_smooth.2.2.2).1.preimage p1ncJ_smooth.continuous
  exact h1.inter ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const))

lemma p1ncCA_smooth {q : ℂ × P1ncW} (h : q ∈ p1ncL) :
    ContMDiffAt 𝓘(ℝ, ℂ × P1ncW) p1I3 ∞ p1ncCA q := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨s1, s2, s3, -⟩ := p1tc_smooth
  have t1 := s1.comp p1ncJ_smooth
  have t2 := s2.comp p1ncJ_smooth
  have t3 := s3.comp p1ncJ_smooth
  have c1 : ContDiff ℝ ∞ fun q : ℂ × P1ncW => q.2.2.1 := by fun_prop
  have c2 : ContDiff ℝ ∞ fun q : ℂ × P1ncW => q.2.2.2 := by fun_prop
  have c3 : ContDiff ℝ ∞ fun q : ℂ × P1ncW => sdnl_cZ (p1ncJ q).1 :=
    sdnl_contDiff_cZ.comp contDiff_fst
  exact p1tt_contMDiffAt_GhT
    (p1cc_div (c2.contDiffAt.mul (ContDiffAt.cexp (contDiffAt_const.mul t3.contDiffAt)))
      c1.contDiffAt h2)
    ((t1.contDiffAt.mul c3.contDiffAt).mul c1.contDiffAt) (p1cc_div t2.contDiffAt c1.contDiffAt h2)
    (div_ne_zero (mul_ne_zero h3 (Complex.exp_ne_zero _)) h2) (p1ncDA_det h1 h2)

/-- **The neck coefficients on the larger parameter space.** -/
theorem p1nc1_coef (v₀ : P1ncW) : P1tc1Coef v₀ (fun q => p1tcB (p1ncJ q))
    (fun q => p1tcK1 (p1ncJ q)) (fun q => p1tcK2 (p1ncJ q)) (fun q => p1tcDp (p1ncJ q))
    (fun q => p1tcDm (p1ncJ q)) (‖v₀.1‖ + 1) (Metric.ball v₀.1 1 ×ˢ Metric.ball v₀.2 1) := by
  have H := p1tc1_coef v₀.1
  have hJ := p1ncJ_smooth
  refine ⟨H.k1_smooth.comp hJ, H.k2_smooth.comp hJ, H.dp_smooth.comp hJ, H.dm_smooth.comp hJ,
    H.M_nonneg, ⟨_, (isCompact_closedBall v₀.1 1).prod (isCompact_closedBall v₀.2 1),
      prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall⟩,
    ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩, fun h hh => ?_⟩
  obtain ⟨ε, hε, K⟩ := H.hyp h hh
  have hm : ∀ q ∈ tr257_dom ε (Metric.ball v₀.1 1 ×ˢ Metric.ball v₀.2 1),
      p1ncJ q ∈ tr257_dom ε (Metric.ball v₀.1 1) := fun q hq => ⟨hq.1, hq.2.1⟩
  exact ⟨ε, hε,
    { h_pos := K.h_pos
      ε_pos := K.ε_pos
      ε_le := K.ε_le
      isOpen_V := Metric.isOpen_ball.prod Metric.isOpen_ball
      b_smooth := K.b_smooth.comp hJ.contDiffOn hm
      b_zero := fun v hv => K.b_zero v.1 hv.1
      b_lt := fun q hq => K.b_lt _ (hm q hq)
      b_ne := fun q hq h => K.b_ne _ (hm q hq) h
      k1_smooth := K.k1_smooth.comp hJ
      k2_smooth := K.k2_smooth.comp hJ
      dp_smooth := K.dp_smooth.comp hJ
      dm_smooth := K.dm_smooth.comp hJ
      cb := fun q hq => K.cb _ (hm q hq)
      M_nonneg := K.M_nonneg
      k1_le := fun q hq => K.k1_le _ (hm q hq)
      k2_le := fun q hq => K.k2_le _ (hm q hq)
      dp_le := fun q hq => K.dp_le _ (hm q hq)
      dm_le := fun q hq => K.dm_le _ (hm q hq)
      small := K.small
      big := K.big }⟩

/-- **The parameters from sc-smooth neck coefficients.** -/
theorem p1nc1_pack {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    {a c c' : S 0 → ℂ} {P : S 0 → ℂ × P1tcW}
    (hPs : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U P)
    (hcs : IsScSmooth (F := ScBanach.const ℂ) U c) (hcs' : IsScSmooth (F := ScBanach.const ℂ) U c')
    (hc : ∀ s ∈ U, c s ≠ 0) (hc' : ∀ s ∈ U, c' s ≠ 0) (hP₀ : (P s₀).1 = 0)
    (hla : ∀ s ∈ U, P s ∈ p1ttLa p1tcK1 p1tcK2) (hB : ∀ s ∈ U, p1tcB (P s) = a s)
    (hz : ∀ s ∈ U, a s = 0 ↔ (P s).1 = 0) :
    P1ncPar U s₀ a c c' (fun s => ((P s).1, ((P s).2, (c' s, c s)))) (fun q => p1tcB (p1ncJ q))
      (fun q => p1tcK1 (p1ncJ q)) (fun q => p1tcK2 (p1ncJ q)) (fun q => p1tcDp (p1ncJ q))
      (fun q => p1tcDm (p1ncJ q)) (‖(P s₀).2‖ + 1)
      (Metric.ball (P s₀).2 1 ×ˢ Metric.ball (c' s₀, c s₀) 1) p1ncL p1ncCA := by
  have hUd := p1nsi_isScDomain hU
  exact
    { isOpen := hU
      mem := hs₀
      P_smooth := by
        have e1 := p1cc_sm_comp (f := fun v : ℂ × P1tcW => (v.1, (v.2, ((0 : ℂ), (0 : ℂ)))))
          (by fun_prop) hU hPs
        have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), ((0 : P1tcW), (v, (0 : ℂ)))))
          (by fun_prop) hU hcs'
        have e3 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), ((0 : P1tcW), ((0 : ℂ), v))))
          (by fun_prop) hU hcs
        refine IsScSmooth.congr hUd (fun s _ => ?_) ((e1.add hUd e2).add hUd e3)
        change ((P s).1 + 0 + 0, ((P s).2 + 0 + 0, (0 + c' s + 0, 0 + 0 + c s))) = _
        simp only [add_zero, zero_add]
      P_zero := hP₀
      coef := p1nc1_coef ((P s₀).2, (c' s₀, c s₀))
      Λ_open := p1ncL_isOpen
      cA_smooth := fun q hq => p1ncCA_smooth hq
      c'_smooth := hcs'
      c'_ne := hc'
      P_mem := fun s hs => ⟨hla s hs, hc' s hs, hc s hs⟩
      P_la := fun s hs => hla s hs
      P_bf := fun s hs => hB s hs
      zero := hz
      scale := fun s hs y => p1ncDA_scale (hla s hs) (hc s hs) (hc' s hs) y }

end GWMemoir
