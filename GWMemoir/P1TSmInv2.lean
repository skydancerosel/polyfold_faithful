import GWMemoir.P1TSmInv1

/-!
# The inverse chart map `Ψ_sm → T`: the pointwise data and the coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169) and Lemma 3.17
(pp. 72–74), for the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

This is `GWMemoir.P1NSmInv15` with the gluing parameter `a` replaced by the two parameters
`(a, κ)` and `Θ_a⁻¹` by `Θ_T(a, κ)⁻¹` (`GWMemoir.P1TSmInv1`).  At a point `(p, ξ)` of the smooth
chart with parameters `(a, κ)`, the glued map of the inverse must be (`p1tst_tau_iff_gl`)
`T'(y') = M_c⁻¹ M_p ex(ι Θ_T⁻¹(y') + V(y'))`, `V(y') = ι ξ(Θ_T⁻¹ y')`.

* `P1tvQ`: the point space `((a, κ), π, x, V)`;
* `p1tvFv`, `p1tvZv`: the far field read in the chart at `z` and the neck field, as for
  `N_s` (`p1neFv`, `p1neZv`); **`contDiffAt_p1tvFv`**, **`contDiffAt_p1tvZv`**: `C^∞` where
  `0 < |a| < 1/2`, `P1TripLam l κ`, `π` lies in the chart target, `ι Θ_T⁻¹(y') + V ≠ 0` and
  `1 + ⟪c(y'), T'⟫ ≠ 0`;
* **`contDiff_p1tvH`**, `p1tvCoef`: with cut-offs, the coefficients of the composition operator
  with `d = 10` parameters (the encoding `p1tsEnc` of `((a, κ), π)`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The pointwise data -/

/-- **The point space of the inverse at `D₁₂₃`**: `((a, κ), π, x, V)`. -/
abbrev P1tvQ := (ℂ × ℂ) × (E2 × E2 × E2) × E2 × E3

/-- The parameter set `0 < |a| < 1/2`, `P1TripLam l κ`. -/
abbrev p1tvΛ (l : ℂ) : Set (ℂ × ℂ) := t4kΛ ×ˢ {κ | P1TripLam l κ}

lemma isOpen_p1tvΛ (l : ℂ) : IsOpen (p1tvΛ l) := isOpen_t4kΛ.prod (p1cet_isOpen_lam l)

section Pt

variable (l : ℂ) (c p₀ : p1Conf3) (z : S2)

/-- The point `y' = ψ_z⁻¹(x)`. -/
abbrev p1tvY (q : P1tvQ) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1

/-- The point `Θ_T⁻¹(y')`. -/
abbrev p1tvYb (q : P1tvQ) : S2 := p1tsThif l (q.1.1, q.1.2, p1tvY z q)

/-- `ι Θ_T⁻¹(y') + V`. -/
def p1tvE (q : P1tvQ) : E3 := ((p1tvYb l z q : S2) : E3) + q.2.2.2

/-- `⟪ι Θ_T⁻¹(y'), ι Θ_T⁻¹(y') + V⟫`. -/
def p1tvI (q : P1tvQ) : ℝ := inner ℝ ((p1tvYb l z q : S2) : E3) (p1tvE l z q)

/-- **The target point** `T' = M_c⁻¹ M_{p(π)} N(ι Θ_T⁻¹(y') + V)`. -/
def p1tvT (q : P1tvQ) : S2 := p1MobInv c (p1Mob (p1nsiCf p₀ q.2.1) (retr (p1tvE l z q)))

/-- `1 + ⟪c(y'), T'⟫`. -/
def p1tvM (q : P1tvQ) : ℝ := 1 + inner ℝ (mmCn z q.2.2.1) ((p1tvT l c p₀ z q : S2) : E3)

/-- **The far field read in the chart at `z`**: `(1 - θ(y')) Γ_{y' → z} ex_{y'}⁻¹(T')`. -/
def p1tvFv (q : P1tvQ) : E2 :=
  (1 - p1neTh (p1tvY z q)) • lbM z q.2.2.1 (mmSD (mmCn z q.2.2.1,
    p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1),
    p1lS (mmCn z q.2.2.1) ((p1tvT l c p₀ z q : S2) : E3) -
      p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)))

/-- **The neck field**: `θ'(y') (φ(T') - b_a(y') φ(y'))`, `φ` the chart at `e₂`. -/
def p1tvZv (q : P1tvQ) : E2 :=
  p1neTh' (p1tvY z q) • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1tvT l c p₀ z q) -
    nodeSec_b stdCutoff (glLength q.1.1) (nodeU_chart (p1tvY z q)) •
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1tvY z q))

lemma p1tv_contDiff_x : ContDiff ℝ ∞ (fun q : P1tvQ => q.2.2.1) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)

lemma contMDiffAt_p1tvY (q : P1tvQ) : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (p1tvY z) q :=
  (contMDiff_s2_symm z).contMDiffAt.comp q p1tv_contDiff_x.contMDiff.contMDiffAt

variable {l} in
lemma contMDiffAt_p1tvYb {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l) :
    ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (p1tvYb l z) q := by
  have hp : ContMDiffAt 𝓘(ℝ, P1tvQ) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) ∞
      (fun q : P1tvQ => (q.1.1, q.1.2, p1tvY z q)) q :=
    (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prodMk
      ((contDiff_snd.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (contMDiffAt_p1tvY z q))
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) (g := p1tsThif l) q
    (contMDiffAt_p1tsThif l ha.1 ha.2 _) hp

variable {l} in
lemma contDiffAt_p1tvYb {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l) :
    ContDiffAt ℝ ∞ (fun q : P1tvQ => ((p1tvYb l z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1tvYb z ha))

variable {l} in
lemma contDiffAt_p1tvE {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l) : ContDiffAt ℝ ∞ (p1tvE l z) q :=
  (contDiffAt_p1tvYb z ha).add (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

variable {l} in
lemma contDiffAt_p1tvI {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l) : ContDiffAt ℝ ∞ (p1tvI l z) q :=
  (contDiffAt_p1tvYb z ha).inner ℝ (contDiffAt_p1tvE z ha)

lemma p1tvE_ne_of_I {q : P1tvQ} (h : p1tvI l z q ≠ 0) : p1tvE l z q ≠ 0 := fun h0 => by
  apply h
  rw [p1tvI, h0, inner_zero_right]

variable {l} in
theorem contMDiffAt_p1tvT {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1tvE l z q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (p1tvT l c p₀ z) q := by
  have hr : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (fun q => retr (p1tvE l z q)) q :=
    (ncM_contMDiffAt_retr hE).comp q (contDiffAt_p1tvE z ha).contMDiffAt
  have hc : ContMDiffAt 𝓘(ℝ, P1tvQ) p1I3 ∞ (fun q : P1tvQ => p1nsiCf p₀ q.2.1) q :=
    ((contMDiffOn_extChartAt_symm (I := p1I3) (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hw)).comp q
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have hpr : ContMDiffAt 𝓘(ℝ, P1tvQ) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : P1tvQ => ((p1nsiCf p₀ q.2.1, retr (p1tvE l z q)) : p1Conf3 × S2)) q :=
    hc.prodMk hr
  have hm : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : P1tvQ => ((p1nsiCf p₀ q.2.1, retr (p1tvE l z q)) : p1Conf3 × S2))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q contMDiff_p1Mob.contMDiffAt hpr
  have h := (contMDiff_p1MobInv_left c).contMDiffAt.comp q hm
  exact h

variable {l} in
lemma contDiffAt_p1tvT {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1tvE l z q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => ((p1tvT l c p₀ z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1tvT c p₀ z ha hw hE))

lemma contDiffAt_p1tvCn (q : P1tvQ) :
    ContDiffAt ℝ ∞ (fun q : P1tvQ => mmCn z q.2.2.1) q :=
  (contDiffAt_mmCn z _).comp q p1tv_contDiff_x.contDiffAt

variable {l} in
lemma contDiffAt_p1tvM {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1tvE l z q ≠ 0) :
    ContDiffAt ℝ ∞ (p1tvM l c p₀ z) q :=
  contDiffAt_const.add ((contDiffAt_p1tvCn z q).inner ℝ (contDiffAt_p1tvT c p₀ z ha hw hE))

variable {l} in
/-- **The far field is `C^∞`** where `0 < |a| < 1/2`, `P1TripLam l κ`, `π` is in the chart
target, `ι Θ_T⁻¹ y' + V ≠ 0` and `T' ≠ -c(y')`. -/
theorem contDiffAt_p1tvFv {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1tvE l z q ≠ 0)
    (hM : p1tvM l c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1tvFv l c p₀ z) q := by
  have hx := p1tv_contDiff_x
  have hCn := contDiffAt_p1tvCn z q
  have hQ : ContDiffAt ℝ ∞ (fun q : P1tvQ => s2Inc z q.2.2.1) q :=
    ((contDiff_s2Inc z).comp hx).contDiffAt
  have hT := contDiffAt_p1tvT c p₀ z ha hw hE
  have hS1 : ContDiffAt ℝ ∞
      (fun q : P1tvQ => p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1tvQ => (mmCn z q.2.2.1, s2Inc z q.2.2.1)) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, s2Inc z q.2.2.1)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞
      (fun q : P1tvQ => p1lS (mmCn z q.2.2.1) ((p1tvT l c p₀ z q : S2) : E3)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1tvQ => (mmCn z q.2.2.1, ((p1tvT l c p₀ z q : S2) : E3))) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, ((p1tvT l c p₀ z q : S2) : E3))) hM)
      (hCn.prodMk hT)
  have hSD := contDiff_mmSD.contDiffAt.comp q (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM z).comp hx).contDiffAt.clm_apply hSD
  have hθ : ContDiffAt ℝ ∞ (fun q => 1 - p1neTh (p1tvY z q)) q :=
    contDiffAt_const.sub (contMDiffAt_iff_contDiffAt.1
      ((contMDiff_p1nsCut _ _).contMDiffAt.comp q (contMDiffAt_p1tvY z q)))
  exact hθ.smul hL

variable {l} in
/-- **The neck field is `C^∞`** under the hypotheses of `contDiffAt_p1tvFv`. -/
theorem contDiffAt_p1tvZv {q : P1tvQ} (ha : q.1 ∈ p1tvΛ l)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1tvE l z q ≠ 0)
    (hM : p1tvM l c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1tvZv l c p₀ z) q := by
  by_cases hy : p1nsHt (p1tvY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1tvY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1tvY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1tvY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1tvY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1tvZv, h0, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq (q := (0, q.2)) z hy
    have hT2 : p1tvT l c p₀ z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1tvM, show mmCn z q.2.2.1 = ((pt 2 : S2) : E3) from hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hy2 : p1tvY z q ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hsrc : p1tvT l c p₀ z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1tvT l c p₀ z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1tvT c p₀ z ha hw hE)
    have hp : ContMDiffAt 𝓘(ℝ, P1tvQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : P1tvQ => (q.1.1, p1tvY z q)) q :=
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (contMDiffAt_p1tvY z q)
    have hbφ := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1.1 hy2).comp q hp
    have hθ := (contMDiff_p1nsCut (1 / 2) (3 / 5)).contMDiffAt.comp q (contMDiffAt_p1tvY z q)
    exact contMDiffAt_iff_contDiffAt.1 (hθ.smul (hφT.sub hbφ))

end Pt

/-! ## 2. The coefficients -/

section Coef

variable {l : ℂ} {c p₀ : p1Conf3} {z : S2}

/-- The parameters `((a, κ), π)` with `0 < |a| < 1/2`, `P1TripLam l κ` and `π` in the chart
target at `p₀`. -/
def p1tvLamU (l : ℂ) (p₀ : p1Conf3) : Set ((ℂ × ℂ) × (E2 × E2 × E2)) :=
  {u | u.1 ∈ p1tvΛ l ∧ u.2 ∈ (extChartAt p1I3 p₀).target}

lemma isOpen_p1tvLamU (l : ℂ) (p₀ : p1Conf3) : IsOpen (p1tvLamU l p₀) :=
  ((isOpen_p1tvΛ l).preimage continuous_fst).inter
    ((isOpen_extChartAt_target p₀).preimage continuous_snd)

variable (l c p₀ z) in
/-- **The cut-off product**: `ρ(u) ρ_K(⟪ι Θ_T⁻¹ y', E⟫) σ_m(1 + ⟪c(y'), T'⟫) e_k*(f)`. -/
def p1tvH (ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (m : ℝ) (f : P1tvQ → E2)
    (k : Fin (Module.finrank ℝ E2)) (q : P1tvQ) : ℝ :=
  ρ (q.1, q.2.1) * (p1nsRK (p1tvI l z q) * (p1nsSig m (p1tvM l c p₀ z q) * crd k (f q)))

/-- The hypotheses under which a value function is smooth. -/
def P1tvSmooth (l : ℂ) (c p₀ : p1Conf3) (z : S2) (f : P1tvQ → E2) : Prop :=
  ∀ q : P1tvQ, q.1 ∈ p1tvΛ l → q.2.1 ∈ (extChartAt p1I3 p₀).target → p1tvE l z q ≠ 0 →
    p1tvM l c p₀ z q ≠ 0 → ContDiffAt ℝ ∞ f q

lemma p1tvFv_smooth : P1tvSmooth l c p₀ z (p1tvFv l c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1tvFv c p₀ z ha hw hE hM

lemma p1tvZv_smooth : P1tvSmooth l c p₀ z (p1tvZv l c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1tvZv c p₀ z ha hw hE hM

/-- **The cut-off product is `C^∞`** for `ρ` smooth with support in `p1tvLamU`, `m > 0` and a
value function smooth under `P1tvSmooth`. -/
theorem contDiff_p1tvH {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1tvLamU l p₀) {m : ℝ} (hm : 0 < m) {f : P1tvQ → E2}
    (hf : P1tvSmooth l c p₀ z f) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1tvH l c p₀ z ρ m f k) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hpr : Continuous fun q : P1tvQ => (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  by_cases h1 : (q.1, q.2.1) ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ne_eventually_zero hpr.continuousAt h1 _
  have hU := hρs h1
  have ha : q.1 ∈ p1tvΛ l := hU.1
  have hw : q.2.1 ∈ (extChartAt p1I3 p₀).target := hU.2
  have hI := contDiffAt_p1tvI z ha
  by_cases h2 : p1tvI l z q ∈ tsupport p1nsRK
  swap
  · have e := p1ne_eventually_zero hI.continuousAt h2 (fun q => p1nsSig m (p1tvM l c p₀ z q) *
      crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1tvH, show p1nsRK (p1tvI l z q') * _ = 0 from hq', mul_zero]
  have hI0 : p1tvI l z q ≠ 0 := by
    have := tsupport_p1nsRK h2
    simp only [mem_Ici] at this
    intro h0; rw [h0] at this; norm_num at this
  have hE := p1tvE_ne_of_I l z hI0
  have hM := contDiffAt_p1tvM c p₀ z ha hw hE
  by_cases h3 : p1tvM l c p₀ z q ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ne_eventually_zero hM.continuousAt h3 (fun q => crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1tvH, show p1nsSig m (p1tvM l c p₀ z q') * _ = 0 from hq', mul_zero, mul_zero]
  have hM0 : p1tvM l c p₀ z q ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hfq := hf q ha hw hE hM0
  have hcrd : ContDiffAt ℝ ∞ (fun q => crd k (f q)) q :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp q hfq
  have hρq : ContDiffAt ℝ ∞ (fun q : P1tvQ => ρ (q.1, q.2.1)) q :=
    hρ.contDiffAt.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact hρq.mul ((contDiff_p1nsRK.contDiffAt.comp q hI).mul
    (((contDiff_p1nsSig m).contDiffAt.comp q hM).mul hcrd))

/-! ### The coefficients of the composition operator -/

/-- The point `((a, κ), π, x, V)` read from a point of the coefficients in the disc `(z, ε)`. -/
def p1tvData (z : S2) (ε : ℝ) (P : P1tsPS) : P1tvQ :=
  ((p1tsEnc.symm (p1tsLamOf P)).1, (p1tsEnc.symm (p1tsLamOf P)).2, p1nsPl z ε (p1tsPtOf P),
    p1tsAOf P)

lemma contDiff_p1tvData (z : S2) (ε : ℝ) : ContDiff ℝ ∞ (p1tvData z ε) := by
  have hdec : ContDiff ℝ ∞ fun P : P1tsPS => p1tsEnc.symm (p1tsLamOf P) :=
    p1tsEnc.symm.contDiff.comp p1tsLamOf.contDiff
  exact (contDiff_fst.comp hdec).prodMk ((contDiff_snd.comp hdec).prodMk
    (((contDiff_p1nsPl z ε).comp p1tsPtOf.contDiff).prodMk p1tsAOf.contDiff))

variable (l c p₀) in
/-- **The coefficients of the inverse at `D₁₂₃`** for a family of value functions `f z` (one for
each centre `z`), in the disc `i`: `χ(p) · p1tvH (f zᵢ) (data)`. -/
def p1tvCoef (As : SectionAtlas (E := E2) sphere3 ncMU)
    {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tvLamU l p₀)
    {m : ℝ} (hm : 0 < m) (f : S2 → P1tvQ → E2) (hf : ∀ z, P1tvSmooth l c p₀ z (f z)) :
    P1nsCoef As 10 where
  g i k P := chiP (p1tsPtOf P) *
    p1tvH l c p₀ (As.center i) ρ m (f (As.center i)) k (p1tvData (As.center i) (As.ε i) P)
  cd i k := (contDiff_chiP.comp p1tsPtOf.contDiff).mul
    ((contDiff_p1tvH hρ hρs hm (hf (As.center i)) k).comp (contDiff_p1tvData _ _))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

end Coef

end GWMemoir
