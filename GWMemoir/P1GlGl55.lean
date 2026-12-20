import GWMemoir.P1GlGl54

/-!
# The corner charts at glued points into a model at a smooth centre: the coefficients of the
inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl54`.

The analogue of `GWMemoir.P1GlGl42` for the corner charts, with the two gluing parameters
`(a₁, a₂)` and `Θ_C = Θ_C(a₁, a₂)` in place of `(a, κ)` and `Θ_T` (the pointwise data as in
`GWMemoir.P1CSmInv2`, with the centre `u` in place of the identity and without the chart of
`Conf₃`):

* the target point `T' = M_c⁻¹ N(ι u(Θ_C⁻¹ y') + V)` (`p1g55T`), the far field `p1g55Fv`, the
  neck field of the first neck `p1g55Zv` and the field `p1g55Wv` of the second neck, `C^∞`
  where `(a₁, a₂) ∈ t4kΛ²`, `ι u(Θ_C⁻¹ y') + V ≠ 0` and `T' ≠ -c(y')`;
* the coefficients `p1g55Coef` (`d = 10`, read through `p1tvData`);
* the target map `p1g55Tg τ c u a₁ a₂ ξ y = M_c⁻¹ ex(u(Θ_C⁻¹ y), ξ(Θ_C⁻¹ y))` and the input
  section `p1g55V`; at the actual data the pointwise functions are these fields;
* **`p1g55_far_isRep`**, **`p1g55_neck_isRep`**, **`p1g55_w_isRep`**: the output blocks represent
  the far field `p1neFarT T'`, the neck field `p1neZtT a₁ T'` and the field `p1cvWT a₁ T'`;
* **`p1g55_exists_xiFam`**: the family `ξ ↦ (y ↦ ι_{u(Θ_C⁻¹ y)} ξ(Θ_C⁻¹ y))` near every
  `(a₁⁰, a₂⁰)` (`p1csi_exists_thiFam` composed with `p1g29Mi`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The pointwise data -/

section Pt

variable (τ : Equiv.Perm (Fin 3)) (c : p1Conf3) {uC : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (z : S2)

variable (uC) in
/-- The base point `u(Θ_C⁻¹(y'))`. -/
abbrev p1g55Yb (q : P1tvQ) : S2 := uC (p1cvYb τ z q)

variable (uC) in
/-- `ι u(Θ_C⁻¹(y')) + V`. -/
def p1g55E (q : P1tvQ) : E3 := ((p1g55Yb τ uC z q : S2) : E3) + q.2.2.2

variable (uC) in
/-- `⟪ι u(Θ_C⁻¹(y')), ι u(Θ_C⁻¹(y')) + V⟫`. -/
def p1g55I (q : P1tvQ) : ℝ := inner ℝ ((p1g55Yb τ uC z q : S2) : E3) (p1g55E τ uC z q)

variable (uC) in
/-- **The target point** `T' = M_c⁻¹ N(ι u(Θ_C⁻¹(y')) + V)`. -/
def p1g55T (q : P1tvQ) : S2 := p1MobInv c (retr (p1g55E τ uC z q))

variable (uC) in
/-- `1 + ⟪c(y'), T'⟫`. -/
def p1g55M (q : P1tvQ) : ℝ := 1 + inner ℝ (mmCn z q.2.2.1) ((p1g55T τ c uC z q : S2) : E3)

variable (uC) in
/-- **The far field read in the chart at `z`.** -/
def p1g55Fv (q : P1tvQ) : E2 :=
  (1 - p1neTh (p1tvY z q)) • lbM z q.2.2.1 (mmSD (mmCn z q.2.2.1,
    p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1),
    p1lS (mmCn z q.2.2.1) ((p1g55T τ c uC z q : S2) : E3) -
      p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)))

variable (uC) in
/-- **The neck field**: `θ'(y') (φ(T') - b_a(y') φ(y'))`. -/
def p1g55Zv (q : P1tvQ) : E2 :=
  p1neTh' (p1tvY z q) • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1g55T τ c uC z q) -
    nodeSec_b stdCutoff (glLength q.1.1) (nodeU_chart (p1tvY z q)) •
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1tvY z q))

include hu in
lemma contDiffAt_p1g55Yb {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) :
    ContDiffAt ℝ ∞ (fun q : P1tvQ => ((p1g55Yb τ uC z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q
      (hu.contMDiffAt.comp q (contMDiffAt_p1cvYb z ha)))

include hu in
lemma contDiffAt_p1g55E {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) : ContDiffAt ℝ ∞ (p1g55E τ uC z) q :=
  (contDiffAt_p1g55Yb τ hu z ha).add
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

include hu in
lemma contDiffAt_p1g55I {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) : ContDiffAt ℝ ∞ (p1g55I τ uC z) q :=
  (contDiffAt_p1g55Yb τ hu z ha).inner ℝ (contDiffAt_p1g55E τ hu z ha)

lemma p1g55E_ne_of_I {q : P1tvQ} (h : p1g55I τ uC z q ≠ 0) : p1g55E τ uC z q ≠ 0 := fun h0 => by
  apply h
  rw [p1g55I, h0, inner_zero_right]

include hu in
theorem contMDiffAt_p1g55T {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) (hE : p1g55E τ uC z q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (p1g55T τ c uC z) q := by
  have hr : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (fun q => retr (p1g55E τ uC z q)) q :=
    (ncM_contMDiffAt_retr hE).comp q (contDiffAt_p1g55E τ hu z ha).contMDiffAt
  exact (contMDiff_p1MobInv_left c).contMDiffAt.comp q hr

include hu in
lemma contDiffAt_p1g55T {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) (hE : p1g55E τ uC z q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => ((p1g55T τ c uC z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1g55T τ c hu z ha hE))

include hu in
lemma contDiffAt_p1g55M {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) (hE : p1g55E τ uC z q ≠ 0) :
    ContDiffAt ℝ ∞ (p1g55M τ c uC z) q :=
  contDiffAt_const.add ((contDiffAt_p1tvCn z q).inner ℝ (contDiffAt_p1g55T τ c hu z ha hE))

include hu in
/-- **The far field is `C^∞`** where `0 < |a₁|, |a₂| < 1/2`, `ι u(Θ_C⁻¹ y') + V ≠ 0` and
`T' ≠ -c(y')`. -/
theorem contDiffAt_p1g55Fv {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) (hE : p1g55E τ uC z q ≠ 0)
    (hM : p1g55M τ c uC z q ≠ 0) : ContDiffAt ℝ ∞ (p1g55Fv τ c uC z) q := by
  have hx := p1tv_contDiff_x
  have hCn := contDiffAt_p1tvCn z q
  have hQ : ContDiffAt ℝ ∞ (fun q : P1tvQ => s2Inc z q.2.2.1) q :=
    ((contDiff_s2Inc z).comp hx).contDiffAt
  have hT := contDiffAt_p1g55T τ c hu z ha hE
  have hS1 : ContDiffAt ℝ ∞
      (fun q : P1tvQ => p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1tvQ => (mmCn z q.2.2.1, s2Inc z q.2.2.1)) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, s2Inc z q.2.2.1)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞
      (fun q : P1tvQ => p1lS (mmCn z q.2.2.1) ((p1g55T τ c uC z q : S2) : E3)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1tvQ => (mmCn z q.2.2.1, ((p1g55T τ c uC z q : S2) : E3))) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, ((p1g55T τ c uC z q : S2) : E3))) hM)
      (hCn.prodMk hT)
  have hSD := contDiff_mmSD.contDiffAt.comp q (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM z).comp hx).contDiffAt.clm_apply hSD
  have hθ : ContDiffAt ℝ ∞ (fun q => 1 - p1neTh (p1tvY z q)) q :=
    contDiffAt_const.sub (contMDiffAt_iff_contDiffAt.1
      ((contMDiff_p1nsCut _ _).contMDiffAt.comp q (contMDiffAt_p1tvY z q)))
  exact hθ.smul hL

include hu in
/-- **The neck field is `C^∞`** under the hypotheses of `contDiffAt_p1g55Fv`. -/
theorem contDiffAt_p1g55Zv {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) (hE : p1g55E τ uC z q ≠ 0)
    (hM : p1g55M τ c uC z q ≠ 0) : ContDiffAt ℝ ∞ (p1g55Zv τ c uC z) q := by
  by_cases hy : p1nsHt (p1tvY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1tvY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1tvY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1tvY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1tvY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1g55Zv, h0, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq (q := (0, q.2)) z hy
    have hT2 : p1g55T τ c uC z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1g55M, show mmCn z q.2.2.1 = ((pt 2 : S2) : E3) from hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hy2 : p1tvY z q ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hsrc : p1g55T τ c uC z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1g55T τ c uC z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1g55T τ c hu z ha hE)
    have hp : ContMDiffAt 𝓘(ℝ, P1tvQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : P1tvQ => (q.1.1, p1tvY z q)) q :=
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (contMDiffAt_p1tvY z q)
    have hbφ := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1.1 hy2).comp q hp
    have hθ := (contMDiff_p1nsCut (1 / 2) (3 / 5)).contMDiffAt.comp q (contMDiffAt_p1tvY z q)
    exact contMDiffAt_iff_contDiffAt.1 (hθ.smul (hφT.sub hbφ))

variable (uC) in
/-- **The field of the second neck, in the variable `y'`**: `θ₂(S_{a₁}⁻¹ y') θ'(y') φ(T')`. -/
def p1g55Wv (q : P1tvQ) : E2 :=
  (p1csTh1 (p1tsSif (q.1.1, p1tvY z q)) * p1neTh' (p1tvY z q)) •
    extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1g55T τ c uC z q)

include hu in
/-- **The field of the second neck is `C^∞`** under the hypotheses of `contDiffAt_p1g55Fv`. -/
theorem contDiffAt_p1g55Wv {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) (hE : p1g55E τ uC z q ≠ 0)
    (hM : p1g55M τ c uC z q ≠ 0) : ContDiffAt ℝ ∞ (p1g55Wv τ c uC z) q := by
  by_cases hy : p1nsHt (p1tvY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1tvY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1tvY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1tvY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1tvY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1g55Wv, h0, mul_zero, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq (q := (0, q.2)) z hy
    have hT2 : p1g55T τ c uC z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1g55M, show mmCn z q.2.2.1 = ((pt 2 : S2) : E3) from hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hsrc : p1g55T τ c uC z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1g55T τ c uC z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1g55T τ c hu z ha hE)
    have hp : ContMDiffAt 𝓘(ℝ, P1tvQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : P1tvQ => (q.1.1, p1tvY z q)) q :=
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (contMDiffAt_p1tvY z q)
    have hS : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
        (fun q : P1tvQ => p1tsSif (q.1.1, p1tvY z q)) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1tsSif) q
        (contMDiffAt_p1tsSif ha.1 _) hp
    have hθ₂ := (contMDiff_p1nsCut (-9 / 10) (-1 / 2)).contMDiffAt.comp q hS
    have hθ := (contMDiff_p1nsCut (1 / 2) (3 / 5)).contMDiffAt.comp q (contMDiffAt_p1tvY z q)
    exact contMDiffAt_iff_contDiffAt.1 ((hθ₂.mul hθ).smul hφT)

end Pt

/-! ## 2. The coefficients -/

section Coef

variable {τ : Equiv.Perm (Fin 3)} {c : p1Conf3} {uC : sphere3.S → S2} {z : S2}

/-- The parameters `((a₁, a₂), w)` with `0 < |a₁|, |a₂| < 1/2`. -/
def p1g55LamU : Set ((ℂ × ℂ) × (E2 × E2 × E2)) := {w | w.1 ∈ p1cvΛ}

lemma isOpen_p1g55LamU : IsOpen p1g55LamU :=
  isOpen_p1cvΛ.preimage continuous_fst

variable (τ c uC z) in
/-- **The cut-off product**: `ρ(a, w) ρ_K(⟪ι u(Θ_C⁻¹ y'), E⟫) σ_m(1 + ⟪c(y'), T'⟫) e_k*(f)`. -/
def p1g55H (ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (m : ℝ) (f : P1tvQ → E2)
    (k : Fin (Module.finrank ℝ E2)) (q : P1tvQ) : ℝ :=
  ρ (q.1, q.2.1) * (p1nsRK (p1g55I τ uC z q) * (p1nsSig m (p1g55M τ c uC z q) * crd k (f q)))

/-- The hypotheses under which a value function is smooth. -/
def P1g55Smooth (τ : Equiv.Perm (Fin 3)) (c : p1Conf3) (uC : sphere3.S → S2) (z : S2)
    (f : P1tvQ → E2) : Prop :=
  ∀ q : P1tvQ, q.1 ∈ p1cvΛ → p1g55E τ uC z q ≠ 0 → p1g55M τ c uC z q ≠ 0 → ContDiffAt ℝ ∞ f q

lemma p1g55Fv_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) :
    P1g55Smooth τ c uC z (p1g55Fv τ c uC z) := fun _ ha hE hM =>
  contDiffAt_p1g55Fv τ c hu z ha hE hM

lemma p1g55Zv_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) :
    P1g55Smooth τ c uC z (p1g55Zv τ c uC z) := fun _ ha hE hM =>
  contDiffAt_p1g55Zv τ c hu z ha hE hM

lemma p1g55Wv_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) :
    P1g55Smooth τ c uC z (p1g55Wv τ c uC z) := fun _ ha hE hM =>
  contDiffAt_p1g55Wv τ c hu z ha hE hM

/-- **The cut-off product is `C^∞`** for `ρ` smooth with support in `p1g55LamU`, `m > 0` and a
value function smooth under `P1g55Smooth`. -/
theorem contDiff_p1g55H (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
    {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g55LamU) {m : ℝ} (hm : 0 < m) {f : P1tvQ → E2}
    (hf : P1g55Smooth τ c uC z f) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1g55H τ c uC z ρ m f k) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hpr : Continuous fun q : P1tvQ => (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  by_cases h1 : (q.1, q.2.1) ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ne_eventually_zero hpr.continuousAt h1 _
  have ha : q.1 ∈ p1cvΛ := hρs h1
  have hI := contDiffAt_p1g55I τ hu z ha
  by_cases h2 : p1g55I τ uC z q ∈ tsupport p1nsRK
  swap
  · have e := p1ne_eventually_zero hI.continuousAt h2 (fun q => p1nsSig m (p1g55M τ c uC z q) *
      crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1g55H, show p1nsRK (p1g55I τ uC z q') * _ = 0 from hq', mul_zero]
  have hI0 : p1g55I τ uC z q ≠ 0 := by
    have := tsupport_p1nsRK h2
    simp only [mem_Ici] at this
    intro h0; rw [h0] at this; norm_num at this
  have hE := p1g55E_ne_of_I τ z hI0
  have hM := contDiffAt_p1g55M τ c hu z ha hE
  by_cases h3 : p1g55M τ c uC z q ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ne_eventually_zero hM.continuousAt h3 (fun q => crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1g55H, show p1nsSig m (p1g55M τ c uC z q') * _ = 0 from hq', mul_zero, mul_zero]
  have hM0 : p1g55M τ c uC z q ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hfq := hf q ha hE hM0
  have hcrd : ContDiffAt ℝ ∞ (fun q => crd k (f q)) q :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp q hfq
  have hρq : ContDiffAt ℝ ∞ (fun q : P1tvQ => ρ (q.1, q.2.1)) q :=
    hρ.contDiffAt.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact hρq.mul ((contDiff_p1nsRK.contDiffAt.comp q hI).mul
    (((contDiff_p1nsSig m).contDiffAt.comp q hM).mul hcrd))

variable (τ c) in
/-- **The coefficients of the inverse at the centre `u`** for a family of value functions `f z`,
in the disc `i`: `χ(p) · p1g55H (f zᵢ) (data)`. -/
def p1g55Coef (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
    (As : SectionAtlas (E := E2) sphere3 ncMU) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g55LamU) {m : ℝ} (hm : 0 < m)
    (f : S2 → P1tvQ → E2) (hf : ∀ z, P1g55Smooth τ c uC z (f z)) : P1nsCoef As 10 where
  g i k P := chiP (p1tsPtOf P) *
    p1g55H τ c uC (As.center i) ρ m (f (As.center i)) k (p1tvData (As.center i) (As.ε i) P)
  cd i k := (contDiff_chiP.comp p1tsPtOf.contDiff).mul
    ((contDiff_p1g55H hu hρ hρs hm (hf (As.center i)) k).comp (contDiff_p1tvData _ _))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

end Coef

/-! ## 3. The target map and the data -/

section Sec

variable (τ : Equiv.Perm (Fin 3)) (c : p1Conf3) (uC : sphere3.S → S2) (a₁ a₂ : ℂ)
  (ξ : Section E2 sphere3)

/-- **The target map** `T'(y) = M_c⁻¹ ex(u(Θ_C⁻¹ y), ξ(Θ_C⁻¹ y))`. -/
def p1g55Tg (y : S2) : S2 :=
  p1MobInv c (ncM_localAddition.ex ⟨uC (p1csThi τ a₁ a₂ y), ξ (p1csThi τ a₁ a₂ y)⟩)

/-- The input section `y ↦ ι_{u(Θ_C⁻¹ y)} ξ(Θ_C⁻¹ y)`. -/
def p1g55V (y : S2) : E3 := incD (uC (p1csThi τ a₁ a₂ y)) (ξ (p1csThi τ a₁ a₂ y))

lemma p1g55Tg_Th (y : S2) :
    p1g55Tg τ c uC a₁ a₂ ξ (p1csThm τ a₁ a₂ y) =
      p1MobInv c (ncM_localAddition.ex ⟨uC y, ξ y⟩) := by
  rw [p1g55Tg, p1csThi_p1csThm]

variable {a₁ a₂} (z : S2) (ha : (a₁, a₂) ∈ p1cvΛ) (w : E2 × E2 × E2) (x : E2)

include ha in
lemma p1g55T_data :
    p1g55T τ c uC z ((a₁, a₂), w, x, p1g55V τ uC a₁ a₂ ξ (lbq z x)) =
      p1g55Tg τ c uC a₁ a₂ ξ (lbq z x) := by
  unfold p1g55T p1g55E p1g55Yb
  rw [p1cvYb_data τ w z ha x]
  rfl

include ha in
lemma p1g55I_data : p1g55I τ uC z ((a₁, a₂), w, x, p1g55V τ uC a₁ a₂ ξ (lbq z x)) = 1 := by
  unfold p1g55I p1g55E p1g55Yb
  rw [p1cvYb_data τ w z ha x]
  exact ncM_inner_lift _ _

include ha in
lemma p1g55M_data : p1g55M τ c uC z ((a₁, a₂), w, x, p1g55V τ uC a₁ a₂ ξ (lbq z x)) =
    1 + inner ℝ (p1lCen (lbq z x)) ((p1g55Tg τ c uC a₁ a₂ ξ (lbq z x) : S2) : E3) := by
  rw [p1g55M, p1g55T_data τ c uC ξ z ha w x]
  rfl

include ha in
lemma p1g55Fv_data : p1g55Fv τ c uC z ((a₁, a₂), w, x, p1g55V τ uC a₁ a₂ ξ (lbq z x)) =
    tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x)
      (p1neFarT (p1g55Tg τ c uC a₁ a₂ ξ) (lbq z x)) := by
  rw [p1neFarT, map_smul, p1ne_tcc_locInv, p1g55Fv, p1g55T_data τ c uC ξ z ha w x]

include ha in
lemma p1g55Zv_data : p1g55Zv τ c uC z ((a₁, a₂), w, x, p1g55V τ uC a₁ a₂ ξ (lbq z x)) =
    p1neZtT a₁ (p1g55Tg τ c uC a₁ a₂ ξ) (lbq z x) := by
  rw [p1g55Zv, p1g55T_data τ c uC ξ z ha w x]
  rfl

include ha in
lemma p1g55Wv_data : p1g55Wv τ c uC z ((a₁, a₂), w, x, p1g55V τ uC a₁ a₂ ξ (lbq z x)) =
    p1cvWT a₁ (p1g55Tg τ c uC a₁ a₂ ξ) (lbq z x) := by
  rw [p1g55Wv, p1g55T_data τ c uC ξ z ha w x, p1cvWT, p1tsS_symm_eq_f ha.1]

end Sec

/-! ## 4. The output blocks -/

section Rep

variable {τ : Equiv.Perm (Fin 3)} {c : p1Conf3} {uC : sphere3.S → S2}
  {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks, pointwise.** -/
theorem p1g55_SB_rep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g55LamU) {m : ℝ} (hm : 0 < m)
    {f : S2 → P1tvQ → E2} (hf : ∀ z, P1g55Smooth τ c uC z (f z))
    {X : (p1nsX 10 As δs h0s hmonos) 0} {w : (ℂ × ℂ) × (E2 × E2 × E2)}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc w) {V : S2 → E3}
    (hX1 : IsRep (A := p1nsCst E3 As) V X.2.1) (hρ1 : ρ w = 1) (i : Fin As.nd)
    (k : Fin (Module.finrank ℝ E2)) {R : ℝ × ℝ → ℝ}
    (hR : ∀ p : ℝ × ℝ, discCut p ≠ 0 →
      1 / 2 ≤ p1g55I τ uC (As.center i) (w.1, w.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      2 * m ≤ p1g55M τ c uC (As.center i) (w.1, w.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      crd k (f (As.center i) (w.1, w.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p))) = R p) :
    (H.val ((p1nsSB GB δs h0s hmonos (p1g55Coef τ c hu As hρ hρs hm f hf) 0 X).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * R p := by
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1g55Coef τ c hu As hρ hρs hm f hf) 0 X (i, k),
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX1 i l'] with p hp h1p
  rw [hp]
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set z := As.center i
  set ε := As.ε i
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 10 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1tsLamOf P = (X.1 : Fin 10 → ℝ) := by
    funext j
    change (X.1 : Fin 10 → ℝ) j * chiP p = _
    rw [hchi, mul_one]
  have hpt : p1tsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1tsAOf P = V (sphere3.discPt z ε p) := by
    refine p1tsAOf_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h1p l', hchi, one_mul]
  have hdata : p1tvData z ε P = (w.1, w.2, p1nsPl z ε p, V (sphere3.discPt z ε p)) := by
    unfold p1tvData
    rw [hlam, hpt, hAv, hXl, p1tsEnc.symm_apply_apply]
  obtain ⟨hI, hM, hv⟩ := hR p hdc
  change discCut p * (chiP (p1tsPtOf P) *
    p1g55H τ c uC z ρ m (f z) k (p1tvData z ε P)) = discCut p * R p
  rw [hpt, hchi, hdata]
  simp only [p1g55H, hρ1, p1nsRK_one hI, p1nsSig_one hm hM, hv]
  ring

variable (τ c hu) in
/-- **The output blocks of the far coefficients represent the far field of `T'`.** -/
theorem p1g55_far_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g55LamU) {m : ℝ} (hm : 0 < m)
    {a₁ a₂ : ℂ} (ha : (a₁, a₂) ∈ p1cvΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1g55V τ uC a₁ a₂ ξ) X.2.1)
    (hρ1 : ρ ((a₁, a₂), w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g55Tg τ c uC a₁ a₂ ξ y : S2) : E3)) :
    IsRep (A := As) (p1neFarT (p1g55Tg τ c uC a₁ a₂ ξ))
      (p1nsSB GB δs h0s hmonos (p1g55Coef τ c hu As hρ hρs hm (p1g55Fv τ c uC)
        fun _ => p1g55Fv_smooth hu) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  refine (p1g55_SB_rep GB hρ hρs hm _ hXl hX1 hρ1 i k fun p _ => ?_)
  set z := As.center i
  set x := p1nsPl z (As.ε i) p
  have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
  rw [hy, p1g55I_data τ uC ξ z ha w x, p1g55M_data τ c uC ξ z ha w x,
    p1g55Fv_data τ c uC ξ z ha w x]
  exact ⟨by norm_num, hmar _, rfl⟩

variable (τ c hu) in
/-- **The output blocks of the neck coefficients represent the neck field of `T'`** in the
constant atlas of `sphere3` with values in `ℝ²`. -/
theorem p1g55_neck_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g55LamU) {m : ℝ} (hm : 0 < m)
    {a₁ a₂ : ℂ} (ha : (a₁, a₂) ∈ p1cvΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1g55V τ uC a₁ a₂ ξ) X.2.1)
    (hρ1 : ρ ((a₁, a₂), w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g55Tg τ c uC a₁ a₂ ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1neZtT a₁ (p1g55Tg τ c uC a₁ a₂ ξ))
      (p1nsSB GB δs h0s hmonos (p1g55Coef τ c hu As hρ hρs hm (p1g55Zv τ c uC)
        fun _ => p1g55Zv_smooth hu) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1g55_SB_rep (R := fun p => crd k (p1neZtT a₁ (p1g55Tg τ c uC a₁ a₂ ξ)
      (sphere3.discPt (As.center i) (As.ε i) p))) (hu := hu) GB hρ hρs hm
      (f := p1g55Zv τ c uC) (fun _ => p1g55Zv_smooth hu) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1g55I_data τ uC ξ z ha w x, p1g55M_data τ c uC ξ z ha w x,
        p1g55Zv_data τ c uC ξ z ha w x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

variable (τ c hu) in
/-- **The output blocks of the coefficients of `p1g55Wv` represent the field `p1cvWT a₁ T'`** in
the constant atlas of `sphere3` with values in `ℝ²`. -/
theorem p1g55_w_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g55LamU) {m : ℝ} (hm : 0 < m)
    {a₁ a₂ : ℂ} (ha : (a₁, a₂) ∈ p1cvΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1g55V τ uC a₁ a₂ ξ) X.2.1)
    (hρ1 : ρ ((a₁, a₂), w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g55Tg τ c uC a₁ a₂ ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1cvWT a₁ (p1g55Tg τ c uC a₁ a₂ ξ))
      (p1nsSB GB δs h0s hmonos (p1g55Coef τ c hu As hρ hρs hm (p1g55Wv τ c uC)
        fun _ => p1g55Wv_smooth hu) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1g55_SB_rep (R := fun p => crd k (p1cvWT a₁ (p1g55Tg τ c uC a₁ a₂ ξ)
      (sphere3.discPt (As.center i) (As.ε i) p))) (hu := hu) GB hρ hρs hm
      (f := p1g55Wv τ c uC) (fun _ => p1g55Wv_smooth hu) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1g55I_data τ uC ξ z ha w x, p1g55M_data τ c uC ξ z ha w x,
        p1g55Wv_data τ c uC ξ z ha w x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

end Rep

/-! ## 5. The family of the input -/

section Xi

variable {uC : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (hDu : DiscsInChartsAt uC As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3))

include hu in
/-- **The section of the model moved by `Θ_C⁻¹`, read in `ℝ³`**: near every `(a₁⁰, a₂⁰)` in
`t4kΛ²`, a family from the blocks of `As` read at `u` to the blocks of the constant atlas with
values in `ℝ³`, in the class `IsScFam n` for every `n`, mapping the representatives of `ξ` to
those of `p1g55V τ u a₁ a₂ ξ`. -/
theorem p1g55_exists_xiFam {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₁, a₂) ∈ B ∧ B ⊆ t4kΛ ×ˢ t4kΛ ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks (reAtlasD uC As hDu) δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks (reAtlasD uC As hDu) δs h0s hmonos)
          (blocks (p1nsCst E3 As) δs h0s hmonos) B U) ∧
        ∀ w ∈ B, ∀ (ξ : Section E2 sphere3) (v : (blocks (reAtlasD uC As hDu) δs h0s hmonos) 0),
          IsRep (A := reAtlasD uC As hDu) ξ v →
          IsRep (A := p1nsCst E3 As) (p1g55V τ uC w.1 w.2 ξ) (U w 0 v) := by
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ :=
    p1csi_exists_thiFam (p1nsCst E3 As) δs h0s hmonos τ ha₁ ha₂
  refine ⟨B, hBo, ha₀B, hBΛ, fun w => (U w).comp (p1g29Mi hu As hDu δs h0s hmonos),
    fun n => ?_, fun w hw ξ v hv => ?_⟩
  · exact IsScFam.comp (X := blocks (reAtlasD uC As hDu) δs h0s hmonos)
      (Y := blocks (p1nsCst E3 As) δs h0s hmonos)
      (Z := blocks (p1nsCst E3 As) δs h0s hmonos) (S := U)
      (T := fun _ => p1g29Mi hu As hDu δs h0s hmonos) hBo (hU n)
      (isScFam_const n B (p1g29Mi hu As hDu δs h0s hmonos))
  · exact hUr w hw (fun y => incD (uC y) (ξ y)) (p1g29Mi hu As hDu δs h0s hmonos 0 v)
      (p1g29Mi_isRep hu As hDu δs h0s hmonos hv)

end Xi

end GWMemoir
