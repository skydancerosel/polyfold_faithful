import GWMemoir.P1CSmInv1
import GWMemoir.P1TSmInv3

/-!
# The inverse of the corner chart map into the smooth chart: the pointwise data, the
coefficients and the output blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169) and Lemma 3.17
(pp. 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

This is `GWMemoir.P1TSmInv2` and `GWMemoir.P1TSmInv3` with the parameters `(a, κ)` replaced by
the two gluing parameters `(a₁, a₂)` and `Θ_T⁻¹` by `Θ_C(a₁, a₂)⁻¹ = M_{W(a₂)}⁻¹ ∘ S_{a₁}⁻¹`
(`GWMemoir.P1CSmInv1`).  At a point `(p, ξ)` of the smooth chart with parameters `(a₁, a₂)`, the
target map in the variable `y' = S_{a₁}(M_{W(a₂)} y)` is
`T'(y') = M_c⁻¹ M_p ex(ι Θ_C⁻¹(y') + V(y'))`, `V(y') = ι ξ(Θ_C⁻¹ y')` (`p1cvTg`).

* `p1cvFv`, `p1cvZv`: the far field and the neck field of the first neck, as for `T`;
* `p1cvWv`: the field `θ₂(S_{a₁}⁻¹ y') θ'(y') φ(T')` (`θ₂ = cut(-9/10, -1/2)`), which read
  through `S_{a₁}` is the neck field of the second neck (`p1cvWT`);
* **`contDiffAt_p1cvFv`**, **`contDiffAt_p1cvZv`**, **`contDiffAt_p1cvWv`**: `C^∞` where
  `(a₁, a₂) ∈ t4kΛ × t4kΛ`, `π` lies in the chart target, `ι Θ_C⁻¹(y') + V ≠ 0` and
  `1 + ⟪c(y'), T'⟫ ≠ 0`; `contDiff_p1cvH`, `p1cvCoef`: the coefficients with `d = 10`
  parameters;
* **`p1cv_far_isRep`**, **`p1cv_neck_isRep`**, **`p1cv_w_isRep`**: the output blocks of the
  composition operator represent the three fields;
* `p1cvTg_Th`, `p1cvTg_pt`, `continuous_p1cvTg`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The pointwise data -/

/-- The parameter set `0 < |a₁|, |a₂| < 1/2`. -/
abbrev p1cvΛ : Set (ℂ × ℂ) := t4kΛ ×ˢ t4kΛ

lemma isOpen_p1cvΛ : IsOpen p1cvΛ := isOpen_t4kΛ.prod isOpen_t4kΛ

section Pt

variable (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3) (z : S2)

/-- The point `Θ_C⁻¹(y')`. -/
abbrev p1cvYb (q : P1tvQ) : S2 := p1csThif τ (q.1.1, q.1.2, p1tvY z q)

/-- `ι Θ_C⁻¹(y') + V`. -/
def p1cvE (q : P1tvQ) : E3 := ((p1cvYb τ z q : S2) : E3) + q.2.2.2

/-- `⟪ι Θ_C⁻¹(y'), ι Θ_C⁻¹(y') + V⟫`. -/
def p1cvI (q : P1tvQ) : ℝ := inner ℝ ((p1cvYb τ z q : S2) : E3) (p1cvE τ z q)

/-- **The target point** `T' = M_c⁻¹ M_{p(π)} N(ι Θ_C⁻¹(y') + V)`. -/
def p1cvT (q : P1tvQ) : S2 := p1MobInv c (p1Mob (p1nsiCf p₀ q.2.1) (retr (p1cvE τ z q)))

/-- `1 + ⟪c(y'), T'⟫`. -/
def p1cvM (q : P1tvQ) : ℝ := 1 + inner ℝ (mmCn z q.2.2.1) ((p1cvT τ c p₀ z q : S2) : E3)

/-- **The far field read in the chart at `z`**: `(1 - θ(y')) Γ_{y' → z} ex_{y'}⁻¹(T')`. -/
def p1cvFv (q : P1tvQ) : E2 :=
  (1 - p1neTh (p1tvY z q)) • lbM z q.2.2.1 (mmSD (mmCn z q.2.2.1,
    p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1),
    p1lS (mmCn z q.2.2.1) ((p1cvT τ c p₀ z q : S2) : E3) -
      p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)))

/-- **The neck field**: `θ'(y') (φ(T') - b_a(y') φ(y'))`, `φ` the chart at `e₂`. -/
def p1cvZv (q : P1tvQ) : E2 :=
  p1neTh' (p1tvY z q) • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1cvT τ c p₀ z q) -
    nodeSec_b stdCutoff (glLength q.1.1) (nodeU_chart (p1tvY z q)) •
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1tvY z q))

variable {τ} in
lemma contMDiffAt_p1cvYb {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) :
    ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (p1cvYb τ z) q := by
  have hp : ContMDiffAt 𝓘(ℝ, P1tvQ) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) ∞
      (fun q : P1tvQ => (q.1.1, q.1.2, p1tvY z q)) q :=
    (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prodMk
      ((contDiff_snd.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (contMDiffAt_p1tvY z q))
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) (g := p1csThif τ) q
    (contMDiffAt_p1csThif τ ha.1 ha.2 _) hp

variable {τ} in
lemma contDiffAt_p1cvYb {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) :
    ContDiffAt ℝ ∞ (fun q : P1tvQ => ((p1cvYb τ z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1cvYb z ha))

variable {τ} in
lemma contDiffAt_p1cvE {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) : ContDiffAt ℝ ∞ (p1cvE τ z) q :=
  (contDiffAt_p1cvYb z ha).add (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

variable {τ} in
lemma contDiffAt_p1cvI {q : P1tvQ} (ha : q.1 ∈ p1cvΛ) : ContDiffAt ℝ ∞ (p1cvI τ z) q :=
  (contDiffAt_p1cvYb z ha).inner ℝ (contDiffAt_p1cvE z ha)

lemma p1cvE_ne_of_I {q : P1tvQ} (h : p1cvI τ z q ≠ 0) : p1cvE τ z q ≠ 0 := fun h0 => by
  apply h
  rw [p1cvI, h0, inner_zero_right]

variable {τ} in
theorem contMDiffAt_p1cvT {q : P1tvQ} (ha : q.1 ∈ p1cvΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1cvE τ z q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (p1cvT τ c p₀ z) q := by
  have hr : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞ (fun q => retr (p1cvE τ z q)) q :=
    (ncM_contMDiffAt_retr hE).comp q (contDiffAt_p1cvE z ha).contMDiffAt
  have hc : ContMDiffAt 𝓘(ℝ, P1tvQ) p1I3 ∞ (fun q : P1tvQ => p1nsiCf p₀ q.2.1) q :=
    ((contMDiffOn_extChartAt_symm (I := p1I3) (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hw)).comp q
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have hpr : ContMDiffAt 𝓘(ℝ, P1tvQ) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : P1tvQ => ((p1nsiCf p₀ q.2.1, retr (p1cvE τ z q)) : p1Conf3 × S2)) q :=
    hc.prodMk hr
  have hm : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : P1tvQ => ((p1nsiCf p₀ q.2.1, retr (p1cvE τ z q)) : p1Conf3 × S2))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q contMDiff_p1Mob.contMDiffAt hpr
  have h := (contMDiff_p1MobInv_left c).contMDiffAt.comp q hm
  exact h

variable {τ} in
lemma contDiffAt_p1cvT {q : P1tvQ} (ha : q.1 ∈ p1cvΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1cvE τ z q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => ((p1cvT τ c p₀ z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1cvT c p₀ z ha hw hE))

lemma contDiffAt_p1cvCn (q : P1tvQ) :
    ContDiffAt ℝ ∞ (fun q : P1tvQ => mmCn z q.2.2.1) q :=
  (contDiffAt_mmCn z _).comp q p1tv_contDiff_x.contDiffAt

variable {τ} in
lemma contDiffAt_p1cvM {q : P1tvQ} (ha : q.1 ∈ p1cvΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1cvE τ z q ≠ 0) :
    ContDiffAt ℝ ∞ (p1cvM τ c p₀ z) q :=
  contDiffAt_const.add ((contDiffAt_p1cvCn z q).inner ℝ (contDiffAt_p1cvT c p₀ z ha hw hE))

variable {τ} in
/-- **The far field is `C^∞`** where `0 < |a₁|, |a₂| < 1/2`, `π` is in the chart
target, `ι Θ_C⁻¹ y' + V ≠ 0` and `T' ≠ -c(y')`. -/
theorem contDiffAt_p1cvFv {q : P1tvQ} (ha : q.1 ∈ p1cvΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1cvE τ z q ≠ 0)
    (hM : p1cvM τ c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1cvFv τ c p₀ z) q := by
  have hx := p1tv_contDiff_x
  have hCn := contDiffAt_p1cvCn z q
  have hQ : ContDiffAt ℝ ∞ (fun q : P1tvQ => s2Inc z q.2.2.1) q :=
    ((contDiff_s2Inc z).comp hx).contDiffAt
  have hT := contDiffAt_p1cvT c p₀ z ha hw hE
  have hS1 : ContDiffAt ℝ ∞
      (fun q : P1tvQ => p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1tvQ => (mmCn z q.2.2.1, s2Inc z q.2.2.1)) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, s2Inc z q.2.2.1)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞
      (fun q : P1tvQ => p1lS (mmCn z q.2.2.1) ((p1cvT τ c p₀ z q : S2) : E3)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1tvQ => (mmCn z q.2.2.1, ((p1cvT τ c p₀ z q : S2) : E3))) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, ((p1cvT τ c p₀ z q : S2) : E3))) hM)
      (hCn.prodMk hT)
  have hSD := contDiff_mmSD.contDiffAt.comp q (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM z).comp hx).contDiffAt.clm_apply hSD
  have hθ : ContDiffAt ℝ ∞ (fun q => 1 - p1neTh (p1tvY z q)) q :=
    contDiffAt_const.sub (contMDiffAt_iff_contDiffAt.1
      ((contMDiff_p1nsCut _ _).contMDiffAt.comp q (contMDiffAt_p1tvY z q)))
  exact hθ.smul hL

variable {τ} in
/-- **The neck field is `C^∞`** under the hypotheses of `contDiffAt_p1cvFv`. -/
theorem contDiffAt_p1cvZv {q : P1tvQ} (ha : q.1 ∈ p1cvΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1cvE τ z q ≠ 0)
    (hM : p1cvM τ c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1cvZv τ c p₀ z) q := by
  by_cases hy : p1nsHt (p1tvY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1tvY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1tvY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1tvY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1tvY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1cvZv, h0, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq (q := (0, q.2)) z hy
    have hT2 : p1cvT τ c p₀ z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1cvM, show mmCn z q.2.2.1 = ((pt 2 : S2) : E3) from hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hy2 : p1tvY z q ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hsrc : p1cvT τ c p₀ z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1cvT τ c p₀ z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1cvT c p₀ z ha hw hE)
    have hp : ContMDiffAt 𝓘(ℝ, P1tvQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : P1tvQ => (q.1.1, p1tvY z q)) q :=
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (contMDiffAt_p1tvY z q)
    have hbφ := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1.1 hy2).comp q hp
    have hθ := (contMDiff_p1nsCut (1 / 2) (3 / 5)).contMDiffAt.comp q (contMDiffAt_p1tvY z q)
    exact contMDiffAt_iff_contDiffAt.1 (hθ.smul (hφT.sub hbφ))


/-- **The field of the second neck, in the variable `y'`**: `θ₂(S_{a₁}⁻¹ y') θ'(y') φ(T')`. -/
def p1cvWv (q : P1tvQ) : E2 :=
  (p1csTh1 (p1tsSif (q.1.1, p1tvY z q)) * p1neTh' (p1tvY z q)) •
    extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1cvT τ c p₀ z q)

variable {τ} in
/-- **The field of the second neck is `C^∞`** under the hypotheses of `contDiffAt_p1cvFv`. -/
theorem contDiffAt_p1cvWv {q : P1tvQ} (ha : q.1 ∈ p1cvΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1cvE τ z q ≠ 0)
    (hM : p1cvM τ c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1cvWv τ c p₀ z) q := by
  by_cases hy : p1nsHt (p1tvY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1tvY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1tvY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1tvY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1tvY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1cvWv, h0, mul_zero, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq (q := (0, q.2)) z hy
    have hT2 : p1cvT τ c p₀ z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1cvM, show mmCn z q.2.2.1 = ((pt 2 : S2) : E3) from hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hsrc : p1cvT τ c p₀ z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1tvQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1cvT τ c p₀ z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1cvT c p₀ z ha hw hE)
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

variable {τ : Equiv.Perm (Fin 3)} {c p₀ : p1Conf3} {z : S2}

/-- The parameters `((a₁, a₂), π)` with `0 < |a₁|, |a₂| < 1/2` and `π` in the chart
target at `p₀`. -/
def p1cvLamU (p₀ : p1Conf3) : Set ((ℂ × ℂ) × (E2 × E2 × E2)) :=
  {u | u.1 ∈ p1cvΛ ∧ u.2 ∈ (extChartAt p1I3 p₀).target}

lemma isOpen_p1cvLamU (p₀ : p1Conf3) : IsOpen (p1cvLamU p₀) :=
  (isOpen_p1cvΛ.preimage continuous_fst).inter
    ((isOpen_extChartAt_target p₀).preimage continuous_snd)

variable (τ c p₀ z) in
/-- **The cut-off product**: `ρ(u) ρ_K(⟪ι Θ_C⁻¹ y', E⟫) σ_m(1 + ⟪c(y'), T'⟫) e_k*(f)`. -/
def p1cvH (ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (m : ℝ) (f : P1tvQ → E2)
    (k : Fin (Module.finrank ℝ E2)) (q : P1tvQ) : ℝ :=
  ρ (q.1, q.2.1) * (p1nsRK (p1cvI τ z q) * (p1nsSig m (p1cvM τ c p₀ z q) * crd k (f q)))

/-- The hypotheses under which a value function is smooth. -/
def P1cvSmooth (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3) (z : S2) (f : P1tvQ → E2) : Prop :=
  ∀ q : P1tvQ, q.1 ∈ p1cvΛ → q.2.1 ∈ (extChartAt p1I3 p₀).target → p1cvE τ z q ≠ 0 →
    p1cvM τ c p₀ z q ≠ 0 → ContDiffAt ℝ ∞ f q

lemma p1cvFv_smooth : P1cvSmooth τ c p₀ z (p1cvFv τ c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1cvFv c p₀ z ha hw hE hM

lemma p1cvZv_smooth : P1cvSmooth τ c p₀ z (p1cvZv τ c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1cvZv c p₀ z ha hw hE hM

lemma p1cvWv_smooth : P1cvSmooth τ c p₀ z (p1cvWv τ c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1cvWv c p₀ z ha hw hE hM

/-- **The cut-off product is `C^∞`** for `ρ` smooth with support in `p1cvLamU`, `m > 0` and a
value function smooth under `P1cvSmooth`. -/
theorem contDiff_p1cvH {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1cvLamU p₀) {m : ℝ} (hm : 0 < m) {f : P1tvQ → E2}
    (hf : P1cvSmooth τ c p₀ z f) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1cvH τ c p₀ z ρ m f k) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hpr : Continuous fun q : P1tvQ => (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  by_cases h1 : (q.1, q.2.1) ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ne_eventually_zero hpr.continuousAt h1 _
  have hU := hρs h1
  have ha : q.1 ∈ p1cvΛ := hU.1
  have hw : q.2.1 ∈ (extChartAt p1I3 p₀).target := hU.2
  have hI := contDiffAt_p1cvI (τ := τ) z ha
  by_cases h2 : p1cvI τ z q ∈ tsupport p1nsRK
  swap
  · have e := p1ne_eventually_zero hI.continuousAt h2 (fun q => p1nsSig m (p1cvM τ c p₀ z q) *
      crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1cvH, show p1nsRK (p1cvI τ z q') * _ = 0 from hq', mul_zero]
  have hI0 : p1cvI τ z q ≠ 0 := by
    have := tsupport_p1nsRK h2
    simp only [mem_Ici] at this
    intro h0; rw [h0] at this; norm_num at this
  have hE := p1cvE_ne_of_I τ z hI0
  have hM := contDiffAt_p1cvM c p₀ z ha hw hE
  by_cases h3 : p1cvM τ c p₀ z q ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ne_eventually_zero hM.continuousAt h3 (fun q => crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1cvH, show p1nsSig m (p1cvM τ c p₀ z q') * _ = 0 from hq', mul_zero, mul_zero]
  have hM0 : p1cvM τ c p₀ z q ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hfq := hf q ha hw hE hM0
  have hcrd : ContDiffAt ℝ ∞ (fun q => crd k (f q)) q :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp q hfq
  have hρq : ContDiffAt ℝ ∞ (fun q : P1tvQ => ρ (q.1, q.2.1)) q :=
    hρ.contDiffAt.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact hρq.mul ((contDiff_p1nsRK.contDiffAt.comp q hI).mul
    (((contDiff_p1nsSig m).contDiffAt.comp q hM).mul hcrd))

/-! ### The coefficients of the composition operator -/

variable (τ c p₀) in
/-- **The coefficients of the inverse on the corner chart** for a family of value functions
`f z` (one for each centre `z`), in the disc `i`: `χ(p) · p1cvH (f zᵢ) (data)`. -/
def p1cvCoef (As : SectionAtlas (E := E2) sphere3 ncMU)
    {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1cvLamU p₀)
    {m : ℝ} (hm : 0 < m) (f : S2 → P1tvQ → E2) (hf : ∀ z, P1cvSmooth τ c p₀ z (f z)) :
    P1nsCoef As 10 where
  g i k P := chiP (p1tsPtOf P) *
    p1cvH τ c p₀ (As.center i) ρ m (f (As.center i)) k (p1tvData (As.center i) (As.ε i) P)
  cd i k := (contDiff_chiP.comp p1tsPtOf.contDiff).mul
    ((contDiff_p1cvH hρ hρs hm (hf (As.center i)) k).comp (contDiff_p1tvData _ _))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

end Coef


/-! ## 1. The target map and the data -/

section Sec

variable (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3) (a₁ a₂ : ℂ) (w : E2 × E2 × E2)
  (ξ : Section E2 sphere3)

/-- **The target point** `T'(y) = M_c⁻¹ M_{p(π)} ex_id(ξ)(Θ_C(a₁, a₂)⁻¹ y)`. -/
def p1cvTg (y : S2) : S2 := p1MobInv c (p1Mob (p1nsiCf p₀ w) (p1SmEx ξ (p1csThi τ a₁ a₂ y)))

/-- The input section `y ↦ ι ξ(Θ_C⁻¹ y)`. -/
def p1cvV (y : S2) : E3 := incD (p1csThi τ a₁ a₂ y) (ξ (p1csThi τ a₁ a₂ y))

variable {a₁ a₂} (z : S2) (ha : (a₁, a₂) ∈ p1cvΛ) (x : E2)

include ha in
lemma p1cvYb_data (V : E3) : p1cvYb τ z ((a₁, a₂), w, x, V) = p1csThi τ a₁ a₂ (lbq z x) :=
  (p1csThi_eq_f τ ha.1 a₂ _).symm

include ha in
lemma p1cvT_data :
    p1cvT τ c p₀ z ((a₁, a₂), w, x, p1cvV τ a₁ a₂ ξ (lbq z x)) =
      p1cvTg τ c p₀ a₁ a₂ w ξ (lbq z x) := by
  unfold p1cvT p1cvE
  rw [p1cvYb_data τ w z ha x]
  rfl

include ha in
lemma p1cvI_data : p1cvI τ z ((a₁, a₂), w, x, p1cvV τ a₁ a₂ ξ (lbq z x)) = 1 := by
  unfold p1cvI p1cvE
  rw [p1cvYb_data τ w z ha x]
  exact ncM_inner_lift _ _

include ha in
lemma p1cvM_data : p1cvM τ c p₀ z ((a₁, a₂), w, x, p1cvV τ a₁ a₂ ξ (lbq z x)) =
    1 + inner ℝ (p1lCen (lbq z x)) ((p1cvTg τ c p₀ a₁ a₂ w ξ (lbq z x) : S2) : E3) := by
  rw [p1cvM, p1cvT_data τ c p₀ w ξ z ha x]
  rfl

include ha in
lemma p1cvFv_data : p1cvFv τ c p₀ z ((a₁, a₂), w, x, p1cvV τ a₁ a₂ ξ (lbq z x)) =
    tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x)
      (p1neFarT (p1cvTg τ c p₀ a₁ a₂ w ξ) (lbq z x)) := by
  rw [p1neFarT, map_smul, p1ne_tcc_locInv, p1cvFv, p1cvT_data τ c p₀ w ξ z ha x]

include ha in
lemma p1cvZv_data : p1cvZv τ c p₀ z ((a₁, a₂), w, x, p1cvV τ a₁ a₂ ξ (lbq z x)) =
    p1neZtT a₁ (p1cvTg τ c p₀ a₁ a₂ w ξ) (lbq z x) := by
  rw [p1cvZv, p1cvT_data τ c p₀ w ξ z ha x]
  rfl

/-- **The field of the second neck in the variable `y'`**, for a target map `T`. -/
def p1cvWT (a₁ : ℂ) (T : S2 → S2) (y : S2) : E2 :=
  (p1csTh1 ((p1tsS a₁).symm y) * p1neTh' y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T y)

include ha in
lemma p1cvWv_data : p1cvWv τ c p₀ z ((a₁, a₂), w, x, p1cvV τ a₁ a₂ ξ (lbq z x)) =
    p1cvWT a₁ (p1cvTg τ c p₀ a₁ a₂ w ξ) (lbq z x) := by
  rw [p1cvWv, p1cvT_data τ c p₀ w ξ z ha x, p1cvWT, p1tsS_symm_eq_f ha.1]

end Sec

/-! ## 2. The output blocks -/

section Rep

variable {τ : Equiv.Perm (Fin 3)} {c p₀ : p1Conf3}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks, pointwise** (as `p1ne_SB_rep`, with `d = 10`). -/
theorem p1cv_SB_rep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1cvLamU p₀) {m : ℝ} (hm : 0 < m)
    {f : S2 → P1tvQ → E2} (hf : ∀ z, P1cvSmooth τ c p₀ z (f z))
    {X : (p1nsX 10 As δs h0s hmonos) 0} {u : (ℂ × ℂ) × (E2 × E2 × E2)}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc u) {V : S2 → E3}
    (hX1 : IsRep (A := p1nsCst E3 As) V X.2.1) (hρ1 : ρ u = 1) (i : Fin As.nd)
    (k : Fin (Module.finrank ℝ E2)) {R : ℝ × ℝ → ℝ}
    (hR : ∀ p : ℝ × ℝ, discCut p ≠ 0 →
      1 / 2 ≤ p1cvI τ (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      2 * m ≤ p1cvM τ c p₀ (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      crd k (f (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p))) = R p) :
    (H.val ((p1nsSB GB δs h0s hmonos (p1cvCoef τ c p₀ As hρ hρs hm f hf) 0 X).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * R p := by
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1cvCoef τ c p₀ As hρ hρs hm f hf) 0 X (i, k),
    ae_all_iff.2 fun τ' => p1ns_rec_rep GB hX1 i τ'] with p hp h1p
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
    refine p1tsAOf_eq P fun τ' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, τ')) : ℝ × ℝ → ℝ) p = _
    rw [h1p τ', hchi, one_mul]
  have hdata : p1tvData z ε P = (u.1, u.2, p1nsPl z ε p, V (sphere3.discPt z ε p)) := by
    unfold p1tvData
    rw [hlam, hpt, hAv, hXl, p1tsEnc.symm_apply_apply]
  obtain ⟨hI, hM, hv⟩ := hR p hdc
  change discCut p * (chiP (p1tsPtOf P) *
    p1cvH τ c p₀ z ρ m (f z) k (p1tvData z ε P)) = discCut p * R p
  rw [hpt, hchi, hdata]
  simp only [p1cvH, hρ1, p1nsRK_one hI, p1nsSig_one hm hM, hv]
  ring

variable (τ c p₀) in
/-- **The output blocks of the far coefficients represent the far field** `p1neFarT T'`, for
`(a₁, a₂) ∈ p1cvΛ`, `λ` the encoding of `((a₁, a₂), π)`, `v` representing `ι ξ ∘ Θ_C⁻¹`,
`ρ((a₁, a₂), π) = 1` and `1 + ⟪c(y), T'(y)⟫ ≥ 2m` for all `y`. -/
theorem p1cv_far_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1cvLamU p₀) {m : ℝ} (hm : 0 < m)
    {a₁ a₂ : ℂ} (ha : (a₁, a₂) ∈ p1cvΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1cvV τ a₁ a₂ ξ) X.2.1) (hρ1 : ρ ((a₁, a₂), w) = 1)
    (hmar : ∀ y : S2,
      2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1cvTg τ c p₀ a₁ a₂ w ξ y : S2) : E3)) :
    IsRep (A := As) (p1neFarT (p1cvTg τ c p₀ a₁ a₂ w ξ))
      (p1nsSB GB δs h0s hmonos (p1cvCoef τ c p₀ As hρ hρs hm (p1cvFv τ c p₀)
        fun _ => p1cvFv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  refine (p1cv_SB_rep GB hρ hρs hm _ hXl hX1 hρ1 i k fun p _ => ?_)
  set z := As.center i
  set x := p1nsPl z (As.ε i) p
  have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
  rw [hy, p1cvI_data τ w ξ z ha x, p1cvM_data τ c p₀ w ξ z ha x,
    p1cvFv_data τ c p₀ w ξ z ha x]
  exact ⟨by norm_num, hmar _, rfl⟩

variable (τ c p₀) in
/-- **The output blocks of the neck coefficients represent the neck field** `p1neZtT a T'` in
the constant atlas of `sphere3` with values in `ℝ²`, under the hypotheses of `p1cv_far_isRep`. -/
theorem p1cv_neck_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1cvLamU p₀) {m : ℝ} (hm : 0 < m)
    {a₁ a₂ : ℂ} (ha : (a₁, a₂) ∈ p1cvΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1cvV τ a₁ a₂ ξ) X.2.1) (hρ1 : ρ ((a₁, a₂), w) = 1)
    (hmar : ∀ y : S2,
      2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1cvTg τ c p₀ a₁ a₂ w ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1neZtT a₁ (p1cvTg τ c p₀ a₁ a₂ w ξ))
      (p1nsSB GB δs h0s hmonos (p1cvCoef τ c p₀ As hρ hρs hm (p1cvZv τ c p₀)
        fun _ => p1cvZv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1cv_SB_rep (R := fun p => crd k (p1neZtT a₁ (p1cvTg τ c p₀ a₁ a₂ w ξ)
      (sphere3.discPt (As.center i) (As.ε i) p))) GB hρ hρs hm (f := p1cvZv τ c p₀)
      (fun _ => p1cvZv_smooth) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1cvI_data τ w ξ z ha x, p1cvM_data τ c p₀ w ξ z ha x,
        p1cvZv_data τ c p₀ w ξ z ha x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

variable (τ c p₀) in
/-- **The output blocks of the coefficients of `p1cvWv` represent the field `p1cvWT a₁ T'`** in
the constant atlas of `sphere3` with values in `ℝ²`, under the hypotheses of `p1cv_far_isRep`. -/
theorem p1cv_w_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1cvLamU p₀) {m : ℝ} (hm : 0 < m)
    {a₁ a₂ : ℂ} (ha : (a₁, a₂) ∈ p1cvΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a₁, a₂), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1cvV τ a₁ a₂ ξ) X.2.1) (hρ1 : ρ ((a₁, a₂), w) = 1)
    (hmar : ∀ y : S2,
      2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1cvTg τ c p₀ a₁ a₂ w ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1cvWT a₁ (p1cvTg τ c p₀ a₁ a₂ w ξ))
      (p1nsSB GB δs h0s hmonos (p1cvCoef τ c p₀ As hρ hρs hm (p1cvWv τ c p₀)
        fun _ => p1cvWv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1cv_SB_rep (R := fun p => crd k (p1cvWT a₁ (p1cvTg τ c p₀ a₁ a₂ w ξ)
      (sphere3.discPt (As.center i) (As.ε i) p))) GB hρ hρs hm (f := p1cvWv τ c p₀)
      (fun _ => p1cvWv_smooth) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1cvI_data τ w ξ z ha x, p1cvM_data τ c p₀ w ξ z ha x,
        p1cvWv_data τ c p₀ w ξ z ha x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

end Rep

/-! ## 3. The target map -/

section Tg

variable (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3) (a₁ a₂ : ℂ) (w : E2 × E2 × E2)
  (ξ : Section E2 sphere3)

/-- `T'(Θ_C y) = M_c⁻¹ M_p ex_id(ξ)(y)`. -/
lemma p1cvTg_Th (y : S2) :
    p1cvTg τ c p₀ a₁ a₂ w ξ (p1csThm τ a₁ a₂ y) =
      p1MobInv c (p1Mob (p1nsiCf p₀ w) (p1SmEx ξ y)) := by
  rw [p1cvTg, p1csThi_p1csThm]

/-- `T'(eⱼ) = eⱼ` if `M_p ex_id(ξ)(Θ_C⁻¹ eⱼ) = M_c(eⱼ)`. -/
lemma p1cvTg_pt (j : Fin 3)
    (h : p1Mob (p1nsiCf p₀ w) (p1SmEx ξ (p1csThi τ a₁ a₂ (pt j))) = p1Mob c (pt j)) :
    p1cvTg τ c p₀ a₁ a₂ w ξ (pt j) = pt j := by
  rw [p1cvTg, h, p1MobInv_p1Mob]

/-- **`T'` is continuous** for `ex_id(ξ)` continuous. -/
lemma continuous_p1cvTg (hξ : Continuous (p1SmEx ξ)) :
    Continuous (p1cvTg τ c p₀ a₁ a₂ w ξ) := by
  have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have hp : Continuous (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2)) :=
    continuous_const.prodMk continuous_id
  have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2))) := h0.comp hp
  have h3 : Continuous (p1SmEx ξ ∘ (p1csThi τ a₁ a₂)) :=
    hξ.comp (continuous_p1csThi τ a₁ a₂)
  have h2 : Continuous (p1MobInv c ∘ (((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2))) ∘ (p1SmEx ξ ∘ (p1csThi τ a₁ a₂)))) :=
    (contMDiff_p1MobInv_left c).continuous.comp (h1.comp h3)
  exact h2

end Tg

end GWMemoir
