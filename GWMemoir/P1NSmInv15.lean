import GWMemoir.P1NSmInv14
import GWMemoir.P1MobCompMRd

/-!
# The inverse chart map `Ψ_sm → N_s`: the pointwise data and the coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (the composition with smooth functions, pp. 107, 164–169) and Lemma 3.17
(pp. 72–74), for the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

At a point `(p, ξ)` of the smooth chart with gluing parameter `a`, the glued map of the inverse
must be (`p1nst_tau_iff_gl`) `T'(y') = M_c⁻¹ M_p ex(ι Θ_a⁻¹(y') + V(y'))`, `V(y') = ι ξ(Θ_a⁻¹ y')`.
The section `η` of the inverse is assembled from two sections of `S²` given by the composition
operator of `GWMemoir.P1NSmTo5` with the input `V`:

* the far field `(1 - θ(y')) ex_{y'}⁻¹(T'(y'))`, `θ = cut(3/5, 4/5)` (`p1neTh`), a tangent field
  of `S²`; read in the chart `ψ_z` at the centre of a disc it is `p1neFv`, the formula
  `lbM z x (dσ_c⁻¹ (σ_c(T') - σ_c(y')))` of `GWMemoir.P1MobCompMRd`, `c = c(y')`;
* the neck field `θ'(y') (φ(T'(y')) - b_a(y') φ(y'))`, `θ' = cut(1/2, 3/5)` (`p1neTh'`), `φ` the
  chart at `e₂`, an `ℝ²`-valued map (`p1neZv`).

Both are smooth functions of the point `(a, π, x, V)` (`P1neQ`: `π` the chart coordinate of
`p`, `x` the chart coordinate of `y'`), where `0 < |a| < 1/2`, `π` lies in the chart target,
`ι Θ_a⁻¹(y') + V ≠ 0` and `1 + ⟪c(y'), T'⟫ ≠ 0` (**`contDiffAt_p1neFv`**,
**`contDiffAt_p1neZv`**).  With cut-offs of the parameters, of `⟪ι Θ_a⁻¹ y', ι Θ_a⁻¹ y' + V⟫` and
of `1 + ⟪c(y'), T'⟫` they become coefficients of the composition operator
(**`contDiff_p1neH`**, `p1neCoef`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Cut-offs of the height -/

/-- The cut-off `θ = cut(3/5, 4/5)` blending the far part and the neck part of the inverse. -/
abbrev p1neTh : S2 → ℝ := p1nsCut (3 / 5) (4 / 5)

/-- The cut-off `θ' = cut(1/2, 3/5)` of the neck field. -/
abbrev p1neTh' : S2 → ℝ := p1nsCut (1 / 2) (3 / 5)

lemma tsupport_p1nsCut {lo hi : ℝ} (hlh : lo < hi) :
    tsupport (p1nsCut lo hi) ⊆ {y | lo ≤ p1nsHt y} := by
  refine closure_minimal (fun y hy => ?_)
    (isClosed_le continuous_const contMDiff_p1nsHt.continuous)
  rw [Function.mem_support] at hy
  show lo ≤ p1nsHt y
  by_contra h
  exact hy (p1nsCut_eq_zero hlh (not_le.1 h).le)

/-- A function vanishing near the image of `q` under a continuous map vanishes near `q`. -/
lemma p1ne_eventually_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {q : X} (hf : ContinuousAt f q) {φ : Y → ℝ} (hφ : f q ∉ tsupport φ) (G : X → ℝ) :
    (fun q => φ (f q) * G q) =ᶠ[𝓝 q] 0 := by
  have h := (notMem_tsupport_iff_eventuallyEq.1 hφ).comp_tendsto hf
  filter_upwards [h] with q' hq'
  change φ (f q') * G q' = 0
  rw [show φ (f q') = 0 from hq', zero_mul]

/-! ## 2. The pointwise data -/

/-- **The point space of the inverse**: `(a, π, x, V)`, `a` the gluing parameter, `π` the chart
coordinate of `p ∈ Conf₃`, `x` the chart coordinate of `y'` and `V ∈ ℝ³`. -/
abbrev P1neQ := ℂ × (E2 × E2 × E2) × E2 × E3

section Pt

variable (s : Fin 3) (c p₀ : p1Conf3) (z : S2)

/-- The point `y' = ψ_z⁻¹(x)`. -/
abbrev p1neY (q : P1neQ) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm q.2.2.1

/-- The point `Θ_a⁻¹(y')`. -/
abbrev p1neYb (q : P1neQ) : S2 := p1nseThif s (q.1, p1neY z q)

/-- `ι Θ_a⁻¹(y') + V`. -/
def p1neE (q : P1neQ) : E3 := ((p1neYb s z q : S2) : E3) + q.2.2.2

/-- `⟪ι Θ_a⁻¹(y'), ι Θ_a⁻¹(y') + V⟫`. -/
def p1neI (q : P1neQ) : ℝ := inner ℝ ((p1neYb s z q : S2) : E3) (p1neE s z q)

/-- **The target point** `T' = M_c⁻¹ M_{p(π)} N(ι Θ_a⁻¹(y') + V)`. -/
def p1neT (q : P1neQ) : S2 := p1MobInv c (p1Mob (p1nsiCf p₀ q.2.1) (retr (p1neE s z q)))

/-- `1 + ⟪c(y'), T'⟫`: it vanishes only at `T' = -c(y')`. -/
def p1neM (q : P1neQ) : ℝ := 1 + inner ℝ (mmCn z q.2.2.1) ((p1neT s c p₀ z q : S2) : E3)

/-- **The far field read in the chart at `z`**: `(1 - θ(y')) Γ_{y' → z} ex_{y'}⁻¹(T')`, by the
formula `lbM z x (dσ_c⁻¹(σ_c y') (σ_c T' - σ_c y'))`, `c = c(y')`. -/
def p1neFv (q : P1neQ) : E2 :=
  (1 - p1neTh (p1neY z q)) • lbM z q.2.2.1 (mmSD (mmCn z q.2.2.1,
    p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1),
    p1lS (mmCn z q.2.2.1) ((p1neT s c p₀ z q : S2) : E3) -
      p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)))

/-- **The neck field**: `θ'(y') (φ(T') - b_a(y') φ(y'))`, `φ` the chart at `e₂`. -/
def p1neZv (q : P1neQ) : E2 :=
  p1neTh' (p1neY z q) • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1neT s c p₀ z q) -
    nodeSec_b stdCutoff (glLength q.1) (nodeU_chart (p1neY z q)) •
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1neY z q))

lemma p1ne_contDiff_x : ContDiff ℝ ∞ (fun q : P1neQ => q.2.2.1) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)

lemma contMDiffAt_p1neY (q : P1neQ) : ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞ (p1neY z) q :=
  (contMDiff_s2_symm z).contMDiffAt.comp q p1ne_contDiff_x.contMDiff.contMDiffAt

lemma contMDiffAt_p1neYb {q : P1neQ} (ha : q.1 ∈ t4kΛ) :
    ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞ (p1neYb s z) q := by
  have hp : ContMDiffAt 𝓘(ℝ, P1neQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : P1neQ => (q.1, p1neY z q)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (contMDiffAt_p1neY z q)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1nseThif s) q
    (contMDiffAt_p1nseThif s ha _) hp

lemma contDiffAt_p1neYb {q : P1neQ} (ha : q.1 ∈ t4kΛ) :
    ContDiffAt ℝ ∞ (fun q : P1neQ => ((p1neYb s z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1neYb s z ha))

lemma contDiffAt_p1neE {q : P1neQ} (ha : q.1 ∈ t4kΛ) : ContDiffAt ℝ ∞ (p1neE s z) q :=
  (contDiffAt_p1neYb s z ha).add (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

lemma contDiffAt_p1neI {q : P1neQ} (ha : q.1 ∈ t4kΛ) : ContDiffAt ℝ ∞ (p1neI s z) q :=
  (contDiffAt_p1neYb s z ha).inner ℝ (contDiffAt_p1neE s z ha)

lemma p1neE_ne_of_I {q : P1neQ} (h : p1neI s z q ≠ 0) : p1neE s z q ≠ 0 := fun h0 => by
  apply h
  rw [p1neI, h0, inner_zero_right]

theorem contMDiffAt_p1neT {q : P1neQ} (ha : q.1 ∈ t4kΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1neE s z q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞ (p1neT s c p₀ z) q := by
  have hr : ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞ (fun q => retr (p1neE s z q)) q :=
    (ncM_contMDiffAt_retr hE).comp q (contDiffAt_p1neE s z ha).contMDiffAt
  have hc : ContMDiffAt 𝓘(ℝ, P1neQ) p1I3 ∞ (fun q : P1neQ => p1nsiCf p₀ q.2.1) q :=
    ((contMDiffOn_extChartAt_symm (I := p1I3) (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hw)).comp q
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have hpr : ContMDiffAt 𝓘(ℝ, P1neQ) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : P1neQ => ((p1nsiCf p₀ q.2.1, retr (p1neE s z q)) : p1Conf3 × S2)) q :=
    hc.prodMk hr
  have hm : ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : P1neQ => ((p1nsiCf p₀ q.2.1, retr (p1neE s z q)) : p1Conf3 × S2))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q contMDiff_p1Mob.contMDiffAt hpr
  have h := (contMDiff_p1MobInv_left c).contMDiffAt.comp q hm
  exact h

lemma contDiffAt_p1neT {q : P1neQ} (ha : q.1 ∈ t4kΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1neE s z q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => ((p1neT s c p₀ z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1neT s c p₀ z ha hw hE))

lemma contDiffAt_p1neCn (q : P1neQ) :
    ContDiffAt ℝ ∞ (fun q : P1neQ => mmCn z q.2.2.1) q :=
  (contDiffAt_mmCn z _).comp q p1ne_contDiff_x.contDiffAt

lemma contDiffAt_p1neM {q : P1neQ} (ha : q.1 ∈ t4kΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1neE s z q ≠ 0) :
    ContDiffAt ℝ ∞ (p1neM s c p₀ z) q :=
  contDiffAt_const.add ((contDiffAt_p1neCn z q).inner ℝ (contDiffAt_p1neT s c p₀ z ha hw hE))

/-- **The far field is `C^∞`** where `0 < |a| < 1/2`, `π` is in the chart target,
`ι Θ_a⁻¹ y' + V ≠ 0` and `T' ≠ -c(y')`. -/
theorem contDiffAt_p1neFv {q : P1neQ} (ha : q.1 ∈ t4kΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1neE s z q ≠ 0)
    (hM : p1neM s c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1neFv s c p₀ z) q := by
  have hx := p1ne_contDiff_x
  have hCn := contDiffAt_p1neCn z q
  have hQ : ContDiffAt ℝ ∞ (fun q : P1neQ => s2Inc z q.2.2.1) q :=
    ((contDiff_s2Inc z).comp hx).contDiffAt
  have hT := contDiffAt_p1neT s c p₀ z ha hw hE
  have hS1 : ContDiffAt ℝ ∞
      (fun q : P1neQ => p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1neQ => (mmCn z q.2.2.1, s2Inc z q.2.2.1)) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, s2Inc z q.2.2.1)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞
      (fun q : P1neQ => p1lS (mmCn z q.2.2.1) ((p1neT s c p₀ z q : S2) : E3)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1neQ => (mmCn z q.2.2.1, ((p1neT s c p₀ z q : S2) : E3))) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, ((p1neT s c p₀ z q : S2) : E3))) hM)
      (hCn.prodMk hT)
  have hSD := contDiff_mmSD.contDiffAt.comp q (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM z).comp hx).contDiffAt.clm_apply hSD
  have hθ : ContDiffAt ℝ ∞ (fun q => 1 - p1neTh (p1neY z q)) q :=
    contDiffAt_const.sub (contMDiffAt_iff_contDiffAt.1
      ((contMDiff_p1nsCut _ _).contMDiffAt.comp q (contMDiffAt_p1neY z q)))
  exact hθ.smul hL

/-- At height `≥ 1/2`, `c(y') = e₂`. -/
lemma p1ne_cn_eq {q : P1neQ} (h : 1 / 2 ≤ p1nsHt (p1neY z q)) :
    mmCn z q.2.2.1 = ((pt 2 : S2) : E3) :=
  p1lCen_eq_pt h

/-- **The neck field is `C^∞`** under the hypotheses of `contDiffAt_p1neFv`. -/
theorem contDiffAt_p1neZv {q : P1neQ} (ha : q.1 ∈ t4kΛ)
    (hw : q.2.1 ∈ (extChartAt p1I3 p₀).target) (hE : p1neE s z q ≠ 0)
    (hM : p1neM s c p₀ z q ≠ 0) : ContDiffAt ℝ ∞ (p1neZv s c p₀ z) q := by
  by_cases hy : p1nsHt (p1neY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1neY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1neY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1neY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1neY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1neZv, h0, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq z hy
    have hT2 : p1neT s c p₀ z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1neM, hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hy2 : p1neY z q ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hsrc : p1neT s c p₀ z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1neT s c p₀ z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1neT s c p₀ z ha hw hE)
    have hp : ContMDiffAt 𝓘(ℝ, P1neQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : P1neQ => (q.1, p1neY z q)) q :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (contMDiffAt_p1neY z q)
    have hbφ := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1 hy2).comp q hp
    have hθ := (contMDiff_p1nsCut (1 / 2) (3 / 5)).contMDiffAt.comp q (contMDiffAt_p1neY z q)
    exact contMDiffAt_iff_contDiffAt.1 (hθ.smul (hφT.sub hbφ))

end Pt

/-! ## 3. The coefficients -/

section Coef

variable {s : Fin 3} {c p₀ : p1Conf3} {z : S2}

/-- The parameters `(a, π)` where `0 < |a| < 1/2` and `π` lies in the chart target at `p₀`. -/
def p1neLamU (p₀ : p1Conf3) : Set (ℂ × (E2 × E2 × E2)) :=
  {u | u.1 ∈ t4kΛ ∧ u.2 ∈ (extChartAt p1I3 p₀).target}

lemma isOpen_p1neLamU (p₀ : p1Conf3) : IsOpen (p1neLamU p₀) :=
  (isOpen_t4kΛ.preimage continuous_fst).inter
    ((isOpen_extChartAt_target p₀).preimage continuous_snd)

variable (s c p₀ z) in
/-- **The cut-off product**: `ρ(a, π) ρ_K(⟪ι Θ_a⁻¹ y', E⟫) σ_m(1 + ⟪c(y'), T'⟫) e_k*(f)`. -/
def p1neH (ρ : ℂ × (E2 × E2 × E2) → ℝ) (m : ℝ) (f : P1neQ → E2)
    (k : Fin (Module.finrank ℝ E2)) (q : P1neQ) : ℝ :=
  ρ (q.1, q.2.1) * (p1nsRK (p1neI s z q) * (p1nsSig m (p1neM s c p₀ z q) * crd k (f q)))

/-- The hypotheses under which a value function is smooth. -/
def P1neSmooth (s : Fin 3) (c p₀ : p1Conf3) (z : S2) (f : P1neQ → E2) : Prop :=
  ∀ q : P1neQ, q.1 ∈ t4kΛ → q.2.1 ∈ (extChartAt p1I3 p₀).target → p1neE s z q ≠ 0 →
    p1neM s c p₀ z q ≠ 0 → ContDiffAt ℝ ∞ f q

lemma p1neFv_smooth : P1neSmooth s c p₀ z (p1neFv s c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1neFv s c p₀ z ha hw hE hM

lemma p1neZv_smooth : P1neSmooth s c p₀ z (p1neZv s c p₀ z) := fun _ ha hw hE hM =>
  contDiffAt_p1neZv s c p₀ z ha hw hE hM

/-- **The cut-off product is `C^∞`** for `ρ` smooth with support in `p1neLamU`, `m > 0` and a
value function smooth under `P1neSmooth`. -/
theorem contDiff_p1neH {ρ : ℂ × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1neLamU p₀) {m : ℝ} (hm : 0 < m) {f : P1neQ → E2}
    (hf : P1neSmooth s c p₀ z f) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1neH s c p₀ z ρ m f k) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hpr : Continuous fun q : P1neQ => (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  by_cases h1 : (q.1, q.2.1) ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ne_eventually_zero hpr.continuousAt h1 _
  have hU := hρs h1
  have ha : q.1 ∈ t4kΛ := hU.1
  have hw : q.2.1 ∈ (extChartAt p1I3 p₀).target := hU.2
  have hI := contDiffAt_p1neI s z ha
  by_cases h2 : p1neI s z q ∈ tsupport p1nsRK
  swap
  · have e := p1ne_eventually_zero hI.continuousAt h2 (fun q => p1nsSig m (p1neM s c p₀ z q) *
      crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1neH, show p1nsRK (p1neI s z q') * _ = 0 from hq', mul_zero]
  have hI0 : p1neI s z q ≠ 0 := by
    have := tsupport_p1nsRK h2
    simp only [mem_Ici] at this
    intro h0; rw [h0] at this; norm_num at this
  have hE := p1neE_ne_of_I s z hI0
  have hM := contDiffAt_p1neM s c p₀ z ha hw hE
  by_cases h3 : p1neM s c p₀ z q ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ne_eventually_zero hM.continuousAt h3 (fun q => crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1neH, show p1nsSig m (p1neM s c p₀ z q') * _ = 0 from hq', mul_zero, mul_zero]
  have hM0 : p1neM s c p₀ z q ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hfq := hf q ha hw hE hM0
  have hcrd : ContDiffAt ℝ ∞ (fun q => crd k (f q)) q :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp q hfq
  have hρq : ContDiffAt ℝ ∞ (fun q : P1neQ => ρ (q.1, q.2.1)) q :=
    hρ.contDiffAt.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact hρq.mul ((contDiff_p1nsRK.contDiffAt.comp q hI).mul
    (((contDiff_p1nsSig m).contDiffAt.comp q hM).mul hcrd))

/-! ### The coefficients of the composition operator -/

lemma p1ne_finrank8 :
    Module.finrank ℝ (ℂ × (E2 × E2 × E2)) = Module.finrank ℝ (Fin 8 → ℝ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_fin_fun]
  simp [finrank_euclideanSpace]

/-- **A linear identification of `ℂ × (ℝ²)³` with `ℝ⁸`.** -/
def p1neEnc : (ℂ × (E2 × E2 × E2)) ≃L[ℝ] (Fin 8 → ℝ) :=
  (LinearEquiv.ofFinrankEq _ _ p1ne_finrank8).toContinuousLinearEquiv

/-- The point `(a, π, x, V)` read from a point of the coefficients in the disc `(z, ε)`. -/
def p1neData (z : S2) (ε : ℝ) (P : P1nsPS) : P1neQ :=
  ((p1neEnc.symm (p1nsLamOf P)).1, (p1neEnc.symm (p1nsLamOf P)).2, p1nsPl z ε (p1nsPtOf P),
    p1nsAOf P)

lemma contDiff_p1neData (z : S2) (ε : ℝ) : ContDiff ℝ ∞ (p1neData z ε) := by
  have hdec : ContDiff ℝ ∞ fun P : P1nsPS => p1neEnc.symm (p1nsLamOf P) :=
    p1neEnc.symm.contDiff.comp p1nsLamOf.contDiff
  exact (contDiff_fst.comp hdec).prodMk ((contDiff_snd.comp hdec).prodMk
    (((contDiff_p1nsPl z ε).comp p1nsPtOf.contDiff).prodMk p1nsAOf.contDiff))

variable (s c p₀) in
/-- **The coefficients of the inverse** for a family of value functions `f z` (one for each
centre `z`), in the disc `i`: `χ(p) · p1neH (f zᵢ) (data)`. -/
def p1neCoef (As : SectionAtlas (E := E2) sphere3 ncMU) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1neLamU p₀) {m : ℝ} (hm : 0 < m)
    (f : S2 → P1neQ → E2) (hf : ∀ z, P1neSmooth s c p₀ z (f z)) : P1nsCoef As 8 where
  g i k P := chiP (p1nsPtOf P) *
    p1neH s c p₀ (As.center i) ρ m (f (As.center i)) k (p1neData (As.center i) (As.ε i) P)
  cd i k := (contDiff_chiP.comp p1nsPtOf.contDiff).mul
    ((contDiff_p1neH hρ hρs hm (hf (As.center i)) k).comp (contDiff_p1neData _ _))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

end Coef

end GWMemoir
