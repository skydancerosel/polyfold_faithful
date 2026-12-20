import GWMemoir.P1GlGl27
import GWMemoir.P1NSmInv25

/-!
# The one-node chart into the model at a smooth centre: the coefficients of the inverse

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12, Theorem 3.13 (pp. 69–75), Proposition 4.12 and Theorem 5.7 (the composition
with smooth functions, pp. 107, 164–169), for genus `0`, three marked points and `Q = S²`;
continued from `GWMemoir.P1GlGl27`.

At a point `v` of the model at a smooth centre `u` with gluing parameter `a`, the glued map of the
point of `N_s` must be `T'(y') = M_c⁻¹ ex(u(Θ_a⁻¹ y'), ξ_v(Θ_a⁻¹ y'))` (`p1g28Tg`), i.e.
`T'(y') = M_c⁻¹ N(ι u(Θ_a⁻¹ y') + V(y'))` with `V(y') = ι_{u(Θ_a⁻¹ y')} ξ_v(Θ_a⁻¹ y')`.  As in
`GWMemoir.P1NSmInv15`/`GWMemoir.P1NSmInv16` (the case `u = id`, with a Möbius map `M_p`), the
section of the point of `N_s` is assembled from the far field `(1 - θ) ex⁻¹(T')` and the neck field
`θ' (φ(T') - b_a φ)` (`p1neFarT`, `p1neZtT`), given by the composition operator of
`GWMemoir.P1NSmTo5` with the input `V`.

* pointwise data on `P1neQ` (the `π`-slot is not used): `p1g28E`, `p1g28I`, `p1g28T`, `p1g28M`,
  `p1g28Fv`, `p1g28Zv`; **`contDiffAt_p1g28Fv`**, **`contDiffAt_p1g28Zv`** where `0 < |a| < 1/2`,
  `ι u(Θ_a⁻¹ y') + V ≠ 0` and `1 + ⟪c(y'), T'⟫ ≠ 0`;
* the cut-off products `p1g28H`, `contDiff_p1g28H`, and the coefficients `p1g28Coef`;
* **`p1g28_far_isRep`**, **`p1g28_neck_isRep`**: for inputs `X = (enc(a, w), v, ·, ·)` with `v`
  representing `V`, `ρ(a, w) = 1` and the margin `1 + ⟪c(y), T'(y)⟫ ≥ 2m`, the output blocks
  represent the far field and the neck field of `T'`.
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

variable (s : Fin 3) (c : p1Conf3) {uC : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) (z : S2)

variable (uC) in
/-- The base point `u(Θ_a⁻¹(y'))`. -/
abbrev p1g28Yb (q : P1neQ) : S2 := uC (p1neYb s z q)

variable (uC) in
/-- `ι u(Θ_a⁻¹(y')) + V`. -/
def p1g28E (q : P1neQ) : E3 := ((p1g28Yb s uC z q : S2) : E3) + q.2.2.2

variable (uC) in
/-- `⟪ι u(Θ_a⁻¹(y')), ι u(Θ_a⁻¹(y')) + V⟫`. -/
def p1g28I (q : P1neQ) : ℝ := inner ℝ ((p1g28Yb s uC z q : S2) : E3) (p1g28E s uC z q)

variable (uC) in
/-- **The target point** `T' = M_c⁻¹ N(ι u(Θ_a⁻¹(y')) + V)`. -/
def p1g28T (q : P1neQ) : S2 := p1MobInv c (retr (p1g28E s uC z q))

variable (uC) in
/-- `1 + ⟪c(y'), T'⟫`. -/
def p1g28M (q : P1neQ) : ℝ := 1 + inner ℝ (mmCn z q.2.2.1) ((p1g28T s c uC z q : S2) : E3)

variable (uC) in
/-- **The far field read in the chart at `z`.** -/
def p1g28Fv (q : P1neQ) : E2 :=
  (1 - p1neTh (p1neY z q)) • lbM z q.2.2.1 (mmSD (mmCn z q.2.2.1,
    p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1),
    p1lS (mmCn z q.2.2.1) ((p1g28T s c uC z q : S2) : E3) -
      p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)))

variable (uC) in
/-- **The neck field**: `θ'(y') (φ(T') - b_a(y') φ(y'))`. -/
def p1g28Zv (q : P1neQ) : E2 :=
  p1neTh' (p1neY z q) • (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1g28T s c uC z q) -
    nodeSec_b stdCutoff (glLength q.1) (nodeU_chart (p1neY z q)) •
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1neY z q))

include hu in
lemma contDiffAt_p1g28Yb {q : P1neQ} (ha : q.1 ∈ t4kΛ) :
    ContDiffAt ℝ ∞ (fun q : P1neQ => ((p1g28Yb s uC z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q
      (hu.contMDiffAt.comp q (contMDiffAt_p1neYb s z ha)))

include hu in
lemma contDiffAt_p1g28E {q : P1neQ} (ha : q.1 ∈ t4kΛ) : ContDiffAt ℝ ∞ (p1g28E s uC z) q :=
  (contDiffAt_p1g28Yb s hu z ha).add
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

include hu in
lemma contDiffAt_p1g28I {q : P1neQ} (ha : q.1 ∈ t4kΛ) : ContDiffAt ℝ ∞ (p1g28I s uC z) q :=
  (contDiffAt_p1g28Yb s hu z ha).inner ℝ (contDiffAt_p1g28E s hu z ha)

lemma p1g28E_ne_of_I {q : P1neQ} (h : p1g28I s uC z q ≠ 0) : p1g28E s uC z q ≠ 0 := fun h0 => by
  apply h
  rw [p1g28I, h0, inner_zero_right]

include hu in
theorem contMDiffAt_p1g28T {q : P1neQ} (ha : q.1 ∈ t4kΛ) (hE : p1g28E s uC z q ≠ 0) :
    ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞ (p1g28T s c uC z) q := by
  have hr : ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞ (fun q => retr (p1g28E s uC z q)) q :=
    (ncM_contMDiffAt_retr hE).comp q (contDiffAt_p1g28E s hu z ha).contMDiffAt
  exact (contMDiff_p1MobInv_left c).contMDiffAt.comp q hr

include hu in
lemma contDiffAt_p1g28T {q : P1neQ} (ha : q.1 ∈ t4kΛ) (hE : p1g28E s uC z q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => ((p1g28T s c uC z q : S2) : E3)) q :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1g28T s c hu z ha hE))

include hu in
lemma contDiffAt_p1g28M {q : P1neQ} (ha : q.1 ∈ t4kΛ) (hE : p1g28E s uC z q ≠ 0) :
    ContDiffAt ℝ ∞ (p1g28M s c uC z) q :=
  contDiffAt_const.add ((contDiffAt_p1neCn z q).inner ℝ (contDiffAt_p1g28T s c hu z ha hE))

include hu in
/-- **The far field is `C^∞`** where `0 < |a| < 1/2`, `ι u(Θ_a⁻¹ y') + V ≠ 0` and
`T' ≠ -c(y')`. -/
theorem contDiffAt_p1g28Fv {q : P1neQ} (ha : q.1 ∈ t4kΛ) (hE : p1g28E s uC z q ≠ 0)
    (hM : p1g28M s c uC z q ≠ 0) : ContDiffAt ℝ ∞ (p1g28Fv s c uC z) q := by
  have hx := p1ne_contDiff_x
  have hCn := contDiffAt_p1neCn z q
  have hQ : ContDiffAt ℝ ∞ (fun q : P1neQ => s2Inc z q.2.2.1) q :=
    ((contDiff_s2Inc z).comp hx).contDiffAt
  have hT := contDiffAt_p1g28T s c hu z ha hE
  have hS1 : ContDiffAt ℝ ∞
      (fun q : P1neQ => p1lS (mmCn z q.2.2.1) (s2Inc z q.2.2.1)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1neQ => (mmCn z q.2.2.1, s2Inc z q.2.2.1)) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, s2Inc z q.2.2.1)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞
      (fun q : P1neQ => p1lS (mmCn z q.2.2.1) ((p1g28T s c uC z q : S2) : E3)) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : P1neQ => (mmCn z q.2.2.1, ((p1g28T s c uC z q : S2) : E3))) q
      (contDiffAt_p1lS (q := (mmCn z q.2.2.1, ((p1g28T s c uC z q : S2) : E3))) hM)
      (hCn.prodMk hT)
  have hSD := contDiff_mmSD.contDiffAt.comp q (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  have hL := ((contDiff_lbM z).comp hx).contDiffAt.clm_apply hSD
  have hθ : ContDiffAt ℝ ∞ (fun q => 1 - p1neTh (p1neY z q)) q :=
    contDiffAt_const.sub (contMDiffAt_iff_contDiffAt.1
      ((contMDiff_p1nsCut _ _).contMDiffAt.comp q (contMDiffAt_p1neY z q)))
  exact hθ.smul hL

include hu in
/-- **The neck field is `C^∞`** under the hypotheses of `contDiffAt_p1g28Fv`. -/
theorem contDiffAt_p1g28Zv {q : P1neQ} (ha : q.1 ∈ t4kΛ) (hE : p1g28E s uC z q ≠ 0)
    (hM : p1g28M s c uC z q ≠ 0) : ContDiffAt ℝ ∞ (p1g28Zv s c uC z) q := by
  by_cases hy : p1nsHt (p1neY z q) < 1 / 2
  · have hc : ContinuousAt (fun q => p1nsHt (p1neY z q)) q :=
      contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1neY z q).continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, p1nsHt (p1neY z q') < 1 / 2 :=
      hc.eventually_lt continuousAt_const hy
    refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    have h0 : p1neTh' (p1neY z q') = 0 := p1nsCut_eq_zero (by norm_num) hq'.le
    rw [p1g28Zv, h0, zero_smul]
  · push Not at hy
    have hcen := p1ne_cn_eq z hy
    have hT2 : p1g28T s c uC z q ≠ -pt 2 := by
      intro h
      apply hM
      rw [p1g28M, hcen, h, real_inner_comm]
      change 1 + p1nsHt (-pt 2) = 0
      rw [p1nsHt_neg_two]
      norm_num
    have hy2 : p1neY z q ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
    have hsrc : p1g28T s c uC z q ∈ (chartAt E2 (pt 2 : S2)).source := by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact p1ng_mem_source hT2
    have hφT : ContMDiffAt 𝓘(ℝ, P1neQ) 𝓘(ℝ, E2) ∞
        (fun q => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1g28T s c uC z q)) q :=
      (contMDiffAt_extChartAt' hsrc).comp q (contMDiffAt_p1g28T s c hu z ha hE)
    have hp : ContMDiffAt 𝓘(ℝ, P1neQ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
        (fun q : P1neQ => (q.1, p1neY z q)) q :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (contMDiffAt_p1neY z q)
    have hbφ := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1 hy2).comp q hp
    have hθ := (contMDiff_p1nsCut (1 / 2) (3 / 5)).contMDiffAt.comp q (contMDiffAt_p1neY z q)
    exact contMDiffAt_iff_contDiffAt.1 (hθ.smul (hφT.sub hbφ))

end Pt

/-! ## 2. The coefficients -/

section Coef

variable {s : Fin 3} {c : p1Conf3} {uC : sphere3.S → S2} {z : S2}

/-- The parameters `(a, w)` with `0 < |a| < 1/2`. -/
def p1g28LamU : Set (ℂ × (E2 × E2 × E2)) := {w | w.1 ∈ t4kΛ}

lemma isOpen_p1g28LamU : IsOpen p1g28LamU := isOpen_t4kΛ.preimage continuous_fst

variable (s c uC z) in
/-- **The cut-off product**: `ρ(a, w) ρ_K(⟪ι u(Θ_a⁻¹ y'), E⟫) σ_m(1 + ⟪c(y'), T'⟫) e_k*(f)`. -/
def p1g28H (ρ : ℂ × (E2 × E2 × E2) → ℝ) (m : ℝ) (f : P1neQ → E2)
    (k : Fin (Module.finrank ℝ E2)) (q : P1neQ) : ℝ :=
  ρ (q.1, q.2.1) * (p1nsRK (p1g28I s uC z q) * (p1nsSig m (p1g28M s c uC z q) * crd k (f q)))

/-- The hypotheses under which a value function is smooth. -/
def P1g28Smooth (s : Fin 3) (c : p1Conf3) (uC : sphere3.S → S2) (z : S2) (f : P1neQ → E2) :
    Prop :=
  ∀ q : P1neQ, q.1 ∈ t4kΛ → p1g28E s uC z q ≠ 0 → p1g28M s c uC z q ≠ 0 → ContDiffAt ℝ ∞ f q

lemma p1g28Fv_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) :
    P1g28Smooth s c uC z (p1g28Fv s c uC z) := fun _ ha hE hM =>
  contDiffAt_p1g28Fv s c hu z ha hE hM

lemma p1g28Zv_smooth (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC) :
    P1g28Smooth s c uC z (p1g28Zv s c uC z) := fun _ ha hE hM =>
  contDiffAt_p1g28Zv s c hu z ha hE hM

/-- **The cut-off product is `C^∞`** for `ρ` smooth with support in `p1g28LamU`, `m > 0` and a
value function smooth under `P1g28Smooth`. -/
theorem contDiff_p1g28H (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
    {ρ : ℂ × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : tsupport ρ ⊆ p1g28LamU) {m : ℝ} (hm : 0 < m) {f : P1neQ → E2}
    (hf : P1g28Smooth s c uC z f) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1g28H s c uC z ρ m f k) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hpr : Continuous fun q : P1neQ => (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  by_cases h1 : (q.1, q.2.1) ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ne_eventually_zero hpr.continuousAt h1 _
  have ha : q.1 ∈ t4kΛ := hρs h1
  have hI := contDiffAt_p1g28I s hu z ha
  by_cases h2 : p1g28I s uC z q ∈ tsupport p1nsRK
  swap
  · have e := p1ne_eventually_zero hI.continuousAt h2 (fun q => p1nsSig m (p1g28M s c uC z q) *
      crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1g28H, show p1nsRK (p1g28I s uC z q') * _ = 0 from hq', mul_zero]
  have hI0 : p1g28I s uC z q ≠ 0 := by
    have := tsupport_p1nsRK h2
    simp only [mem_Ici] at this
    intro h0; rw [h0] at this; norm_num at this
  have hE := p1g28E_ne_of_I s z hI0
  have hM := contDiffAt_p1g28M s c hu z ha hE
  by_cases h3 : p1g28M s c uC z q ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ne_eventually_zero hM.continuousAt h3 (fun q => crd k (f q))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with q' hq'
    rw [p1g28H, show p1nsSig m (p1g28M s c uC z q') * _ = 0 from hq', mul_zero, mul_zero]
  have hM0 : p1g28M s c uC z q ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hfq := hf q ha hE hM0
  have hcrd : ContDiffAt ℝ ∞ (fun q => crd k (f q)) q :=
    (LinearMap.toContinuousLinearMap (crd k)).contDiff.contDiffAt.comp q hfq
  have hρq : ContDiffAt ℝ ∞ (fun q : P1neQ => ρ (q.1, q.2.1)) q :=
    hρ.contDiffAt.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact hρq.mul ((contDiff_p1nsRK.contDiffAt.comp q hI).mul
    (((contDiff_p1nsSig m).contDiffAt.comp q hM).mul hcrd))

variable (s c) in
/-- **The coefficients of the inverse at the centre `u`** for a family of value functions `f z`,
in the disc `i`: `χ(p) · p1g28H (f zᵢ) (data)`. -/
def p1g28Coef (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC)
    (As : SectionAtlas (E := E2) sphere3 ncMU) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g28LamU) {m : ℝ} (hm : 0 < m)
    (f : S2 → P1neQ → E2) (hf : ∀ z, P1g28Smooth s c uC z (f z)) : P1nsCoef As 8 where
  g i k P := chiP (p1nsPtOf P) *
    p1g28H s c uC (As.center i) ρ m (f (As.center i)) k (p1neData (As.center i) (As.ε i) P)
  cd i k := (contDiff_chiP.comp p1nsPtOf.contDiff).mul
    ((contDiff_p1g28H hu hρ hρs hm (hf (As.center i)) k).comp (contDiff_p1neData _ _))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

end Coef

/-! ## 3. The target map and the data -/

section Sec

variable (s : Fin 3) (c : p1Conf3) (uC : sphere3.S → S2) (a : ℂ) (ξ : Section E2 sphere3)

/-- **The target map** `T'(y) = M_c⁻¹ ex(u(Θ_a⁻¹ y), ξ(Θ_a⁻¹ y))`. -/
def p1g28Tg (y : S2) : S2 :=
  p1MobInv c (ncM_localAddition.ex ⟨uC (p1nseThi s a y), ξ (p1nseThi s a y)⟩)

/-- The input section `y ↦ ι_{u(Θ_a⁻¹ y)} ξ(Θ_a⁻¹ y)`. -/
def p1g28V (y : S2) : E3 := incD (uC (p1nseThi s a y)) (ξ (p1nseThi s a y))

lemma p1g28Tg_Th (y : S2) :
    p1g28Tg s c uC a ξ (p1nsTh s a y) = p1MobInv c (ncM_localAddition.ex ⟨uC y, ξ y⟩) := by
  rw [p1g28Tg, p1nseThi_p1nsTh]

variable {a} (z : S2) (ha : a ∈ t4kΛ) (w : E2 × E2 × E2) (x : E2)

include ha in
lemma p1g28T_data :
    p1g28T s c uC z (a, w, x, p1g28V s uC a ξ (lbq z x)) = p1g28Tg s c uC a ξ (lbq z x) := by
  unfold p1g28T p1g28E p1g28Yb
  rw [p1neYb_data s w z ha x]
  rfl

include ha in
lemma p1g28I_data : p1g28I s uC z (a, w, x, p1g28V s uC a ξ (lbq z x)) = 1 := by
  unfold p1g28I p1g28E p1g28Yb
  rw [p1neYb_data s w z ha x]
  exact ncM_inner_lift _ _

include ha in
lemma p1g28M_data : p1g28M s c uC z (a, w, x, p1g28V s uC a ξ (lbq z x)) =
    1 + inner ℝ (p1lCen (lbq z x)) ((p1g28Tg s c uC a ξ (lbq z x) : S2) : E3) := by
  rw [p1g28M, p1g28T_data s c uC ξ z ha w x]
  rfl

include ha in
lemma p1g28Fv_data : p1g28Fv s c uC z (a, w, x, p1g28V s uC a ξ (lbq z x)) =
    tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x)
      (p1neFarT (p1g28Tg s c uC a ξ) (lbq z x)) := by
  rw [p1neFarT, map_smul, p1ne_tcc_locInv, p1g28Fv, p1g28T_data s c uC ξ z ha w x]

include ha in
lemma p1g28Zv_data : p1g28Zv s c uC z (a, w, x, p1g28V s uC a ξ (lbq z x)) =
    p1neZtT a (p1g28Tg s c uC a ξ) (lbq z x) := by
  rw [p1g28Zv, p1g28T_data s c uC ξ z ha w x]
  rfl

end Sec

/-! ## 4. The output blocks -/

section Rep

variable {s : Fin 3} {c : p1Conf3} {uC : sphere3.S → S2} {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ uC}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks, pointwise.** -/
theorem p1g28_SB_rep (GB : GlueData (p1nsCst E3 As)) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g28LamU) {m : ℝ} (hm : 0 < m)
    {f : S2 → P1neQ → E2} (hf : ∀ z, P1g28Smooth s c uC z (f z))
    {X : (p1nsX 8 As δs h0s hmonos) 0} {w : ℂ × (E2 × E2 × E2)}
    (hXl : (X.1 : Fin 8 → ℝ) = p1neEnc w) {V : S2 → E3}
    (hX1 : IsRep (A := p1nsCst E3 As) V X.2.1) (hρ1 : ρ w = 1) (i : Fin As.nd)
    (k : Fin (Module.finrank ℝ E2)) {R : ℝ × ℝ → ℝ}
    (hR : ∀ p : ℝ × ℝ, discCut p ≠ 0 →
      1 / 2 ≤ p1g28I s uC (As.center i) (w.1, w.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      2 * m ≤ p1g28M s c uC (As.center i) (w.1, w.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      crd k (f (As.center i) (w.1, w.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p))) = R p) :
    (H.val ((p1nsSB GB δs h0s hmonos (p1g28Coef s c hu As hρ hρs hm f hf) 0 X).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * R p := by
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1g28Coef s c hu As hρ hρs hm f hf) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l] with p hp h1p
  rw [hp]
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set z := As.center i
  set ε := As.ε i
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nsLamOf P = (X.1 : Fin 8 → ℝ) := by
    funext j
    change (X.1 : Fin 8 → ℝ) j * chiP p = _
    rw [hchi, mul_one]
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = V (sphere3.discPt z ε p) := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hdata : p1neData z ε P = (w.1, w.2, p1nsPl z ε p, V (sphere3.discPt z ε p)) := by
    unfold p1neData
    rw [hlam, hpt, hAv, hXl, p1neEnc.symm_apply_apply]
  obtain ⟨hI, hM, hv⟩ := hR p hdc
  change discCut p * (chiP (p1nsPtOf P) *
    p1g28H s c uC z ρ m (f z) k (p1neData z ε P)) = discCut p * R p
  rw [hpt, hchi, hdata]
  simp only [p1g28H, hρ1, p1nsRK_one hI, p1nsSig_one hm hM, hv]
  ring

variable (s c hu) in
/-- **The output blocks of the far coefficients represent the far field of `T'`.** -/
theorem p1g28_far_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g28LamU) {m : ℝ} (hm : 0 < m)
    {a : ℂ} (ha : a ∈ t4kΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 8 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 8 → ℝ) = p1neEnc (a, w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1g28V s uC a ξ) X.2.1) (hρ1 : ρ (a, w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g28Tg s c uC a ξ y : S2) : E3)) :
    IsRep (A := As) (p1neFarT (p1g28Tg s c uC a ξ))
      (p1nsSB GB δs h0s hmonos (p1g28Coef s c hu As hρ hρs hm (p1g28Fv s c uC)
        fun _ => p1g28Fv_smooth hu) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  refine (p1g28_SB_rep GB hρ hρs hm _ hXl hX1 hρ1 i k fun p _ => ?_)
  set z := As.center i
  set x := p1nsPl z (As.ε i) p
  have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
  rw [hy, p1g28I_data s uC ξ z ha w x, p1g28M_data s c uC ξ z ha w x,
    p1g28Fv_data s c uC ξ z ha w x]
  exact ⟨by norm_num, hmar _, rfl⟩

variable (s c hu) in
/-- **The output blocks of the neck coefficients represent the neck field of `T'`** in the
constant atlas of `sphere3` with values in `ℝ²`. -/
theorem p1g28_neck_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : ℂ × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g28LamU) {m : ℝ} (hm : 0 < m)
    {a : ℂ} (ha : a ∈ t4kΛ) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 8 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 8 → ℝ) = p1neEnc (a, w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1g28V s uC a ξ) X.2.1) (hρ1 : ρ (a, w) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1g28Tg s c uC a ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1neZtT a (p1g28Tg s c uC a ξ))
      (p1nsSB GB δs h0s hmonos (p1g28Coef s c hu As hρ hρs hm (p1g28Zv s c uC)
        fun _ => p1g28Zv_smooth hu) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1g28_SB_rep (R := fun p => crd k (p1neZtT a (p1g28Tg s c uC a ξ)
      (sphere3.discPt (As.center i) (As.ε i) p))) (hu := hu) GB hρ hρs hm (f := p1g28Zv s c uC)
      (fun _ => p1g28Zv_smooth hu) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1g28I_data s uC ξ z ha w x, p1g28M_data s c uC ξ z ha w x,
        p1g28Zv_data s c uC ξ z ha w x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

end Rep

end GWMemoir
