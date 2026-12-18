import GWMemoir.SaDiskNlPhiZero

/-!
# The change of gluing parameter `a′ = c⁻¹(λ c(a))`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 70–75), for `Z̄₀,₃(ℙ¹, [ℙ¹])`.  In a transition between two nodal charts the coordinates at
the node change by `z ↦ λz + O(z²)` on one side, `λ ∈ ℂ^×`, and in the gluing relation
`zw = c(a)` (`nodeSa_gluing_relation`) the gluing parameter changes by

  `a′(λ, a) = c⁻¹(λ c(a))`,   `a′(λ, 0) = 0`                                    (`p1pm`)

with the exponential gluing profile `c(a) = e^{-2π(φ(|a|) + 2)} a/|a|`, `φ(r) = e^{1/r} - e`
(`nodeSa_c`), and its explicit inverse `c⁻¹(w) = w / (|w| log(e - 2 - log|w|/2π))`
(`sdnl_cinv`).  The map `c` is not holomorphic: only its radial part carries the profile.

## The closed form

With `E(a) = e^{-1/|a|}` (`em257_E`, flat at `0`), `ℓ(λ) = log|λ|/2π` (`p1pmL`) and
`ℓ_{-1}(x) = log(1 - x)/x` (`h257_ℓ (-1)`), for `λ ≠ 0` and `|λ c(a)| < η = e^{-20π}`:

  `a′(λ, a) = (λ/|λ|) · a / (1 + |a| E(a) ℓ(λ) ℓ_{-1}(E(a) ℓ(λ)))`             (`p1pm_eq_F`).

So `a′` is the rotation `a ↦ (λ/|λ|) a` up to a real factor that is `1` plus a flat function of
`a`; the modulus `|λ|` enters only through the flat term.  The right side is jointly C^∞ in
`(λ, a)`, also at `a = 0`, because `E` and `|a| E(a)` are C^∞ on `ℂ` (`em257_contDiff_E`,
`em257_contDiff_normE`).  For `|λ| = 1` it is the rotation `a′ = λa` (`p1pm_of_norm_one`).

## Main results

* **`p1pm_contDiffOn`**: `(λ, a) ↦ a′(λ, a)` is C^∞ on the open set
  `p1pmDom = {λ ≠ 0, |λ c(a)| < η}` (with `c(0) = 0`, `sdnl_cZ`), which contains `(λ, 0)` for
  every `λ ≠ 0`.
* **`p1pm_contDiff`**: for `λ₀ ≠ 0` there are `δ, ρ > 0` with `a′` C^∞ on
  `B(λ₀, δ) × B(0, ρ)`, and `a′(λ, 0) = 0`.
* **`p1pm_cZ`**, **`p1pm_eq_iff`**: `a′(λ, a)` is the unique `b` with `c(b) = λ c(a)`.
* **`p1pm_inv`**: on `p1pmW = p1pmDom ∩ {|c(a)| < η}` the map `a′(λ⁻¹, ·)` inverts `a′(λ, ·)`;
  **`p1pmΨ_contDiffOn`**, **`p1pmΨ_mapsTo`**, **`p1pmΨ_invol`**: `(λ, a) ↦ (λ⁻¹, a′(λ, a))` is a
  C^∞ involution of the open set `p1pmW`.
* **`p1pm_comp`**: the composition law `a′(μ, a′(λ, a)) = a′(μλ, a)`.
* **`p1pm_one`**: `a′(1, a) = a`; **`p1pm_witness`**: `λ = 1` gives the identity, and at `λ = 2`
  the map moves every `a ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir

open Neck Trans257

/-! ## 1. Definitions -/

/-- `ℓ(λ) = log|λ| / 2π`. -/
def p1pmL (l : ℂ) : ℝ := Real.log ‖l‖ / (2 * Real.pi)

/-- **The change of gluing parameter** `a′(λ, a) = c⁻¹(λ c(a))`, `a′(λ, 0) = 0`. -/
def p1pm (l a : ℂ) : ℂ := if a = 0 then 0 else sdnl_cinv (l * nodeSa_c a)

/-- The denominator `D(λ, a) = 1 + |a| E(a) ℓ(λ) ℓ_{-1}(E(a) ℓ(λ))`. -/
def p1pmD (l a : ℂ) : ℝ :=
  1 + (‖a‖ * em257_E a) * p1pmL l * h257_ℓ (-1) (em257_E a * p1pmL l)

/-- **The closed form** `(λ/|λ|) · a / D(λ, a)`. -/
def p1pmF (l a : ℂ) : ℂ := (((p1pmD l a)⁻¹ * ‖l‖⁻¹ : ℝ) : ℂ) * (l * a)

/-- The domain `{λ ≠ 0, |λ c(a)| < η}`, `c(0) = 0`. -/
def p1pmDom : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ ‖p.1 * sdnl_cZ p.2‖ < sdnl_η}

/-- The domain on which `a′(λ⁻¹, ·)` inverts `a′(λ, ·)`: also `|c(a)| < η`. -/
def p1pmW : Set (ℂ × ℂ) := {p | p ∈ p1pmDom ∧ ‖sdnl_cZ p.2‖ < sdnl_η}

/-- `Ψ(λ, a) = (λ⁻¹, a′(λ, a))`. -/
def p1pmΨ (p : ℂ × ℂ) : ℂ × ℂ := (p.1⁻¹, p1pm p.1 p.2)

/-! ## 2. Basic facts -/

lemma p1pm_zero (l : ℂ) : p1pm l 0 = 0 := if_pos rfl

lemma p1pm_of_ne (l : ℂ) {a : ℂ} (ha : a ≠ 0) : p1pm l a = sdnl_cinv (l * nodeSa_c a) :=
  if_neg ha

lemma p1pm_η_pos : 0 < sdnl_η := Real.exp_pos _

lemma p1pmD_zero (l : ℂ) : p1pmD l 0 = 1 := by simp [p1pmD]

lemma p1pmF_zero (l : ℂ) : p1pmF l 0 = 0 := by simp [p1pmF]

/-- `c(a) = |c(a)| |a|⁻¹ a`. -/
lemma p1pm_c_eq {a : ℂ} (ha : a ≠ 0) :
    nodeSa_c a = ((‖nodeSa_c a‖ * ‖a‖⁻¹ : ℝ) : ℂ) * a := by
  rw [nodeSa_norm_c, glLength, expProfile]; exact sdnl_c_eq ha

/-- **`c⁻¹ ∘ c = id`** on `ℂ^×`. -/
theorem p1pm_cinv_c {a : ℂ} (ha : a ≠ 0) : sdnl_cinv (nodeSa_c a) = a := by
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hpi := Real.pi_pos
  have hX : sdnl_X (nodeSa_c a) = Real.exp ‖a‖⁻¹ := by
    rw [sdnl_X, nodeSa_norm_c, Real.log_exp, glLength, expProfile]
    field_simp
    ring
  have hc := p1pm_c_eq ha
  set c := nodeSa_c a
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  rw [sdnl_cinv, hX, Real.log_exp, inv_inv]
  have : ‖a‖ * ‖c‖⁻¹ * (‖c‖ * ‖a‖⁻¹) = 1 := by field_simp
  calc ((‖a‖ * ‖c‖⁻¹ : ℝ) : ℂ) * c
      = ((‖a‖ * ‖c‖⁻¹ : ℝ) : ℂ) * (((‖c‖ * ‖a‖⁻¹ : ℝ) : ℂ) * a) := congrArg _ hc
    _ = a := by rw [← mul_assoc, ← Complex.ofReal_mul, this, Complex.ofReal_one, one_mul]

/-- `|c(a)| ≤ |a|` on `ℂ`, with `c(0) = 0`. -/
lemma p1pm_norm_cZ_le (a : ℂ) : ‖sdnl_cZ a‖ ≤ ‖a‖ := by
  by_cases ha : a = 0
  · subst ha; simp [sdnl_cZ_zero]
  · rw [sdnl_cZ_eq ha]; exact sdnl_norm_c_le ha

/-- **`c` is injective on `ℂ`** (with `c(0) = 0`). -/
theorem p1pm_cZ_injective : Injective sdnl_cZ := by
  intro a b h
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · rw [ha, hb]
    · rw [ha, sdnl_cZ_zero, sdnl_cZ_eq hb] at h
      exact absurd h.symm (nodeSa_c_ne_zero b)
  · by_cases hb : b = 0
    · rw [hb, sdnl_cZ_zero, sdnl_cZ_eq ha] at h
      exact absurd h (nodeSa_c_ne_zero a)
    · rw [sdnl_cZ_eq ha, sdnl_cZ_eq hb] at h
      exact nodeSa_c_injective ha hb h

lemma p1pm_cZ_eq_zero {a : ℂ} : sdnl_cZ a = 0 ↔ a = 0 :=
  ⟨fun h => p1pm_cZ_injective (h.trans sdnl_cZ_zero.symm), fun h => h ▸ sdnl_cZ_zero⟩

lemma p1pm_isOpen_dom : IsOpen p1pmDom :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_lt (continuous_norm.comp
    (continuous_fst.mul (sdnl_contDiff_cZ.continuous.comp continuous_snd))) continuous_const)

lemma p1pm_isOpen_W : IsOpen p1pmW :=
  p1pm_isOpen_dom.inter (isOpen_lt (continuous_norm.comp
    (sdnl_contDiff_cZ.continuous.comp continuous_snd)) continuous_const)

lemma p1pm_W_sub_dom : p1pmW ⊆ p1pmDom := fun _ h => h.1

/-- `(λ, 0) ∈ p1pmW` for every `λ ≠ 0`. -/
lemma p1pm_mem_W_zero {l : ℂ} (hl : l ≠ 0) : (l, 0) ∈ p1pmW :=
  ⟨⟨hl, by simp [sdnl_cZ_zero, p1pm_η_pos]⟩, by simp [sdnl_cZ_zero, p1pm_η_pos]⟩

/-! ## 3. The closed form -/

/-- `X(λ c(a)) = e^{1/|a|} (1 - E(a) ℓ(λ))`. -/
lemma p1pm_X_eq {l a : ℂ} (hl : l ≠ 0) (ha : a ≠ 0) :
    sdnl_X (l * nodeSa_c a) = Real.exp ‖a‖⁻¹ * (1 - em257_E a * p1pmL l) := by
  have hln := norm_pos_iff.2 hl
  have hpi := Real.pi_pos
  have hEe : em257_E a * Real.exp ‖a‖⁻¹ = 1 := h257_E_mul_exp ha
  rw [sdnl_X, norm_mul, Real.log_mul hln.ne' (norm_pos_iff.2 (nodeSa_c_ne_zero a)).ne',
    nodeSa_norm_c, Real.log_exp, glLength, expProfile, p1pmL]
  have h1 : (Real.log ‖l‖ + -2 * Real.pi * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) /
      (2 * Real.pi) = Real.log ‖l‖ / (2 * Real.pi) - (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2) := by
    field_simp
    ring
  rw [h1]
  linear_combination (Real.log ‖l‖ / (2 * Real.pi)) * hEe

/-- On the domain, for `a ≠ 0`: `X(λ c(a)) > e²`, `1 - E ℓ > 0`, and
`log X(λ c(a)) = 1/|a| + E ℓ ℓ_{-1}(E ℓ)`. -/
lemma p1pm_dom_ne {l a : ℂ} (hp : (l, a) ∈ p1pmDom) (ha : a ≠ 0) :
    Real.exp 2 < sdnl_X (l * nodeSa_c a) ∧ 0 < 1 + (-1) * (em257_E a * p1pmL l) ∧
      Real.log (sdnl_X (l * nodeSa_c a)) =
        ‖a‖⁻¹ + em257_E a * p1pmL l * h257_ℓ (-1) (em257_E a * p1pmL l) := by
  obtain ⟨hl, hη⟩ := hp
  change l ≠ 0 at hl
  change ‖l * sdnl_cZ a‖ < sdnl_η at hη
  rw [sdnl_cZ_eq ha] at hη
  have hw0 : l * nodeSa_c a ≠ 0 := mul_ne_zero hl (nodeSa_c_ne_zero a)
  have hX := sdnl_X_gt hw0 hη
  refine ⟨hX, ?_, ?_⟩
  · rw [p1pm_X_eq hl ha] at hX
    have h := pos_of_mul_pos_right ((Real.exp_pos 2).trans hX) (Real.exp_pos _).le
    linarith
  · rw [p1pm_X_eq hl ha] at hX ⊢
    have h := pos_of_mul_pos_right ((Real.exp_pos 2).trans hX) (Real.exp_pos _).le
    rw [Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]
    have hL := h257_mul_ℓ (-1) (x := em257_E a * p1pmL l) (by linarith)
    rw [hL]
    congr 2
    ring

/-- **`D(λ, a) > 0`** on the domain. -/
lemma p1pm_D_pos {l a : ℂ} (hp : (l, a) ∈ p1pmDom) : 0 < p1pmD l a := by
  by_cases ha : a = 0
  · subst ha; rw [p1pmD_zero]; exact one_pos
  obtain ⟨hX, -, hlog⟩ := p1pm_dom_ne hp ha
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h2 : 2 < Real.log (sdnl_X (l * nodeSa_c a)) := by
    rw [Real.lt_log_iff_exp_lt ((Real.exp_pos 2).trans hX)]; exact hX
  have hden : p1pmD l a = ‖a‖ * (‖a‖⁻¹ +
      em257_E a * p1pmL l * h257_ℓ (-1) (em257_E a * p1pmL l)) := by
    rw [p1pmD, mul_add, mul_inv_cancel₀ hr.ne']; ring
  rw [hden, ← hlog]
  positivity

/-- **`a′(λ, a)` is given by the closed form** on the domain. -/
theorem p1pm_eq_F {l a : ℂ} (hp : (l, a) ∈ p1pmDom) : p1pm l a = p1pmF l a := by
  by_cases ha : a = 0
  · subst ha; rw [p1pm_zero, p1pmF_zero]
  have hl : l ≠ 0 := hp.1
  obtain ⟨hX, -, hlog⟩ := p1pm_dom_ne hp ha
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hln : 0 < ‖l‖ := norm_pos_iff.2 hl
  have h2 : 2 < Real.log (sdnl_X (l * nodeSa_c a)) := by
    rw [Real.lt_log_iff_exp_lt ((Real.exp_pos 2).trans hX)]; exact hX
  have hc2 := p1pm_c_eq ha
  set c := nodeSa_c a with hcdef
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  set x := em257_E a * p1pmL l * h257_ℓ (-1) (em257_E a * p1pmL l) with hx
  have hpos : 0 < ‖a‖⁻¹ + x := by rw [← hlog]; linarith
  have hden : p1pmD l a = ‖a‖ * (‖a‖⁻¹ + x) := by
    rw [p1pmD, mul_add, mul_inv_cancel₀ hr.ne', hx]; ring
  have key : (‖a‖⁻¹ + x)⁻¹ * (‖l‖ * ‖c‖)⁻¹ * (‖c‖ * ‖a‖⁻¹) = (p1pmD l a)⁻¹ * ‖l‖⁻¹ := by
    rw [hden]
    field_simp
  have hlc : l * c = ((‖c‖ * ‖a‖⁻¹ : ℝ) : ℂ) * (l * a) := by
    conv_lhs => rw [hc2]
    ring
  rw [p1pm_of_ne l ha, sdnl_cinv, hlog, norm_mul, p1pmF, hlc, ← mul_assoc,
    ← Complex.ofReal_mul, key]

/-! ## 4. Smoothness -/

/-- The closed form is C^∞ at every point of the domain, including `a = 0`. -/
theorem p1pm_contDiffAt_F {p : ℂ × ℂ} (hp : p ∈ p1pmDom) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1pmF q.1 q.2) p := by
  obtain ⟨l, a⟩ := p
  have hl : l ≠ 0 := hp.1
  have h1 : 0 < 1 + (-1) * (em257_E a * p1pmL l) := by
    by_cases ha : a = 0
    · subst ha; simp [sdnl_E_zero]
    · exact (p1pm_dom_ne hp ha).2.1
  have hD : 0 < p1pmD l a := p1pm_D_pos hp
  have hfst : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.1) (l, a) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2) (l, a) := contDiffAt_snd
  have hn0 : ‖l‖ ≠ 0 := norm_ne_zero_iff.2 hl
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖) (l, a) :=
    ContDiffAt.comp (g := fun z : ℂ => ‖z‖) (l, a) (contDiffAt_norm ℝ hl) hfst
  have hL : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1pmL q.1) (l, a) :=
    (ContDiffAt.comp (g := Real.log) (l, a) (Real.contDiffAt_log.2 hn0) hn).div_const _
  have hE : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => em257_E q.2) (l, a) :=
    ContDiffAt.comp (g := em257_E) (l, a) em257_contDiff_E.contDiffAt hsnd
  have hx : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => em257_E q.2 * p1pmL q.1) (l, a) := hE.mul hL
  have hO : IsOpen {x : ℝ | 0 < 1 + (-1) * x} := isOpen_lt continuous_const (by fun_prop)
  have hh : ContDiffAt ℝ ∞ (h257_ℓ (-1)) (em257_E a * p1pmL l) :=
    (h257_contDiffOn_ℓ (-1)).contDiffAt (hO.mem_nhds h1)
  have hhx : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => h257_ℓ (-1) (em257_E q.2 * p1pmL q.1)) (l, a) :=
    ContDiffAt.comp (g := h257_ℓ (-1)) (f := fun q : ℂ × ℂ => em257_E q.2 * p1pmL q.1)
      (l, a) hh hx
  have hNE : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.2‖ * em257_E q.2) (l, a) :=
    ContDiffAt.comp (g := fun z : ℂ => ‖z‖ * em257_E z) (l, a)
      em257_contDiff_normE.contDiffAt hsnd
  have hDd : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1pmD q.1 q.2) (l, a) :=
    contDiffAt_const.add ((hNE.mul hL).mul hhx)
  have hr : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (p1pmD q.1 q.2)⁻¹ * ‖q.1‖⁻¹) (l, a) :=
    (hDd.inv hD.ne').mul (hn.inv hn0)
  exact (ofRealCLM.contDiff.contDiffAt.comp (l, a) hr).mul (hfst.mul hsnd)

/-- **`(λ, a) ↦ a′(λ, a)` is C^∞ on the open domain `{λ ≠ 0, |λ c(a)| < η}`.** -/
theorem p1pm_contDiffOn : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => p1pm p.1 p.2) p1pmDom := by
  intro p hp
  refine ((p1pm_contDiffAt_F hp).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [p1pm_isOpen_dom.mem_nhds hp] with q hq
  exact p1pm_eq_F (l := q.1) (a := q.2) hq

/-- For fixed `λ`, `a ↦ a′(λ, a)` is C^∞ on `{a : |λ c(a)| < η}`. -/
theorem p1pm_contDiffOn_fiber {l : ℂ} :
    ContDiffOn ℝ ∞ (p1pm l) {a | (l, a) ∈ p1pmDom} :=
  p1pm_contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ h => h

/-- **Product neighbourhoods**: for `λ₀ ≠ 0` there are `δ, ρ > 0`, `ρ ≤ 1/2`, with
`B(λ₀, δ) × B(0, ρ) ⊆ p1pmW`. -/
theorem p1pm_ball_subset {l₀ : ℂ} (hl0 : l₀ ≠ 0) :
    ∃ δ > 0, ∃ ρ > 0, ρ ≤ 1 / 2 ∧ Metric.ball l₀ δ ×ˢ Metric.ball 0 ρ ⊆ p1pmW := by
  have hn0 : 0 < ‖l₀‖ := norm_pos_iff.2 hl0
  have hη := p1pm_η_pos
  have hη8 := sdnl_η_lt
  refine ⟨‖l₀‖ / 2, by positivity, sdnl_η / (2 * (‖l₀‖ + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  rintro ⟨l, a⟩ ⟨hl, ha⟩
  rw [Metric.mem_ball, dist_eq_norm] at hl
  rw [Metric.mem_ball, dist_zero_right] at ha
  have hl1 : ‖l₀‖ / 2 < ‖l‖ := by
    have := norm_sub_norm_le l₀ l
    rw [norm_sub_rev] at this; linarith
  have hl2 : ‖l‖ < 2 * (‖l₀‖ + 1) := by
    have := norm_le_norm_add_norm_sub' l l₀
    linarith
  have hlpos : 0 < ‖l‖ := by linarith
  have hc := p1pm_norm_cZ_le a
  have hρ : sdnl_η / (2 * (‖l₀‖ + 1)) * (2 * (‖l₀‖ + 1)) = sdnl_η := by field_simp
  have hρ2 : sdnl_η / (2 * (‖l₀‖ + 1)) < sdnl_η := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨⟨norm_pos_iff.1 hlpos, ?_⟩, ?_⟩
  · change ‖l * sdnl_cZ a‖ < sdnl_η
    rw [norm_mul]
    calc ‖l‖ * ‖sdnl_cZ a‖ ≤ ‖l‖ * ‖a‖ := mul_le_mul_of_nonneg_left hc hlpos.le
      _ < ‖l‖ * (sdnl_η / (2 * (‖l₀‖ + 1))) := mul_lt_mul_of_pos_left ha hlpos
      _ ≤ (2 * (‖l₀‖ + 1)) * (sdnl_η / (2 * (‖l₀‖ + 1))) :=
          mul_le_mul_of_nonneg_right hl2.le (by positivity)
      _ = sdnl_η := by rw [mul_comm, hρ]
  · change ‖sdnl_cZ a‖ < sdnl_η
    linarith

/-- **`a′` is C^∞ on a product neighbourhood `B(λ₀, δ) × B(0, ρ)`** of `(λ₀, 0)`, `λ₀ ≠ 0`, and
`a′(λ, 0) = 0`. -/
theorem p1pm_contDiff {l₀ : ℂ} (hl0 : l₀ ≠ 0) :
    ∃ δ > 0, ∃ ρ > 0, ρ ≤ 1 / 2 ∧ Metric.ball l₀ δ ×ˢ Metric.ball 0 ρ ⊆ p1pmW ∧
      ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => p1pm p.1 p.2) (Metric.ball l₀ δ ×ˢ Metric.ball 0 ρ) ∧
      ∀ l : ℂ, p1pm l 0 = 0 := by
  obtain ⟨δ, hδ, ρ, hρ, hρ2, hsub⟩ := p1pm_ball_subset hl0
  exact ⟨δ, hδ, ρ, hρ, hρ2, hsub,
    p1pm_contDiffOn.mono (hsub.trans p1pm_W_sub_dom), p1pm_zero⟩

/-- On the unit circle `a′` is the rotation: `a′(λ, a) = λa` for `|λ| = 1`. -/
theorem p1pm_of_norm_one {l a : ℂ} (hl : ‖l‖ = 1) (hp : (l, a) ∈ p1pmDom) :
    p1pm l a = l * a := by
  rw [p1pm_eq_F hp, p1pmF, p1pmD, p1pmL, hl, Real.log_one]
  simp

/-! ## 5. The characterization, the inverse and the composition law -/

/-- **`a′` on the domain**: for `a ≠ 0`, `a′ ≠ 0`, `|a′| < 1/2` and `c(a′) = λ c(a)`. -/
theorem p1pm_spec {l a : ℂ} (hp : (l, a) ∈ p1pmDom) (ha : a ≠ 0) :
    p1pm l a ≠ 0 ∧ ‖p1pm l a‖ < 1 / 2 ∧ nodeSa_c (p1pm l a) = l * nodeSa_c a := by
  have hl : l ≠ 0 := hp.1
  have hη : ‖l * sdnl_cZ a‖ < sdnl_η := hp.2
  rw [sdnl_cZ_eq ha] at hη
  rw [p1pm_of_ne l ha]
  exact sdnl_cinv_spec (mul_ne_zero hl (nodeSa_c_ne_zero a)) hη

/-- **`c(a′(λ, a)) = λ c(a)`** on the domain (with `c(0) = 0`). -/
theorem p1pm_cZ {l a : ℂ} (hp : (l, a) ∈ p1pmDom) : sdnl_cZ (p1pm l a) = l * sdnl_cZ a := by
  by_cases ha : a = 0
  · subst ha; rw [p1pm_zero, sdnl_cZ_zero, mul_zero]
  obtain ⟨h0, -, hc⟩ := p1pm_spec hp ha
  rw [sdnl_cZ_eq h0, hc, sdnl_cZ_eq ha]

/-- **`a′(λ, a)` is the unique `b` with `c(b) = λ c(a)`.** -/
theorem p1pm_eq_iff {l a b : ℂ} (hp : (l, a) ∈ p1pmDom) :
    p1pm l a = b ↔ sdnl_cZ b = l * sdnl_cZ a :=
  ⟨fun h => h ▸ p1pm_cZ hp, fun h => p1pm_cZ_injective ((p1pm_cZ hp).trans h.symm)⟩

/-- **The witness `λ = 1`**: `a′(1, a) = a` for every `a`. -/
theorem p1pm_one (a : ℂ) : p1pm 1 a = a := by
  by_cases ha : a = 0
  · subst ha; exact p1pm_zero 1
  · rw [p1pm_of_ne 1 ha, one_mul, p1pm_cinv_c ha]

/-- **The inverse**: on `p1pmW`, `(λ⁻¹, a′(λ, a)) ∈ p1pmW` and `a′(λ⁻¹, a′(λ, a)) = a`. -/
theorem p1pm_inv {l a : ℂ} (hp : (l, a) ∈ p1pmW) :
    (l⁻¹, p1pm l a) ∈ p1pmW ∧ p1pm l⁻¹ (p1pm l a) = a := by
  obtain ⟨hd, hc⟩ := hp
  have hl : l ≠ 0 := hd.1
  have hη : ‖l * sdnl_cZ a‖ < sdnl_η := hd.2
  change ‖sdnl_cZ a‖ < sdnl_η at hc
  have hcz := p1pm_cZ hd
  have e : l⁻¹ * sdnl_cZ (p1pm l a) = sdnl_cZ a := by
    rw [hcz, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  have hd' : (l⁻¹, p1pm l a) ∈ p1pmDom := by
    refine ⟨inv_ne_zero hl, ?_⟩
    change ‖l⁻¹ * sdnl_cZ (p1pm l a)‖ < sdnl_η
    rw [e]; exact hc
  refine ⟨⟨hd', ?_⟩, (p1pm_eq_iff hd').2 e.symm⟩
  change ‖sdnl_cZ (p1pm l a)‖ < sdnl_η
  rw [hcz]; exact hη

/-- **The composition law** `a′(μ, a′(λ, a)) = a′(μλ, a)`. -/
theorem p1pm_comp {l m a : ℂ} (hp : (l, a) ∈ p1pmDom) (hq : (m, p1pm l a) ∈ p1pmDom) :
    (m * l, a) ∈ p1pmDom ∧ p1pm m (p1pm l a) = p1pm (m * l) a := by
  have hl : l ≠ 0 := hp.1
  have hm : m ≠ 0 := hq.1
  have hη : ‖m * sdnl_cZ (p1pm l a)‖ < sdnl_η := hq.2
  rw [p1pm_cZ hp, ← mul_assoc] at hη
  have hml : (m * l, a) ∈ p1pmDom := ⟨mul_ne_zero hm hl, hη⟩
  refine ⟨hml, ((p1pm_eq_iff hml).2 ?_).symm⟩
  rw [p1pm_cZ hq, p1pm_cZ hp, mul_assoc]

/-! ## 6. `(λ, a) ↦ (λ⁻¹, a′(λ, a))` as a C^∞ involution -/

lemma p1pmΨ_mapsTo : MapsTo p1pmΨ p1pmW p1pmW := fun _ hp => (p1pm_inv hp).1

lemma p1pmΨ_invol {p : ℂ × ℂ} (hp : p ∈ p1pmW) : p1pmΨ (p1pmΨ p) = p := by
  obtain ⟨l, a⟩ := p
  simp only [p1pmΨ, inv_inv, (p1pm_inv hp).2]

/-- **`Ψ(λ, a) = (λ⁻¹, a′(λ, a))` is C^∞ on `p1pmW`**; with `p1pmΨ_mapsTo` and `p1pmΨ_invol`
it is a C^∞ diffeomorphism of the open set `p1pmW` onto itself, its own inverse. -/
theorem p1pmΨ_contDiffOn : ContDiffOn ℝ ∞ p1pmΨ p1pmW := by
  refine ContDiffOn.prodMk ?_ (p1pm_contDiffOn.mono p1pm_W_sub_dom)
  intro p hp
  have hl : p.1 ≠ 0 := hp.1.1
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) p.1 :=
    (contDiffAt_inv ℂ hl).restrict_scalars ℝ
  exact (ContDiffAt.comp (g := fun z : ℂ => z⁻¹) p h contDiffAt_fst).contDiffWithinAt

/-! ## 7. Witnesses -/

/-- **Witness**: the hypotheses are satisfiable and the map is not trivial.  `λ = 1` gives the
identity on every `a`; `(1, a) ∈ p1pmW` for `|a| < η`; for `λ = 2` and `a = η/4 ≠ 0`,
`(2, a) ∈ p1pmW` and `a′(2, a) ≠ a`. -/
theorem p1pm_witness :
    (∀ a : ℂ, p1pm 1 a = a) ∧ (∀ a : ℂ, ‖a‖ < sdnl_η → (1, a) ∈ p1pmW) ∧
    ∃ a : ℂ, a ≠ 0 ∧ (2, a) ∈ p1pmW ∧ p1pm 2 a ≠ a := by
  have hη := p1pm_η_pos
  refine ⟨p1pm_one, fun a ha => ⟨⟨one_ne_zero, ?_⟩, ?_⟩, ?_⟩
  · change ‖1 * sdnl_cZ a‖ < sdnl_η
    rw [one_mul]; exact (p1pm_norm_cZ_le a).trans_lt ha
  · exact (p1pm_norm_cZ_le a).trans_lt ha
  set a : ℂ := ((sdnl_η / 4 : ℝ) : ℂ) with hadef
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have han : ‖a‖ = sdnl_η / 4 := by
    rw [hadef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc := p1pm_norm_cZ_le a
  have hd : (2, a) ∈ p1pmDom := by
    refine ⟨two_ne_zero, ?_⟩
    change ‖2 * sdnl_cZ a‖ < sdnl_η
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  refine ⟨a, ha0, ⟨hd, by change ‖sdnl_cZ a‖ < sdnl_η; linarith⟩, fun h => ha0 ?_⟩
  have e := (p1pm_eq_iff hd).1 h
  have : sdnl_cZ a = 0 := by linear_combination -e
  exact p1pm_cZ_eq_zero.1 this

end GWMemoir
