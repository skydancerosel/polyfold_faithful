import GWMemoir.SaQFredVWit

/-!
# A nonzero smooth section at a point of `O_q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the splicing core
(Theorem 2.49 (2), p. 50) and (4.18) (p. 116), at a constant map `u ≡ q` on two spheres joined at
a node, with `E = ℝ²`, `a ≠ 0` and the standard neck charts with all shifts `s₀ⱼ = 1`.

## The core condition

A point `(a, v)` with `|a| < a₂` lies in `O` exactly when `π_a v = v`, that is, when the
anti-glued part `⊖_a` of every node pair `(c, r⁺, r⁻)` of `v` vanishes (`saProj_eq_self_iff_saK`).
By `Phi`, `⊖_a(c, r⁺, r⁻) = (½([r⁺]_{R/2} + [r⁻]_{-R/2}), (β_a - 1) r⁺ + β_a τr⁻)`.  If `r⁻ = 0`
and `r⁺` vanishes on `s > R/2 - 1`, so that `r⁺` lives where `β_a = 1`, both parts vanish
(**`saQX_saK`**): the section equals its nodal value on the second neck and on the part
`s > R/2` of the first neck, in the polar coordinates.

## The section

`η = ψ e₀` on the first sphere and `η = 0` on the second, with
`ψ(y) = y₀ β((1 - y₂)/ε - 1)`, `β` the smooth transition and `ε = e^{-11π}`.  In the polar
coordinates of the first neck, `1 - y₂ = 2N/(N + 1)` with `N = e^{-4πs}`, so `ψ = 0` for `s ≥ 3`
(**`saQX_psi_far`**), and at `s = 5/2` the sign of `ψ` is that of `cos 2πt` (**`saQX_psi_mid_pos`**,
**`saQX_psi_mid_neg`**).  `η` is smooth on `S² ⊔ S²` and vanishes at both nodal points.

## Main results

* **`saQX_exists_point`**: for any data `D`, a point `(a, v)` of `O_r` with `a ≠ 0` and
  `R = φ(|a|) ≥ 6` (`saA1_len`), where `v` represents `c η` with `0 < c ≤ 1/2`.  The blocks of
  `η` are `smoothBlocks2`; the scalar `c` brings the norm below `r`.
* **`saQX_gv_ne`**: for `R ≥ 6` and `c ≠ 0`, the glued function `⊕_a(c η)` takes different
  values at `(3/2, 0)` and `(3/2, 1/2)`, both in `(1, R - 1) × S¹`.
* **`saQX_witness_nonconst`**: with `J = ncAnyWit` at `q = 0`, all hypotheses of
  `saQW_section_neck` and `saQV_section_anti` at a point of `O_q` with `a ≠ 0`, for the nonzero
  smooth section `c η`, whose glued function is not constant on `(1, R - 1) × S¹`; `J` takes two
  different values inside the ball on which `J̃ = J`.
* **`saQX_witness_const`**: the same with `J = ncNodeJ`, constant on the unit ball, together
  with the hypotheses of `saQW_section_neck_const` and `saQV_section_anti_const` for `r = 1`.

## What this file leaves open

* `⊕_a η = 0` and `⊖̂_a η = 0` on `s ≥ 2`, which contains `|s - R/2| ≤ 1`, where `β_a` varies:
  on the open strip `(1, R - 1) × S¹` the glued function is constant for `s ≥ 2`.
  A section of the core that is not constant where `β_a` varies needs `r⁺` and `τr⁻` with
  `(β_a - 1) r⁺ + β_a τr⁻ = 0` and `[r⁺]_{R/2} + [r⁻]_{-R/2} = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

section Core

variable {p : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => p)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The neck block `r⁺` of `v` at `x` vanishes on `s > S` when `η ∘ σ_x = η(x)` there. -/
lemma saQX_van_x (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v) {S : ℝ}
    (hPX : ∀ s t, S < s → η (PX (s + 1, t)) = η nodeU_x) (k : Fin (Module.finrank ℝ E)) :
    Van (Ioi S) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (v.2 (glNodeX A, k)).2) := by
  have hX : A.node (glNodeX A) = Sum.inl (pt 2) := saU_node_x
  have hhol : A.hol (glNodeX A) = nodeChart (Sum.inl (pt 2)) := by rw [hA, hX]
  filter_upwards [(hr.2 (glNodeX A) k).2] with x ex hx
  refine ex.trans ?_
  rw [neckRep_const, vPolar, hhol, h1, hX, hPX x.1 x.2 hx, sub_self, mul_zero]

/-- The neck block `r⁻` of `v` at `y` is `0` when `η ∘ σ_y = η(y)` on `s > 0`. -/
lemma saQX_zero_y (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {v : (blocks A δ h0 hmono) 0}
    {η : Section E twoSpheres} (hr : IsRep η v)
    (hPY : ∀ s t, 0 < s → η (PY (s + 1, t)) = η nodeU_y) (k : Fin (Module.finrank ℝ E)) :
    (v.2 (glNodeY A, k)).2 = 0 := by
  have hY : A.node (glNodeY A) = Sum.inr (pt 2) := saU_node_y
  have hhol : A.hol (glNodeY A) = nodeChart (Sum.inr (pt 2)) := by rw [hA, hY]
  apply eq_zero_of_van_univ
  filter_upwards [(hr.2 (glNodeY A) k).2] with x ex _
  refine ex.trans ?_
  rw [neckRep_const, vPolar, hhol, h1, hY]
  by_cases hs : 0 < x.1
  · rw [hPY x.1 x.2 hs, sub_self, mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hs), zero_mul]

/-- **The node pairs lie in the splicing core over `a`**: for the standard neck charts with
`s₀ⱼ = 1`, `0 < |a| < 1/2`, and `v` representing a section `η` with `η ∘ σ_x = η(x)` on
`s > R/2 - 1` and `η ∘ σ_y = η(y)` on `s > 0`, `π_a` is the identity on every node pair of `v`. -/
theorem saQX_saK (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha : a ≠ 0)
    (h2 : ‖a‖ < 1 / 2) {v : (blocks A δ h0 hmono) 0} {η : Section E twoSpheres}
    (hr : IsRep η v) (hPX : ∀ s t, glLength a / 2 - 1 < s → η (PX (s + 1, t)) = η nodeU_x)
    (hPY : ∀ s t, 0 < s → η (PY (s + 1, t)) = η nodeU_y) :
    SaK A δ h0 hmono isCutoff_stdCutoff a v := by
  intro k
  rw [piSc_of_mem isCutoff_stdCutoff ⟨ha, h2⟩]
  refine (piLvl_eq_self_iff δ h0 hmono isCutoff_stdCutoff _ _ 0 _).2 ?_
  have hv := saQX_van_x hA h1 hr hPX k
  have hw := saQX_zero_y hA h1 hr hPY k
  refine Prod.ext ?_ ?_
  · change (1 / 2 : ℝ) • trH (hm3 0) (glLength a / 2) (v.2 (glNodeX A, k)).2 +
      (1 / 2 : ℝ) • trH (hm3 0) (-(glLength a / 2)) (reflH 0 0 (v.2 (glNodeY A, k)).2) = 0
    rw [hw]; erw [map_zero, smul_zero, add_zero]
    rw [trH_eq_zero_of_vanish (hm3 0) (glLength a / 2) (η := fun s => 2 * (1 - βa stdCutoff
      (glLength a) s)) (multβ isCutoff_stdCutoff (glLength a) (F := fun b => 2 * (1 - b))
      (by fun_prop) (3 + 0)) (fun s hs => by
        simp only [mem_Ioi, not_lt] at hs
        rw [βa_one isCutoff_stdCutoff hs, sub_self, mul_zero])
      (by rw [βa_half isCutoff_stdCutoff]; norm_num) hv, smul_zero]
  · change mulHL _ (m5 isCutoff_stdCutoff (glLength a) (3 + 0)) (v.2 (glNodeX A, k)).2 +
      mulHL _ (m1 isCutoff_stdCutoff (glLength a) (3 + 0)) (shH (glLength a) (glTwist a)
        (reflH 0 0 (v.2 (glNodeY A, k)).2)) = 0
    rw [hw]; erw [map_zero]
    refine (add_zero _).trans (eq_zero_of_van_univ (van_mulHL hv _ fun s _ hs => ?_))
    simp only [mem_Ioi, not_lt] at hs
    rw [βa_one isCutoff_stdCutoff hs, sub_self]

end Core

/-! ## 2. The section -/

/-- The threshold `ε = e^{-11π}` of the cut-off near the nodal point. -/
def saQX_eps : ℝ := Real.exp (-11 * Real.pi)

/-- `ψ(y) = y₀ β((1 - y₂)/ε - 1)` on `ℝ³`, with `β` the smooth transition. -/
def saQX_psi (y : E3) : ℝ := y 0 * Real.smoothTransition ((1 - y 2) / saQX_eps - 1)

/-- The section `η = ψ e₀` on the first sphere and `η = 0` on the second. -/
def saQX_sec : Section NcJR2 twoSpheres :=
  Sum.elim (fun y : S2 => saQX_psi y • saQV_e0) fun _ => 0

/-- `ψ e₀` is smooth on `ℝ³`. -/
lemma saQX_contDiff_psi : ContDiff ℝ ∞ fun y : E3 => saQX_psi y • saQV_e0 := by
  have h0 : ContDiff ℝ ∞ fun y : E3 => y 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun y : E3 => y 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hst : ContDiff ℝ ∞ fun y : E3 => Real.smoothTransition ((1 - y 2) / saQX_eps - 1) :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.sub h2).div_const _).sub contDiff_const)
  exact (h0.mul hst).smul contDiff_const

/-- `η` is smooth on `S² ⊔ S²`. -/
lemma saQX_contMDiff_sec : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ saQX_sec :=
  ContMDiff.sumElim (saQX_contDiff_psi.comp_contMDiff contMDiff_coe_sphere) contMDiff_const

/-- `η` in the polar coordinates of the first neck. -/
lemma saQX_sec_polar_inl (p : ℝ × ℝ) :
    saQX_sec (PX p) = saQX_psi (stereoCInv (-1) (expPolar p)) • saQV_e0 := rfl

/-- `η` in the polar coordinates of the second neck. -/
lemma saQX_sec_polar_inr (p : ℝ × ℝ) : saQX_sec (PY p) = 0 := rfl

/-- `η(x) = 0`: the nodal point `x = e₂` has first coordinate `0`. -/
lemma saQX_sec_x : saQX_sec nodeU_x = 0 := by
  simp [saQX_sec, saQX_psi, pt]

/-- `η(y) = 0`. -/
lemma saQX_sec_y : saQX_sec nodeU_y = 0 := rfl

/-- `η ∘ σ_x` is smooth on `ℝ × ℝ`. -/
lemma saQX_contDiff_polar :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => saQX_psi (stereoCInv (-1) (expPolar p)) • saQV_e0 :=
  saQX_contDiff_psi.comp ((contDiff_stereoCInv (-1)).comp contDiff_expPolar)

/-- `1 - y₂ = 2N/(N + 1)` along the polar coordinates, `N = e^{-4πs}`. -/
lemma saQX_one_sub (p : ℝ × ℝ) :
    1 - stereoCInv (-1) (expPolar p) 2 =
      2 * Real.exp (-4 * Real.pi * p.1) / (Real.exp (-4 * Real.pi * p.1) + 1) := by
  rw [(stereoCInv_apply (-1) _).2.2, normSq_expPolar]
  have hN : 0 < Real.exp (-4 * Real.pi * p.1) + 1 := by positivity
  field_simp
  ring

/-- `2 ≤ e^π`. -/
lemma saQX_two_le_exp_pi : 2 ≤ Real.exp Real.pi := by
  have := Real.add_one_le_exp Real.pi
  linarith [Real.pi_gt_three]

/-- `ψ = 0` on the polar coordinates `s ≥ 3`. -/
lemma saQX_psi_far {p : ℝ × ℝ} (hp : 3 ≤ p.1) : saQX_psi (stereoCInv (-1) (expPolar p)) = 0 := by
  rw [saQX_psi, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [saQX_one_sub, sub_nonpos, div_le_one (by unfold saQX_eps; positivity)]
  set N := Real.exp (-4 * Real.pi * p.1)
  have hN : 0 ≤ N := (Real.exp_pos _).le
  have h1 : 2 * N / (N + 1) ≤ 2 * N := div_le_self (by positivity) (by linarith)
  have h2 : N ≤ Real.exp (-12 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 : 2 * Real.exp (-12 * Real.pi) ≤ saQX_eps := by
    have e : saQX_eps = Real.exp Real.pi * Real.exp (-12 * Real.pi) := by
      rw [saQX_eps, ← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right saQX_two_le_exp_pi (Real.exp_pos _).le
  linarith

/-- The cut-off factor is positive at `s = 5/2`. -/
lemma saQX_st_pos (t : ℝ) :
    0 < Real.smoothTransition ((1 - stereoCInv (-1) (expPolar (5 / 2, t)) 2) / saQX_eps - 1) := by
  apply Real.smoothTransition.pos_of_pos
  rw [saQX_one_sub, sub_pos, one_lt_div (by unfold saQX_eps; positivity)]
  set N := Real.exp (-4 * Real.pi * (5 / 2 : ℝ))
  have hN : 0 < N := Real.exp_pos _
  have hN1 : N ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h1 : N ≤ 2 * N / (N + 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h2 : saQX_eps < N := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  linarith

/-- `Re e^{-2π(s + it)} = e^{-2πs} cos 2πt`. -/
lemma saQX_re_expPolar (s t : ℝ) :
    (expPolar (s, t)).re = Real.exp (-2 * Real.pi * s) * Real.cos (2 * Real.pi * t) := by
  simp only [expPolar, Complex.exp_re]
  congr 1
  · congr 1; simp
  · have : (-2 * Real.pi * ((s : ℂ) + (t : ℂ) * Complex.I) : ℂ).im = -(2 * Real.pi * t) := by
      simp
    rw [this, Real.cos_neg]

/-- The value of `ψ` at `s = 5/2`: its sign is that of `cos 2πt`. -/
lemma saQX_psi_mid (t : ℝ) :
    saQX_psi (stereoCInv (-1) (expPolar (5 / 2, t))) =
      2 * (Real.exp (-2 * Real.pi * (5 / 2)) * Real.cos (2 * Real.pi * t)) /
        (Complex.normSq (expPolar (5 / 2, t)) + 1) *
      Real.smoothTransition ((1 - stereoCInv (-1) (expPolar (5 / 2, t)) 2) / saQX_eps - 1) := by
  rw [saQX_psi, (stereoCInv_apply (-1) _).1, saQX_re_expPolar]

/-- `|z|² + 1 > 0`. -/
lemma saQX_normSq_pos (p : ℝ × ℝ) : 0 < Complex.normSq (expPolar p) + 1 :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos

/-- `ψ > 0` at `(5/2, 0)`. -/
lemma saQX_psi_mid_pos : 0 < saQX_psi (stereoCInv (-1) (expPolar (5 / 2, 0))) := by
  rw [saQX_psi_mid]
  refine mul_pos (div_pos ?_ (saQX_normSq_pos _)) (saQX_st_pos 0)
  simp only [mul_zero, Real.cos_zero, mul_one]
  positivity

/-- `ψ < 0` at `(5/2, 1/2)`. -/
lemma saQX_psi_mid_neg : saQX_psi (stereoCInv (-1) (expPolar (5 / 2, 1 / 2))) < 0 := by
  rw [saQX_psi_mid]
  refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (saQX_normSq_pos _)) (saQX_st_pos _)
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  have := Real.exp_pos (-2 * Real.pi * (5 / 2))
  linarith

/-- **The glued function is not constant** on `(1, R - 1) × S¹`: for `R ≥ 6` and `c ≠ 0`, the
glued function of `c η` takes different values at `(3/2, 0)` and `(3/2, 1/2)`. -/
lemma saQX_gv_ne {R : ℝ} (hR : 6 ≤ R) (ϑ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    saQW_gv stdCutoff R ϑ (c • saQX_sec) (3 / 2, 0) ≠
      saQW_gv stdCutoff R ϑ (c • saQX_sec) (3 / 2, 1 / 2) := by
  intro h
  have hb : βa stdCutoff R (3 / 2) = 1 := βa_one isCutoff_stdCutoff (by linarith)
  simp only [saQW_gv, hb, sub_self, zero_smul, add_zero, one_smul, Pi.smul_apply] at h
  rw [saQX_sec_polar_inl, saQX_sec_polar_inl] at h
  have e0 := congrArg (fun u : NcJR2 => u 0) h
  simp only [PiLp.smul_apply, smul_eq_mul, saQV_e0] at e0
  norm_num at e0
  rcases e0 with e0 | e0
  · linarith [saQX_psi_mid_pos, saQX_psi_mid_neg]
  · exact hc e0

/-- `‖η‖ ≤ 1`. -/
lemma saQX_norm_le (y : twoSpheres.S) : ‖saQX_sec y‖ ≤ 1 := by
  rcases y with z | z
  · change ‖saQX_psi z • saQV_e0‖ ≤ 1
    have he : ‖saQV_e0‖ = 1 := by simp [saQV_e0]
    rw [norm_smul, he, mul_one, saQX_psi, Real.norm_eq_abs, abs_mul]
    have h1 : |(z : E3) 0| ≤ 1 := by
      have := PiLp.norm_apply_le (z : E3) 0
      rw [norm_eq_of_mem_sphere z, Real.norm_eq_abs] at this
      exact this
    have h2 : |Real.smoothTransition ((1 - (z : E3) 2) / saQX_eps - 1)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    nlinarith [abs_nonneg ((z : E3) 0),
      abs_nonneg (Real.smoothTransition ((1 - (z : E3) 2) / saQX_eps - 1))]
  · change ‖(0 : NcJR2)‖ ≤ 1
    simp

/-- The properties of `c η` used by the classical readings, for `c ≠ 0`. -/
lemma saQX_props {c : ℝ} (hc : c ≠ 0) :
    c • saQX_sec ≠ 0 ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ (c • saQX_sec) ∧
      IsContSection (fun _ => (0 : NcJR2)) (c • saQX_sec) ∧
      IsMatchingSection twoSpheres (c • saQX_sec) ∧
      ContDiffOn ℝ ∞ (fun p => (c • saQX_sec) (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => (c • saQX_sec) (PY p)) {p | 1 < p.1} := by
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ (c • saQX_sec) :=
    (contDiff_const_smul c : ContDiff ℝ ∞ fun w : NcJR2 => c • w).comp_contMDiff
      saQX_contMDiff_sec
  refine ⟨fun h => ?_, hs, isContSection_of_const (fun _ => rfl) hs.continuous,
    isMatchingSection_twoSpheres (by
      change c • saQX_sec nodeU_x = c • saQX_sec nodeU_y
      rw [saQX_sec_x, saQX_sec_y]), ?_, ?_⟩
  · have e := congrArg (fun u : NcJR2 => u 0) (congrFun h (PX (5 / 2, 0)))
    simp only [Pi.smul_apply, saQX_sec_polar_inl, Pi.zero_apply, PiLp.smul_apply, smul_eq_mul,
      saQV_e0] at e
    norm_num at e
    rcases e with e | e
    · exact hc e
    · linarith [saQX_psi_mid_pos]
  · exact (contDiff_const.smul saQX_contDiff_polar).contDiffOn
  · simp only [Pi.smul_apply, saQX_sec_polar_inr, smul_zero]
    exact contDiffOn_const

/-! ## 3. The point of `O_q` -/

/-- The weights `δ_m = π - 1/(m + 2)` of `nodeWeights_spec`. -/
lemma saQX_wd : 0 ≤ nodeWeights 0 := nodeWeights_spec.1.le
lemma saQX_wm : StrictMono nodeWeights := nodeWeights_spec.2.1
lemma saQX_wb : ∀ m, nodeWeights m < 2 * Real.pi := nodeWeights_spec.2.2
lemma saQX_wp : 0 < nodeWeights 0 := nodeWeights_spec.1

local notation "WD" => saQX_wd
local notation "WM" => saQX_wm
local notation "WB" => saQX_wb
local notation "WP" => saQX_wp

/-- **A point of `O_r` with `a ≠ 0` and a nonzero smooth section**: for the standard neck charts
with all `s₀ⱼ = 1`, data `N` with `N.D = D` and `u = 0`, on `Q = ℝ²` at `q = 0`, a point
`(a, v)` of `O_r` with `a ≠ 0` and `R = φ(|a|) ≥ 6`, where `v` represents `c η` for some
`0 < c ≤ 1/2`. -/
theorem saQX_exists_point (D : NcAnyData NcJR2) {r : ℝ} (hr : 0 < r) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A) (x : saNlOr N hsm G nodeWeights WD WM hA WB WP hG r)
      (v : (blocks A nodeWeights WD WM) 0) (c : ℝ),
      N.D = D ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 ≠ 0 ∧
      6 ≤ glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).2.1 = v ∧
      0 < c ∧ c ≤ 1 / 2 ∧ IsRep (c • saQX_sec) v := by
  obtain ⟨A, hA, h1, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, -, -, -⟩ := NcNodeData.nreg_exists_ncNodeData hA D ncNodeE
  set a₀ : ℂ := ((saA2 hG / 2 : ℝ) : ℂ)
  have hpos := saA2_pos hG
  have ha₀ : ‖a₀‖ = saA2 hG / 2 := by
    simp only [a₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hpos)]
  have ha₀0 : a₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at ha₀; linarith
  have ha₁ : ‖a₀‖ < saA1 hG := by rw [ha₀]; linarith [saA2_le_a1 hG]
  have hlen := saA1_len hG ha₀0 ha₁
  have hR : 6 ≤ glLength a₀ := by linarith [saSig_nonneg hG]
  have hδ : nodeWeights 0 < 2 * Real.pi := nodeWeights_spec.2.2 0
  have hm0 : saQX_sec (Sum.inl (pt 2)) = saQX_sec (Sum.inr (pt 2)) := saQX_sec_x
  set v₁ := smoothBlocks2 nodeWeights WD WM saQX_contMDiff_sec hA hδ
  have hv₁ : v₁ ∈ sectionSpace A nodeWeights WD WM :=
    smoothNeckRep_mem nodeWeights WD WM saQX_contMDiff_sec hA hδ hm0
  have hr₁ : IsRep saQX_sec v₁ := isRep_smoothBlocks2 nodeWeights WD WM saQX_contMDiff_sec hA hδ
  set SE := secScN N.withZero.D.acs hsm G nodeWeights WD WM hA WB WP hG
  let y₁ : SE 0 := ⟨v₁, (ScBanach.mem_levelSub _).2 hv₁⟩
  have hK : SaK A nodeWeights WD WM isCutoff_stdCutoff a₀ v₁ := by
    refine saQX_saK hA h1 ha₀0 (ha₁.trans_le (saA1_le_half hG)) hr₁ (fun s t hs => ?_)
      (fun s t _ => by rw [saQX_sec_polar_inr, saQX_sec_y])
    rw [saQX_sec_polar_inl, saQX_psi_far (by simp only; linarith), zero_smul, saQX_sec_x]
  have hcore : saProj N.withZero.D.acs hsm G nodeWeights WD WM hA WB WP hG isCutoff_stdCutoff a₀
      y₁ = y₁ :=
    (saProj_eq_self_iff_saK N.withZero.D.acs hsm G nodeWeights WD WM hA WB WP hG
      isCutoff_stdCutoff ha₀0 ha₁ y₁).2 hK
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  set c := r' / (2 * (‖y₁‖ + 1))
  have hn : 0 < 2 * (‖y₁‖ + 1) := by positivity
  have hc : 0 < c := div_pos hr' hn
  have hc2 : c ≤ 1 / 2 := by
    rw [div_le_iff₀ hn]
    nlinarith [min_le_right r 1, norm_nonneg y₁]
  have hcn : ‖c • y₁‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have : c * ‖y₁‖ < r' := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hn]
      nlinarith [norm_nonneg y₁]
    exact this.trans_le (min_le_left r 1)
  have hO : ((a₀, c • y₁) : (linFamDom SE) 0) ∈ saO N.withZero.D.acs hsm G nodeWeights WD WM hA
      WB WP hG :=
    (mem_saO_iff _ hsm G _ _ _ hA _ _ hG _).2 ⟨by
      change ‖a₀‖ < saA2 hG
      rw [ha₀]; linarith, by
      change saProj N.withZero.D.acs hsm G nodeWeights WD WM hA WB WP hG isCutoff_stdCutoff a₀
        (c • y₁) = c • y₁
      rw [map_smul, hcore]⟩
  let x : saNlOr N.withZero hsm G nodeWeights WD WM hA WB WP hG r :=
    ⟨⟨(a₀, c • y₁), hO⟩, hcn⟩
  exact ⟨A, hsm, G, hA, hG, h1, N.withZero, x, c • v₁, c, hND, rfl, ha₀0, hR, rfl, hc, hc2,
    hr₁.smul c⟩

/-! ## 4. The witnesses -/

/-- **A nonzero smooth section at a point of `O_q`, with `J` nonconstant in the chart**: on
`Q = ℝ²` with `J = ncAnyWit` at `q = 0`, there are an atlas with the standard neck charts and all
`s₀ⱼ = 1`, gluing data, data `N` with `N.D = J̃` and `u = 0`, a point `(a, v)` of `O_q` with
`a ≠ 0`, and a nonzero smooth section `η` represented by `v`, with matching values and smooth on
the punctured discs, so that `saQW_section_neck` and `saQV_section_anti` apply; `⊕_a η` takes two
different values on `(1, R - 1) × S¹`, and `J` takes two different values inside the ball on
which `J̃ = J`. -/
theorem saQX_witness_nonconst :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights WD WM hA WB WP hG (saQRadJ ncAnyWit.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights WD WM) 0) (η : Section NcJR2 twoSpheres),
      N.D = saQExt ncAnyWit.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).2.1 = v ∧
      IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧
      η ≠ 0 ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ η ∧
      (∃ y y' : ℝ × ℝ,
        y.1 ∈ Ioo 1 (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
          (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 - 1) ∧
        y'.1 ∈ Ioo 1 (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
          (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 - 1) ∧
        saQW_gv stdCutoff (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1)
          (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1) η y ≠
        saQW_gv stdCutoff (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1)
          (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1) η y') ∧
      ∃ w : NcJR2, ‖w‖ < saQExtRad ncAnyWit.acs (0 : NcJR2) ∧
        ncAnyWit.acs.J w ≠ ncAnyWit.acs.J 0 ∧ N.D.acs.J w ≠ N.D.acs.J 0 := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, v, c, hND, hu, ha, hR, hv, hc, -, hr⟩ :=
    saQX_exists_point (saQExt ncAnyWit.acs (0 : NcJR2)) (saQRadJ_pos ncAnyWit.acs (0 : NcJR2))
  obtain ⟨hne, hs, hcs, hm, hX, hY⟩ := saQX_props hc.ne'
  obtain ⟨w, hw, hJ, hJ'⟩ := saQA_ncAnyWit_nonconst
  refine ⟨A, hsm, G, hA, hG, h1, N, x, v, c • saQX_sec, hND, hu, ha, hv, hcs, hr, hm, hX, hY,
    hne, hs, ⟨(3 / 2, 0), (3 / 2, 1 / 2), ⟨by norm_num, by simp only; linarith⟩,
      ⟨by norm_num, by simp only; linarith⟩, saQX_gv_ne hR _ hc.ne'⟩, w, hw, hJ, hND ▸ hJ'⟩

/-- **A nonzero smooth section at a point of `O_q`, for `J` constant near `q`**: on `Q = ℝ²`
with `J = ncNodeJ` at `q = 0`, equal to `J(0)` on the unit ball but not constant on `ℝ²`, the
same data with a nonzero smooth section `η` with values in the unit ball, so that
`saQW_section_neck_const` and `saQV_section_anti_const` apply with `r = 1`; `⊕_a η` takes two
different values on `(1, R - 1) × S¹`. -/
theorem saQX_witness_const :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (_ : ∀ j, A.s0 j = 1)
      (N : NcNodeData NcJR2 A)
      (x : saNlOr N hsm G nodeWeights WD WM hA WB WP hG (saQRadJ ncNodeJ.acs (0 : NcJR2)))
      (v : (blocks A nodeWeights WD WM) 0) (η : Section NcJR2 twoSpheres),
      N.D = saQExt ncNodeJ.acs (0 : NcJR2) ∧ N.u = 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 ≠ 0 ∧
      ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
        (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).2.1 = v ∧
      IsContSection (fun _ => (0 : NcJR2)) η ∧ IsRep η v ∧ IsMatchingSection twoSpheres η ∧
      ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧
      (∀ w : NcJR2, ‖w‖ < 1 →
        saQJq ncNodeJ.acs (0 : NcJR2) w = qJMat ncNodeJ.acs (0 : NcJR2) (0 : NcJR2)) ∧
      (∀ y, ‖η y‖ < 1) ∧ η ≠ 0 ∧ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, NcJR2) ∞ η ∧
      (∃ y y' : ℝ × ℝ,
        y.1 ∈ Ioo 1 (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
          (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 - 1) ∧
        y'.1 ∈ Ioo 1 (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
          (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1 - 1) ∧
        saQW_gv stdCutoff (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1)
          (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1) η y ≠
        saQW_gv stdCutoff (glLength ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1)
          (glTwist ((x.1 : saO N.D.acs hsm G nodeWeights WD WM hA WB WP hG) :
            (linFamDom (secScN N.D.acs hsm G nodeWeights WD WM hA WB WP hG)) 0).1) η y') ∧
      ncNodeJ.acs.J ncNodeE ≠ ncNodeJ.acs.J 0 := by
  obtain ⟨A, hsm, G, hA, hG, h1, N, x, v, c, hND, hu, ha, hR, hv, hc, hc2, hr⟩ :=
    saQX_exists_point (saQExt ncNodeJ.acs (0 : NcJR2)) (saQRadJ_pos ncNodeJ.acs (0 : NcJR2))
  obtain ⟨hne, hs, hcs, hm, hX, hY⟩ := saQX_props hc.ne'
  have hJc : ∀ w : NcJR2, ‖w‖ < 1 →
      saQJq ncNodeJ.acs (0 : NcJR2) w = qJMat ncNodeJ.acs (0 : NcJR2) (0 : NcJR2) := by
    intro w hw
    have e : qJMat ncNodeJ.acs (0 : NcJR2) (0 : NcJR2) = saQJq ncNodeJ.acs (0 : NcJR2) 0 := by
      rw [saQJq, nodeQ_exp_zero]
    rw [e, saQJq_model, saQJq_model]
    exact ncNodeJ_constNear w hw
  have hb : ∀ y, ‖(c • saQX_sec) y‖ < 1 := fun y => by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    nlinarith [saQX_norm_le y, norm_nonneg (saQX_sec y)]
  refine ⟨A, hsm, G, hA, hG, h1, N, x, v, c • saQX_sec, hND, hu, ha, hv, hcs, hr, hm, hX, hY,
    hJc, hb, hne, hs, ⟨(3 / 2, 0), (3 / 2, 1 / 2), ⟨by norm_num, by simp only; linarith⟩,
      ⟨by norm_num, by simp only; linarith⟩, saQX_gv_ne hR _ hc.ne'⟩, ncNodeJ_ne⟩

end GWMemoir
