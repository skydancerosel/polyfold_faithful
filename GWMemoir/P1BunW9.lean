import GWMemoir.P1BunW4
import GWMemoir.P1CornerInjRd
import GWMemoir.P1CornerUnif
import GWMemoir.NTBundleG3Tree
import GWMemoir.P1NGluReg

/-!
# The discs and necks of a chart on `chain3` relative to the gluing regions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4, (4.18)
(p. 116) and Theorem 1.12 (p. 9), on a chart `C : NTChart chain3 ntCentre3` of the double node:
the main sphere `A = comp 0`, the ghosts `B = comp 1`, `C = comp 2`, the main–ghost node
`comp 0 e₂ ∼ comp 1 e₂` and the ghost–ghost node `comp 1 (-e₂) ∼ comp 2 e₂`; the neck chart at
`comp 1 (-e₂)` is `χ ∘ r` with `r = rotS ntFlip`.

The far set `P1bw9Far ρ₁ ρ₂` is the complement of the two glued regions of thresholds `ρ₁`
(main–ghost node) and `ρ₂` (ghost–ghost node), read in `φ = φ_{e₂}` on each sphere:

* on `A`: `z = -e₂ ∨ ρ₁ < ‖φ z‖`;
* on `B`: `ρ₁ < ‖φ z‖ ∧ ρ₂ < ‖φ (r z)‖`;
* on `C`: `z = -e₂ ∨ ρ₂ < ‖φ z‖`.

## Main results

* `p1bw9_farBound`, `p1bw9_far_lt_sig`, `p1bw9_len`, `p1bw9_len_bounds`, `p1bw9_rho`: the far
  bound `σ_far = ntSpFar C` of a tree chart, `σ_far < ntSpSig C`, `R(a) > 2 ntSpSig + 6` on the
  domain of the patching, and the thresholds `ρ = 2 e^{-π R}` below `2 e^{-2π σ_far}` and
  `2 e^{-6π}`;
* `p1bw9_disc_hol`, `p1bw9_disc_sgn`: a closed-disc point read in a neck chart of a tree chart is
  at least `e^{-2π σ_far}` from the node;
* `p1bw9_norm_mul`, `p1bw9_phi_flip_polar`: `‖σ₁ y‖ ‖χ y‖ = 1`, and
  `‖φ (r (χ⁻¹ (expPolar q)))‖ = 2 e^{2π q₁}`;
* **`p1bw9_disc_far`**: for `ρᵢ < 2 e^{-2π σ_far}`, every closed-disc point is in
  `P1bw9Far ρ₁ ρ₂`;
* **`p1bw9_neck_far0`**, **`p1bw9_neck_far1`**, **`p1bw9_neck_far`**: a neck point of the node
  `j` with `ρⱼ < 2 e^{-2π q₁}` (in particular `q₁ ≤ 3` and `ρⱼ < 2 e^{-6π}`, or `ρⱼ = 0`) is in
  the far set;
* **`p1bw9_cover`**: a property `P` of the points of `chain3` holding at the disc points
  `|q - (0, 1/2)|² ≤ 1/16` and at the neck points `s₀ + 1 ≤ q₁` of the node `j` with
  `ρⱼ < 2 e^{-2π q₁}` holds on the far set; `p1bw9_cover_glued` (`ρ₁ = ρ₂ = 2 e^{-6π}`, necks
  `q₁ < 3`), `p1bw9_cover_mixed0`, `p1bw9_cover_mixed1` (one threshold `0`, whole necks of that
  node);
* `p1bw9_exists`: a chart of `p1corner_exists_chart` with `s₀ = 1`, `L = p1NLoc`, and for every
  `a ≠ 0` of the domain of the patching the threshold `2 e^{-π R(a)}` satisfies the hypotheses of
  `p1bw9_disc_far` and `p1bw9_neck_far`; such `a` exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. A tree chart: the far bound and the disc points read in the necks -/

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma p1bw9_farBound : ntFarBound C.A (ntSpFar C) :=
  (ntExists_farBound T.chartsOnto C.hG).choose_spec

lemma p1bw9_far_lt_sig : ntSpFar C < ntSpSig C := by
  have : 0 ≤ ∑ j, |C.A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [ntSpSig]; linarith [le_abs_self (ntSpFar C)]

/-- On the domain of the patching, `R(a) > 2 ntSpSig + 6`. -/
lemma p1bw9_len {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < ntSpA1 C) : 2 * ntSpSig C + 6 < glLength a :=
  lt_glLength ha0 ha

lemma p1bw9_len_bounds {R : ℝ} (hR : 2 * ntSpSig C + 6 < R) :
    2 * ntSpFar C < R ∧ 6 < R ∧ 8 < R := by
  have h1 := ntSpSig_one C
  have h2 := p1bw9_far_lt_sig C
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The threshold `ρ = 2 e^{-π R}`** for `R > 2 ntSpSig + 6` is below `2 e^{-2π σ_far}` and
below `2 e^{-6π}`. -/
lemma p1bw9_rho {R : ℝ} (hR : 2 * ntSpSig C + 6 < R) :
    0 ≤ 2 * Real.exp (-Real.pi * R) ∧
      2 * Real.exp (-Real.pi * R) < 2 * Real.exp (-2 * Real.pi * ntSpFar C) ∧
      2 * Real.exp (-Real.pi * R) < 2 * Real.exp (-6 * Real.pi) := by
  obtain ⟨h1, h2, -⟩ := p1bw9_len_bounds C hR
  have hpi := Real.pi_pos
  refine ⟨by positivity, ?_, ?_⟩
  · have := Real.exp_lt_exp.2 (show -Real.pi * R < -2 * Real.pi * ntSpFar C by nlinarith)
    linarith
  · have := Real.exp_lt_exp.2 (show -Real.pi * R < -6 * Real.pi by nlinarith)
    linarith

lemma p1bw9_secT_cover (ζ : ℂ) : ∃ a : Fin 2, ζ ∈ secT a := by
  by_cases h : ζ.re ≤ 0
  · exact ⟨0, by simp [secT, h]⟩
  · refine ⟨1, ?_⟩
    simp only [secT, if_true]
    change -(‖ζ‖ / 2) ≤ ζ.re
    have : 0 ≤ ‖ζ‖ / 2 := by positivity
    linarith [not_le.1 h]

/-- **A closed-disc point read in a neck chart is at least `e^{-2π σ_far}` from the node.** -/
theorem p1bw9_disc_hol (i : Fin C.A.nd) {q : ℝ × ℝ} (hq : q ∈ closedDisc) (o : Fin C.A.nn)
    (hs : T.X.discPt (C.A.center i) (C.A.ε i) q ∈ (C.A.hol o).source) :
    Real.exp (-2 * Real.pi * ntSpFar C) ≤
      ‖C.A.hol o (T.X.discPt (C.A.center i) (C.A.ε i) q)‖ := by
  set y := T.X.discPt (C.A.center i) (C.A.ε i) q
  set w := C.A.hol o y
  have hpi := Real.pi_pos
  have hF := p1bw9_farBound C
  have hw0 : w ≠ 0 := by
    intro h
    have hn : C.A.hol o (C.A.node o) = 0 := (C.A.isHol o).2.1
    have hns : C.A.node o ∈ (C.A.hol o).source := (C.A.isHol o).1
    exact C.hG.avoid i q hq o ((C.A.hol o).injOn hs hns (h.trans hn.symm))
  have hσ1 : C.A.s0 o + 1 ≤ ntSpFar C := hF.1 o
  by_cases hsm : ‖w‖ < rN (C.A.s0 o)
  · obtain ⟨a, ha⟩ := p1bw9_secT_cover w
    have hK : q ∈ KDn C.A i o a := by
      refine ⟨hq, subset_tsupport _ ?_, ha⟩
      change chiSN (C.A.hol o) (C.A.s0 o) y ≠ 0
      rw [chiSN_of_mem hs]
      refine (Real.smoothTransition.pos_of_pos ?_).ne'
      refine div_pos ?_ (gN_den_pos _)
      rw [← rN_sq]
      exact sub_pos.2 (pow_lt_pow_left₀ hsm (norm_nonneg _) two_ne_zero)
    have h := hF.2 i o a q hK
    change -Real.log ‖w‖ / (2 * Real.pi) ≤ ntSpFar C at h
    rw [div_le_iff₀ (by positivity)] at h
    have hl : -2 * Real.pi * ntSpFar C ≤ Real.log ‖w‖ := by linarith
    calc Real.exp (-2 * Real.pi * ntSpFar C) ≤ Real.exp (Real.log ‖w‖) := Real.exp_le_exp.2 hl
      _ = ‖w‖ := Real.exp_log (norm_pos_iff.2 hw0)
  · refine le_trans ?_ (not_lt.1 hsm)
    rw [rN]
    exact Real.exp_le_exp.2 (by nlinarith)

lemma p1bw9_src {o : Fin C.A.nn} {vb : Fin (T.k + 1) × Bool} (hvb : C.A.node o = T.endPt vb)
    {z : S2} (hz : z ∈ (ntSgnHol vb.2).source) :
    NTSph.comp T.k vb.1 z ∈ (C.A.hol o).source := by
  rw [C.hA o, hvb, SphTree.nodeChart_endPt, NTSph.liftChart_source]
  exact ⟨z, hz, rfl⟩

lemma p1bw9_apply {o : Fin C.A.nn} {vb : Fin (T.k + 1) × Bool} (hvb : C.A.node o = T.endPt vb)
    (z : S2) : C.A.hol o (NTSph.comp T.k vb.1 z) = ntSgnHol vb.2 z := by
  rw [C.hA o, hvb, SphTree.nodeChart_endPt]
  exact NTSph.liftChart_apply z

/-- **A closed-disc point `comp v z` read in the sphere chart of a neck at an end `(v, b)`** is at
least `e^{-2π σ_far}` from the node. -/
theorem p1bw9_disc_sgn (i : Fin C.A.nd) {q : ℝ × ℝ} (hq : q ∈ closedDisc) {o : Fin C.A.nn}
    {vb : Fin (T.k + 1) × Bool} (hvb : C.A.node o = T.endPt vb) {z : S2}
    (hz : z ∈ (ntSgnHol vb.2).source)
    (hy : T.X.discPt (C.A.center i) (C.A.ε i) q = NTSph.comp T.k vb.1 z) :
    Real.exp (-2 * Real.pi * ntSpFar C) ≤ ‖ntSgnHol vb.2 z‖ := by
  have hs : T.X.discPt (C.A.center i) (C.A.ε i) q ∈ (C.A.hol o).source := by
    rw [hy]; exact p1bw9_src C hvb hz
  have h := p1bw9_disc_hol C i hq o hs
  rwa [hy, p1bw9_apply C hvb] at h

end Gen

/-! ## 2. The two stereographic charts of `S²` -/

lemma p1bw9_one_src (y : S2) : y ∈ (holChart 1 (by norm_num)).source ↔ y ≠ pt 2 := by
  refine (nt_holChart_one_source_iff y).trans ((nodeSa_mem_chi_source_iff _).trans ?_)
  constructor
  · rintro h rfl
    exact h p1ci_flip_pt2
  · intro h e
    apply h
    rw [← p1cg_flip_flip y, e, ntFlip_rotS_neg_pt2]

lemma p1bw9_normSq_stereo (s : ℝ) (hs : s ^ 2 = 1) (y : S2) (h1 : s * (y : E3) 2 ≠ 1) :
    Complex.normSq (stereoC s y) = (1 + s * (y : E3) 2) / (1 - s * (y : E3) 2) := by
  have hd : 1 - s * (y : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hS := S2_sq y
  have key : (y : E3) 0 ^ 2 + s ^ 2 * (y : E3) 1 ^ 2 =
      (1 + s * (y : E3) 2) * (1 - s * (y : E3) 2) := by
    linear_combination hS + ((y : E3) 1 ^ 2 + (y : E3) 2 ^ 2) * hs
  rw [Complex.normSq_apply, stereoC_re, stereoC_im, eq_div_iff hd]
  field_simp
  linear_combination key

/-- **`‖σ₁ y‖ ‖χ y‖ = 1`** away from `±e₂`. -/
lemma p1bw9_norm_mul {y : S2} (h1 : y ≠ -pt 2) (h2 : y ≠ pt 2) :
    ‖holChart 1 (by norm_num) y‖ * ‖nodeU_chart y‖ = 1 := by
  have hs1 : (1 : ℝ) * (y : E3) 2 ≠ 1 := (p1bw9_one_src y).2 h2
  have hs2 : (-1 : ℝ) * (y : E3) 2 ≠ 1 := (nodeSa_mem_chi_source_iff y).2 h1
  have e1 := p1bw9_normSq_stereo 1 (by norm_num) y hs1
  have e2 := p1bw9_normSq_stereo (-1) (by norm_num) y hs2
  have hd1 : 1 - (1 : ℝ) * (y : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hd2 : 1 - (-1 : ℝ) * (y : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hs2)
  have hp : Complex.normSq (stereoC 1 y) * Complex.normSq (stereoC (-1) y) = 1 := by
    rw [e1, e2, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hd1 hd2)]
    ring
  have hsq : (‖holChart 1 (by norm_num) y‖ * ‖nodeU_chart y‖) ^ 2 = 1 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hp
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 hsq

lemma p1bw9_expPolar_ne (q : ℝ × ℝ) : expPolar q ≠ 0 := Complex.exp_ne_zero _

lemma p1bw9_polar_ne_pt2 (q : ℝ × ℝ) : nodeU_chart.symm (expPolar q) ≠ pt 2 := by
  intro e
  have h := nodeSa_chi_chi_symm (expPolar q)
  rw [e, show nodeU_chart (pt 2) = 0 from holChart_neg_pt2] at h
  exact p1bw9_expPolar_ne q h.symm

lemma p1bw9_flip_ne {y : S2} (h : y ≠ pt 2) : rotS ntFlip y ≠ -pt 2 := fun e =>
  h (by rw [← p1cg_flip_flip y, e, ntFlip_rotS_neg_pt2])

/-- **`‖φ (r (χ⁻¹ (expPolar q)))‖ = 2 e^{2π q₁}`.** -/
lemma p1bw9_phi_flip_polar (q : ℝ × ℝ) :
    ‖φp (rotS ntFlip (nodeU_chart.symm (expPolar q)))‖ = 2 * Real.exp (2 * Real.pi * q.1) := by
  set w := nodeU_chart.symm (expPolar q)
  have hw1 : w ≠ -pt 2 := nodeSa_chi_symm_ne _
  have hw2 : w ≠ pt 2 := p1bw9_polar_ne_pt2 q
  rw [p1ng_norm_phi (p1bw9_flip_ne hw2)]
  have e : nodeU_chart (rotS ntFlip w) = holChart 1 (by norm_num) w :=
    (nt_holChart_one_eq_rot w).symm
  have hm := p1bw9_norm_mul hw1 hw2
  rw [show nodeU_chart w = expPolar q from nodeSa_chi_chi_symm _, norm_expPolar] at hm
  rw [e]
  have h1 : ‖holChart 1 (by norm_num) w‖ = Real.exp (2 * Real.pi * q.1) := by
    calc ‖holChart 1 (by norm_num) w‖
        = ‖holChart 1 (by norm_num) w‖ * Real.exp (-2 * Real.pi * q.1) *
            Real.exp (2 * Real.pi * q.1) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (2 * Real.pi * q.1) := by rw [hm, one_mul]
  rw [h1]

lemma p1bw9_two_le_phi_flip_polar {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    2 ≤ ‖φp (rotS ntFlip (nodeU_chart.symm (expPolar q)))‖ := by
  rw [p1bw9_phi_flip_polar]
  have : 1 ≤ Real.exp (2 * Real.pi * q.1) := Real.one_le_exp (by positivity)
  linarith

/-! ## 3. The far set on `chain3` -/

/-- **The far set** of the thresholds `ρ₁` (main–ghost node) and `ρ₂` (ghost–ghost node). -/
def P1bw9Far (ρ₁ ρ₂ : ℝ) (y : chain3.X.S) : Prop :=
  (∀ z, y = NTSph.comp chain3.k 0 z → z = -pt 2 ∨ ρ₁ < ‖φp z‖) ∧
    (∀ z, y = NTSph.comp chain3.k 1 z → ρ₁ < ‖φp z‖ ∧ ρ₂ < ‖φp (rotS ntFlip z)‖) ∧
    ∀ z, y = NTSph.comp chain3.k 2 z → z = -pt 2 ∨ ρ₂ < ‖φp z‖

lemma p1bw9_fin3 (v : Fin (chain3.k + 1)) : v = 0 ∨ v = 1 ∨ v = 2 := by
  obtain ⟨n, hn⟩ := v
  have hn' : n < 3 := hn
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma p1bw9_fin2 (j : Fin chain3.k) : j = p1ccrMG ∨ j = p1ccrGG := by
  obtain ⟨n, hn⟩ := j
  have hn' : n < 2 := hn
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma p1bw9_far0 {ρ₁ ρ₂ : ℝ} (z : S2) :
    P1bw9Far ρ₁ ρ₂ (NTSph.comp chain3.k 0 z) ↔ (z = -pt 2 ∨ ρ₁ < ‖φp z‖) := by
  refine ⟨fun h => h.1 z rfl, fun h => ⟨fun z' e => ?_, fun z' e => ?_, fun z' e => ?_⟩⟩
  · obtain ⟨-, rfl⟩ := NTSph.comp_inj.1 e; exact h
  · exact absurd (NTSph.comp_inj.1 e).1 (by decide)
  · exact absurd (NTSph.comp_inj.1 e).1 (by decide)

lemma p1bw9_far1 {ρ₁ ρ₂ : ℝ} (z : S2) :
    P1bw9Far ρ₁ ρ₂ (NTSph.comp chain3.k 1 z) ↔
      (ρ₁ < ‖φp z‖ ∧ ρ₂ < ‖φp (rotS ntFlip z)‖) := by
  refine ⟨fun h => h.2.1 z rfl, fun h => ⟨fun z' e => ?_, fun z' e => ?_, fun z' e => ?_⟩⟩
  · exact absurd (NTSph.comp_inj.1 e).1 (by decide)
  · obtain ⟨-, rfl⟩ := NTSph.comp_inj.1 e; exact h
  · exact absurd (NTSph.comp_inj.1 e).1 (by decide)

lemma p1bw9_far2 {ρ₁ ρ₂ : ℝ} (z : S2) :
    P1bw9Far ρ₁ ρ₂ (NTSph.comp chain3.k 2 z) ↔ (z = -pt 2 ∨ ρ₂ < ‖φp z‖) := by
  refine ⟨fun h => h.2.2 z rfl, fun h => ⟨fun z' e => ?_, fun z' e => ?_, fun z' e => ?_⟩⟩
  · exact absurd (NTSph.comp_inj.1 e).1 (by decide)
  · exact absurd (NTSph.comp_inj.1 e).1 (by decide)
  · obtain ⟨-, rfl⟩ := NTSph.comp_inj.1 e; exact h

section Chain

variable (C : NTChart chain3 ntCentre3)

lemma p1bw9_X0 : C.A.node (ntNodeX C.A p1ccrMG) = chain3.endPt (0, true) :=
  ntNodeX_spec C.A p1ccrMG

lemma p1bw9_Y0 : C.A.node (ntNodeY C.A p1ccrMG) = chain3.endPt (1, true) :=
  ntNodeY_spec C.A p1ccrMG

lemma p1bw9_X1 : C.A.node (ntNodeX C.A p1ccrGG) = chain3.endPt (1, false) :=
  ntNodeX_spec C.A p1ccrGG

lemma p1bw9_Y1 : C.A.node (ntNodeY C.A p1ccrGG) = chain3.endPt (2, true) :=
  ntNodeY_spec C.A p1ccrGG

/-- **The closed-disc points are in the far set** for thresholds below `2 e^{-2π σ_far}`. -/
theorem p1bw9_disc_far {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ < 2 * Real.exp (-2 * Real.pi * ntSpFar C))
    (hρ₂ : ρ₂ < 2 * Real.exp (-2 * Real.pi * ntSpFar C)) (i : Fin C.A.nd) {q : ℝ × ℝ}
    (hq : q ∈ closedDisc) :
    P1bw9Far ρ₁ ρ₂ (chain3.X.discPt (C.A.center i) (C.A.ε i) q) := by
  have hav := C.hG.avoid i q hq
  have hphi : ∀ w : S2, w ≠ -pt 2 → Real.exp (-2 * Real.pi * ntSpFar C) ≤ ‖nodeU_chart w‖ →
      ∀ ρ : ℝ, ρ < 2 * Real.exp (-2 * Real.pi * ntSpFar C) → ρ < ‖φp w‖ := by
    intro w hw h ρ hρ
    rw [p1ng_norm_phi hw]
    linarith
  obtain ⟨v, z, hy⟩ := NTSph.exists_comp (chain3.X.discPt (C.A.center i) (C.A.ε i) q)
  rw [← hy]
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · refine (p1bw9_far0 z).2 ?_
    by_cases hz : z = -pt 2
    · exact Or.inl hz
    · exact Or.inr (hphi z hz (p1bw9_disc_sgn C i hq (vb := (0, true)) (p1bw9_X0 C)
        ((nodeSa_mem_chi_source_iff z).2 hz) hy.symm) ρ₁ hρ₁)
  · have hz1 : z ≠ -pt 2 := fun e =>
      hav (ntNodeX C.A p1ccrGG) (by rw [← hy, e, p1ci_nodeX1, p1ci_flip_pt2])
    have hz2 : z ≠ pt 2 := fun e => hav (ntNodeY C.A p1ccrMG) (by rw [← hy, e, p1ci_nodeY0])
    refine (p1bw9_far1 z).2 ⟨hphi z hz1 (p1bw9_disc_sgn C i hq (vb := (1, true)) (p1bw9_Y0 C)
      ((nodeSa_mem_chi_source_iff z).2 hz1) hy.symm) ρ₁ hρ₁, ?_⟩
    have h := p1bw9_disc_sgn C i hq (vb := (1, false)) (p1bw9_X1 C) ((p1bw9_one_src z).2 hz2)
      hy.symm
    have e : ntSgnHol false z = nodeU_chart (rotS ntFlip z) := nt_holChart_one_eq_rot z
    rw [e] at h
    exact hphi _ (p1bw9_flip_ne hz2) h ρ₂ hρ₂
  · refine (p1bw9_far2 z).2 ?_
    by_cases hz : z = -pt 2
    · exact Or.inl hz
    · exact Or.inr (hphi z hz (p1bw9_disc_sgn C i hq (vb := (2, true)) (p1bw9_Y1 C)
        ((nodeSa_mem_chi_source_iff z).2 hz) hy.symm) ρ₂ hρ₂)

lemma p1bw9_nonneg_of_s0 {o : Fin C.A.nn} {q : ℝ × ℝ} (hq : C.A.s0 o ≤ q.1) : 0 ≤ q.1 := by
  linarith [C.hs0 o]

/-- **The neck points of the main–ghost node with `ρ₁ < 2 e^{-2π q₁}` are in the far set.** -/
theorem p1bw9_neck_far0 {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ < 2) {o : Fin C.A.nn}
    (ho : o = ntNodeX C.A p1ccrMG ∨ o = ntNodeY C.A p1ccrMG) {q : ℝ × ℝ}
    (hq0 : C.A.s0 o ≤ q.1) (hq : ρ₁ < 2 * Real.exp (-2 * Real.pi * q.1)) :
    P1bw9Far ρ₁ ρ₂ (chain3.X.polar (C.A.hol o) q) := by
  have h0 := p1bw9_nonneg_of_s0 C hq0
  rcases ho with rfl | rfl
  · rw [p1ci_polarX0]
    exact (p1bw9_far0 _).2 (Or.inr (by rw [g3t_norm_phi_polar]; exact hq))
  · rw [p1ci_polarY0]
    refine (p1bw9_far1 _).2 ⟨by rw [g3t_norm_phi_polar]; exact hq, ?_⟩
    linarith [p1bw9_two_le_phi_flip_polar h0]

/-- **The neck points of the ghost–ghost node with `ρ₂ < 2 e^{-2π q₁}` are in the far set.** -/
theorem p1bw9_neck_far1 {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ < 2) {o : Fin C.A.nn}
    (ho : o = ntNodeX C.A p1ccrGG ∨ o = ntNodeY C.A p1ccrGG) {q : ℝ × ℝ}
    (hq0 : C.A.s0 o ≤ q.1) (hq : ρ₂ < 2 * Real.exp (-2 * Real.pi * q.1)) :
    P1bw9Far ρ₁ ρ₂ (chain3.X.polar (C.A.hol o) q) := by
  have h0 := p1bw9_nonneg_of_s0 C hq0
  rcases ho with rfl | rfl
  · rw [p1ci_polarX1]
    refine (p1bw9_far1 _).2 ⟨by linarith [p1bw9_two_le_phi_flip_polar h0], ?_⟩
    rw [p1cg_flip_flip, g3t_norm_phi_polar]
    exact hq
  · rw [p1ci_polarY1]
    exact (p1bw9_far2 _).2 (Or.inr (by rw [g3t_norm_phi_polar]; exact hq))

lemma p1bw9_lt_of_le3 {ρ t : ℝ} (hρ : ρ < 2 * Real.exp (-6 * Real.pi)) (ht : t ≤ 3) :
    ρ < 2 * Real.exp (-2 * Real.pi * t) := by
  have hpi := Real.pi_pos
  have : Real.exp (-6 * Real.pi) ≤ Real.exp (-2 * Real.pi * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  linarith

lemma p1bw9_lt3_of_lt {t : ℝ} (h : 2 * Real.exp (-6 * Real.pi) < 2 * Real.exp (-2 * Real.pi * t)) :
    t < 3 := by
  have hpi := Real.pi_pos
  by_contra hc
  have : Real.exp (-2 * Real.pi * t) ≤ Real.exp (-6 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith)
  linarith

/-- **The neck points with `s₀ ≤ q₁ ≤ 3` are in the far set** for thresholds below
`2 e^{-6π}`. -/
theorem p1bw9_neck_far {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ < 2 * Real.exp (-6 * Real.pi))
    (hρ₂ : ρ₂ < 2 * Real.exp (-6 * Real.pi)) (o : Fin C.A.nn) {q : ℝ × ℝ}
    (hq0 : C.A.s0 o ≤ q.1) (hq3 : q.1 ≤ 3) :
    P1bw9Far ρ₁ ρ₂ (chain3.X.polar (C.A.hol o) q) := by
  have h2 : 2 * Real.exp (-6 * Real.pi) < 2 := by
    have : Real.exp (-6 * Real.pi) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
    linarith
  obtain ⟨j, hj⟩ := ntg1_neck_node C o
  rcases p1bw9_fin2 j with rfl | rfl
  · exact p1bw9_neck_far0 C (by linarith) hj hq0 (p1bw9_lt_of_le3 hρ₁ hq3)
  · exact p1bw9_neck_far1 C (by linarith) hj hq0 (p1bw9_lt_of_le3 hρ₂ hq3)

/-! ## 4. The cover of the far set by discs and necks -/

/-- **The far set is covered by the small discs and the necks below the thresholds**: a
property `P` holding at the disc points with `|q - (0, 1/2)|² ≤ 1/16` and at the neck points
`s₀ + 1 ≤ q₁` of the node `j` with `ρⱼ < 2 e^{-2π q₁}` holds on `P1bw9Far ρ₁ ρ₂`. -/
theorem p1bw9_cover {P : chain3.X.S → Prop} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hd : ∀ i q, q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      P (chain3.X.discPt (C.A.center i) (C.A.ε i) q))
    (hn0 : ∀ o, (o = ntNodeX C.A p1ccrMG ∨ o = ntNodeY C.A p1ccrMG) → ∀ q : ℝ × ℝ,
      C.A.s0 o + 1 ≤ q.1 → ρ₁ < 2 * Real.exp (-2 * Real.pi * q.1) →
        P (chain3.X.polar (C.A.hol o) q))
    (hn1 : ∀ o, (o = ntNodeX C.A p1ccrGG ∨ o = ntNodeY C.A p1ccrGG) → ∀ q : ℝ × ℝ,
      C.A.s0 o + 1 ≤ q.1 → ρ₂ < 2 * Real.exp (-2 * Real.pi * q.1) →
        P (chain3.X.polar (C.A.hol o) q))
    (y : chain3.X.S) (hy : P1bw9Far ρ₁ ρ₂ y) : P y := by
  have hφ0 : ‖φp (pt 2)‖ = 0 := by rw [p1ng_phi_pt2, norm_zero]
  rcases C.A.cover y with ⟨i, q, hq, rfl⟩ | ⟨o, rfl | ⟨q, hq, rfl⟩⟩
  · exact hd i q hq
  · exfalso
    obtain ⟨j, hj⟩ := ntg1_neck_node C o
    rcases p1bw9_fin2 j with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [p1ci_nodeX0] at hy
      rcases (p1bw9_far0 _).1 hy with h | h
      · exact pt_ne_neg 2 h
      · linarith
    · rw [p1ci_nodeY0] at hy
      have h := ((p1bw9_far1 _).1 hy).1
      linarith
    · rw [p1ci_nodeX1] at hy
      have h := ((p1bw9_far1 _).1 hy).2
      rw [p1cg_flip_flip] at h
      linarith
    · rw [p1ci_nodeY1] at hy
      rcases (p1bw9_far2 _).1 hy with h | h
      · exact pt_ne_neg 2 h
      · linarith
  · obtain ⟨j, hj⟩ := ntg1_neck_node C o
    rcases p1bw9_fin2 j with rfl | rfl
    · refine hn0 o hj q hq ?_
      rcases hj with rfl | rfl
      · rw [p1ci_polarX0] at hy
        rcases (p1bw9_far0 _).1 hy with h | h
        · exact absurd h (nodeSa_chi_symm_ne _)
        · rwa [g3t_norm_phi_polar] at h
      · rw [p1ci_polarY0] at hy
        have h := ((p1bw9_far1 _).1 hy).1
        rwa [g3t_norm_phi_polar] at h
    · refine hn1 o hj q hq ?_
      rcases hj with rfl | rfl
      · rw [p1ci_polarX1] at hy
        have h := ((p1bw9_far1 _).1 hy).2
        rwa [p1cg_flip_flip, g3t_norm_phi_polar] at h
      · rw [p1ci_polarY1] at hy
        rcases (p1bw9_far2 _).1 hy with h | h
        · exact absurd h (nodeSa_chi_symm_ne _)
        · rwa [g3t_norm_phi_polar] at h

/-- **Both nodes glued**: `P` at the small discs and at the neck points `s₀ + 1 ≤ q₁ < 3` holds
on the far set of thresholds `2 e^{-6π}`. -/
theorem p1bw9_cover_glued {P : chain3.X.S → Prop}
    (hd : ∀ i q, q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      P (chain3.X.discPt (C.A.center i) (C.A.ε i) q))
    (hn : ∀ o q, C.A.s0 o + 1 ≤ q.1 → q.1 < 3 → P (chain3.X.polar (C.A.hol o) q))
    (y : chain3.X.S)
    (hy : P1bw9Far (2 * Real.exp (-6 * Real.pi)) (2 * Real.exp (-6 * Real.pi)) y) : P y :=
  p1bw9_cover C (by positivity) (by positivity) hd
    (fun o _ q hq h => hn o q hq (p1bw9_lt3_of_lt h))
    (fun o _ q hq h => hn o q hq (p1bw9_lt3_of_lt h)) y hy

/-- **The main–ghost node unglued**: `P` at the small discs, at the whole necks
`s₀ + 1 ≤ q₁` of the main–ghost node and at the neck points `s₀ + 1 ≤ q₁ < 3` of the ghost–ghost
node holds on `P1bw9Far 0 (2 e^{-6π})`. -/
theorem p1bw9_cover_mixed0 {P : chain3.X.S → Prop}
    (hd : ∀ i q, q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      P (chain3.X.discPt (C.A.center i) (C.A.ε i) q))
    (hu : ∀ o, (o = ntNodeX C.A p1ccrMG ∨ o = ntNodeY C.A p1ccrMG) → ∀ q : ℝ × ℝ,
      C.A.s0 o + 1 ≤ q.1 → P (chain3.X.polar (C.A.hol o) q))
    (hn : ∀ o q, C.A.s0 o + 1 ≤ q.1 → q.1 < 3 → P (chain3.X.polar (C.A.hol o) q))
    (y : chain3.X.S) (hy : P1bw9Far 0 (2 * Real.exp (-6 * Real.pi)) y) : P y :=
  p1bw9_cover C le_rfl (by positivity) hd (fun o ho q hq _ => hu o ho q hq)
    (fun o _ q hq h => hn o q hq (p1bw9_lt3_of_lt h)) y hy

/-- **The ghost–ghost node unglued**: `P` at the small discs, at the neck points
`s₀ + 1 ≤ q₁ < 3` of the main–ghost node and at the whole necks `s₀ + 1 ≤ q₁` of the ghost–ghost
node holds on `P1bw9Far (2 e^{-6π}) 0`. -/
theorem p1bw9_cover_mixed1 {P : chain3.X.S → Prop}
    (hd : ∀ i q, q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      P (chain3.X.discPt (C.A.center i) (C.A.ε i) q))
    (hn : ∀ o q, C.A.s0 o + 1 ≤ q.1 → q.1 < 3 → P (chain3.X.polar (C.A.hol o) q))
    (hu : ∀ o, (o = ntNodeX C.A p1ccrGG ∨ o = ntNodeY C.A p1ccrGG) → ∀ q : ℝ × ℝ,
      C.A.s0 o + 1 ≤ q.1 → P (chain3.X.polar (C.A.hol o) q))
    (y : chain3.X.S) (hy : P1bw9Far (2 * Real.exp (-6 * Real.pi)) 0 y) : P y :=
  p1bw9_cover C (by positivity) le_rfl hd (fun o _ q hq h => hn o q hq (p1bw9_lt3_of_lt h))
    (fun o ho q hq _ => hu o ho q hq) y hy

end Chain

/-! ## 5. Satisfiability -/

/-- **The hypotheses hold together**: a chart of `p1corner_exists_chart` with `s₀ = 1`,
`L = p1NLoc`, gluing parameters `a ≠ 0` of the domain of the patching, and for each of them the
threshold `2 e^{-π R(a)}` satisfies the hypotheses of `p1bw9_disc_far` and `p1bw9_neck_far`;
the threshold `0` satisfies those of `p1bw9_disc_far` and `p1bw9_neck_far0/1` at every neck
point. -/
theorem p1bw9_exists :
    ∃ (C : NTChart chain3 ntCentre3), (∀ j, C.A.s0 j = 1) ∧ C.L = p1NLoc ∧
      (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < ntSpA1 C) ∧
      (∀ a : ℂ, a ≠ 0 → ‖a‖ < ntSpA1 C →
        0 ≤ 2 * Real.exp (-Real.pi * glLength a) ∧
          2 * Real.exp (-Real.pi * glLength a) < 2 * Real.exp (-2 * Real.pi * ntSpFar C) ∧
          2 * Real.exp (-Real.pi * glLength a) < 2 * Real.exp (-6 * Real.pi)) ∧
      (0 : ℝ) < 2 * Real.exp (-2 * Real.pi * ntSpFar C) ∧
      ∀ t : ℝ, (0 : ℝ) < 2 * Real.exp (-2 * Real.pi * t) := by
  obtain ⟨C, h1, hL, -⟩ := p1corner_exists_chart
  refine ⟨C, h1, hL, ⟨((ntSpA1 C / 2 : ℝ) : ℂ), ?_, ?_⟩,
    fun a ha0 ha => p1bw9_rho C (p1bw9_len C ha0 ha), by positivity, fun t => by positivity⟩
  · have := ntSpA1_pos C
    exact Complex.ofReal_ne_zero.2 (by linarith)
  · have := ntSpA1_pos C
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

end GWMemoir
