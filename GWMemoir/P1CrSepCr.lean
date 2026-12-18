import GWMemoir.P1CornerDomIso

/-!
# A cross-ratio that tells the three corners of `D₁₂₃` apart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (third
condition, p. 30), Proposition 3.12 (p. 69) and Theorem 3.13 (p. 70), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  An isomorphism of noded Riemann surfaces keeps the labels of the marked
points and is holomorphic, so on a component it keeps the cross-ratio of four special points
(`GWMemoir.p1cd_cr_eq_of_holo`).  At the corner `τ_s` (`p1cdTau s`) the label `s` sits at the
point `z_k` of the middle ghost and the two other labels at `z_i, z_j` of the far ghost.  Read in
the coordinate of the glued ghosts, the three labels sit at `1`, `1/c`, `i/c` with `c = c(a)`
tiny, and a fourth point (the node to the main sphere, or a point of the main sphere) at `d`
near `0`.  The cross-ratio `K_s(c, d) = (x₀, x₁, x₂; d)` of the labels `0, 1, 2` and `d` then lies
near `1` for `s = 0`, near `∞` for `s = 1` and near `0` for `s = 2`
(**`p1crsK_reg`**), three disjoint regions (**`p1crsReg_disjoint`**).

## Main results

* `p1crsLab s l = chain3Lab (p1cdTau s l)`, `p1crsLab_eq_two_iff`: the index of the label `l`
  at the corner `τ_s`; it is `z_k` exactly for `l = s`;
* `p1crsPos c`, `p1crsK s c d`, `p1crsReg s K`; **`p1crsK_reg`**: for `0 < |c| ≤ 1/32` and
  `|d| ≤ 1/8`, `K_s(c, d)` lies in the region of `s`; **`p1crsReg_disjoint`**;
* `p1crs_norm_c_le`: `|c(a)| ≤ 1/32` for `0 < |a| < 1/2`;
* `p1crsPt z = R(χ⁻¹ z)`, the point with coordinate `z` in `σ = 1/χ` (`R = gwIso_R`);
  **`p1crs_cr_eq_of_holo_R`**: holomorphic diffeomorphisms of `S²` keep the cross-ratio read in
  `σ`;
* `p1crsRestrR`, **`p1crsRestrR_holo`**: a diffeomorphism of `S² ⊔ S²` sending one point of the
  second sphere into the second sphere, read on the second sphere; `p1crs_node_inr`: if it
  keeps the nodal pair of `twoSpheres`, it maps `inr e₂` to itself.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. The labels at the corner `τ_s` -/

/-- **The index of the label `l` at the corner `τ_s`**: `chain3Lab (p1cdTau s l)`, one of
`2` (`z_k`), `3` (`z_i`), `4` (`z_j`). -/
def p1crsLab (s l : Fin 3) : Fin 5 := chain3Lab (p1cdTau s l)

lemma p1crsLab_eq (s l : Fin 3) : p1cdLab (p1cdTau s) l = p1crsLab s l := rfl

/-- The index of a label is `2`, `3` or `4`. -/
lemma p1crsLab_mem (s l : Fin 3) :
    p1crsLab s l = 2 ∨ p1crsLab s l = 3 ∨ p1crsLab s l = 4 := by
  revert s l; decide

/-- **The label `l` sits at `z_k` exactly for `l = s`.** -/
lemma p1crsLab_eq_two_iff (s l : Fin 3) : p1crsLab s l = 2 ↔ l = s := by
  revert s l; decide

lemma p1crsLab_injective (s : Fin 3) : Injective (p1crsLab s) := by
  intro l l' h
  revert s l l'; decide

/-- A third label. -/
lemma p1crs_exists_third {s s' : Fin 3} (h : s ≠ s') : ∃ v : Fin 3, v ≠ s ∧ v ≠ s' := by
  revert h; revert s s'; decide

/-! ## 2. The cross-ratio of the three labels and a fourth point -/

/-- **The positions of `z_k, z_i, z_j`** in the coordinate of the glued ghosts: `1`, `1/c`,
`i/c` (indices `2, 3, 4`; the indices `0, 1` of `σ₁, σ₂` are not used). -/
def p1crsPos (c : ℂ) : Fin 5 → ℂ := ![0, 0, 1, 1 / c, Complex.I / c]

/-- **The cross-ratio `K_s(c, d) = (x₀, x₁, x₂; d)`** of the positions of the labels `0, 1, 2`
at the corner `τ_s` and a fourth point `d`. -/
def p1crsK (s : Fin 3) (c d : ℂ) : ℂ :=
  p1cco_cr (p1crsPos c (p1crsLab s 0)) (p1crsPos c (p1crsLab s 1)) (p1crsPos c (p1crsLab s 2)) d

lemma p1crsK_zero (c d : ℂ) : p1crsK 0 c d = p1cco_cr 1 (Complex.I / c) (1 / c) d := rfl

lemma p1crsK_one (c d : ℂ) : p1crsK 1 c d = p1cco_cr (1 / c) 1 (Complex.I / c) d := rfl

lemma p1crsK_two (c d : ℂ) : p1crsK 2 c d = p1cco_cr (1 / c) (Complex.I / c) 1 d := rfl

/-- **The three regions**: near `1` for `s = 0`, near `∞` for `s = 1`, near `0` for `s = 2`. -/
def p1crsReg (s : Fin 3) (K : ℂ) : Prop :=
  (s = 0 → ‖K - 1‖ < 1 / 4) ∧ (s = 1 → 4 < ‖K‖) ∧ (s = 2 → ‖K‖ < 1 / 4)

/-- **The three regions are disjoint.** -/
theorem p1crsReg_disjoint {s s' : Fin 3} (hss : s ≠ s') {K : ℂ} (h : p1crsReg s K)
    (h' : p1crsReg s' K) : False := by
  have t1 : ‖K‖ ≤ ‖K - 1‖ + 1 := by
    have := norm_add_le (K - 1) 1
    rwa [sub_add_cancel, norm_one] at this
  have t2 : 1 ≤ ‖K - 1‖ + ‖K‖ := by
    have := norm_sub_le K (K - 1)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  fin_cases s <;> fin_cases s' <;> simp_all [p1crsReg] <;> linarith

/-! ### Norm estimates -/

lemma p1crs_norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := by
  have := norm_sub_le (1 : ℂ) Complex.I
  rw [norm_one, Complex.norm_I] at this
  linarith

lemma p1crs_one_sub_I_ne : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

lemma p1crs_norm_lb_sub {x y : ℂ} : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y

/-- `‖X / Y‖ < t` from `‖X‖ ≤ x`, `y ≤ ‖Y‖`, `0 < y` and `x < t y`. -/
lemma p1crs_norm_div_lt {X Y : ℂ} {x y t : ℝ} (hX : ‖X‖ ≤ x) (hY : y ≤ ‖Y‖) (hy : 0 < y)
    (hxt : x < t * y) : ‖X / Y‖ < t := by
  have hY0 : 0 < ‖Y‖ := hy.trans_le hY
  rw [norm_div, div_lt_iff₀ hY0]
  have ht : 0 ≤ t := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg X]
  nlinarith

/-- `t < ‖X / Y‖` from `x ≤ ‖X‖`, `‖Y‖ ≤ y`, `0 < ‖Y‖` and `t y < x`. -/
lemma p1crs_lt_norm_div {X Y : ℂ} {x y t : ℝ} (hX : x ≤ ‖X‖) (hY : ‖Y‖ ≤ y) (hY0 : Y ≠ 0)
    (hxt : t * y < x) (ht : 0 ≤ t) : t < ‖X / Y‖ := by
  have hYp : 0 < ‖Y‖ := norm_pos_iff.2 hY0
  rw [norm_div, lt_div_iff₀ hYp]
  nlinarith

section Reg

variable {c d : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ ≤ 1 / 32) (hd : ‖d‖ ≤ 1 / 8)
include hc0 hc hd

lemma p1crs_norm_cd : ‖c * d‖ ≤ 1 / 256 := by
  rw [norm_mul]
  calc ‖c‖ * ‖d‖ ≤ 1 / 32 * (1 / 8) :=
        mul_le_mul hc hd (norm_nonneg _) (by norm_num)
    _ = 1 / 256 := by norm_num

lemma p1crs_cd_sub_I : 255 / 256 ≤ ‖c * d - Complex.I‖ := by
  have h1 := p1crs_norm_cd hc0 hc hd
  have h2 : ‖Complex.I‖ - ‖c * d‖ ≤ ‖Complex.I - c * d‖ := norm_sub_norm_le _ _
  rw [Complex.norm_I, norm_sub_rev] at h2
  linarith

lemma p1crs_cd_sub_I_ne : c * d - Complex.I ≠ 0 := fun h => by
  have := p1crs_cd_sub_I hc0 hc hd
  rw [h, norm_zero] at this
  linarith

omit hd in
lemma p1crs_one_sub_c : 31 / 32 ≤ ‖1 - c‖ := by
  have h2 : ‖(1 : ℂ)‖ - ‖c‖ ≤ ‖1 - c‖ := norm_sub_norm_le _ _
  rw [norm_one] at h2
  linarith

omit hd in
lemma p1crs_one_sub_c_ne : 1 - c ≠ 0 := fun h => by
  have := p1crs_one_sub_c hc0 hc
  rw [h, norm_zero] at this
  linarith

omit hc0 hc in
lemma p1crs_d_sub_one : ‖d - 1‖ ≤ 9 / 8 := by
  have := norm_sub_le d 1
  rw [norm_one] at this
  linarith

omit hc0 hc in
lemma p1crs_d_sub_one_ne : d - 1 ≠ 0 := fun h => by
  have : d = 1 := sub_eq_zero.1 h
  rw [this, norm_one] at hd
  norm_num at hd

lemma p1crs_d_ne_div : d - Complex.I / c ≠ 0 := fun h => by
  have e : c * d - Complex.I = 0 := by
    rw [sub_eq_zero] at h
    rw [h]; field_simp; ring
  exact p1crs_cd_sub_I_ne hc0 hc hd e

lemma p1crs_d_ne_one_div : d - 1 / c ≠ 0 := fun h => by
  have e : c * d = 1 := by
    rw [sub_eq_zero] at h
    rw [h]; field_simp
  have := p1crs_norm_cd hc0 hc hd
  rw [e, norm_one] at this
  norm_num at this

/-- `K_0(c, d) - 1 = c (1 - i)(d - 1) / ((c d - i)(c - 1))`. -/
lemma p1crsK_zero_sub_one :
    p1crsK 0 c d - 1 = c * (1 - Complex.I) * (d - 1) / ((c * d - Complex.I) * (c - 1)) := by
  have h1 := p1crs_cd_sub_I_ne hc0 hc hd
  have h2 : c - 1 ≠ 0 := fun h => p1crs_one_sub_c_ne hc0 hc (by rw [← neg_sub, h, neg_zero])
  have h3 := p1crs_d_ne_div hc0 hc hd
  have h4 : 1 - 1 / c ≠ 0 := by rw [one_sub_div hc0]; exact div_ne_zero h2 hc0
  have h1' : d * c - Complex.I ≠ 0 := by rw [mul_comm]; exact h1
  rw [p1crsK_zero, p1cco_cr]
  field_simp
  ring

/-- `K_1(c, d) = (c d - i)(1 - c) / (c (d - 1)(1 - i))`. -/
lemma p1crsK_one_eq :
    p1crsK 1 c d = (c * d - Complex.I) * (1 - c) / (c * (d - 1) * (1 - Complex.I)) := by
  have h3 := p1crs_d_sub_one_ne hd
  have h4 : 1 / c - Complex.I / c ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero (p1crs_one_sub_I_ne) hc0
  rw [p1crsK_one, p1cco_cr]
  field_simp

/-- `K_2(c, d) = (d - 1)(1 - i) c / ((c d - i)(1 - c))`. -/
lemma p1crsK_two_eq :
    p1crsK 2 c d = (d - 1) * (1 - Complex.I) * c / ((c * d - Complex.I) * (1 - c)) := by
  have h1 := p1crs_cd_sub_I_ne hc0 hc hd
  have h2 := p1crs_one_sub_c_ne hc0 hc
  have h3 := p1crs_d_ne_div hc0 hc hd
  have h4 : 1 / c - 1 ≠ 0 := by rw [div_sub_one hc0]; exact div_ne_zero h2 hc0
  have h1' : d * c - Complex.I ≠ 0 := by rw [mul_comm]; exact h1
  rw [p1crsK_two, p1cco_cr]
  field_simp

/-- **The cross-ratio lies in the region of the corner**: for `0 < |c| ≤ 1/32` and `|d| ≤ 1/8`,
`|K_0 - 1| < 1/4`, `|K_1| > 4`, `|K_2| < 1/4`. -/
theorem p1crsK_reg (s : Fin 3) : p1crsReg s (p1crsK s c d) := by
  have hcd := p1crs_cd_sub_I hc0 hc hd
  have h1c := p1crs_one_sub_c hc0 hc
  have hd1 := p1crs_d_sub_one hd
  have hI := p1crs_norm_one_sub_I
  have hcn := norm_nonneg c
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · subst hs
    rw [p1crsK_zero_sub_one hc0 hc hd]
    refine p1crs_norm_div_lt (x := 1 / 32 * 2 * (9 / 8)) (y := 255 / 256 * (31 / 32))
      ?_ ?_ (by norm_num) (by norm_num)
    · rw [norm_mul, norm_mul]
      have := mul_le_mul (mul_le_mul hc hI (norm_nonneg _) (by norm_num)) hd1 (norm_nonneg _)
        (by norm_num)
      linarith
    · rw [norm_mul, ← norm_neg (c - 1), neg_sub]
      exact mul_le_mul hcd h1c (by norm_num) (norm_nonneg _)
  · subst hs
    rw [p1crsK_one_eq hc0 hc hd]
    refine p1crs_lt_norm_div (x := 255 / 256 * (31 / 32)) (y := 1 / 32 * (9 / 8) * 2)
      ?_ ?_ ?_ (by norm_num) (by norm_num)
    · rw [norm_mul]
      exact mul_le_mul hcd h1c (by norm_num) (norm_nonneg _)
    · rw [norm_mul, norm_mul]
      have := mul_le_mul (mul_le_mul hc hd1 (norm_nonneg _) (by norm_num)) hI (norm_nonneg _)
        (by norm_num)
      linarith
    · exact mul_ne_zero (mul_ne_zero hc0 (p1crs_d_sub_one_ne hd)) p1crs_one_sub_I_ne
  · subst hs
    rw [p1crsK_two_eq hc0 hc hd]
    refine p1crs_norm_div_lt (x := 9 / 8 * 2 * (1 / 32)) (y := 255 / 256 * (31 / 32))
      ?_ ?_ (by norm_num) (by norm_num)
    · rw [norm_mul, norm_mul]
      have := mul_le_mul (mul_le_mul hd1 hI (norm_nonneg _) (by norm_num)) hc (norm_nonneg _)
        (by norm_num)
      linarith
    · rw [norm_mul]
      exact mul_le_mul hcd h1c (by norm_num) (norm_nonneg _)

end Reg

/-- **The gluing constants are tiny**: `|c(a)| ≤ 1/32` for `0 < |a| < 1/2`
(`|c(a)| = e^{-2π(R(a) + 2)}` with `R(a) > 4`). -/
theorem p1crs_norm_c_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : ‖nodeSa_c a‖ ≤ 1 / 32 := by
  rw [nodeSa_norm_c]
  have hR := Neck.four_lt_glLength ha0 ha
  have h1 := Real.add_one_le_exp (2 * Real.pi * (Neck.glLength a + 2))
  have h32 : 32 ≤ Real.exp (2 * Real.pi * (Neck.glLength a + 2)) := by nlinarith [Real.pi_gt_three]
  rw [show -2 * Real.pi * (Neck.glLength a + 2) = -(2 * Real.pi * (Neck.glLength a + 2)) by ring,
    Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-! ### The positions are distinct -/

lemma p1crsPos_two (c : ℂ) : p1crsPos c 2 = 1 := rfl

lemma p1crsPos_three (c : ℂ) : p1crsPos c 3 = 1 / c := rfl

lemma p1crsPos_four (c : ℂ) : p1crsPos c 4 = Complex.I / c := rfl

section Pos

variable {c : ℂ} (hc : P1cdPar c)
include hc

/-- The positions of the three labels are distinct. -/
lemma p1crsPos_lab_ne (s : Fin 3) {l l' : Fin 3} (h : l ≠ l') :
    p1crsPos c (p1crsLab s l) ≠ p1crsPos c (p1crsLab s l') := by
  have hne := (p1crsLab_injective s).ne h
  have e1 := hc.inv_ne1
  have e2 := hc.I_div_neI
  have e3 := hc.inv_ne_I_div
  rcases p1crsLab_mem s l with h1 | h1 | h1 <;> rcases p1crsLab_mem s l' with h2 | h2 | h2 <;>
    rw [h1, h2] at hne ⊢ <;>
    simp only [p1crsPos_two, p1crsPos_three, p1crsPos_four, ne_eq, not_true_eq_false] at hne ⊢ <;>
    first | exact e1 | exact e2 | exact e3 | exact fun h => e1 h.symm | exact fun h => e2 h.symm |
      exact fun h => e3 h.symm

/-- The positions of the labels are nonzero. -/
lemma p1crsPos_lab_ne_zero (s l : Fin 3) : p1crsPos c (p1crsLab s l) ≠ 0 := by
  rcases p1crsLab_mem s l with h1 | h1 | h1 <;> rw [h1]
  · exact one_ne_zero
  · exact hc.inv_ne0
  · exact hc.I_div_ne0

/-- A point with `|d| ≤ 1/8` is none of the positions, for `|c| ≤ 1/32`. -/
lemma p1crsPos_lab_ne_small (hc' : ‖c‖ ≤ 1 / 32) (s l : Fin 3) {d : ℂ} (hd : ‖d‖ ≤ 1 / 8) :
    d ≠ p1crsPos c (p1crsLab s l) := by
  rcases p1crsLab_mem s l with h1 | h1 | h1 <;> rw [h1]
  · exact fun h => by rw [p1crsPos_two] at h; rw [h, norm_one] at hd; norm_num at hd
  · exact fun h => p1crs_d_ne_one_div hc.ne0 hc' hd (sub_eq_zero.2 h)
  · exact fun h => p1crs_d_ne_div hc.ne0 hc' hd (sub_eq_zero.2 h)

end Pos

/-! ## 3. The cross-ratio read in the coordinate `σ = 1/χ` -/

/-- **The point with coordinate `z` in `σ = 1/χ`**: `R(χ⁻¹ z)`, `R = gwIso_R`; `-e₂` for
`z = 0`. -/
def p1crsPt (z : ℂ) : S2 := gwIso_R (nodeU_chart.symm z)

lemma p1crs_R_chi_symm {z : ℂ} (hz : z ≠ 0) :
    gwIso_R (nodeU_chart.symm z) = nodeU_chart.symm z⁻¹ := by
  rw [gwIso_R_apply, nodeSaMfd_inv_eq (p1cd_chi_symm_ne_pt2 hz), one_mul, p1cd_sig_chi_symm hz]

lemma p1crsPt_of_ne {z : ℂ} (hz : z ≠ 0) : p1crsPt z = nodeU_chart.symm z⁻¹ :=
  p1crs_R_chi_symm hz

lemma p1crsPt_zero : p1crsPt 0 = -pt 2 := by
  rw [p1crsPt, nodeSa_chi_symm_zero, gwIso_R_pt2]

/-- `χ⁻¹ w = R(χ⁻¹ w⁻¹)` for `w ≠ 0`. -/
lemma p1crs_chi_symm_eq {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w = p1crsPt w⁻¹ := by
  rw [p1crsPt_of_ne (inv_ne_zero hw), inv_inv]

/-- A point off `±e₂` is `R(χ⁻¹ (χ y)⁻¹)`. -/
lemma p1crs_eq_pt {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    y = p1crsPt (nodeU_chart y)⁻¹ := by
  rw [← p1crs_chi_symm_eq h0, nodeSa_chi_symm_chi hy]

/-- The sphere with no marked point. -/
abbrev p1crsSph0 : NodalSurface 0 := p1nmSph (fun i => i.elim0) (fun i => i.elim0)

/-- A `j`-holomorphic diffeomorphism of `S²` as an automorphism of `p1crsSph0`. -/
def p1crsIso0 (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x)) : p1crsSph0.Iso p1crsSph0 where
  φ := ψ
  holo := hholo
  marked i := i.elim0
  nodes := Set.image_empty _

/-- **A `j`-holomorphic diffeomorphism of `S²` keeps the cross-ratio read in `σ = 1/χ`**: if `ψ`
sends `R χ⁻¹ a, R χ⁻¹ b, R χ⁻¹ c, R χ⁻¹ d` to `R χ⁻¹ a', …` (`a, b, c` distinct, `d ≠ b`), then
`(a, b, c; d) = (a', b', c'; d')`: apply `p1cd_cr_eq_of_holo` to `R ∘ ψ ∘ R`. -/
theorem p1crs_cr_eq_of_holo_R {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    {a b c d a' b' c' d' : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdb : d ≠ b)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') (hdb' : d' ≠ b')
    (ha : ψ (p1crsPt a) = p1crsPt a') (hb : ψ (p1crsPt b) = p1crsPt b')
    (hc : ψ (p1crsPt c) = p1crsPt c') (hd : ψ (p1crsPt d) = p1crsPt d') :
    p1cco_cr a b c d = p1cco_cr a' b' c' d' := by
  let Rn := p1crsIso0 gwIso_R gwIso_R_holo
  let H := Rn.trans ((p1crsIso0 ψ hholo).trans Rn)
  have key : ∀ {z z' : ℂ}, ψ (p1crsPt z) = p1crsPt z' →
      H.φ (nodeU_chart.symm z) = nodeU_chart.symm z' := fun {z z'} h => by
    change gwIso_R (ψ (gwIso_R (nodeU_chart.symm z))) = _
    change gwIso_R (ψ (p1crsPt z)) = _
    rw [h, p1crsPt, gwIso_R_R]
  exact p1cd_cr_eq_of_holo (ψ := H.φ) H.holo hab hac hbc hdb hab' hac' hbc' hdb' (key ha)
    (key hb) (key hc) (key hd)

/-! ## 4. Diffeomorphisms of `S² ⊔ S²` read on the second sphere -/

section Restr

variable (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S22 S22 ∞) {p p' : S2}
  (h : g (Sum.inr p) = Sum.inr p')

/-- A continuous map of `S² ⊔ S²` sending one point of the second sphere into the second sphere
maps the second sphere into itself. -/
lemma p1crs_mapsTo_inr {f : S22 → S22} (hf : Continuous f) {p p' : S2}
    (h : f (Sum.inr p) = Sum.inr p') (x : S2) : ∃ y, f (Sum.inr x) = Sum.inr y := by
  have hc : IsPreconnected (f '' range (Sum.inr : S2 → S22)) :=
    (isConnected_range continuous_inr).isPreconnected.image _ hf.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inr p') ⟨_, ⟨p, rfl⟩, h⟩
  rw [connectedComponent_inr] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy.symm⟩

include h

lemma p1crs_g_inr (x : S2) : g (Sum.inr x) = Sum.inr (nodeU_prR (g (Sum.inr x))) := by
  obtain ⟨y, hy⟩ := p1crs_mapsTo_inr g.continuous h x
  rw [hy]; rfl

lemma p1crs_symm_inr : g.symm (Sum.inr p') = Sum.inr p := by
  rw [← h]; exact g.symm_apply_apply _

/-- **The diffeomorphism `g` of `S² ⊔ S²`, with `g(inr p) = inr p'`, read on the second
sphere.** -/
def p1crsRestrR : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prR (g (Sum.inr x))
  invFun x := nodeU_prR (g.symm (Sum.inr x))
  left_inv x := by
    simp only
    rw [← p1crs_g_inr g h x]
    exact congrArg nodeU_prR (g.symm_apply_apply (Sum.inr x))
  right_inv x := by
    simp only
    rw [← p1crs_g_inr g.symm (p1crs_symm_inr g h) x]
    exact congrArg nodeU_prR (g.apply_symm_apply (Sum.inr x))
  contMDiff_toFun := nodeU_contMDiff_prR.comp (g.contMDiff.comp ContMDiff.inr)
  contMDiff_invFun := nodeU_contMDiff_prR.comp (g.symm.contMDiff.comp ContMDiff.inr)

lemma p1crsRestrR_apply (x : S2) : p1crsRestrR g h x = nodeU_prR (g (Sum.inr x)) := rfl

lemma p1crsRestrR_of {x y : S2} (hxy : g (Sum.inr x) = Sum.inr y) : p1crsRestrR g h x = y := by
  rw [p1crsRestrR_apply, hxy]; rfl

variable (hg : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x).comp (twoSpheres.j.J x) =
  (twoSpheres.j.J (g x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x))
include hg

/-- **The restriction to the second sphere is `j`-holomorphic.** -/
theorem p1crsRestrR_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crsRestrR g h) x).comp (jStdMap x) =
      (jStdMap (p1crsRestrR g h x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crsRestrR g h) x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (g (Sum.inr x)) :=
    (nodeU_contMDiff_prR _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => g (Sum.inr y)) x :=
    ((g.contMDiff.comp ContMDiff.inr) x).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crsRestrR g h) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inr x) := by
    have e : (p1crsRestrR g h : S2 → S2) = nodeU_prR ∘ fun y : S2 => g (Sum.inr y) := rfl
    rw [e]
    erw [mfderiv_comp x hd1 hd2]
    have e2 := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (g : S22 → S22) x
    have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (g (Sum.inr x)) =
        ContinuousLinearMap.id ℝ E2 := by
      rw [p1crs_g_inr g h x]; exact nodeU_mfderiv_prR _
    erw [e3, ContinuousLinearMap.id_comp]
    exact e2.symm
  have h' := hg (Sum.inr x)
  rw [p1crs_g_inr g h x] at h'
  rw [hD]
  exact h'

end Restr

/-- **A diffeomorphism of `S² ⊔ S²` keeping the nodal pair of `twoSpheres` and sending one point
of the second sphere into it maps `inr e₂` to itself.** -/
theorem p1crs_node_inr (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S22 S22 ∞) {p p' : S2}
    (h : g (Sum.inr p) = Sum.inr p') (hn : Sym2.map g '' twoSpheres.nodes = twoSpheres.nodes) :
    g (Sum.inr (pt 2)) = Sum.inr (pt 2) := by
  have hmem : s(g (Sum.inl (pt 2)), g (Sum.inr (pt 2))) ∈ twoSpheres.nodes := by
    rw [← hn]
    exact ⟨_, rfl, rfl⟩
  have hpair : s(g (Sum.inl (pt 2)), g (Sum.inr (pt 2))) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
  rcases Sym2.eq_iff.1 hpair with e | e
  · exact e.2
  · exfalso
    have hr := p1crs_g_inr g h (pt 2)
    exact Sum.inl_ne_inr (e.2.symm.trans hr)

end GWMemoir
