import GWMemoir.P1NN23

/-!
# Two ghost-bubble charts of one stratum: the rest of the new section near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the neck
blocks `(c, β⁺(v⁺ − c))`) and Lemmas 3.14–3.17 (the transitions between charts of the same type),
for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN23` represents the new section `η'` of the transition over `a = 0`, cut off near
the node, `χ η'(inl ·) ⊔ 0`, in the blocks of `p1NAtlas`.  The rest of `η'` is read in the chart
of `S²` at `e₂`:

  `η' = χ η'(inl ·) ⊔ 0 + p1nseZinv θ ζ'`,   `ζ' = (1 − χ) Γ_{· → e₂} η'(inl ·) ⊔ η'(inr ·)`

(`p1nnRest`, **`p1nn_rest_eq`**), so a representative of `ζ'` in the constant atlas of
`twoSpheres` with values in `ℝ²` completes the representative of `η'` (**`p1nn_rep_of_rest`**,
by `p1nseMt`).  On the necks the constant atlas and `p1NAtlas` read the same chart, and:

* **`p1nn_rest_neckConst`**: the constants of `ζ'` are those of `η'`;
* **`p1nn_rest_neckRep_inr`**: at the node of the ghost sphere the neck representatives agree;
* **`p1nn_rest_neckRep_inl`**: at the node of the main sphere, with `χ̃(s, t) = χ(σ(s + 1, t))`,
  the representative of `ζ'` is `(1 − χ̃) r − χ̃ β⁺ c`, `(c, r)` the neck block of `η'`;
* **`p1nn_rest_neck_far`**: hence, if `χ̃ = κ(s)` with `κ = 1` on `s < 3/2`, any `r_f` equal to the
  representative of `η'` almost everywhere on `s ≥ 3/2` (the far neck map,
  `GWMemoir.p1nn_far_rep_tau_small`) gives the representative of `ζ'` as `(1 − κ) r_f − κ β⁺ c`.

A cut-off with all these hypotheses: `p1nnChiN = 1 − cut(H(5/2), H(21/8))`, `H(s)` the height at
polar coordinate `s` (`p1nnHs`); it is `1` at height `< 19/20`, vanishes near `e₂`, is nonzero only
at height `≤ h₁`, and on the neck at `inl e₂` it is `κ(s) = p1nnKapN s`, `1` on `s < 3/2`
(**`p1nn_chiN_spec`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The rest of the section, read in the chart at `e₂` -/

section Rest

/-- **The rest** `(1 − χ) Γ_{· → e₂} η(inl ·) ⊔ η(inr ·)`, an `ℝ²`-valued map on `twoSpheres`. -/
def p1nnRest (χ : S2 → ℝ) (η : Section E2 twoSpheres) : Section E2 twoSpheres :=
  Sum.elim (fun y => (1 - χ y) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (fun y => η (Sum.inr y))

/-- **The decomposition** `η = χ η(inl ·) ⊔ 0 + p1nseZinv θ (p1nnRest χ η)`, for `χ = 1` at
height `< 19/20`. -/
theorem p1nn_rest_eq {χ : S2 → ℝ} (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1)
    (η : Section E2 twoSpheres) :
    η = p1nseF0 (fun y => χ y • η (Sum.inl y)) + p1nseZinv p1nnTh (p1nnRest χ η) := by
  funext w
  rcases w with y | y
  · change η (Sum.inl y) = χ y • η (Sum.inl y) + p1nnTh y • tangentCoordChange 𝓘(ℝ, E2)
      (pt 2 : S2) y y ((1 - χ y) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    by_cases h : p1nsHt y < 19 / 20
    · rw [hχ1 y h, sub_self, zero_smul, map_zero, smul_zero, add_zero, one_smul]
    · have hy : 9 / 10 ≤ p1nsHt y := by linarith [not_lt.1 h]
      have hs : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ns_mem_source_pt2 (by linarith)
      rw [p1nnTh_one y hy, one_smul, map_smul,
        tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hs⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y), ← add_smul, add_sub_cancel, one_smul]
  · change η (Sum.inr y) = 0 + η (Sum.inr y)
    rw [zero_add]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **A representative of the rest completes the representative of `η`**: for `v` representing
`χ η(inl ·) ⊔ 0` in `p1NAtlas` (`GWMemoir.p1nn_main_rep_new`) and `w` representing the rest in the
constant atlas of `twoSpheres` with values in `ℝ²`, `v + Mt(w)` represents `η`. -/
theorem p1nn_rep_of_rest (hs : ∀ j, A.s0 j = 1) {χ : S2 → ℝ}
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) {η : Section E2 twoSpheres}
    {v : (blocks (p1NAtlas A hA) δ h0 hmono) 0} {w : (blocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hv : IsRep (A := p1NAtlas A hA) (p1nseF0 (fun y => χ y • η (Sum.inl y))) v)
    (hw : IsRep (A := p1nsCst E2 A) (p1nnRest χ η) w) :
    IsRep (A := p1NAtlas A hA) η
      (v + p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero 0 w) := by
  have h := hv.add (p1nseMt_isRep hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero hs p1nnTh_one hw)
  convert h using 1
  exact p1nn_rest_eq hχ1 η

/-! ## 2. The neck blocks of the rest -/

/-- **The constants of the rest are those of `η`** (for `χ(e₂) = 0`). -/
theorem p1nn_rest_neckConst {χ : S2 → ℝ} (hχ0 : χ (pt 2) = 0) (η : Section E2 twoSpheres)
    (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    neckConst (p1nsCst E2 A) j k (p1nnRest χ η) = neckConst (p1NAtlas A hA) j k η := by
  change crd k (p1nnRest χ η (A.node j)) = crd k (η (A.node j))
  rcases p1ns_node_cases j with h | h
  · rw [h]
    change crd k ((1 - χ (pt 2)) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
      (pt 2 : S2) (η (Sum.inl (pt 2)))) = _
    rw [hχ0, sub_zero, one_smul, tangentCoordChange_self (mem_extChartAt_source _)]
  · rw [h]; rfl

include hA in
/-- **At the node of the ghost sphere the neck representatives of the rest are those of `η`.** -/
theorem p1nn_rest_neckRep_inr (hs : ∀ j, A.s0 j = 1) (χ : S2 → ℝ) (η : Section E2 twoSpheres)
    {j : Fin A.nn} (hj : A.node j = Sum.inr (pt 2)) (k : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) :
    neckRep (p1nsCst E2 A) j k (p1nnRest χ η) p = neckRep (p1NAtlas A hA) j k η p := by
  rw [p1ns_neckRep_cst]
  change Real.smoothTransition p.1 * (crd k (p1nnRest χ η
      (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) - crd k (p1nnRest χ η (A.node j))) =
    Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) (p1NFold (A.node j))
      (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))
      (η (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) - crd k (η (A.node j)))
  rcases le_or_gt p.1 0 with hp | hp
  · rw [Real.smoothTransition.zero_of_nonpos hp, zero_mul, zero_mul]
  · obtain ⟨w, -, h | h⟩ := p1ns_polar_eq hA hs j hp.le
    · rw [hj] at h; exact absurd h.1 (by simp)
    · rw [h.2, hj]
      change Real.smoothTransition p.1 * (crd k (η (Sum.inr (nodeU_chart.symm w))) -
          crd k (η (Sum.inr (pt 2)))) =
        Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
          (pt 2 : S2) (η (Sum.inr (nodeU_chart.symm w)))) - crd k (η (Sum.inr (pt 2))))
      rw [tangentCoordChange_self (mem_extChartAt_source _)]

include hA in
/-- **At the node of the main sphere**: with `χ̃(p) = χ(σ(p₁ + 1, p₂))`, the neck representative
of the rest is `(1 − χ̃) r − χ̃ β⁺ c`, `r`, `c` the neck representative and constant of `η` (for
`χ(e₂) = 0`). -/
theorem p1nn_rest_neckRep_inl (hs : ∀ j, A.s0 j = 1) {χ : S2 → ℝ} (hχ0 : χ (pt 2) = 0)
    (η : Section E2 twoSpheres) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    neckRep (p1nsCst E2 A) j k (p1nnRest χ η) p =
      (1 - χ (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) *
          neckRep (p1NAtlas A hA) j k η p -
        χ (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) *
          (Real.smoothTransition p.1 * neckConst (p1NAtlas A hA) j k η) := by
  have hc := p1nn_rest_neckConst hA hχ0 η j k
  rw [p1ns_neckRep_cst]
  change Real.smoothTransition p.1 * (crd k (p1nnRest χ η
      (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) - neckConst (p1nsCst E2 A) j k
        (p1nnRest χ η)) = _
  rw [hc]
  change _ = (1 - χ (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) *
      (Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) (p1NFold (A.node j))
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))
        (η (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
          neckConst (p1NAtlas A hA) j k η)) - _
  rcases le_or_gt p.1 0 with hp | hp
  · rw [Real.smoothTransition.zero_of_nonpos hp]; ring
  · obtain ⟨w, -, h | h⟩ := p1ns_polar_eq hA hs j hp.le
    · rw [h.2, hj]
      change Real.smoothTransition p.1 * (crd k ((1 - χ (nodeU_chart.symm w)) •
          tangentCoordChange 𝓘(ℝ, E2) (nodeU_chart.symm w) (pt 2 : S2) (nodeU_chart.symm w)
            (η (Sum.inl (nodeU_chart.symm w)))) - _) =
        (1 - χ (nodeU_chart.symm w)) * (Real.smoothTransition p.1 *
          (crd k (tangentCoordChange 𝓘(ℝ, E2) (nodeU_chart.symm w) (pt 2 : S2)
            (nodeU_chart.symm w) (η (Sum.inl (nodeU_chart.symm w)))) - _)) -
        χ (nodeU_chart.symm w) * (Real.smoothTransition p.1 * _)
      rw [map_smul, smul_eq_mul]
      ring
    · rw [hj] at h; exact absurd h.1 (by simp)

include hA in
/-- **The neck representative of the rest at the node of the main sphere from a far
representative**: if `χ̃ = κ(s)` on `s ≥ 0` with `κ = 1` on `s < 3/2`, and `r_f` agrees almost
everywhere on `s ≥ 3/2` with the neck representative of `η` (as the remainder of the far neck map
does, `GWMemoir.p1nn_far_rep_tau_small`), then the neck representative of the rest is
`(1 − κ) r_f − κ β⁺ c` almost everywhere. -/
theorem p1nn_rest_neck_far (hs : ∀ j, A.s0 j = 1) {χ : S2 → ℝ} (hχ0 : χ (pt 2) = 0)
    (η : Section E2 twoSpheres) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    (k : Fin (Module.finrank ℝ E2)) {κ : ℝ → ℝ}
    (hκ : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      χ (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) = κ p.1)
    (hκ1 : ∀ s, s < 3 / 2 → κ s = 1) {rf : ℝ × ℝ → ℝ}
    (hrf : ∀ᵐ x ∂cyl, 3 / 2 ≤ x.1 → rf x = neckRep (p1NAtlas A hA) j k η x) :
    ∀ᵐ x ∂cyl, neckRep (p1nsCst E2 A) j k (p1nnRest χ η) x =
      (1 - κ x.1) * rf x -
        κ x.1 * (Real.smoothTransition x.1 * neckConst (p1NAtlas A hA) j k η) := by
  filter_upwards [hrf] with x hx
  rcases le_or_gt 0 x.1 with h0 | h0
  · rw [p1nn_rest_neckRep_inl hA hs hχ0 η hj k x, hκ x h0]
    by_cases h32 : 3 / 2 ≤ x.1
    · rw [hx h32]
    · rw [hκ1 _ (not_le.1 h32)]; ring
  · rw [p1ns_neckRep_cst, Real.smoothTransition.zero_of_nonpos h0.le, hκ1 _ (by linarith)]
    ring

end Rest

/-! ## 3. A cut-off for the near and the far part -/

section Cut

/-- **The height at polar coordinate `s`**: `(1 − e^{−4πs})/(1 + e^{−4πs})`. -/
def p1nnHs (s : ℝ) : ℝ :=
  (1 - Real.exp (-2 * Real.pi * s) ^ 2) / (1 + Real.exp (-2 * Real.pi * s) ^ 2)

lemma p1nnHs_eq (s : ℝ) : p1nnHs s = 2 / (1 + Real.exp (-2 * Real.pi * s) ^ 2) - 1 := by
  have hp : 0 < 1 + Real.exp (-2 * Real.pi * s) ^ 2 := by positivity
  rw [p1nnHs]
  field_simp
  ring

/-- `H` is monotone. -/
lemma p1nnHs_mono {a b : ℝ} (hab : a ≤ b) : p1nnHs a ≤ p1nnHs b := by
  rw [p1nnHs_eq, p1nnHs_eq]
  have h1 : Real.exp (-2 * Real.pi * b) ≤ Real.exp (-2 * Real.pi * a) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h2 : Real.exp (-2 * Real.pi * b) ^ 2 ≤ Real.exp (-2 * Real.pi * a) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have hpa : 0 < 1 + Real.exp (-2 * Real.pi * a) ^ 2 := by positivity
  have hpb : 0 < 1 + Real.exp (-2 * Real.pi * b) ^ 2 := by positivity
  have : 2 / (1 + Real.exp (-2 * Real.pi * a) ^ 2) ≤ 2 / (1 + Real.exp (-2 * Real.pi * b) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) hpb (by linarith)
  linarith

/-- `H` is strictly monotone. -/
lemma p1nnHs_strictMono {a b : ℝ} (hab : a < b) : p1nnHs a < p1nnHs b := by
  rw [p1nnHs_eq, p1nnHs_eq]
  have h1 : Real.exp (-2 * Real.pi * b) < Real.exp (-2 * Real.pi * a) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h2 : Real.exp (-2 * Real.pi * b) ^ 2 < Real.exp (-2 * Real.pi * a) ^ 2 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
  have hpb : 0 < 1 + Real.exp (-2 * Real.pi * b) ^ 2 := by positivity
  have : 2 / (1 + Real.exp (-2 * Real.pi * a) ^ 2) < 2 / (1 + Real.exp (-2 * Real.pi * b) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) hpb (by linarith)
  linarith

lemma p1nnHs_lt_one (s : ℝ) : p1nnHs s < 1 := by
  rw [p1nnHs_eq]
  have hp : 0 < Real.exp (-2 * Real.pi * s) ^ 2 := by positivity
  have : 2 / (1 + Real.exp (-2 * Real.pi * s) ^ 2) < 2 :=
    (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  linarith

/-- `h₁ = H(3)`. -/
lemma p1nnH1_eq : p1nnH1 = p1nnHs 3 := by
  have e : Real.exp (-2 * Real.pi * 3) ^ 2 = Real.exp (-12 * Real.pi) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [p1nnHs, e, p1nnH1]

/-- `19/20 ≤ H(5/2)`. -/
lemma p1nn_le_Hs52 : (19 / 20 : ℝ) ≤ p1nnHs (5 / 2) := by
  have h1 : Real.exp (-2 * Real.pi * (5 / 2)) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h2 := p1ns_exp_lt
  have h3 := Real.exp_pos (-2 * Real.pi * (5 / 2))
  have ha : Real.exp (-2 * Real.pi * (5 / 2)) ^ 2 < 1 / 39 := by nlinarith
  have hp : 0 < 1 + Real.exp (-2 * Real.pi * (5 / 2)) ^ 2 := by positivity
  rw [p1nnHs, le_div_iff₀ hp]
  nlinarith

/-- The height of the polar point `σ(s, t) = χ⁻¹(e^{−2π(s + it)})` is `H(s)`. -/
lemma p1nsHt_polar (p : ℝ × ℝ) : p1nsHt (nodeU_chart.symm (expPolar p)) = p1nnHs p.1 := by
  rw [p1nsHt_symm, p1nn_norm_expPolar, p1nnHs]

/-- **The cut-off of the near and the far part**: `1 − cut(H(5/2), H(21/8))`. -/
def p1nnChiN : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' (p1nnHs (5 / 2)) (p1nnHs (21 / 8))

lemma p1nnChiN_lohi : p1nnHs (5 / 2) < p1nnHs (21 / 8) := p1nnHs_strictMono (by norm_num)

/-- `κ(s)`: the cut-off `p1nnChiN` on the neck at `inl e₂`, `s₀ = 1`. -/
def p1nnKapN (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((p1nnHs (s + 1) - p1nnHs (5 / 2)) /
    (p1nnHs (21 / 8) - p1nnHs (5 / 2)))

lemma p1nnKapN_one {s : ℝ} (hs : s < 3 / 2) : p1nnKapN s = 1 := by
  have h : p1nnHs (s + 1) ≤ p1nnHs (5 / 2) := p1nnHs_mono (by linarith)
  rw [p1nnKapN, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [p1nnChiN_lohi])), sub_zero]

/-- **The cut-off `p1nnChiN` satisfies the hypotheses** of `GWMemoir.p1nn_main_moved`
(`1` at height `< 19/20`, `0` near `e₂`), of `GWMemoir.p1nn_main_eq_new` for `μ = id` (nonzero
only at height `≤ h₁`), and of `p1nn_rest_neck_far` (`0` at `e₂`, `κ = p1nnKapN` on the neck at
`inl e₂`). -/
theorem p1nn_chiN_spec {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (hs : ∀ j, A.s0 j = 1) :
    (∀ᶠ y in 𝓝 (pt 2), p1nnChiN y = 0) ∧ (∀ y, p1nsHt y < 19 / 20 → p1nnChiN y = 1) ∧
      (∀ y, p1nnChiN y ≠ 0 → p1nsHt y ≤ p1nnH1) ∧ p1nnChiN (pt 2) = 0 ∧
      ∀ j, A.node j = Sum.inl (pt 2) → ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        p1nnChiN (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) = p1nnKapN p.1 := by
  have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hlt : p1nnHs (21 / 8) < 1 := p1nnHs_lt_one _
  have hnear : ∀ᶠ y in 𝓝 (pt 2), p1nnChiN y = 0 := by
    have hm : ∀ᶠ y in 𝓝 (pt 2), p1nnHs (21 / 8) < p1nsHt y :=
      hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; exact hlt))
    filter_upwards [hm] with y hy
    change 1 - p1nsCut _ _ y = 0
    rw [p1nsCut_eq_one p1nnChiN_lohi hy.le, sub_self]
  refine ⟨hnear, fun y hy => ?_, fun y hy => ?_, hnear.self_of_nhds, fun j hj p hp => ?_⟩
  · change 1 - p1nsCut _ _ y = 1
    rw [p1nsCut_eq_zero p1nnChiN_lohi (by linarith [p1nn_le_Hs52]), sub_zero]
  · by_contra h
    apply hy
    have h3 : p1nnHs (21 / 8) ≤ p1nnH1 := by rw [p1nnH1_eq]; exact p1nnHs_mono (by norm_num)
    change 1 - p1nsCut _ _ y = 0
    rw [p1nsCut_eq_one p1nnChiN_lohi (by linarith [not_le.1 h]), sub_self]
  · have hhol : A.hol j = holChartInl := by rw [hA j, hj]; rfl
    rw [hhol, hs j, p1nn_polar_inl]
    change 1 - Real.smoothTransition ((p1nsHt (nodeU_chart.symm (expPolar (p.1 + 1, p.2))) -
      p1nnHs (5 / 2)) / (p1nnHs (21 / 8) - p1nnHs (5 / 2))) = _
    rw [p1nsHt_polar]
    rfl

end Cut

end GWMemoir
