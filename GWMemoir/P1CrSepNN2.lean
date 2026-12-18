import GWMemoir.P1CrSepNN

/-!
# Two ghost-bubble charts of different strata at two centres have no isomorphic objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Proposition 3.12
(p. 69) and Theorem 3.13 (p. 70: the transition sets), for the ghost-bubble charts `N_s`
(`p1npUnif … s`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  `GWMemoir.P1CrSepNN` treats two charts `N_s`,
`N_{s'}`, `s ≠ s'`, at one centre.  Here the centres `c` of `N_s` and `c'` of `N_{s'}` may differ.
The cases with a nodal domain are those of `p1crs_N_N_obj` (the components of the labels).  For
two glued surfaces `S_a`, `S_{a'}`:

* the stabilization point `σ = -e₂` of `N_s` has the value `c₁ = M_c(e₁)`
  (`p1np_mapSa_sigma`), so an isomorphism maps it to a point `Q` of `S_{a'}` where the map of
  `N_{s'}` takes the value `c₁`;
* under `P1crsFarV c₁ c'` (every `q` with `M_{c'}(q) = c₁` has `q ≠ -e₂` and `‖χ(q)‖ ≥ 3/4`), the
  glued map takes the value `c₁` only off the neck: `Q = Ψ_{a'}(z)` with `z = -e₂` or
  `‖χ(z)‖ ≥ 1/4` (**`p1crs_glN_loc`**, **`p1crs_mapSaN_loc`**).  On the neck the glued map is
  `φ⁻¹(b φ + G)` with `‖b φ + G‖ < 3/2`; no section bound beyond the reading `‖ζ‖ < 1` at the node
  is used;
* in the coordinate `u = 1/z` of the sphere before the normalization `Ψ_a = M_{c(a)}`
  (`p1crsUIso`), the marked points `e₀, σ, e₂, χ⁻¹(κ)` of `S_a` sit at `1, -i, 1/c, i/c`
  (`p1crsUPos`, `c = c(a)`, `|c| ≤ 1/1000`) and `Q` at `u` with `‖u‖ ≤ 4`.  The cross-ratio of
  the three labels and a point `‖u‖ ≤ 4` lies in the region of the main label
  (**`p1crsKU_reg`**); for `σ` on `S_a` it is the region of `p1NMain s`, for `Q` on `S_{a'}` that
  of `p1NMain s'`, and these are disjoint (**`p1crs_coreNN2`**).

The condition `P1crsFarV c₁ c'` is the one of `GWMemoir.P1CrSepN` (there for a corner chart); it
holds for `c' = c` and, more generally, whenever `c'₁ = c₁` (`p1crs_farV_of_eq`).

## Main results

* `p1crs_exp_ten_pi`, `p1crs_norm_c_mul`, `p1crs_norm_c_milli`: `|c(a)| e^{2π} ≤ 1/1000`;
* **`p1crs_glN_loc`**, **`p1crs_mapSaN_loc`**, `p1crs_pt_of_loc`: the localization;
* `p1crsUPos`, `p1crsUIso`, `p1crsUIso_symm`, `p1crsUPos_marked`, `p1crsKU`, **`p1crsKU_reg`**;
* **`p1crs_coreNN2`**: the cross-ratio argument on two glued surfaces;
* **`p1crs_N_N2_obj`**, **`p1crs_N_N2_isEmpty`**, **`p1crs_N_N2_localTrans`**: `s ≠ s'`, centres
  `c, c'` with `P1crsFarV c₁ c'`, any radii and cut-offs;
* `p1crs_farV_of_eq`; **`p1crs_N_N2_witness`**: the atlas of `p1np_exists_rad` with the centres
  `p1Std = (e₀, e₁, e₂)` and `p1crsStd2 = (e₀, e₁, -e₂)`, which differ and share `c₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The gluing constants -/

/-- `e^{10π} ≥ 1000`. -/
lemma p1crs_exp_ten_pi : (1000 : ℝ) ≤ Real.exp (10 * Real.pi) := by
  have h10 : (11 : ℝ) ≤ Real.exp 10 := by
    have := Real.add_one_le_exp (10 : ℝ); linarith
  have h30 : Real.exp 30 = Real.exp 10 * Real.exp 10 * Real.exp 10 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1331 : (1331 : ℝ) ≤ Real.exp 30 := by
    rw [h30]
    have h0 : (0 : ℝ) ≤ 11 := by norm_num
    calc (1331 : ℝ) = 11 * 11 * 11 := by norm_num
      _ ≤ _ := by gcongr
  have hle : Real.exp 30 ≤ Real.exp (10 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  linarith

/-- **`|c(a)| e^{2π} ≤ 1/1000`** for `0 < |a| < 1/2` (`|c(a)| = e^{-2π(R + 2)}`, `R > 4`). -/
theorem p1crs_norm_c_mul {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ‖nodeSa_c a‖ * Real.exp (2 * Real.pi) ≤ 1 / 1000 := by
  rw [nodeSa_norm_c, ← Real.exp_add]
  have hR := Neck.four_lt_glLength ha0 ha
  have hle : -2 * Real.pi * (glLength a + 2) + 2 * Real.pi ≤ -(10 * Real.pi) := by
    nlinarith [Real.pi_pos]
  calc Real.exp (-2 * Real.pi * (glLength a + 2) + 2 * Real.pi)
      ≤ Real.exp (-(10 * Real.pi)) := Real.exp_le_exp.2 hle
    _ = (Real.exp (10 * Real.pi))⁻¹ := Real.exp_neg _
    _ ≤ 1 / 1000 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) p1crs_exp_ten_pi

/-- `|c(a)| ≤ 1/1000` for `0 < |a| < 1/2`. -/
theorem p1crs_norm_c_milli {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ‖nodeSa_c a‖ ≤ 1 / 1000 := by
  have h := p1crs_norm_c_mul ha0 ha
  have h1 : 1 ≤ Real.exp (2 * Real.pi) := Real.one_le_exp (by positivity)
  nlinarith [norm_nonneg (nodeSa_c a)]

/-! ## 2. Where the glued map of a ghost-bubble chart takes a value far from the node -/

section Loc

variable {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ} {β : ℝ → ℝ}

/-- **Localization on the glued map**: a value `q ≠ -e₂` with `‖χ(q)‖ ≥ 3/4` is taken by
`⊕_a exp_{u₀}(η)` only at `z = -e₂` or at `‖χ(z)‖ ≥ 1/4`.  For `‖φ(z)‖ < 1/2` the glued map is
`φ⁻¹(b φ(z) + G(z))` (`p1NGl_eq_neck`) with `‖b φ(z) + G(z)‖ < 1/2 + 1`, and a point `φ⁻¹(w)` with
`‖w‖ < 3/2` has `‖χ‖ < 3/4` (`p1crs_symm_ne`). -/
theorem p1crs_glN_loc (hN : P1NGluNeck 1 d η ζ) (hβ : IsCutoff β) (a : ℂ) {q : S2}
    (hq : q ≠ -pt 2) (hq34 : 3 / 4 ≤ ‖nodeU_chart q‖) {z : S2}
    (hz : p1NGl β a (p1NPre p1NLoc η) z = q) :
    z = -pt 2 ∨ (z ≠ -pt 2 ∧ 1 / 4 ≤ ‖nodeU_chart z‖) := by
  by_cases hzm : z = -pt 2
  · exact Or.inl hzm
  refine Or.inr ⟨hzm, ?_⟩
  by_contra hlt
  push Not at hlt
  have hφ : ‖φp z‖ < 1 / 2 := by rw [p1ng_norm_phi hzm]; linarith
  rw [p1NGl_eq_neck p1NLoc_affine hN β a hzm (hφ.trans (by norm_num))] at hz
  refine p1crs_symm_ne hq hq34 ?_ hz
  obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart z)
  have h3 : ‖nodeSec_b β (glLength a) (nodeU_chart z) • φp z‖ ≤ ‖φp z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
    exact mul_le_of_le_one_left (norm_nonneg _) hb1
  have h4 := p1np_norm_G_lt hβ hN.small a z
  calc _ ≤ ‖nodeSec_b β (glLength a) (nodeU_chart z) • φp z‖ + ‖nodeSec_G β a ζ z‖ :=
        norm_add_le _ _
    _ < 3 / 2 := by linarith

/-- **Localization on the map of the object over `a ≠ 0`**: under `P1crsFarV v κ'`, the map
`M_{κ'} ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` takes the value `v` only at points `Ψ_a(z)` with `z = -e₂` or
`‖χ(z)‖ ≥ 1/4`. -/
theorem p1crs_mapSaN_loc (hN : P1NGluNeck 1 d η ζ) (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {v : S2} {κ' : p1Conf3} (hF : P1crsFarV v κ') {y : S2}
    (hy : p1NMapSa p1NLoc κ' β a η y = v) :
    ∃ z : S2, y = nodeSa_mob (nodeSa_c a) z ∧
      (z = -pt 2 ∨ (z ≠ -pt 2 ∧ 1 / 4 ≤ ‖nodeU_chart z‖)) := by
  obtain ⟨h1, h2⟩ := hF (p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) y)) hy
  exact ⟨nodeSa_mobInv (nodeSa_c a) y,
    (nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y).symm,
    p1crs_glN_loc hN hβ a h1 h2 rfl⟩

end Loc

/-- A point `z = -e₂` or with `‖χ(z)‖ ≥ 1/4` is `p1crsPt u` with `‖u‖ ≤ 4`. -/
lemma p1crs_pt_of_loc {z : S2} (hz : z = -pt 2 ∨ (z ≠ -pt 2 ∧ 1 / 4 ≤ ‖nodeU_chart z‖)) :
    ∃ u : ℂ, ‖u‖ ≤ 4 ∧ z = p1crsPt u := by
  rcases hz with hz | ⟨hz, h4⟩
  · exact ⟨0, by rw [norm_zero]; norm_num, by rw [hz, p1crsPt_zero]⟩
  · have h0 : nodeU_chart z ≠ 0 := fun h => by rw [h, norm_zero] at h4; linarith
    refine ⟨(nodeU_chart z)⁻¹, ?_, p1crs_eq_pt hz h0⟩
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith

/-- **`P1crsFarV c₁ c'` for centres with the same second point** `c'₁ = c₁`: then
`M_{c'}(q) = c₁` forces `q = e₁` (`‖χ(e₁)‖ = 1`). -/
theorem p1crs_farV_of_eq {c c' : p1Conf3} (h : p1Pt c' 1 = p1Pt c 1) :
    P1crsFarV (p1Pt c 1) c' := by
  rw [← h, ← p1Mob_eval]
  exact p1crs_farV_self c' (Or.inr rfl)

/-! ## 3. The coordinate `u = 1/z` on the sphere model of `S_a` -/

section U

variable {c : ℂ}

/-- **The positions of the marked points `e₀, σ, e₂, χ⁻¹(κ)` of `S_a` in the coordinate `u`**:
`1, -i, 1/c, i/c` (before the normalization `M_c` they are `z = 1, i, c, -ic`, and `u = 1/z`). -/
def p1crsUPos (c : ℂ) : Fin 4 → ℂ := ![1, -Complex.I, 1 / c, Complex.I / c]

/-- `M_c` as an automorphism of the sphere. -/
def p1crsMIso (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) : p1crsSph0.Iso p1crsSph0 :=
  p1crsIso0 (nodeSaMfd_mobC hc1 hcI) (nodeSaMfd_mobC_holo hc1 hcI)

/-- **The coordinate `u`**: `R ∘ M_c⁻¹`, so that the point of coordinate `u` is `M_c(R χ⁻¹ u)`. -/
def p1crsUIso (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) : p1crsSph0.Iso p1crsSph0 :=
  (p1crsMIso hc1 hcI).symm.trans p1crsRIso

lemma p1crsUIso_symm (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (u : ℂ) :
    (p1crsUIso hc1 hcI).φ.symm (nodeU_chart.symm u) = nodeSa_mob c (p1crsPt u) := by
  have hy : (p1crsUIso hc1 hcI).φ (nodeSa_mob c (p1crsPt u)) = nodeU_chart.symm u := by
    change gwIso_R ((nodeSaMfd_mobC hc1 hcI).symm (nodeSa_mob c (p1crsPt u))) = _
    rw [← nodeSaMfd_mobC_apply hc1 hcI, Diffeomorph.symm_apply_apply, p1crsPt, gwIso_R_R]
  rw [← hy]
  exact (p1crsUIso hc1 hcI).φ.symm_apply_apply _

lemma p1crs_inv_I_div {c : ℂ} (hc0 : c ≠ 0) : (Complex.I / c)⁻¹ = -Complex.I * c := by
  rw [inv_div]
  field_simp
  linear_combination Complex.I_sq

/-- **The marked points of `S_a` in the coordinate `u`.** -/
theorem p1crsUPos_marked {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (i : Fin 4) :
    nodeSa_mob (nodeSa_c a) (p1crsPt (p1crsUPos (nodeSa_c a) i)) = nodeSa_marked a i := by
  have hc0 := nodeSa_c_ne_zero a
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hcm := nodeSa_c_ne_neg_one ha0 ha
  fin_cases i
  · change nodeSa_mob (nodeSa_c a) (p1crsPt 1) = pt 0
    rw [p1crsPt_of_ne one_ne_zero, inv_one, nodeSa_chi_symm_one]
    exact nodeSa_Psi_marked ha0 ha 0
  · change nodeSa_mob (nodeSa_c a) (p1crsPt (-Complex.I)) = -pt 2
    have e : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    rw [p1crsPt_of_ne (neg_ne_zero.2 Complex.I_ne_zero), e, nodeSa_chi_symm_I]
    exact nodeSa_mob_pt1
  · change nodeSa_mob (nodeSa_c a) (p1crsPt (1 / nodeSa_c a)) = pt 2
    rw [p1crsPt_of_ne (one_div_ne_zero hc0), one_div, inv_inv, p1td_mob_chi hcI,
      nodeSa_M_self hc1, nodeSa_chi_symm_zero]
  · change nodeSa_mob (nodeSa_c a) (p1crsPt (Complex.I / nodeSa_c a)) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))
    have hne : -Complex.I * nodeSa_c a ≠ Complex.I := fun h => hcm (by
      linear_combination Complex.I * h + (nodeSa_c a + 1) * Complex.I_sq)
    rw [p1crsPt_of_ne (div_ne_zero Complex.I_ne_zero hc0), p1crs_inv_I_div hc0,
      p1td_mob_chi hne, nodeSa_M_neg_I_mul hc1 hcm]

/-- The positions are distinct. -/
theorem p1crsUPos_injective {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Injective (p1crsUPos (nodeSa_c a)) := fun i j h =>
  nodeSa_marked_injective ha0 ha (by
    rw [← p1crsUPos_marked ha0 ha i, ← p1crsUPos_marked ha0 ha j, h])

/-- The labels never sit at `σ` (index `1`). -/
lemma p1crs_lab_ne_one (s l : Fin 3) : p1NLab s l ≠ 1 := by
  revert s l; decide

/-! ### The cross-ratio of the labels and a point `‖u‖ ≤ 4` -/

/-- **The cross-ratio of the three labels and a point `d`**, read in `u`. -/
def p1crsKU (s : Fin 3) (c d : ℂ) : ℂ :=
  p1cco_cr (p1crsUPos c (p1NLab s 0)) (p1crsUPos c (p1NLab s 1)) (p1crsUPos c (p1NLab s 2)) d

lemma p1crsKU_zero (c d : ℂ) : p1crsKU 0 c d = p1cco_cr (1 / c) (Complex.I / c) 1 d := rfl

lemma p1crsKU_one (c d : ℂ) : p1crsKU 1 c d = p1cco_cr (1 / c) 1 (Complex.I / c) d := rfl

lemma p1crsKU_two (c d : ℂ) : p1crsKU 2 c d = p1cco_cr 1 (1 / c) (Complex.I / c) d := rfl

section KU

variable {c d : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ ≤ 1 / 1000) (hd : ‖d‖ ≤ 4)

include hc hd in
lemma p1crs_norm_cd4 : ‖c * d‖ ≤ 1 / 250 := by
  rw [norm_mul]
  nlinarith [norm_nonneg c, norm_nonneg d]

include hc hd in
lemma p1crs_cd_sub_I' : 1 / 2 ≤ ‖c * d - Complex.I‖ := by
  have h := norm_sub_norm_le Complex.I (c * d)
  rw [Complex.norm_I, norm_sub_rev] at h
  linarith [p1crs_norm_cd4 hc hd]

include hc hd in
lemma p1crs_cd_sub_one' : 1 / 2 ≤ ‖c * d - 1‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (c * d)
  rw [norm_one, norm_sub_rev] at h
  linarith [p1crs_norm_cd4 hc hd]

include hc in
lemma p1crs_one_sub_c' : 1 / 2 ≤ ‖1 - c‖ := by
  have h := norm_sub_norm_le (1 : ℂ) c
  rw [norm_one] at h
  linarith

include hc in
lemma p1crs_c_sub_I' : 1 / 2 ≤ ‖c - Complex.I‖ := by
  have h := norm_sub_norm_le Complex.I c
  rw [Complex.norm_I, norm_sub_rev] at h
  linarith

include hd in
lemma p1crs_d_sub_one' : ‖d - 1‖ ≤ 5 := by
  have h := norm_sub_le d 1
  rw [norm_one] at h
  linarith

include hc hd in
/-- The numerator bound `|c| |d - 1| |1 - i| ≤ 1/100`. -/
lemma p1crs_num_le : ‖c * (1 - d) * (1 - Complex.I)‖ ≤ 1 / 100 := by
  rw [norm_mul, norm_mul, norm_sub_rev 1 d]
  have h1 := p1crs_d_sub_one' hd
  have h2 := p1crs_norm_one_sub_I
  have hc' := norm_nonneg c
  have := mul_le_mul hc h1 (norm_nonneg _) (by norm_num)
  have := mul_le_mul this h2 (norm_nonneg _) (by norm_num)
  linarith

lemma p1crs_ne_of_half {x : ℂ} (h : 1 / 2 ≤ ‖x‖) : x ≠ 0 := fun e => by
  rw [e, norm_zero] at h; norm_num at h

include hc0 hc hd in
/-- **The cross-ratio lies in the region of the main label**, for `0 < |c| ≤ 1/1000`,
`‖d‖ ≤ 4` and `d` not at the second label: `K = (d - 1)(1 - i)c/((cd - i)(1 - c))`
(`s = 0`, main label `2`), its inverse (`s = 1`, main label `1`), and
`K - 1 = c(1 - d)(1 - i)/((cd - 1)(c - i))` (`s = 2`, main label `0`). -/
theorem p1crsKU_reg (s : Fin 3) (hdb : d ≠ p1crsUPos c (p1NLab s 1)) :
    p1crsReg (p1NMain s) (p1crsKU s c d) := by
  have hcdI := p1crs_cd_sub_I' hc hd
  have hcd1 := p1crs_cd_sub_one' hc hd
  have h1c := p1crs_one_sub_c' hc
  have hcI := p1crs_c_sub_I' hc
  have hnum := p1crs_num_le hc hd
  have n1 := p1crs_ne_of_half hcdI
  have n2 := p1crs_ne_of_half hcd1
  have n3 := p1crs_ne_of_half h1c
  have n4 := p1crs_ne_of_half hcI
  have hden : 1 / 4 ≤ ‖(c * d - Complex.I) * (1 - c)‖ := by
    rw [norm_mul]; nlinarith
  have hden2 : 1 / 4 ≤ ‖(c * d - 1) * (c - Complex.I)‖ := by
    rw [norm_mul]; nlinarith
  have hnum' : ‖(d - 1) * (1 - Complex.I) * c‖ ≤ 1 / 100 := by
    have e : (d - 1) * (1 - Complex.I) * c = -(c * (1 - d) * (1 - Complex.I)) := by ring
    rw [e, norm_neg]; exact hnum
  fin_cases s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    have e : p1crsKU 0 c d = (d - 1) * (1 - Complex.I) * c / ((c * d - Complex.I) * (1 - c)) := by
      rw [p1crsKU_zero, p1cco_cr]
      have e2 : d - Complex.I / c = (c * d - Complex.I) / c := by field_simp
      have e3 : 1 / c - 1 = (1 - c) / c := by field_simp
      have e1 : 1 / c - Complex.I / c = (1 - Complex.I) / c := by ring
      rw [e1, e2, e3]
      field_simp
    change ‖p1crsKU 0 c d‖ < 1 / 4
    rw [e]
    exact p1crs_norm_div_lt (x := 1 / 100) (y := 1 / 4) hnum' hden (by norm_num) (by norm_num)
  · have hd1 : d ≠ 1 := hdb
    have hd1' : d - 1 ≠ 0 := sub_ne_zero.2 hd1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
    have e : p1crsKU 1 c d = (c * d - Complex.I) * (1 - c) / ((d - 1) * (1 - Complex.I) * c) := by
      rw [p1crsKU_one, p1cco_cr]
      have e2 : d - Complex.I / c = (c * d - Complex.I) / c := by field_simp
      have e3 : 1 / c - 1 = (1 - c) / c := by field_simp
      have e1 : 1 / c - Complex.I / c = (1 - Complex.I) / c := by ring
      rw [e1, e2, e3]
      field_simp
    change 4 < ‖p1crsKU 1 c d‖
    rw [e]
    refine p1crs_lt_norm_div (x := 1 / 4) (y := 1 / 100) hden hnum'
      (mul_ne_zero (mul_ne_zero hd1' p1crs_one_sub_I_ne) hc0) (by norm_num) (by norm_num)
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    have e : p1crsKU 2 c d - 1 =
        c * (1 - d) * (1 - Complex.I) / ((c * d - 1) * (c - Complex.I)) := by
      rw [p1crsKU_two, p1cco_cr]
      have e2 : d - Complex.I / c = (c * d - Complex.I) / c := by field_simp
      have e3 : d - 1 / c = (c * d - 1) / c := by field_simp
      have e4 : 1 - Complex.I / c = (c - Complex.I) / c := by field_simp
      have e5 : 1 - 1 / c = (c - 1) / c := by field_simp
      rw [e2, e3, e4, e5]
      field_simp
      ring
    change ‖p1crsKU 2 c d - 1‖ < 1 / 4
    rw [e]
    exact p1crs_norm_div_lt (x := 1 / 100) (y := 1 / 4) hnum hden2 (by norm_num) (by norm_num)

end KU

end U

/-! ## 4. Two glued surfaces -/

/-- **The cross-ratio argument on the glued surfaces of `N_s` and `N_{s'}`**, for
`p1NMain s ≠ p1NMain s'`: if an isomorphism maps `σ = -e₂` of `S_a` to `Ψ_{a'}(p1crsPt u)`,
`‖u‖ ≤ 4`, the cross-ratio of the three labels and `σ` (in the region of `p1NMain s`) equals the
cross-ratio of the three labels and that point (in the region of `p1NMain s'`). -/
theorem p1crs_coreNN2 {s s' : Fin 3} (hm : p1NMain s ≠ p1NMain s') {a a' : ℂ} {ha0 : a ≠ 0}
    {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
    (f : (p1NDomSa s a ha0 ha).Iso (p1NDomSa s' a' ha0' ha')) {u : ℂ} (hu : ‖u‖ ≤ 4)
    (hQ : (f.φ (-pt 2) : S2) = nodeSa_mob (nodeSa_c a') (p1crsPt u)) : False := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hc1' := nodeSa_c_ne_one ha0' ha'
  have hcI' := nodeSa_c_ne_I ha0' ha'
  set T₁ := p1crsUIso hc1 hcI with hT₁
  set T₂ := p1crsUIso hc1' hcI' with hT₂
  have hinj := p1crsUPos_injective ha0 ha
  have hinj' := p1crsUPos_injective ha0' ha'
  have hlab : ∀ (s : Fin 3) {l l' : Fin 3}, l ≠ l' → p1NLab s l ≠ p1NLab s l' :=
    fun s l l' h e => h ((p1NLab s).injective e)
  have hm' : ∀ l : Fin 3,
      f.φ (T₁.φ.symm (nodeU_chart.symm (p1crsUPos (nodeSa_c a) (p1NLab s l)))) =
        T₂.φ.symm (nodeU_chart.symm (p1crsUPos (nodeSa_c a') (p1NLab s' l))) := fun l => by
    rw [hT₁, hT₂, p1crsUIso_symm, p1crsUIso_symm, p1crsUPos_marked ha0 ha,
      p1crsUPos_marked ha0' ha']
    exact f.marked l
  have hσ : f.φ (T₁.φ.symm (nodeU_chart.symm (p1crsUPos (nodeSa_c a) 1))) =
      T₂.φ.symm (nodeU_chart.symm u) := by
    rw [hT₁, hT₂, p1crsUIso_symm, p1crsUIso_symm, p1crsUPos_marked ha0 ha, ← hQ]
    rfl
  have hdb : p1crsUPos (nodeSa_c a) 1 ≠ p1crsUPos (nodeSa_c a) (p1NLab s 1) := fun e =>
    p1crs_lab_ne_one s 1 (hinj e).symm
  have hdb' : u ≠ p1crsUPos (nodeSa_c a') (p1NLab s' 1) := fun e => by
    have h2 : (f.φ (-pt 2) : S2) = f.φ (nodeSa_marked a (p1NLab s 1)) := by
      rw [hQ, e, p1crsUPos_marked ha0' ha']
      exact (f.marked 1).symm
    have h3 := f.φ.injective h2
    have h4 : nodeSa_marked a 1 = nodeSa_marked a (p1NLab s 1) := h3
    exact p1crs_lab_ne_one s 1 (nodeSa_marked_injective ha0 ha h4).symm
  have hX := p1crs_cr_eq_conj T₁ T₂ (ψ := f.φ) f.holo
    (fun e => hlab s (by decide : (0 : Fin 3) ≠ 1) (hinj e))
    (fun e => hlab s (by decide : (0 : Fin 3) ≠ 2) (hinj e))
    (fun e => hlab s (by decide : (1 : Fin 3) ≠ 2) (hinj e)) hdb
    (fun e => hlab s' (by decide : (0 : Fin 3) ≠ 1) (hinj' e))
    (fun e => hlab s' (by decide : (0 : Fin 3) ≠ 2) (hinj' e))
    (fun e => hlab s' (by decide : (1 : Fin 3) ≠ 2) (hinj' e)) hdb'
    (hm' 0) (hm' 1) (hm' 2) hσ
  change p1crsKU s (nodeSa_c a) (p1crsUPos (nodeSa_c a) 1) = p1crsKU s' (nodeSa_c a') u at hX
  have hσn : ‖p1crsUPos (nodeSa_c a) 1‖ ≤ 4 := by
    change ‖-Complex.I‖ ≤ 4
    rw [norm_neg, Complex.norm_I]; norm_num
  have r1 := p1crsKU_reg (nodeSa_c_ne_zero a) (p1crs_norm_c_milli ha0 ha) hσn s hdb
  have r2 := p1crsKU_reg (nodeSa_c_ne_zero a') (p1crs_norm_c_milli ha0' ha') hu s' hdb'
  rw [hX] at r1
  exact p1crsReg_disjoint hm r1 r2

/-! ## 5. The objects -/

section NN2

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β β' : ℝ → ℝ} (hβ : IsCutoff β)
  (hβ' : IsCutoff β') {c c' : p1Conf3} {r r' : ℝ}
  (h : P1NFRad hA δ h0 hmono hD c r) (h' : P1NFRad hA δ h0 hmono hD c' r')
  (hF : P1crsFarV (p1Pt c 1) c')

include hF

/-- **No object of `N_s` at the centre `c` is isomorphic to an object of `N_{s'}` at the centre
`c'`**, `s ≠ s'`, under `P1crsFarV c₁ c'` (any radii and cut-offs). -/
theorem p1crs_N_N2_obj {s s' : Fin 3} (hss : s ≠ s')
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ' r')
    (f : (p1nfObj s h x).Iso (p1nfObj s' h' x')) : False := by
  have hm := p1es_main_ne hss
  by_cases ha : x.1.1 = 0
  · have eN := (p1nfObj_zero_dom_u s h x ha).1
    by_cases ha' : x'.1.1 = 0
    · have eN' := (p1nfObj_zero_dom_u s' h' x' ha').1
      have key : ∀ X Y : NodalSurface 3, X = p1NDom0 s → Y = p1NDom0 s' → X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        obtain ⟨v, hvm, hvm'⟩ := p1es_exists_third hm
        exact p1crs_N0_not_same s' hvm'
          (P1crsSame.iso g (p1crs_N0_same s (Ne.symm hm) hvm))
      exact key _ _ eN eN' f.φ
    · have ha'' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ').1 x'.2).1
      have eN' := (p1nfObj_ne_dom_u s' h' x' ha').1
      have key : ∀ X Y : NodalSurface 3, X = p1NDom0 s → Y = p1NDomSa s' x'.1.1 ha' ha'' →
          X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_N0_not_same s (Ne.symm hm)
          (P1crsSame.iso g.symm (p1crs_NSa_same s' _ ha' ha'' _ _))
      exact key _ _ eN eN' f.φ
  · have ha2 := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
    have eN := (p1nfObj_ne_dom_u s h x ha).1
    by_cases ha' : x'.1.1 = 0
    · have eN' := (p1nfObj_zero_dom_u s' h' x' ha').1
      have key : ∀ X Y : NodalSurface 3, X = p1NDomSa s x.1.1 ha ha2 → Y = p1NDom0 s' →
          X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_N0_not_same s' hm (P1crsSame.iso g (p1crs_NSa_same s _ ha ha2 _ _))
      exact key _ _ eN eN' f.φ
    · have ha'' := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ').1 x'.2).1
      have hw : p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (-pt 2) = p1Pt c 1 :=
        (p1np_mapSa_sigma p1NLoc hβ c ha ha2 _).trans
          (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1
      obtain ⟨ζ, hN⟩ := (h'.glu x'.1.2 (p1np_norm_lt x')).neck
      revert f
      rw [p1nfObj_of_ne s h x ha, p1nfObj_of_ne s' h' x' ha']
      intro f
      have hcomm := f.comm (-pt 2)
      obtain ⟨z, hz, hzl⟩ := p1crs_mapSaN_loc hN hβ' ha' ha'' hF (hcomm.trans hw)
      obtain ⟨u, hu, rfl⟩ := p1crs_pt_of_loc hzl
      exact p1crs_coreNN2 hm (ha0 := ha) (ha := ha2) (ha0' := ha') (ha' := ha'') f.φ hu hz

variable (h1 : ∀ j, A.s0 j = 1) (hS : P1NPSig hA δ h0 hmono hD r)
  (hS' : P1NPSig hA δ h0 hmono hD r')

/-- **`N_s ∩ N_{s'} = ∅`**, `s ≠ s'`, for the charts at two centres `c, c'` with
`P1crsFarV c₁ c'`, on the uniformizers. -/
theorem p1crs_N_N2_isEmpty {s s' : Fin 3} (hss : s ≠ s')
    (z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1).obj z').1) :=
  ⟨fun f => p1crs_N_N2_obj hA δ h0 hmono hD hG hσ hδ0 hβ hβ' h h' hF hss z.down z'.down f⟩

/-- **The local transition property for `(N_s, N_{s'})` and `(N_{s'}, N_s)`**, `s ≠ s'`, at two
centres with `P1crsFarV c₁ c'`, on every family `t4gCat Ob haut` containing the objects of both
charts. -/
theorem p1crs_N_N2_localTrans {s s' : Fin 3} (hss : s ≠ s') {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1)) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ' s' h' hS' h1))
        (t4gLiftU hin (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1crs_N_N2_isEmpty hA δ h0 hmono hD hG hσ hδ0 hβ hβ' h h' hF h1 hS hS' hss z z'

end NN2

/-! ## 6. Witness -/

/-- **A second centre** `(e₀, e₁, -e₂)`: it differs from `p1Std` and has the same second
point. -/
def p1crsStd2 : p1Conf3 :=
  ⟨(pt 0, pt 1, -pt 2), fun h => absurd (pt_injective h) (by decide), pt_ne_neg 0, pt_ne_neg 1⟩

lemma p1crsStd2_ne : p1Std ≠ p1crsStd2 := fun h => by
  have e : p1Pt p1Std 2 = p1Pt p1crsStd2 2 := by rw [h]
  change (pt 2 : S2) = -pt 2 at e
  exact pt_ne_neg 2 e

/-- **Witness**: the atlas, weights `nodeWeights` and radii of `p1np_exists_rad` at the two
centres `c = p1Std` and `c' = p1crsStd2`; they differ, `P1crsFarV c₁ c'` holds
(`p1crs_farV_of_eq`), and for every two strata `s ≠ s'` the charts `N_s` at `c` and `N_{s'}` at
`c'` have no isomorphic objects. -/
theorem p1crs_N_N2_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1) (r r' : ℝ)
      (h : P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1Std r)
      (hS : P1NPSig hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r)
      (h' : P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1crsStd2 r')
      (hS' : P1NPSig hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) r'),
        p1Std ≠ p1crsStd2 ∧ P1crsFarV (p1Pt p1Std 1) p1crsStd2 ∧
        ∀ (s s' : Fin 3), s ≠ s' → ∀ z z',
          IsEmpty (StableMap.Iso
            ((p1npUnif hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG hσ
              nodeWeights_spec.1 Neck.isCutoff_stdCutoff s h hS h1).obj z).1
            ((p1npUnif hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG hσ
              nodeWeights_spec.1 Neck.isCutoff_stdCutoff s' h' hS' h1).obj z').1) := by
  obtain ⟨A, hA, hG, hσ, h1, hrad⟩ := p1np_exists_rad
  obtain ⟨r, h, hS⟩ := hrad p1Std
  obtain ⟨r', h', hS'⟩ := hrad p1crsStd2
  have hF : P1crsFarV (p1Pt p1Std 1) p1crsStd2 := p1crs_farV_of_eq rfl
  exact ⟨A, hA, hG, hσ, h1, r, r', h, hS, h', hS', p1crsStd2_ne, hF, fun s s' hss z z' =>
    p1crs_N_N2_isEmpty hA _ _ _ _ hG hσ _ Neck.isCutoff_stdCutoff Neck.isCutoff_stdCutoff h h'
      hF h1 hS hS' hss z z'⟩

end GWMemoir
