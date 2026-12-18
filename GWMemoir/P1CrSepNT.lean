import GWMemoir.P1CrSepNN2

/-!
# A ghost-bubble chart and a chart at the triple point have no isomorphic objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Proposition 3.12
(p. 69) and Theorem 3.13 (p. 70: the transition sets), for the ghost-bubble charts `N_s`
(`p1npUnif … s`, centre `c`) and the charts `T` at `D₁₂₃` (`p1t1Unif`, centre `c'`, ghost
cross-ratio `κ = κ₀ + λ ∈ Λ₀`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  On `N_s` the label `m = p1NMain s` lies
on the main sphere, on `T` the three labels lie on the ghost.  No object of `N_s` is isomorphic to
an object of `T` (**`p1crs_N_T_isEmpty`**), under `P1crsFarV c₁ c'` and the condition
`P1crsGhostFar κ` on `Λ₀`:

* `N_s` over `a = 0` against `T` over `a' = 0` or `a' ≠ 0`: on `T` the labels `m` and a third
  label `v` lie on one component, on `N_s` not;
* `N_s` over `a ≠ 0` (a sphere, no node) against `T` over `a' = 0` (one node);
* `N_s` over `a ≠ 0` against `T` over `a' ≠ 0`: the maps of `T` are those of the ghost-bubble
  charts (`p1TripObj_of_ne`), so by `p1crs_mapSaN_loc` the image `Q` of `σ = -e₂` is
  `Ψ_{a'}(z)` with `z = -e₂` or `‖χ(z)‖ ≥ 1/4`.  Before the normalization `Ψ_{a'} = M_{c'}`, the
  three labels of `T` sit at `z = c'/λ, 0, c'/(λκ)` (`p1TripDomSa_marked_two/three/four`), tiny
  (`|c'| e^{2π} ≤ 1/1000`, `|λ|, |λκ| > e^{-2π}`).  In the coordinate `v = 8z/(8z - 1)`
  (`p1crsVIso`) all points are finite, `Q` has `|v| ≥ 2/3`, and the cross-ratio of the labels and
  `Q` is `(1 - v(g)/v(Q))(1 - 8g) κ/(κ - 1)` with `g = c'/(λκ)` (`p1crs_crT_eq`), within `1/12` of
  the ghost cross-ratio `κ/(κ - 1)` (`p1crs_crT_close`).  Under `P1crsGhostFar κ`
  (`1/3 ≤ |κ/(κ - 1)| ≤ 3`, `|κ/(κ - 1) - 1| ≥ 1/3`) this value is in none of the three regions
  of `p1crsReg` (`p1crs_not_reg`), while on `N_s` the cross-ratio of the labels and `σ` is in the
  region of `p1NMain s` (`p1crsKU_reg`).

The condition `P1crsGhostFar κ` keeps `κ` away from `0`, `1` and `∞`; it holds on the parameter
region `Λ₀ = {|κ + 1| < 1/2}` of the witness chart at `D₁₂₃` (`p1crs_trcLam_far`).

## Main results

* `p1crsF`, `p1crsV`, `p1crsVIso`, `p1crsVIso_symm`, `p1crsGPos`, `p1crs_tripF_marked`;
* `p1crs_crT_eq`, `p1crs_crT_close`, `P1crsGhostFar`, `p1crs_not_reg`, `p1crs_trcLam_far`;
* **`p1crs_coreNT`**: the cross-ratio argument on the glued surfaces;
* `p1crs_T0_same`, `p1crs_TSa_same`, `p1crs_T0_node`;
* **`p1crs_N_T_obj`**: for the ghost-bubble objects of two atlases with the same weights;
* **`p1crs_N_T_isEmpty`**, **`p1crs_N_T_localTrans`**: on the uniformizers, `N_s` with the
  weights `C.δ` of the chart at `D₁₂₃`;
* **`p1crs_N_T_witness`**: the charts of `p1es_N_T_witness` at `c = c' = p1Std`,
  `Λ₀ = {|κ + 1| < 1/2}`, for every `s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The coordinate `v = 8z/(8z - 1)` -/

/-- `F(z) = 8z/(8z - 1)` (as `nodeSaMfd_F 8 0 8 (-1)`). -/
def p1crsF (z : ℂ) : ℂ := nodeSaMfd_F 8 0 8 (-1) z

lemma p1crsF_eq (z : ℂ) : p1crsF z = 8 * z / (8 * z - 1) := by
  unfold p1crsF nodeSaMfd_F
  congr 1
  ring

lemma p1crsF_zero : p1crsF 0 = 0 := by rw [p1crsF_eq]; simp

lemma p1crsF_inj {x y : ℂ} (hx : 8 * x - 1 ≠ 0) (hy : 8 * y - 1 ≠ 0)
    (h : p1crsF x = p1crsF y) : x = y := by
  rw [p1crsF_eq, p1crsF_eq, div_eq_div_iff hx hy] at h
  linear_combination (-1 / 8 : ℂ) * h

lemma p1crsV_hr : (8 : ℂ) ≠ 0 := by norm_num

lemma p1crsV_hd : (8 : ℂ) * -1 - 0 * 8 ≠ 0 := by norm_num

/-- **The Möbius map `z ↦ 8z/(8z - 1)`** of `S²`: `-e₂ ↦ χ⁻¹(1)`, the pole at `z = 1/8`. -/
def p1crsV : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := nodeSaMfd_mobD p1crsV_hr p1crsV_hd

lemma p1crsV_neg : p1crsV (-pt 2) = nodeU_chart.symm 1 := by
  rw [p1crsV, nodeSaMfd_mobD_apply, nodeSaMfd_mob_neg, div_self p1crsV_hr]

lemma p1crsV_chi {z : ℂ} (hz : z ≠ 1 / 8) :
    p1crsV (nodeU_chart.symm z) = nodeU_chart.symm (p1crsF z) := by
  have h : nodeU_chart (nodeU_chart.symm z) ≠ -(-1 : ℂ) / 8 := by
    rw [nodeSa_chi_chi_symm]; intro e; apply hz; rw [e]; norm_num
  rw [p1crsV, nodeSaMfd_mobD_apply, nodeSaMfd_mob_of (nodeSa_chi_symm_ne z) h,
    nodeSa_chi_chi_symm]
  rfl

section V

variable {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I)

/-- **The coordinate `v`**: `V ∘ M_c⁻¹`, so that the point of coordinate `V(y)` is `M_c(y)`. -/
def p1crsVIso : p1crsSph0.Iso p1crsSph0 :=
  (p1crsMIso hc1 hcI).symm.trans
    (p1crsIso0 p1crsV fun y => (nodeSaMfd_mob_smooth p1crsV_hr p1crsV_hd y).2)

lemma p1crsVIso_symm (y : S2) : (p1crsVIso hc1 hcI).φ.symm (p1crsV y) = nodeSa_mob c y := by
  have hy : (p1crsVIso hc1 hcI).φ (nodeSa_mob c y) = p1crsV y := by
    change p1crsV ((nodeSaMfd_mobC hc1 hcI).symm (nodeSa_mob c y)) = _
    rw [← nodeSaMfd_mobC_apply hc1 hcI, Diffeomorph.symm_apply_apply]
  rw [← hy]
  exact (p1crsVIso hc1 hcI).φ.symm_apply_apply _

lemma p1crsVIso_symm_chi {z : ℂ} (hz : z ≠ 1 / 8) :
    (p1crsVIso hc1 hcI).φ.symm (nodeU_chart.symm (p1crsF z)) =
      nodeSa_mob c (nodeU_chart.symm z) := by
  rw [← p1crsV_chi hz, p1crsVIso_symm]

end V

/-! ## 2. The marked points of the glued domains at `D₁₂₃` -/

/-- **The positions of the three labels of `T` before the normalization**: `c/λ, 0, c/(λκ)`. -/
def p1crsGPos (c l κ : ℂ) : Fin 3 → ℂ := ![c / l, 0, c / (l * κ)]

/-- **The three labels of the glued domain at `D₁₂₃`** are `M_c(χ⁻¹ g)`, `g = c/λ, 0, c/(λκ)`,
`c = c(a)`. -/
theorem p1crs_tripF_marked {a l κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
    (i : Fin 3) :
    (p1TripDomSaF a l κ ha0 ha h).marked i =
      nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (p1crsGPos (nodeSa_c a) l κ i)) := by
  have hc := p1tco_norm_c_lt ha0 ha
  fin_cases i
  · change (p1TripDomSa a l κ ha0 ha h).marked 2 =
      nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a / l))
    rw [p1TripDomSa_marked_two ha0 ha h, p1td_mob_chi (p1td_div_ne_I hc h.2.2.1)]
  · change (p1TripDomSa a l κ ha0 ha h).marked 3 =
      nodeSa_mob (nodeSa_c a) (nodeU_chart.symm 0)
    rw [p1TripDomSa_marked_three ha0 ha h, p1td_mob_chi (Ne.symm Complex.I_ne_zero)]
  · change (p1TripDomSa a l κ ha0 ha h).marked 4 =
      nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a / (l * κ)))
    rw [p1TripDomSa_marked_four ha0 ha h, p1td_mob_chi (p1td_div_ne_I hc h.2.2.2)]

/-- `|c/w| ≤ 1/1000` for `|c| e^{2π} ≤ 1/1000` and `|w| > e^{-2π}`. -/
lemma p1crs_norm_div_small {c w : ℂ} (hc : ‖c‖ * Real.exp (2 * Real.pi) ≤ 1 / 1000)
    (hw : Real.exp (-2 * Real.pi) < ‖w‖) : ‖c / w‖ ≤ 1 / 1000 := by
  have hE := Real.exp_pos (-2 * Real.pi)
  have hw0 : 0 < ‖w‖ := hE.trans hw
  rw [norm_div, div_le_iff₀ hw0]
  have e : ‖c‖ = ‖c‖ * Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
  rw [e]
  exact mul_le_mul hc hw.le hE.le (by norm_num)

lemma p1crs_eight_sub_ne {g : ℂ} (hg : ‖g‖ ≤ 1 / 1000) : 8 * g - 1 ≠ 0 := fun e => by
  have h : (8 : ℂ) * g = 1 := by linear_combination e
  have := congrArg norm h
  rw [norm_mul, norm_one, show ‖(8 : ℂ)‖ = 8 by simp] at this
  linarith

/-! ## 3. The cross-ratio at the triple point -/

/-- **The cross-ratio of the three labels of `T` and a fourth point `d`, read in `v`**: with the
labels at `v(κg), v(0) = 0, v(g)`, it is `(1 - v(g)/d)(1 - 8g) κ/(κ - 1)`. -/
theorem p1crs_crT_eq {g κ d : ℂ} (hg : g ≠ 0) (hκ0 : κ ≠ 0) (hκ1 : κ ≠ 1) (h8 : 8 * g - 1 ≠ 0)
    (h8' : 8 * (κ * g) - 1 ≠ 0) (hd : d ≠ 0) :
    p1cco_cr (p1crsF (κ * g)) (p1crsF 0) (p1crsF g) d =
      (1 - p1crsF g / d) * (1 - 8 * g) * (κ / (κ - 1)) := by
  have hk1 : κ - 1 ≠ 0 := sub_ne_zero.2 hκ1
  have hAB : p1crsF (κ * g) - p1crsF g ≠ 0 := fun e => by
    have := p1crsF_inj h8' h8 (sub_eq_zero.1 e)
    apply hκ1
    have h2 : (κ - 1) * g = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hg
  have hA : p1crsF (κ * g) / (p1crsF (κ * g) - p1crsF g) = (1 - 8 * g) * (κ / (κ - 1)) := by
    have e : p1crsF (κ * g) - p1crsF g = 8 * (g - κ * g) / ((8 * (κ * g) - 1) * (8 * g - 1)) := by
      rw [p1crsF_eq, p1crsF_eq, div_sub_div _ _ h8' h8]
      congr 1
      ring
    rw [e, p1crsF_eq, div_div_eq_mul_div, div_eq_iff (by
      refine mul_ne_zero (by norm_num) ?_
      intro h0
      apply hκ1
      have h2 : (κ - 1) * g = 0 := by linear_combination -h0
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 hg)]
    rw [div_mul_eq_mul_div, div_eq_iff h8']
    field_simp
    ring
  rw [p1crsF_zero, p1cco_cr, sub_zero, sub_zero]
  rw [show (d - p1crsF g) * p1crsF (κ * g) / (d * (p1crsF (κ * g) - p1crsF g)) =
      ((d - p1crsF g) / d) * (p1crsF (κ * g) / (p1crsF (κ * g) - p1crsF g)) by
    rw [mul_div_mul_comm]]
  rw [hA, ← mul_assoc]
  congr 2
  rw [sub_div, div_self hd]

/-- **The cross-ratio at `T` is close to the ghost cross-ratio**: for `|g| ≤ 1/1000`,
`|d| ≥ 2/3` and `|K| ≤ 3`, `|(1 - v(g)/d)(1 - 8g) K - K| < 1/12`. -/
theorem p1crs_crT_close {g d K : ℂ} (hg : ‖g‖ ≤ 1 / 1000) (hd : 2 / 3 ≤ ‖d‖) (hK : ‖K‖ ≤ 3) :
    ‖(1 - p1crsF g / d) * (1 - 8 * g) * K - K‖ < 1 / 12 := by
  set x := p1crsF g / d with hx
  set y := 8 * g with hy
  have hy' : ‖y‖ ≤ 1 / 125 := by
    rw [hy, norm_mul, show ‖(8 : ℂ)‖ = 8 by simp]; linarith
  have h8 : 124 / 125 ≤ ‖8 * g - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (8 * g)
    rw [norm_one, norm_sub_rev] at h
    rw [← hy] at h ⊢
    linarith
  have hF : ‖p1crsF g‖ ≤ 1 / 120 := by
    rw [p1crsF_eq, norm_div]
    rw [div_le_iff₀ (by linarith)]
    rw [← hy]
    nlinarith
  have hx' : ‖x‖ ≤ 1 / 80 := by
    rw [hx, norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  have e : (1 - x) * (1 - y) * K - K = K * (x * y - x - y) := by ring
  rw [e, norm_mul]
  have h1 : ‖x * y - x - y‖ ≤ ‖x‖ * ‖y‖ + ‖x‖ + ‖y‖ := by
    calc ‖x * y - x - y‖ ≤ ‖x * y - x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ ‖x * y‖ + ‖x‖ + ‖y‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖x‖ * ‖y‖ + ‖x‖ + ‖y‖ := by rw [norm_mul]
  have h2 : ‖x‖ * ‖y‖ ≤ 1 / 10000 := by
    have := mul_le_mul hx' hy' (norm_nonneg _) (by norm_num)
    linarith
  have h3 : ‖x * y - x - y‖ ≤ 1 / 48 := by linarith
  have := mul_le_mul hK h3 (norm_nonneg _) (by norm_num)
  linarith

/-- **The ghost cross-ratio away from `0`, `1`, `∞`**: `K₀ = κ/(κ - 1)` with
`1/3 ≤ |K₀| ≤ 3` and `|K₀ - 1| ≥ 1/3`. -/
def P1crsGhostFar (κ : ℂ) : Prop :=
  1 / 3 ≤ ‖κ / (κ - 1)‖ ∧ ‖κ / (κ - 1)‖ ≤ 3 ∧ 1 / 3 ≤ ‖κ / (κ - 1) - 1‖

/-- **A value within `1/12` of a ghost cross-ratio away from `0, 1, ∞` lies in none of the three
regions.** -/
theorem p1crs_not_reg {κ K : ℂ} (hK : P1crsGhostFar κ) (hc : ‖K - κ / (κ - 1)‖ < 1 / 12)
    (s : Fin 3) : ¬ p1crsReg s K := by
  obtain ⟨h1, h2, h3⟩ := hK
  set K₀ := κ / (κ - 1)
  intro ⟨r0, r1, r2⟩
  have t1 := norm_sub_norm_le K₀ K
  have t2 := norm_sub_norm_le K K₀
  have t3 := norm_sub_norm_le (K₀ - 1) (K - 1)
  rw [show K₀ - 1 - (K - 1) = K₀ - K by ring] at t3
  rw [norm_sub_rev K₀ K] at t1 t3
  fin_cases s
  · have := r0 rfl; linarith
  · have := r1 rfl; linarith
  · have := r2 rfl; linarith

/-- **Witness**: every `κ` with `|κ + 1| < 1/2` (the region `p1trcLam` of the chart at `D₁₂₃`)
satisfies `P1crsGhostFar κ`: then `|κ| > 1/2`, `3/2 < |κ - 1| < 5/2`, so
`|K₀| = |κ|/|κ - 1| ∈ [1/3, 1]` and `|K₀ - 1| = 1/|κ - 1| > 2/5`. -/
theorem p1crs_trcLam_far : (p1trcLam : Set ℂ) ⊆ {κ | P1crsGhostFar κ} := by
  intro κ hκ
  have hb : ‖κ + 1‖ < 1 / 2 := by
    have : dist κ (-1) < 1 / 2 := hκ
    rwa [Complex.dist_eq, sub_neg_eq_add] at this
  have hκ1 : 1 / 2 < ‖κ‖ := by
    have h := norm_sub_le (κ + 1) κ
    rw [show κ + 1 - κ = 1 by ring, norm_one] at h
    linarith
  have hκ2 : ‖κ‖ < 3 / 2 := by
    have h := norm_sub_le (κ + 1) 1
    rw [show κ + 1 - 1 = κ by ring, norm_one] at h
    linarith
  have hm1 : 3 / 2 < ‖κ - 1‖ := by
    have h := norm_sub_le (κ + 1) (κ - 1)
    rw [show κ + 1 - (κ - 1) = 2 by ring, show ‖(2 : ℂ)‖ = 2 by simp] at h
    linarith
  have hm2 : ‖κ - 1‖ ≤ ‖κ‖ + 1 := by
    have h := norm_sub_le κ 1
    rwa [norm_one] at h
  have hm2' : ‖κ - 1‖ < 5 / 2 := by linarith
  have hpos : 0 < ‖κ - 1‖ := by linarith
  have hne : κ - 1 ≠ 0 := norm_pos_iff.1 hpos
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, le_div_iff₀ hpos]; linarith
  · rw [norm_div, div_le_iff₀ hpos]; linarith
  · have e : κ / (κ - 1) - 1 = 1 / (κ - 1) := by field_simp; ring
    rw [e, norm_div, norm_one, le_div_iff₀ hpos]
    linarith

/-! ## 4. The glued surfaces of `N_s` and `T` -/

/-- **The cross-ratio argument on the glued surfaces of `N_s` and `T`**: if an isomorphism maps
`σ = -e₂` of `S_a` to `Ψ_{a'}(z)` with `z = -e₂` or `‖χ(z)‖ ≥ 1/4`, the cross-ratio of the three
labels and `σ` (in the region of `p1NMain s`) equals the cross-ratio of the three labels of `T`
and that point (within `1/12` of `κ/(κ - 1)`, in no region under `P1crsGhostFar κ`). -/
theorem p1crs_coreNT {s : Fin 3} {a a' l κ : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2} {h : P1TripLam l κ} (hK : P1crsGhostFar κ)
    (f : (p1NDomSa s a ha0 ha).Iso (p1TripDomSaF a' l κ ha0' ha' h)) {z : S2}
    (hz : z = -pt 2 ∨ (z ≠ -pt 2 ∧ 1 / 4 ≤ ‖nodeU_chart z‖))
    (hQ : (f.φ (-pt 2) : S2) = nodeSa_mob (nodeSa_c a') z) : False := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hc1' := nodeSa_c_ne_one ha0' ha'
  have hcI' := nodeSa_c_ne_I ha0' ha'
  set T₁ := p1crsUIso hc1 hcI with hT₁
  set T₂ := p1crsVIso hc1' hcI' with hT₂
  have hl0 := p1tco_lam_ne_zero h
  have hκ0 := h.1
  have hκ1 := h.2.1
  have hcm := p1crs_norm_c_mul ha0' ha'
  set g := nodeSa_c a' / (l * κ) with hgdef
  have hg : ‖g‖ ≤ 1 / 1000 := p1crs_norm_div_small hcm h.2.2.2
  have hg0' : ‖nodeSa_c a' / l‖ ≤ 1 / 1000 := p1crs_norm_div_small hcm h.2.2.1
  have hgκ : nodeSa_c a' / l = κ * g := by
    rw [hgdef]; field_simp
  have hg0 : g ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a') (mul_ne_zero hl0 hκ0)
  have h8 : 8 * g - 1 ≠ 0 := p1crs_eight_sub_ne hg
  have h8' : 8 * (κ * g) - 1 ≠ 0 := by rw [← hgκ]; exact p1crs_eight_sub_ne hg0'
  have hpole : ∀ {w : ℂ}, 8 * w - 1 ≠ 0 → w ≠ 1 / 8 := fun hw e => hw (by rw [e]; ring)
  -- the labels of `T`
  have hT : ∀ i : Fin 3, (p1TripDomSaF a' l κ ha0' ha' h).marked i =
      T₂.φ.symm (nodeU_chart.symm (p1crsF (p1crsGPos (nodeSa_c a') l κ i))) := by
    intro i
    have hp : 8 * p1crsGPos (nodeSa_c a') l κ i - 1 ≠ 0 := by
      fin_cases i
      · exact p1crs_eight_sub_ne hg0'
      · change (8 : ℂ) * 0 - 1 ≠ 0; norm_num
      · exact h8
    rw [p1crs_tripF_marked ha0' ha' h i, hT₂, p1crsVIso_symm_chi hc1' hcI' (hpole hp)]
  -- the fourth point
  obtain ⟨d, hd, hdz⟩ : ∃ d : ℂ, 2 / 3 ≤ ‖d‖ ∧ T₂.φ.symm (nodeU_chart.symm d) =
      nodeSa_mob (nodeSa_c a') z := by
    rcases hz with hz | ⟨hz, h4⟩
    · refine ⟨1, by rw [norm_one]; norm_num, ?_⟩
      rw [hz, ← p1crsV_neg, hT₂, p1crsVIso_symm]
    · set w := nodeU_chart z with hw
      have h8w : 2 ≤ ‖8 * w‖ := by
        rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by simp]; linarith
      have hw8 : 8 * w - 1 ≠ 0 := fun e => by
        have : (8 : ℂ) * w = 1 := by linear_combination e
        rw [this, norm_one] at h8w; norm_num at h8w
      refine ⟨p1crsF w, ?_, ?_⟩
      · rw [p1crsF_eq, norm_div]
        have hden : ‖8 * w - 1‖ ≤ ‖8 * w‖ + 1 := by
          have := norm_sub_le (8 * w) 1; rwa [norm_one] at this
        have hpos : 0 < ‖8 * w - 1‖ := norm_pos_iff.2 hw8
        rw [le_div_iff₀ hpos]
        linarith
      · rw [hT₂, p1crsVIso_symm_chi hc1' hcI' (hpole hw8), hw, nodeSa_chi_symm_chi hz]
  -- the labels and `σ` on `N_s`
  have hm' : ∀ i : Fin 3,
      f.φ (T₁.φ.symm (nodeU_chart.symm (p1crsUPos (nodeSa_c a) (p1NLab s i)))) =
        T₂.φ.symm (nodeU_chart.symm (p1crsF (p1crsGPos (nodeSa_c a') l κ i))) := fun i => by
    rw [hT₁, p1crsUIso_symm, p1crsUPos_marked ha0 ha, ← hT i]
    exact f.marked i
  have hσ : f.φ (T₁.φ.symm (nodeU_chart.symm (p1crsUPos (nodeSa_c a) 1))) =
      T₂.φ.symm (nodeU_chart.symm d) := by
    rw [hT₁, p1crsUIso_symm, p1crsUPos_marked ha0 ha, hdz, ← hQ]
    rfl
  have hinj := p1crsUPos_injective ha0 ha
  have hlab : ∀ {l l' : Fin 3}, l ≠ l' → p1NLab s l ≠ p1NLab s l' :=
    fun hll e => hll ((p1NLab s).injective e)
  have hdb : p1crsUPos (nodeSa_c a) 1 ≠ p1crsUPos (nodeSa_c a) (p1NLab s 1) := fun e =>
    p1crs_lab_ne_one s 1 (hinj e).symm
  -- distinct positions on `T`
  have hG0 : p1crsGPos (nodeSa_c a') l κ 0 = κ * g := hgκ
  have hG1 : p1crsGPos (nodeSa_c a') l κ 1 = 0 := rfl
  have hG2 : p1crsGPos (nodeSa_c a') l κ 2 = g := rfl
  have hκg0 : κ * g ≠ 0 := mul_ne_zero hκ0 hg0
  have hF0 : p1crsF (κ * g) ≠ p1crsF 0 := fun e =>
    hκg0 (p1crsF_inj h8' (by norm_num) e)
  have hF1 : p1crsF (κ * g) ≠ p1crsF g := fun e => by
    have := p1crsF_inj h8' h8 e
    apply hκ1
    have h2 : (κ - 1) * g = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hg0
  have hF2 : p1crsF 0 ≠ p1crsF g := fun e => hg0 (p1crsF_inj (by norm_num) h8 e).symm
  have hd0 : d ≠ 0 := fun e => by rw [e, norm_zero] at hd; norm_num at hd
  have hdb' : d ≠ p1crsF 0 := by rw [p1crsF_zero]; exact hd0
  have hm0 := hm' 0
  have hm1 := hm' 1
  have hm2 := hm' 2
  rw [hG0] at hm0
  rw [hG1] at hm1
  rw [hG2] at hm2
  have hX := p1crs_cr_eq_conj T₁ T₂ (ψ := f.φ) f.holo
    (fun e => hlab (by decide : (0 : Fin 3) ≠ 1) (hinj e))
    (fun e => hlab (by decide : (0 : Fin 3) ≠ 2) (hinj e))
    (fun e => hlab (by decide : (1 : Fin 3) ≠ 2) (hinj e)) hdb
    hF0 hF1 hF2 hdb' hm0 hm1 hm2 hσ
  change p1crsKU s (nodeSa_c a) (p1crsUPos (nodeSa_c a) 1) =
    p1cco_cr (p1crsF (κ * g)) (p1crsF 0) (p1crsF g) d at hX
  rw [p1crs_crT_eq hg0 hκ0 hκ1 h8 h8' hd0] at hX
  have hσn : ‖p1crsUPos (nodeSa_c a) 1‖ ≤ 4 := by
    change ‖-Complex.I‖ ≤ 4
    rw [norm_neg, Complex.norm_I]; norm_num
  have r1 := p1crsKU_reg (nodeSa_c_ne_zero a) (p1crs_norm_c_milli ha0 ha) hσn s hdb
  rw [hX] at r1
  exact p1crs_not_reg hK (p1crs_crT_close hg hd hK.2.1) _ r1

/-! ## 5. The components and the nodes at `D₁₂₃` -/

/-- On the nodal domain at `D₁₂₃` the three labels lie on the ghost. -/
lemma p1crs_T0_same {l κ : ℂ} (h : P1TripLam l κ) (i j : Fin 3) :
    P1crsSame (p1TripDom0F l κ h) i j := by
  unfold P1crsSame
  rw [p1TripDom0F_marked, p1TripDom0F_marked, p1TripMarked_lab, p1TripMarked_lab]
  change (Sum.inr _ : S22) ∈ connectedComponent (Sum.inr _ : S22)
  rw [connectedComponent_inr]
  exact ⟨_, rfl⟩

/-- On the glued domain at `D₁₂₃` all labels lie on one component (the sphere). -/
lemma p1crs_TSa_same {a l κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
    (i j : Fin 3) : P1crsSame (p1TripDomSaF a l κ ha0 ha h) i j := by
  have hS : ∀ x y : S2, x ∈ connectedComponent y := fun x y =>
    isPreconnected_univ.subset_connectedComponent (mem_univ y) (mem_univ x)
  exact hS _ _

/-- The nodal domain at `D₁₂₃` has the nodal pair `{inl e₂, inr e₂}`. -/
lemma p1crs_T0_node {l κ : ℂ} (h : P1TripLam l κ) :
    s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ (p1TripDom0F l κ h).nodes := rfl

/-! ## 6. The objects -/

section NT

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA' : IsStdNeck A'}
  {hD' : P1NDense hA' δ h0 hmono} {hG' : GlueCharts A'} {hσ' : P1NSigDisc A'}
  {hδ0' : 0 < δ 0} {β' : ℝ → ℝ} (hβ' : IsCutoff β')
  (s : Fin 3) {c c' : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hR' : P1NFRad hA' δ h0 hmono hD' c' r') {l κ : ℂ} (hl : P1TripLam l κ)
  (hK : P1crsGhostFar κ) (hF : P1crsFarV (p1Pt c 1) c')

include hK hF

/-- **No object of `N_s` (centre `c`) is isomorphic to an object at `D₁₂₃` (centre `c'`, ghost
cross-ratio `κ`)**, under `P1crsGhostFar κ` and `P1crsFarV c₁ c'`; the two ghost-bubble sets may
come from two atlases with the same weights. -/
theorem p1crs_N_T_obj (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA' δ h0 hmono hD' hG' hσ' hδ0' hβ' r')
    (f : (p1nfObj s h x).Iso (p1TripObjF hl hR' x')) : False := by
  by_cases ha : x.1.1 = 0
  · have eN := (p1nfObj_zero_dom_u s h x ha).1
    obtain ⟨v, hv⟩ : ∃ v : Fin 3, v ≠ p1NMain s := ⟨p1NGhost s 0, p1es_ghost0_ne_main s⟩
    by_cases ha' : x'.1.1 = 0
    · have eT := p1TripObjF_dom_zero hl hR' x' ha'
      have key : ∀ X Y : NodalSurface 3, X = p1NDom0 s → Y = p1TripDom0F l κ hl →
          X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_N0_not_same s hv (P1crsSame.iso g.symm (p1crs_T0_same hl _ _))
      exact key _ _ eN eT f.φ
    · have eT := p1TripObjF_dom_ne hl hR' x' ha'
      have key : ∀ X Y : NodalSurface 3, X = p1NDom0 s →
          Y = p1TripDomSaF x'.1.1 l κ ha' (p1to_half x') hl → X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_N0_not_same s hv (P1crsSame.iso g.symm (p1crs_TSa_same _ _ hl _ _))
      exact key _ _ eN eT f.φ
  · have ha2 := p1to_half x
    have eN := (p1nfObj_ne_dom_u s h x ha).1
    by_cases ha' : x'.1.1 = 0
    · have eT := p1TripObjF_dom_zero hl hR' x' ha'
      have key : ∀ X Y : NodalSurface 3, X = p1NDomSa s x.1.1 ha ha2 →
          Y = p1TripDom0F l κ hl → X.Iso Y → False := by
        intro X Y eX eY g
        subst eX eY
        have hn := g.nodes
        have h1 : (p1NDomSa s x.1.1 ha ha2).nodes = ∅ := rfl
        rw [h1, Set.image_empty] at hn
        have h2 := p1crs_T0_node hl
        rw [← hn] at h2
        exact Set.notMem_empty _ h2
      exact key _ _ eN eT f.φ
    · have hw : p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (-pt 2) = p1Pt c 1 :=
        (p1np_mapSa_sigma p1NLoc hβ c ha ha2 _).trans
          (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1
      obtain ⟨ζ, hN⟩ := (hR'.glu x'.1.2 (p1to_lt x')).neck
      revert f
      rw [p1nfObj_of_ne s h x ha]
      unfold p1TripObjF
      generalize p1TripObj_forget_stable hl hR' x' = hα'
      revert hα'
      rw [p1TripObj_of_ne hl hR' x' ha']
      intro hα' f
      have hcomm := f.comm (-pt 2)
      obtain ⟨z, hz, hzl⟩ := p1crs_mapSaN_loc hN hβ' ha' (p1to_half x') hF (hcomm.trans hw)
      exact p1crs_coreNT (ha0 := ha) (ha := ha2) (ha0' := ha') (ha' := p1to_half x') (h := hl)
        hK f.φ hzl hz

end NT

section NTUnif

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β' : ℝ → ℝ} (hβ' : IsCutoff β')
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛK : Λ₀ ⊆ {κ | P1crsGhostFar κ})
  {κ₀ : ℂ} {c' : p1Conf3} {r' ρ : ℝ}
  (hR' : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c' r')
  (hS' : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r')
  (hE : P1TripObjE0 C) (hT1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (hρ : 0 < ρ)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
  (hδ0 : 0 < C.δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1)
  (s : Fin 3) {c : p1Conf3} {r : ℝ}
  (h : P1NFRad hA C.δ C.h0 C.hmono hD c r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r)
  (hF : P1crsFarV (p1Pt c 1) c')

include hΛK hF

/-- **`N_s ∩ T = ∅`** on the uniformizers: the ghost-bubble chart `N_s` at `c` with the weights
`C.δ` of the chart `T` at `D₁₂₃` (centre `c'`), for `Λ₀ ⊆ {P1crsGhostFar}` and
`P1crsFarV c₁ c'`. -/
theorem p1crs_N_T_isEmpty
    (z : (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ).O) :
    IsEmpty (StableMap.Iso ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ).obj z').1) :=
  ⟨fun f => p1crs_N_T_obj hβ hβ' s h hR' (p1tuLam hΛ (p1t1In z'.down))
    (hΛK (p1t1In z'.down).2.1) hF z.down
    (p1toPt C hle hβ' (p1tuPt (p1t1In z'.down)) (p1tuPt_lt (p1t1In z'.down))) f⟩

/-- **The local transition property for `(N_s, T)` and `(T, N_s)`** on every family
`t4gCat Ob haut` containing the objects of both charts. -/
theorem p1crs_N_T_localTrans {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1npOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
    (hin' : p1t1Ob C hle hβ' hΛ κ₀ ρ hR' ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1))
        (t4gLiftU hin' (p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ)) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1t1Unif C hle hβ' hΛ hR' hS' hE hT1 hΛo hκ hρ))
        (t4gLiftU hin (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1)) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1crs_N_T_isEmpty C hle hβ' hΛ hΛK hR' hS' hE hT1 hΛo hκ hρ hA hD hG hσ hδ0 hβ h1 s h hS hF
      z z'

end NTUnif

/-! ## 7. Witness -/

/-- **Witness**: the chart at `D₁₂₃` of `p1t1_exists_chart` at the centre `p1Std` with the
standard cut-off, `Λ₀ = {|κ + 1| < 1/2}` (`P1crsGhostFar` on it, `p1crs_trcLam_far`), `κ₀ = -1`;
an atlas of the ghost-bubble chart with the weights `C.δ` and a radius at `p1Std`; the centres
`c = c' = p1Std` satisfy `P1crsFarV c₁ c'`; for every stratum `s` the charts `N_s` and `T` have no
isomorphic objects. -/
theorem p1crs_N_T_witness :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hT1 : ∀ j, (ntA2 C).s0 j = 1)
      (hE : P1TripObjE0 C) (r' : ℝ)
      (hR' : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1Std r')
      (hS' : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r')
      (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)
      (h1 : ∀ j, A.s0 j = 1) (r : ℝ)
      (h : P1NFRad hA C.δ C.h0 C.hmono hD p1Std r) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r),
      (p1trcLam : Set ℂ) ⊆ {κ | P1crsGhostFar κ} ∧ P1crsFarV (p1Pt p1Std 1) p1Std ∧
      ∀ (s : Fin 3) z z',
        IsEmpty (StableMap.Iso
          ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ C.hδ0 Neck.isCutoff_stdCutoff s h hS h1).obj
            z).1
          ((p1t1Unif C hle Neck.isCutoff_stdCutoff p1tu_lam_sub hR' hS' hE hT1
            p1trcLam.isOpen p1trcLam_mem (ntA0_pos C)).obj z').1) := by
  obtain ⟨C, hle, hT1, hE, -, -, -, -, -, -, H⟩ := p1t1_exists_chart
  obtain ⟨r₁, -, hR₁, hS₁, -⟩ := H p1Std Neck.isCutoff_stdCutoff
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hD : P1NDense hA C.δ C.h0 C.hmono := p1n_dense hA C.δ C.h0 C.hmono hG C.hδ C.hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA C.δ C.h0 C.hmono hD hs1 C.hδ0 (C.hδ 0) p1Std
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA C.δ C.h0 C.hmono hD hs0
  have hr : 0 < min r₀ r₂ := lt_min hR₀.pos hr₂
  have h := hR₀.mono hr (min_le_left _ _)
  have hS := hS₂.mono (min_le_right _ _ : min r₀ r₂ ≤ r₂)
  have hF : P1crsFarV (p1Pt p1Std 1) p1Std := p1crs_farV_of_eq rfl
  exact ⟨C, hle, hT1, hE, r₁, hR₁.rad, hS₁, A, hA, hD, hG, hσ, h1, min r₀ r₂, h, hS,
    p1crs_trcLam_far, hF, fun s z z' => p1crs_N_T_isEmpty C hle Neck.isCutoff_stdCutoff
      p1tu_lam_sub p1crs_trcLam_far hR₁.rad hS₁ hE hT1 p1trcLam.isOpen p1trcLam_mem (ntA0_pos C)
      hA hD hG hσ C.hδ0 Neck.isCutoff_stdCutoff h1 s h hS hF z z'⟩

end GWMemoir
