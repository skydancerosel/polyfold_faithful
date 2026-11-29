import GWMemoir.NodeUnif

/-!
# The glued surface `S_a` at the node of `twoSpheres` is a four-pointed Riemann sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13, 20; Definition 2.12, third condition; Theorem 2.13) and Definition 3.6 (10)
(p. 66), at the nodal pair of `twoSpheres` (two spheres with marked points `e₀, e₁` each, joined
at `e₂ ∼ e₂`), with the exponential gluing profile and the small disk structure
`nodeU_stdDisks` of `GWMemoir.NodeUnifDisks`.

`GWMemoir.NodeUnif` builds `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` as a set (`nodeU_Sa`).  Here it is
identified with the Riemann sphere `(S², j)` for `0 < |a| < 1/2`.

* In the coordinate `z = χ` (`χ = σ₋₁`, centred at `e₂`) of the first sphere and `w = χ` of the
  second, a point `[s, t] ∈ Z_a` has the coordinates `z = e^{-2π(s + 1 + it)}` and
  `w = e^{-2π(R - s + 1 - i(t - ϑ))}`, so the gluing reads `z w = c(a)`,
  `c(a) = e^{-2π(R + 2)} a/|a|`, `R = φ(|a|)` (`nodeSa_c`, `nodeSa_c_eq`,
  **`nodeSa_gluing_relation`**).
* **`nodeSa_Phi_bijective`**: `Φ_a : S_a → S²`, the identity on the core of the first sphere,
  `[s, t] ↦ χ⁻¹(e^{-2π(s + 1 + it)})` on `Z_a`, and `z = c(a)/w` on the core of the second
  sphere, is a bijection; on `Z_a` it agrees with the formulas on both spheres at the two lifts
  of a point (`nodeSa_Phi_cyl_lifts`), and in the holomorphic coordinates of the three pieces it
  is the identity, `ζ ↦ c(a) ζ` and `ζ ↦ e^{-2π(ζ + 1)}` (`nodeSa_Phi_charts`).
* The marked points go to `z = 1, i, c(a), -i c(a)`.  The Möbius map
  `M_c(z) = (1 - i)(z - c)/((1 - c)(z - i))` (`nodeSa_mob`, a bijection of `S²`,
  `nodeSa_mob_bijective`, holomorphic in the charts `χ`, `σ₁`, `nodeSa_mob_charts`) sends them to
  `1, ∞, 0` and the cross-ratio **`κ(c) = -2ic/(1 - c²)`** (`nodeSa_M_neg_I_mul`).
* **`nodeSa_surf a`**: `S_a` as a noded Riemann surface, `(S², j)` with the marked points
  `e₀, -e₂, e₂, χ⁻¹(κ(c(a)))` (`nodeSa_marked`), the image of `M_a` under
  `Ψ_a = M_{c(a)} ∘ Φ_a` (`nodeSa_Psi_bijective`, `nodeSa_Psi_marked`), and no nodal pairs.

## Results

* **`nodeSa_kappa_c_injective`**: `a ↦ κ(c(a))` is injective on `0 < |a| < 1/2`
  (`nodeSa_c_injective`, and `κ(c) = κ(c')` gives `(c - c')(1 + c c') = 0`).
* `nodeSa_eq_id_of_fix`: a `j`-preserving diffeomorphism of `S²` fixing `e₀, -e₂, e₂` is the
  identity (Liouville, from `GWMemoir.SphereStability`).
* **`nodeSa_iso_eq`** (Definition 2.12, third condition, and Definition 3.6 (10)): an isomorphism
  `S_a → S_{a'}` of noded Riemann surfaces exists only for `a' = a`, and it is the identity.
* `nodeSa_not_iso_twoSpheres`: `S_a` is not isomorphic to `S₀ = twoSpheres`.
* **`memoir_definition_2_12_three_node`**: for the family `a ↦ α_a` over `|a| < 1/2` (`nodeSa_family`,
  `α₀ = twoSpheres`), `α_a ≅ α_{a'}` forces `a' = a`, and every automorphism of `α_a` is `1_a`.

The complex structure `j(a)` of `S_a` is the one of its three pieces, read through `Ψ_a`; the set
`nodeU_Sa` is not given a manifold structure of its own, and `Ψ_a` is shown to be holomorphic by
its chart expressions, not as a diffeomorphism of manifolds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The two stereographic coordinates -/

lemma nodeSa_mem_chi_source_iff (y : S2) : y ∈ nodeU_chart.source ↔ y ≠ -pt 2 := by
  change -1 * (y : E3) 2 ≠ 1 ↔ _
  constructor
  · rintro h rfl
    exact h (by simp [pt])
  · intro h h2
    apply h
    have hS := S2_sq y
    have h2' : (y : E3) 2 = -1 := by linarith
    rw [h2'] at hS
    have h0 : (y : E3) 0 = 0 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
    have h1 : (y : E3) 1 = 0 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [pt, h0, h1, h2']

lemma nodeSa_chi_symm_mem (z : ℂ) : nodeU_chart.symm z ∈ nodeU_chart.source :=
  nodeU_chart.map_target (mem_univ z)

lemma nodeSa_chi_chi_symm (z : ℂ) : nodeU_chart (nodeU_chart.symm z) = z :=
  nodeU_chart.right_inv (mem_univ z)

lemma nodeSa_chi_symm_ne (z : ℂ) : nodeU_chart.symm z ≠ -pt 2 :=
  (nodeSa_mem_chi_source_iff _).1 (nodeSa_chi_symm_mem z)

lemma nodeSa_chi_symm_chi {y : S2} (hy : y ≠ -pt 2) : nodeU_chart.symm (nodeU_chart y) = y :=
  nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff y).2 hy)

lemma nodeSa_chi_injOn {y y' : S2} (hy : y ≠ -pt 2) (hy' : y' ≠ -pt 2)
    (h : nodeU_chart y = nodeU_chart y') : y = y' := by
  rw [← nodeSa_chi_symm_chi hy, ← nodeSa_chi_symm_chi hy', h]

lemma nodeSa_chi_eq_zero_iff {y : S2} (hy : y ≠ -pt 2) : nodeU_chart y = 0 ↔ y = pt 2 := by
  constructor
  · intro h
    rw [← nodeSa_chi_symm_chi hy, h]
    exact holChart_neg_symm_zero
  · rintro rfl
    exact holChart_neg_pt2

lemma nodeSa_chi_symm_zero : nodeU_chart.symm 0 = pt 2 := holChart_neg_symm_zero

lemma nodeSa_chi_symm_one : nodeU_chart.symm 1 = pt 0 := by
  rw [← nodeU_chart_pt0]
  exact nodeSa_chi_symm_chi (pt_ne_neg 0)

lemma nodeSa_chi_symm_I : nodeU_chart.symm Complex.I = pt 1 := by
  rw [← nodeU_chart_pt1]
  exact nodeSa_chi_symm_chi (pt_ne_neg 1)

lemma nodeSa_pt2_ne_neg : pt 2 ≠ -pt 2 := pt_ne_neg 2

lemma nodeSa_sig_neg_pt2 : sig (-pt 2) = 0 := by
  change stereoC 1 (-pt 2 : S2) = 0
  simp [stereoC, pt]

lemma nodeSa_sig_symm_zero : sig.symm 0 = -pt 2 := by
  have h := sig.left_inv ((mem_sig_source_iff (-pt 2)).2 nodeSa_pt2_ne_neg.symm)
  rw [nodeSa_sig_neg_pt2] at h
  exact h

lemma nodeSa_sig_pt0 : sig (pt 0) = 1 := by
  change stereoC 1 (pt 0) = 1
  simp [stereoC, pt]

lemma nodeSa_sig_pt1 : sig (pt 1) = -Complex.I := by
  change stereoC 1 (pt 1) = -Complex.I
  simp [stereoC, pt]

/-- `σ₁ = 1/χ` away from `±e₂`. -/
lemma nodeSa_sig_eq_inv {y : S2} (hy : y ≠ -pt 2) (hy2 : y ≠ pt 2) : sig y = (nodeU_chart y)⁻¹ := by
  have hz : nodeU_chart y ≠ 0 := fun h => hy2 ((nodeSa_chi_eq_zero_iff hy).1 h)
  have h := holChart_neg_symm_inv (nodeU_chart y)⁻¹ (inv_ne_zero hz)
  rw [inv_inv, nodeSa_chi_symm_chi hy] at h
  conv_lhs => rw [h]
  exact sig_sig_symm _

lemma nodeSa_chi_symm_inv {z : ℂ} (hz : z ≠ 0) : nodeU_chart.symm z⁻¹ = sig.symm z :=
  holChart_neg_symm_inv z hz

/-! ## 2. The gluing constant `c(a)` and the cross-ratio -/

/-- **The gluing constant** `c(a) = e^{-2π(R + 2)} e^{-2πiϑ}`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`:
in the coordinates `z = χ` on the first sphere and `w = χ` on the second, the gluing of `Z_a`
reads `z w = c(a)` (`nodeSa_gluing_relation`). -/
def nodeSa_c (a : ℂ) : ℂ := nodeU_ep (glLength a + 1, (glTwist a : S1))

lemma nodeSa_c_def (a : ℂ) : nodeSa_c a = (Real.exp (-2 * Real.pi * (glLength a + 2)) : ℂ) *
    ((AddCircle.toCircle (-(glTwist a : S1)) : Circle) : ℂ) := by
  rw [nodeSa_c, nodeU_ep]
  congr 3
  ring

lemma nodeSa_c_ne_zero (a : ℂ) : nodeSa_c a ≠ 0 := nodeU_ep_ne_zero _

lemma nodeSa_norm_c (a : ℂ) : ‖nodeSa_c a‖ = Real.exp (-2 * Real.pi * (glLength a + 2)) := by
  rw [nodeSa_c, nodeU_norm_ep]
  congr 1
  ring

lemma nodeSa_toCircle_twist {a : ℂ} (ha : a ≠ 0) :
    ((AddCircle.toCircle (-(glTwist a : S1)) : Circle) : ℂ) = a / (‖a‖ : ℂ) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ha).ne'
  rw [eq_div_iff hn, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hs := glTwist_spec a
  rw [mul_comm]
  conv_rhs => rw [hs]
  congr 2
  push_cast
  ring

/-- `c(a) = e^{-2π(R + 2)} a / |a|`. -/
lemma nodeSa_c_eq {a : ℂ} (ha : a ≠ 0) :
    nodeSa_c a = (Real.exp (-2 * Real.pi * (glLength a + 2)) : ℂ) * (a / (‖a‖ : ℂ)) := by
  rw [nodeSa_c_def, nodeSa_toCircle_twist ha]

/-- **`a ↦ c(a)` is injective on the punctured plane.** -/
theorem nodeSa_c_injective {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : nodeSa_c a = nodeSa_c a') :
    a = a' := by
  have hn := congrArg norm h
  rw [nodeSa_norm_c, nodeSa_norm_c] at hn
  have hR : glLength a = glLength a' := by
    have h1 := Real.exp_injective hn
    have hpi : (-2 * Real.pi) ≠ 0 := by nlinarith [Real.pi_pos]
    have := mul_left_cancel₀ hpi h1
    linarith
  have hr : ‖a‖ = ‖a'‖ := by
    unfold glLength expProfile at hR
    have h1 : Real.exp ‖a‖⁻¹ = Real.exp ‖a'‖⁻¹ := by linarith
    exact inv_inj.1 (Real.exp_injective h1)
  rw [nodeSa_c_eq ha, nodeSa_c_eq ha', hR, hr] at h
  have he : (Real.exp (-2 * Real.pi * (glLength a' + 2)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have hn' : (‖a'‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ha').ne'
  have := mul_left_cancel₀ he h
  rwa [div_left_inj' hn'] at this

/-- For `0 < |a| < 1/2`, `|c(a)| < 1/4` (in fact `|c(a)| < e^{-12π}`). -/
lemma nodeSa_norm_c_lt {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : ‖nodeSa_c a‖ < 1 / 4 := by
  rw [nodeSa_norm_c]
  have hR := four_lt_glLength ha0 ha
  have h1 := Real.add_one_le_exp (2 * Real.pi * (glLength a + 2))
  have h4 : 4 < Real.exp (2 * Real.pi * (glLength a + 2)) := by nlinarith [Real.pi_gt_three]
  rw [show -2 * Real.pi * (glLength a + 2) = -(2 * Real.pi * (glLength a + 2)) by ring,
    Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma nodeSa_one_add_mul_ne {c c' : ℂ} (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1) : 1 + c * c' ≠ 0 := by
  intro h
  have h1 : c * c' = -1 := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, norm_one] at h2
  have : ‖c‖ * ‖c'‖ < 1 := by
    calc ‖c‖ * ‖c'‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hc'.le (norm_nonneg _)
      _ < 1 := by linarith
  linarith

lemma nodeSa_one_sub_sq_ne {c : ℂ} (hc : ‖c‖ < 1) : 1 - c ^ 2 ≠ 0 := by
  have := nodeSa_one_add_mul_ne hc (c' := -c) (by rwa [norm_neg])
  intro h; apply this; linear_combination h

/-- **The cross-ratio** `κ(c) = -2ic / (1 - c²)` of the four points `1, i, c, -ic`, the image of
`-ic` under the Möbius map sending `c, 1, i` to `0, 1, ∞` (`nodeSa_M_neg_I_mul`). -/
def nodeSa_kappa (c : ℂ) : ℂ := -2 * Complex.I * c / (1 - c ^ 2)

/-- **`κ` is injective on the unit disc**: `κ(c) = κ(c')` gives `(c - c')(1 + c c') = 0`. -/
theorem nodeSa_kappa_injOn {c c' : ℂ} (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1)
    (h : nodeSa_kappa c = nodeSa_kappa c') : c = c' := by
  unfold nodeSa_kappa at h
  rw [div_eq_div_iff (nodeSa_one_sub_sq_ne hc) (nodeSa_one_sub_sq_ne hc')] at h
  have h2 : (c - c') * (1 + c * c') * (-2 * Complex.I) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd h4 (nodeSa_one_add_mul_ne hc hc')
  · exfalso
    have : Complex.I = 0 := by linear_combination -h3 / 2
    exact Complex.I_ne_zero this

lemma nodeSa_kappa_ne_zero {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) : nodeSa_kappa c ≠ 0 := by
  unfold nodeSa_kappa
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc0)
    (nodeSa_one_sub_sq_ne hc)

lemma nodeSa_kappa_ne_one {c : ℂ} (hc : ‖c‖ < 1 / 4) : nodeSa_kappa c ≠ 1 := by
  have hc1 : ‖c‖ < 1 := by linarith
  unfold nodeSa_kappa
  intro h
  rw [div_eq_one_iff_eq (nodeSa_one_sub_sq_ne hc1)] at h
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_ofNat] at h1
  have h2 : 1 - ‖c‖ ^ 2 ≤ ‖1 - c ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (c ^ 2)
    rw [norm_one, norm_pow] at this
    linarith
  nlinarith [norm_nonneg c]

/-- The injectivity of `a ↦ κ(c(a))` on `0 < |a| < 1/2`: **the cross-ratio of the four marked
points determines the gluing parameter.** -/
theorem nodeSa_kappa_c_injective {a a' : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0)
    (ha' : ‖a'‖ < 1 / 2) (h : nodeSa_kappa (nodeSa_c a) = nodeSa_kappa (nodeSa_c a')) : a = a' :=
  nodeSa_c_injective ha0 ha0' (nodeSa_kappa_injOn (by linarith [nodeSa_norm_c_lt ha0 ha])
    (by linarith [nodeSa_norm_c_lt ha0' ha']) h)

/-! ## 3. The glued surface `S_a` as the Riemann sphere -/

section Ep

lemma nodeSa_exp_le_iff (r s : ℝ) :
    Real.exp (-2 * Real.pi * (s + 1)) ≤ Real.exp (-2 * Real.pi * (r + 1)) ↔ r ≤ s := by
  rw [Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma nodeSa_exp_lt_iff (r s : ℝ) :
    Real.exp (-2 * Real.pi * (s + 1)) < Real.exp (-2 * Real.pi * (r + 1)) ↔ r < s := by
  rw [Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma nodeSa_exp_le_iff0 (s : ℝ) :
    Real.exp (-2 * Real.pi * (s + 1)) ≤ Real.exp (-2 * Real.pi) ↔ 0 ≤ s := by
  have := nodeSa_exp_le_iff 0 s
  rwa [zero_add, mul_one] at this

/-- `e^{-2π(s + 1 + it)}` takes every value `z ≠ 0`. -/
lemma nodeSa_ep_surj {z : ℂ} (hz : z ≠ 0) : ∃ q : ℝ × S1, nodeU_ep q = z := by
  refine ⟨(-Real.log ‖z‖ / (2 * Real.pi) - 1, ((-Complex.arg z / (2 * Real.pi) : ℝ) : S1)), ?_⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [nodeU_ep, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have e1 : -2 * Real.pi * (-Real.log ‖z‖ / (2 * Real.pi) - 1 + 1) = Real.log ‖z‖ := by
    field_simp; ring
  have e2 : 2 * Real.pi / 1 * -(-Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp
  simp only
  rw [e1, e2, Real.exp_log hnz]
  exact Complex.norm_mul_exp_arg_mul_I z

end Ep

/-- The points of `S²` lying in the closed disc `|χ| ≤ e^{-2π}` around `e₂`: those whose image in
either sphere of `twoSpheres` lies in `D_x`, resp. `D_y` (`nodeSa_mem_Dx`, `nodeSa_mem_Dy`). -/
def nodeSa_disc (p : S2) : Prop := p ≠ -pt 2 ∧ ‖nodeU_chart p‖ ≤ Real.exp (-2 * Real.pi)

lemma nodeSa_disc_of_chi {z : ℂ} (h : ‖z‖ ≤ Real.exp (-2 * Real.pi)) :
    nodeSa_disc (nodeU_chart.symm z) :=
  ⟨nodeSa_chi_symm_ne z, by rwa [nodeSa_chi_chi_symm]⟩

lemma nodeSa_mem_range_ep_iff (p : S2) :
    (∃ q : ℝ × S1, 0 ≤ q.1 ∧ nodeU_chart.symm (nodeU_ep q) = p) ↔
      nodeSa_disc p ∧ p ≠ pt 2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨nodeSa_disc_of_chi ?_, nodeU_symm_ep_ne_pt2 q⟩
    rw [nodeU_norm_ep, nodeSa_exp_le_iff0]
    exact hq
  · rintro ⟨⟨hn, hle⟩, h2⟩
    have hz : nodeU_chart p ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hn).1 h)
    obtain ⟨q, hq⟩ := nodeSa_ep_surj hz
    refine ⟨q, ?_, by rw [hq, nodeSa_chi_symm_chi hn]⟩
    rw [← hq, nodeU_norm_ep, nodeSa_exp_le_iff0] at hle
    exact hle

lemma nodeSa_disc_pt2 : nodeSa_disc (pt 2) :=
  ⟨nodeSa_pt2_ne_neg, by rw [holChart_neg_pt2, norm_zero]; exact (Real.exp_pos _).le⟩

lemma nodeSa_mem_Dx (p : S2) : (Sum.inl p : twoSpheres.S) ∈ nodeU_stdDisks.Dx ↔ nodeSa_disc p := by
  constructor
  · rintro (h | ⟨q, hq⟩)
    · rw [Sum.inl_injective h]; exact nodeSa_disc_pt2
    · exact ((nodeSa_mem_range_ep_iff p).1 ⟨(q.1.1, q.2), q.1.2, Sum.inl_injective hq⟩).1
  · intro h
    by_cases h2 : p = pt 2
    · rw [h2]; exact Or.inl rfl
    · obtain ⟨q, hq0, hq⟩ := (nodeSa_mem_range_ep_iff p).2 ⟨h, h2⟩
      exact Or.inr ⟨(⟨q.1, hq0⟩, q.2), by rw [← hq]; rfl⟩

lemma nodeSa_mem_Dy (p : S2) : (Sum.inr p : twoSpheres.S) ∈ nodeU_stdDisks.Dy ↔ nodeSa_disc p := by
  constructor
  · rintro (h | ⟨q, hq⟩)
    · rw [Sum.inr_injective h]; exact nodeSa_disc_pt2
    · refine ((nodeSa_mem_range_ep_iff p).1 ⟨(-q.1.1, -q.2), ?_, Sum.inr_injective hq⟩).1
      have := q.1.2
      simp only [mem_Iic] at this
      simp only; linarith
  · intro h
    by_cases h2 : p = pt 2
    · rw [h2]; exact Or.inl rfl
    · obtain ⟨q, hq0, hq⟩ := (nodeSa_mem_range_ep_iff p).2 ⟨h, h2⟩
      refine Or.inr ⟨(⟨-q.1, by simp only [mem_Iic]; linarith⟩, -q.2), ?_⟩
      rw [← hq]
      change (Sum.inr (nodeU_chart.symm (nodeU_ep (-(-q.1), -(-q.2)))) : S22) = _
      rw [neg_neg, neg_neg]

lemma nodeSa_inl_not_mem_Dy (p : S2) : (Sum.inl p : twoSpheres.S) ∉ nodeU_stdDisks.Dy := by
  rintro (h | ⟨q, hq⟩)
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl hq

lemma nodeSa_inr_not_mem_Dx (p : S2) : (Sum.inr p : twoSpheres.S) ∉ nodeU_stdDisks.Dx := by
  rintro (h | ⟨q, hq⟩)
  · exact Sum.inr_ne_inl h
  · exact Sum.inl_ne_inr hq

/-- The core points of the first sphere. -/
def nodeSa_core1 (p : S2) (hp : ¬ nodeSa_disc p) : nodeU_Core nodeU_stdDisks :=
  ⟨Sum.inl p, fun h => hp ((nodeSa_mem_Dx p).1 h), nodeSa_inl_not_mem_Dy p⟩

/-- The core points of the second sphere. -/
def nodeSa_core2 (p : S2) (hp : ¬ nodeSa_disc p) : nodeU_Core nodeU_stdDisks :=
  ⟨Sum.inr p, nodeSa_inr_not_mem_Dx p, fun h => hp ((nodeSa_mem_Dy p).1 h)⟩

lemma nodeSa_core_cases (z : nodeU_Core nodeU_stdDisks) :
    (∃ p hp, z = nodeSa_core1 p hp) ∨ ∃ p hp, z = nodeSa_core2 p hp := by
  obtain ⟨p | p, h1, h2⟩ := z
  · exact Or.inl ⟨p, fun h => h1 ((nodeSa_mem_Dx p).2 h), rfl⟩
  · exact Or.inr ⟨p, fun h => h2 ((nodeSa_mem_Dy p).2 h), rfl⟩

lemma nodeSa_not_disc_neg : ¬ nodeSa_disc (-pt 2) := fun h => h.1 rfl

/-- A core point of either sphere is `-e₂` or has `|χ| > e^{-2π}`. -/
lemma nodeSa_not_disc_iff (p : S2) :
    ¬ nodeSa_disc p ↔ p = -pt 2 ∨ (p ≠ -pt 2 ∧ Real.exp (-2 * Real.pi) < ‖nodeU_chart p‖) := by
  unfold nodeSa_disc
  constructor
  · intro h
    by_cases hp : p = -pt 2
    · exact Or.inl hp
    · exact Or.inr ⟨hp, lt_of_not_ge fun hle => h ⟨hp, hle⟩⟩
  · rintro (h | ⟨-, h⟩) ⟨h1, h2⟩
    · exact h1 h
    · linarith

section Phi

variable (a : ℂ)

/-- **The identification of `S_a = (S \ (D_x ∪ D_y)) ∪ Z_a` with the Riemann sphere**, read in the
coordinate `χ` of the first sphere: the core of the first sphere by the identity, `Z_a` by
`(s, t) ↦ χ⁻¹(e^{-2π(s + 1 + it)})` (that is, `σ_x`), and the core of the second sphere by
`χ = c(a) σ₁`, i.e. `z = c(a)/w` in the coordinate `w = χ` of the second sphere. -/
def nodeSa_Phi : nodeU_Sa nodeU_stdDisks (glLength a) → S2 :=
  Sum.elim (fun z => Sum.elim id (fun p => nodeU_chart.symm (nodeSa_c a * sig p)) (z.1 : S22))
    (fun z => nodeU_chart.symm (nodeU_ep (z.1.1, z.2)))

lemma nodeSa_Phi_core1 (p : S2) (hp : ¬ nodeSa_disc p) :
    nodeSa_Phi a (Sum.inl (nodeSa_core1 p hp)) = p := rfl

lemma nodeSa_Phi_core2 (p : S2) (hp : ¬ nodeSa_disc p) :
    nodeSa_Phi a (Sum.inl (nodeSa_core2 p hp)) = nodeU_chart.symm (nodeSa_c a * sig p) := rfl

lemma nodeSa_Phi_cyl (z : Zcyl (glLength a)) :
    nodeSa_Phi a (Sum.inr z) = nodeU_chart.symm (nodeU_ep (z.1.1, z.2)) := rfl

/-- The second core lies in `|χ| < e^{-2π(R + 1)}`. -/
lemma nodeSa_norm_core2 {p : S2} (hp : ¬ nodeSa_disc p) :
    ‖nodeSa_c a * sig p‖ < Real.exp (-2 * Real.pi * (glLength a + 1)) := by
  rcases (nodeSa_not_disc_iff p).1 hp with rfl | ⟨hn, hlt⟩
  · rw [nodeSa_sig_neg_pt2, mul_zero, norm_zero]; exact Real.exp_pos _
  · have h2 : p ≠ pt 2 := by rintro rfl; exact hp nodeSa_disc_pt2
    have hz : 0 < ‖nodeU_chart p‖ := (Real.exp_pos _).trans hlt
    rw [norm_mul, nodeSa_norm_c, nodeSa_sig_eq_inv hn h2, norm_inv]
    rw [mul_inv_lt_iff₀ hz]
    calc Real.exp (-2 * Real.pi * (glLength a + 2))
        = Real.exp (-2 * Real.pi * (glLength a + 1)) * Real.exp (-2 * Real.pi) := by
          rw [← Real.exp_add]; ring_nf
      _ < Real.exp (-2 * Real.pi * (glLength a + 1)) * ‖nodeU_chart p‖ :=
          mul_lt_mul_of_pos_left hlt (Real.exp_pos _)

/-- `Z_a` lies in `e^{-2π(R + 1)} ≤ |χ| ≤ e^{-2π}`. -/
lemma nodeSa_norm_cyl (z : Zcyl (glLength a)) :
    Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ ‖nodeU_ep (z.1.1, z.2)‖ ∧
      ‖nodeU_ep (z.1.1, z.2)‖ ≤ Real.exp (-2 * Real.pi) := by
  rw [nodeU_norm_ep, nodeSa_exp_le_iff, nodeSa_exp_le_iff0]
  exact ⟨z.1.2.2, z.1.2.1⟩

variable {a}

/-- **`Φ_a : S_a → S²` is a bijection** for `0 < |a| < 1/2`. -/
theorem nodeSa_Phi_bijective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : Bijective (nodeSa_Phi a) := by
  have hR : 0 ≤ glLength a := by linarith [four_lt_glLength ha0 ha]
  have hRR : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ Real.exp (-2 * Real.pi) := by
    have := (nodeSa_exp_le_iff0 (glLength a)).2 hR
    exact this
  constructor
  · -- injectivity, piece by piece
    have key1 : ∀ (p : S2) (hp : ¬ nodeSa_disc p) (w : ℂ), ‖w‖ ≤ Real.exp (-2 * Real.pi) →
        p ≠ nodeU_chart.symm w := by
      intro p hp w hw h
      exact hp (h ▸ nodeSa_disc_of_chi hw)
    rintro (z | z) (z' | z') h
    · rcases nodeSa_core_cases z with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
        rcases nodeSa_core_cases z' with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
      · rw [nodeSa_Phi_core1, nodeSa_Phi_core1] at h
        subst h; rfl
      · rw [nodeSa_Phi_core1, nodeSa_Phi_core2] at h
        exact absurd h (key1 p hp _ ((nodeSa_norm_core2 a hp').le.trans hRR))
      · rw [nodeSa_Phi_core1, nodeSa_Phi_core2] at h
        exact absurd h.symm (key1 p' hp' _ ((nodeSa_norm_core2 a hp).le.trans hRR))
      · rw [nodeSa_Phi_core2, nodeSa_Phi_core2] at h
        have h1 := mul_left_cancel₀ (nodeSa_c_ne_zero a) (nodeU_chart_symm_injective h)
        have h2 : p ≠ pt 2 := by rintro rfl; exact hp nodeSa_disc_pt2
        have h2' : p' ≠ pt 2 := by rintro rfl; exact hp' nodeSa_disc_pt2
        have := sig.injOn ((mem_sig_source_iff p).2 h2) ((mem_sig_source_iff p').2 h2') h1
        subst this; rfl
    · rcases nodeSa_core_cases z with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [nodeSa_Phi_core1, nodeSa_Phi_cyl] at h
        exact absurd h (key1 p hp _ (nodeSa_norm_cyl a z').2)
      · rw [nodeSa_Phi_core2, nodeSa_Phi_cyl] at h
        have h1 := congrArg norm (nodeU_chart_symm_injective h)
        linarith [nodeSa_norm_core2 a hp, (nodeSa_norm_cyl a z').1]
    · rcases nodeSa_core_cases z' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [nodeSa_Phi_core1, nodeSa_Phi_cyl] at h
        exact absurd h.symm (key1 p hp _ (nodeSa_norm_cyl a z).2)
      · rw [nodeSa_Phi_core2, nodeSa_Phi_cyl] at h
        have h1 := congrArg norm (nodeU_chart_symm_injective h)
        linarith [nodeSa_norm_core2 a hp, (nodeSa_norm_cyl a z).1]
    · rw [nodeSa_Phi_cyl, nodeSa_Phi_cyl] at h
      have h1 := nodeU_ep_injective (nodeU_chart_symm_injective h)
      have e1 : z.1.1 = z'.1.1 := congrArg (fun r : ℝ × S1 => r.1) h1
      have e2 : z.2 = z'.2 := congrArg (fun r : ℝ × S1 => r.2) h1
      exact congrArg Sum.inr (Prod.ext (Subtype.ext e1) e2)
  · -- surjectivity
    intro y
    by_cases hy : y = -pt 2
    · exact ⟨Sum.inl (nodeSa_core1 (-pt 2) nodeSa_not_disc_neg), hy.symm⟩
    set w := nodeU_chart y with hw
    by_cases h1 : Real.exp (-2 * Real.pi) < ‖w‖
    · refine ⟨Sum.inl (nodeSa_core1 y ?_), rfl⟩
      exact (nodeSa_not_disc_iff y).2 (Or.inr ⟨hy, h1⟩)
    push Not at h1
    by_cases h2 : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ ‖w‖
    · have hw0 : w ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h2; exact absurd h2 (not_le.2 (Real.exp_pos _))
      obtain ⟨q, hq⟩ := nodeSa_ep_surj hw0
      have hq1 : 0 ≤ q.1 := by
        rw [← hq, nodeU_norm_ep, nodeSa_exp_le_iff0] at h1
        exact h1
      have hq2 : q.1 ≤ glLength a := by
        rw [← hq, nodeU_norm_ep, nodeSa_exp_le_iff] at h2
        exact h2
      refine ⟨Sum.inr (⟨q.1, hq1, hq2⟩, q.2), ?_⟩
      rw [nodeSa_Phi_cyl]
      change nodeU_chart.symm (nodeU_ep q) = y
      rw [hq, hw, nodeSa_chi_symm_chi hy]
    push Not at h2
    by_cases hw0 : w = 0
    · refine ⟨Sum.inl (nodeSa_core2 (-pt 2) nodeSa_not_disc_neg), ?_⟩
      rw [nodeSa_Phi_core2, nodeSa_sig_neg_pt2, mul_zero, nodeSa_chi_symm_zero]
      exact ((nodeSa_chi_eq_zero_iff hy).1 hw0).symm
    set p := nodeU_chart.symm (nodeSa_c a / w) with hpdef
    have hcw : nodeSa_c a / w ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a) hw0
    have hpn : p ≠ -pt 2 := nodeSa_chi_symm_ne _
    have hp2 : p ≠ pt 2 := by
      intro h
      have := congrArg nodeU_chart h
      rw [hpdef, nodeSa_chi_chi_symm, holChart_neg_pt2] at this
      exact hcw this
    have hpd : ¬ nodeSa_disc p := by
      refine (nodeSa_not_disc_iff p).2 (Or.inr ⟨hpn, ?_⟩)
      rw [hpdef, nodeSa_chi_chi_symm, norm_div, nodeSa_norm_c,
        lt_div_iff₀ (norm_pos_iff.2 hw0)]
      calc Real.exp (-2 * Real.pi) * ‖w‖
          < Real.exp (-2 * Real.pi) * Real.exp (-2 * Real.pi * (glLength a + 1)) :=
            mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
        _ = Real.exp (-2 * Real.pi * (glLength a + 2)) := by rw [← Real.exp_add]; ring_nf
    refine ⟨Sum.inl (nodeSa_core2 p hpd), ?_⟩
    rw [nodeSa_Phi_core2, nodeSa_sig_eq_inv hpn hp2, hpdef, nodeSa_chi_chi_symm, inv_div,
      mul_div_cancel₀ _ (nodeSa_c_ne_zero a), hw, nodeSa_chi_symm_chi hy]

/-! ### The identification is compatible with the gluing and holomorphic in the charts -/

variable (a)

/-- `e^{-2π(s + 1 + it)}` for a real representative `t` of the angle. -/
lemma nodeSa_ep_real (s t : ℝ) :
    nodeU_ep (s, (t : S1)) = Complex.exp (-2 * Real.pi * ((s : ℂ) + 1 + t * Complex.I)) := by
  rw [nodeU_ep, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The gluing relation `z w = c(a)`.**  A point `[s, t] ∈ Z_a` has the lift `σ_x(s, t)` to the
first sphere and the lift `σ_y(s - R, t - ϑ)` to the second (Memoir p. 43, Figure 2.4); their
coordinates `z = χ(σ_x(s, t)) = e^{-2π(s + 1 + it)}` and
`w = χ(σ_y(s - R, t - ϑ)) = e^{-2π(R - s + 1 - i(t - ϑ))}` satisfy `z w = c(a)`. -/
theorem nodeSa_gluing_relation (z : Zcyl (glLength a)) :
    nodeU_ep (z.1.1, z.2) *
      nodeU_ep (-(sh (glLength a) (glTwist a) (z.1.1, z.2)).1,
        -(sh (glLength a) (glTwist a) (z.1.1, z.2)).2) = nodeSa_c a := by
  simp only [nodeU_ep, sh, nodeSa_c, neg_neg]
  have h1 : (Real.exp (-2 * Real.pi * (z.1.1 + 1)) : ℂ) *
      (Real.exp (-2 * Real.pi * (-(z.1.1 - glLength a) + 1)) : ℂ) =
        (Real.exp (-2 * Real.pi * (glLength a + 1 + 1)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have h2 : ((AddCircle.toCircle (-z.2) : Circle) : ℂ) *
      ((AddCircle.toCircle (z.2 - (glTwist a : S1)) : Circle) : ℂ) =
        ((AddCircle.toCircle (-(glTwist a : S1)) : Circle) : ℂ) := by
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
    congr 3
    abel
  calc _ = ((Real.exp (-2 * Real.pi * (z.1.1 + 1)) : ℂ) *
        (Real.exp (-2 * Real.pi * (-(z.1.1 - glLength a) + 1)) : ℂ)) *
      (((AddCircle.toCircle (-z.2) : Circle) : ℂ) *
        ((AddCircle.toCircle (z.2 - (glTwist a : S1)) : Circle) : ℂ)) := by ring
    _ = _ := by rw [h1, h2]

/-- The lift of `[s, t] ∈ Z_a` to the second sphere, `σ_y(s - R, t - ϑ)`. -/
def nodeSa_liftY (z : Zcyl (glLength a)) : HalfN :=
  (⟨(sh (glLength a) (glTwist a) (z.1.1, z.2)).1, by
    simp only [sh, mem_Iic]; linarith [z.1.2.2]⟩, (sh (glLength a) (glTwist a) (z.1.1, z.2)).2)

/-- **On `Z_a` the identification agrees with the formulas on both spheres**: `Φ_a[s, t]` is
the point `σ_x(s, t)` of the first sphere, and it is `χ⁻¹(c(a) σ₁(q))` for the lift
`inr q = σ_y(s - R, t - ϑ)` to the second sphere, i.e. the formula of `Φ_a` on the second core. -/
theorem nodeSa_Phi_cyl_lifts (z : Zcyl (glLength a)) :
    (Sum.inl (nodeSa_Phi a (Sum.inr z)) : twoSpheres.S) =
      nodeU_stdDisks.σx (⟨z.1.1, z.1.2.1⟩, z.2) ∧
      ∃ q : S2, (Sum.inr q : twoSpheres.S) = nodeU_stdDisks.σy (nodeSa_liftY a z) ∧
        nodeSa_Phi a (Sum.inr z) = nodeU_chart.symm (nodeSa_c a * sig q) := by
  refine ⟨rfl, nodeU_chart.symm (nodeU_ep (-(nodeSa_liftY a z).1.1, -(nodeSa_liftY a z).2)),
    rfl, ?_⟩
  set w := nodeU_ep (-(nodeSa_liftY a z).1.1, -(nodeSa_liftY a z).2) with hw
  have hw0 : w ≠ 0 := nodeU_ep_ne_zero _
  have hq2 : nodeU_chart.symm w ≠ pt 2 := nodeU_symm_ep_ne_pt2 _
  rw [nodeSa_sig_eq_inv (nodeSa_chi_symm_ne w) hq2, nodeSa_chi_chi_symm, nodeSa_Phi_cyl]
  congr 1
  rw [← nodeSa_gluing_relation a z, mul_assoc]
  have : nodeU_ep (-(sh (glLength a) (glTwist a) (z.1.1, z.2)).1,
      -(sh (glLength a) (glTwist a) (z.1.1, z.2)).2) = w := rfl
  rw [this, mul_inv_cancel₀ hw0, mul_one]

/-- **`Φ_a` in the holomorphic coordinates of the three pieces** (the complex structure `j(a)` of
`S_a` is that of the pieces, glued by `nodeSa_gluing_relation`):
* on the core of the first sphere, `Φ_a` is the identity of `S²`;
* on the core of the second sphere, in the chart `σ₁` there (centred at `-e₂`, the point
  `w = ∞`) and the chart `χ` on `S²`, it is the linear map `ζ ↦ c(a) ζ`;
* on `Z_a`, in the coordinate `s + it` and the chart `χ`, it is the entire function
  `ζ ↦ e^{-2π(ζ + 1)}`. -/
theorem nodeSa_Phi_charts :
    (∀ p hp, nodeSa_Phi a (Sum.inl (nodeSa_core1 p hp)) = p) ∧
    (∀ p hp, nodeU_chart (nodeSa_Phi a (Sum.inl (nodeSa_core2 p hp))) = nodeSa_c a * sig p) ∧
    (∀ (s t : ℝ) (hs : s ∈ Icc 0 (glLength a)),
      nodeU_chart (nodeSa_Phi a (Sum.inr (⟨s, hs⟩, (t : S1)))) =
        Complex.exp (-2 * Real.pi * ((s + t * Complex.I : ℂ) + 1))) ∧
    Differentiable ℂ (fun ζ : ℂ => Complex.exp (-2 * Real.pi * (ζ + 1))) := by
  refine ⟨fun _ _ => rfl, fun p hp => nodeSa_chi_chi_symm _, fun s t hs => ?_, by fun_prop⟩
  rw [nodeSa_Phi_cyl, nodeSa_chi_chi_symm]
  change nodeU_ep (s, (t : S1)) = _
  rw [nodeSa_ep_real]
  congr 1
  ring

end Phi

/-! ## 4. The normalizing Möbius map -/

section Mob

variable (c : ℂ)

/-- `M_c(z) = (1 - i)(z - c) / ((1 - c)(z - i))`, the Möbius map with `c ↦ 0`, `1 ↦ 1`, `i ↦ ∞`
(and `∞ ↦ (1 - i)/(1 - c)`, `nodeSa_Minf`). -/
def nodeSa_M (z : ℂ) : ℂ := (1 - Complex.I) * (z - c) / ((1 - c) * (z - Complex.I))

/-- `M_c(∞)`. -/
def nodeSa_Minf : ℂ := (1 - Complex.I) / (1 - c)

/-- `M_c⁻¹(w) = (i w (1 - c) - c (1 - i)) / (w (1 - c) - (1 - i))`. -/
def nodeSa_Minv (w : ℂ) : ℂ :=
  (Complex.I * w * (1 - c) - c * (1 - Complex.I)) / (w * (1 - c) - (1 - Complex.I))

/-- **The Möbius map `M_c` as a map of `S²`**, read in `χ`; `i = χ(e₁) ↦ -e₂` and `-e₂ ↦ M_c(∞)`. -/
def nodeSa_mob (y : S2) : S2 :=
  if y = -pt 2 then nodeU_chart.symm (nodeSa_Minf c)
  else if y = pt 1 then -pt 2
  else nodeU_chart.symm (nodeSa_M c (nodeU_chart y))

/-- Its inverse. -/
def nodeSa_mobInv (y : S2) : S2 :=
  if y = -pt 2 then pt 1
  else if nodeU_chart y = nodeSa_Minf c then -pt 2
  else nodeU_chart.symm (nodeSa_Minv c (nodeU_chart y))

variable {c}

lemma nodeSa_one_sub_I_ne : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

lemma nodeSa_chi_eq_I_iff {y : S2} (hy : y ≠ -pt 2) : nodeU_chart y = Complex.I ↔ y = pt 1 := by
  constructor
  · intro h; rw [← nodeSa_chi_symm_chi hy, h, nodeSa_chi_symm_I]
  · rintro rfl; exact nodeU_chart_pt1

lemma nodeSa_mob_of {y : S2} (hy : y ≠ -pt 2) (h1 : y ≠ pt 1) :
    nodeSa_mob c y = nodeU_chart.symm (nodeSa_M c (nodeU_chart y)) := by
  simp [nodeSa_mob, hy, h1]

lemma nodeSa_mob_neg : nodeSa_mob c (-pt 2) = nodeU_chart.symm (nodeSa_Minf c) := by
  simp [nodeSa_mob]

lemma nodeSa_mob_pt1 : nodeSa_mob c (pt 1) = -pt 2 := by
  simp [nodeSa_mob, pt_ne_neg 1]

variable (hc1 : c ≠ 1) (hcI : c ≠ Complex.I)
include hc1 hcI

lemma nodeSa_M_ne_Minf {z : ℂ} (hz : z ≠ Complex.I) : nodeSa_M c z ≠ nodeSa_Minf c := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have h2 : z - Complex.I ≠ 0 := sub_ne_zero.2 hz
  unfold nodeSa_M nodeSa_Minf
  intro h
  rw [div_eq_div_iff (mul_ne_zero h1 h2) h1] at h
  apply hcI
  have : (1 - Complex.I) * (1 - c) * (Complex.I - c) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 nodeSa_one_sub_I_ne
    · exact absurd h4 h1
  · exact (sub_eq_zero.1 h3).symm

lemma nodeSa_Minv_ne_I (w : ℂ) : nodeSa_Minv c w ≠ Complex.I := by
  unfold nodeSa_Minv
  intro h
  by_cases hd : w * (1 - c) - (1 - Complex.I) = 0
  · rw [hd, div_zero] at h; exact Complex.I_ne_zero h.symm
  rw [div_eq_iff hd] at h
  apply hcI
  have : (1 - Complex.I) * (Complex.I - c) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h3 | h3
  · exact absurd h3 nodeSa_one_sub_I_ne
  · exact (sub_eq_zero.1 h3).symm

lemma nodeSa_Minv_M {z : ℂ} (hz : z ≠ Complex.I) : nodeSa_Minv c (nodeSa_M c z) = z := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have h2 : z - Complex.I ≠ 0 := sub_ne_zero.2 hz
  have h3 : Complex.I - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcI)
  have hden : nodeSa_M c z * (1 - c) - (1 - Complex.I) =
      (1 - Complex.I) * (Complex.I - c) / (z - Complex.I) := by
    unfold nodeSa_M; field_simp; ring
  have hnum : Complex.I * nodeSa_M c z * (1 - c) - c * (1 - Complex.I) =
      (1 - Complex.I) * (Complex.I - c) * z / (z - Complex.I) := by
    unfold nodeSa_M; field_simp; ring
  unfold nodeSa_Minv
  rw [hden, hnum]
  have h4 : (1 - Complex.I) * (Complex.I - c) ≠ 0 := mul_ne_zero nodeSa_one_sub_I_ne h3
  have h5 := nodeSa_one_sub_I_ne
  field_simp

lemma nodeSa_M_Minv {w : ℂ} (hw : w ≠ nodeSa_Minf c) : nodeSa_M c (nodeSa_Minv c w) = w := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have h3 : Complex.I - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcI)
  have hd : w * (1 - c) - (1 - Complex.I) ≠ 0 := by
    intro h; apply hw; unfold nodeSa_Minf; rw [eq_div_iff h1]; linear_combination h
  have e1 : nodeSa_Minv c w - c =
      w * (1 - c) * (Complex.I - c) / (w * (1 - c) - (1 - Complex.I)) := by
    unfold nodeSa_Minv; field_simp; ring
  have e2 : nodeSa_Minv c w - Complex.I =
      (1 - Complex.I) * (Complex.I - c) / (w * (1 - c) - (1 - Complex.I)) := by
    unfold nodeSa_Minv; field_simp; ring
  unfold nodeSa_M
  rw [e1, e2]
  have h4 := nodeSa_one_sub_I_ne
  field_simp

lemma nodeSa_mobInv_mob (y : S2) : nodeSa_mobInv c (nodeSa_mob c y) = y := by
  by_cases hy : y = -pt 2
  · subst hy
    rw [nodeSa_mob_neg]
    simp [nodeSa_mobInv, nodeSa_chi_symm_ne, nodeSa_chi_chi_symm]
  by_cases h1 : y = pt 1
  · subst h1
    rw [nodeSa_mob_pt1]
    simp [nodeSa_mobInv]
  have hz : nodeU_chart y ≠ Complex.I := fun h => h1 ((nodeSa_chi_eq_I_iff hy).1 h)
  rw [nodeSa_mob_of hy h1]
  simp only [nodeSa_mobInv, nodeSa_chi_symm_ne, if_false, nodeSa_chi_chi_symm,
    nodeSa_M_ne_Minf hc1 hcI hz, nodeSa_Minv_M hc1 hcI hz, nodeSa_chi_symm_chi hy]

lemma nodeSa_mob_mobInv (y : S2) : nodeSa_mob c (nodeSa_mobInv c y) = y := by
  by_cases hy : y = -pt 2
  · subst hy
    simp only [nodeSa_mobInv, if_true]
    exact nodeSa_mob_pt1
  by_cases h1 : nodeU_chart y = nodeSa_Minf c
  · simp only [nodeSa_mobInv, hy, h1, if_false, if_true]
    rw [nodeSa_mob_neg, ← h1, nodeSa_chi_symm_chi hy]
  simp only [nodeSa_mobInv, hy, h1, if_false]
  have hne : nodeU_chart.symm (nodeSa_Minv c (nodeU_chart y)) ≠ pt 1 := by
    intro h
    have := congrArg nodeU_chart h
    rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this
    exact nodeSa_Minv_ne_I hc1 hcI _ this
  rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) hne, nodeSa_chi_chi_symm, nodeSa_M_Minv hc1 hcI h1,
    nodeSa_chi_symm_chi hy]

/-- **`M_c` is a bijection of `S²`.** -/
theorem nodeSa_mob_bijective : Bijective (nodeSa_mob c) :=
  ⟨Function.LeftInverse.injective (nodeSa_mobInv_mob hc1 hcI),
    Function.RightInverse.surjective (nodeSa_mob_mobInv hc1 hcI)⟩

omit hcI in
lemma nodeSa_M_one : nodeSa_M c 1 = 1 := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  unfold nodeSa_M
  rw [div_eq_one_iff_eq (mul_ne_zero h1 nodeSa_one_sub_I_ne)]
  ring

omit hcI in
lemma nodeSa_M_self : nodeSa_M c c = 0 := by
  simp [nodeSa_M]

omit hcI in
/-- `M_c(-ic) = κ(c)`: the cross-ratio. -/
lemma nodeSa_M_neg_I_mul (hcm : c ≠ -1) : nodeSa_M c (-Complex.I * c) = nodeSa_kappa c := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have h2 : (1 : ℂ) + c ≠ 0 := fun h => hcm (by linear_combination h)
  unfold nodeSa_M nodeSa_kappa
  have h3 : (1 - c) * (-Complex.I * c - Complex.I) ≠ 0 := by
    refine mul_ne_zero h1 ?_
    rw [show -Complex.I * c - Complex.I = -Complex.I * (1 + c) by ring]
    exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h2
  have h4 : (1 : ℂ) - c ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - c ^ 2 = (1 - c) * (1 + c) by ring]; exact mul_ne_zero h1 h2
  rw [div_eq_div_iff h3 h4]
  linear_combination (-(c - c ^ 3)) * Complex.I_sq

omit hcI in
/-- **`M_c` is holomorphic, read in the charts `χ`, `σ₁` of `S²`**: away from `e₁` and `-e₂` it is
`z ↦ M_c(z)` in `χ`; near `e₁` (where `χ = i ↦ ∞`) it is `z ↦ 1/M_c(z)` from `χ` to `σ₁`; near
`-e₂` (`z = ∞`) it is `ζ ↦ M_c(1/ζ)` from `σ₁` to `χ`; all three are rational functions,
complex differentiable on the respective domains. -/
theorem nodeSa_mob_charts :
    (∀ y, y ≠ -pt 2 → y ≠ pt 1 →
      nodeU_chart (nodeSa_mob c y) = nodeSa_M c (nodeU_chart y)) ∧
    (∀ y, y ≠ -pt 2 → nodeU_chart y ≠ c →
      sig (nodeSa_mob c y) = (1 - c) * (nodeU_chart y - Complex.I) /
        ((1 - Complex.I) * (nodeU_chart y - c))) ∧
    (∀ ζ : ℂ, ζ ≠ -Complex.I →
      nodeU_chart (nodeSa_mob c (sig.symm ζ)) = (1 - Complex.I) * (1 - c * ζ) /
        ((1 - c) * (1 - Complex.I * ζ))) ∧
    (∀ z, z ≠ Complex.I → DifferentiableAt ℂ (nodeSa_M c) z) ∧
    (∀ z, z ≠ c → DifferentiableAt ℂ
      (fun z => (1 - c) * (z - Complex.I) / ((1 - Complex.I) * (z - c))) z) ∧
    (∀ ζ : ℂ, ζ ≠ -Complex.I → DifferentiableAt ℂ
      (fun ζ => (1 - Complex.I) * (1 - c * ζ) / ((1 - c) * (1 - Complex.I * ζ))) ζ) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  refine ⟨fun y hy h1' => by rw [nodeSa_mob_of hy h1', nodeSa_chi_chi_symm], ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy hyc
    by_cases hp : y = pt 1
    · subst hp
      rw [nodeSa_mob_pt1, nodeSa_sig_neg_pt2, nodeU_chart_pt1]
      simp
    have hz : nodeU_chart y ≠ Complex.I := fun h => hp ((nodeSa_chi_eq_I_iff hy).1 h)
    have hM0 : nodeSa_M c (nodeU_chart y) ≠ 0 := by
      unfold nodeSa_M
      exact div_ne_zero (mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 hyc))
        (mul_ne_zero h1 (sub_ne_zero.2 hz))
    have hne2 : nodeU_chart.symm (nodeSa_M c (nodeU_chart y)) ≠ pt 2 := by
      intro h
      have := congrArg nodeU_chart h
      rw [nodeSa_chi_chi_symm, holChart_neg_pt2] at this
      exact hM0 this
    rw [nodeSa_mob_of hy hp, nodeSa_sig_eq_inv (nodeSa_chi_symm_ne _) hne2, nodeSa_chi_chi_symm]
    unfold nodeSa_M
    rw [inv_div]
  · intro ζ hζ
    by_cases h0 : ζ = 0
    · subst h0
      rw [nodeSa_sig_symm_zero, nodeSa_mob_neg, nodeSa_chi_chi_symm]
      simp [nodeSa_Minf]
    have hy : sig.symm ζ = nodeU_chart.symm ζ⁻¹ := (nodeSa_chi_symm_inv h0).symm
    have hzI : ζ⁻¹ ≠ Complex.I := by
      intro h; apply hζ
      rw [← inv_inv ζ, h, Complex.inv_I]
    have hp : nodeU_chart.symm ζ⁻¹ ≠ pt 1 := by
      intro h
      have := congrArg nodeU_chart h
      rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this
      exact hzI this
    rw [hy, nodeSa_mob_of (nodeSa_chi_symm_ne _) hp, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm]
    have h3 : 1 - Complex.I * ζ ≠ 0 := by
      intro h; apply hζ
      have : Complex.I * ζ = 1 := by linear_combination -h
      calc ζ = -Complex.I * (Complex.I * ζ) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I := by rw [this, mul_one]
    unfold nodeSa_M
    have h4 : ζ⁻¹ - Complex.I ≠ 0 := sub_ne_zero.2 hzI
    field_simp
  · intro z hz
    unfold nodeSa_M
    exact ((differentiableAt_id.sub_const c).const_mul _).div
      ((differentiableAt_id.sub_const _).const_mul _) (mul_ne_zero h1 (sub_ne_zero.2 hz))
  · intro z hz
    exact ((differentiableAt_id.sub_const _).const_mul _).div
      ((differentiableAt_id.sub_const c).const_mul _)
      (mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 hz))
  · intro ζ hζ
    have h3 : 1 - Complex.I * ζ ≠ 0 := by
      intro h; apply hζ
      have : Complex.I * ζ = 1 := by linear_combination -h
      calc ζ = -Complex.I * (Complex.I * ζ) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I := by rw [this, mul_one]
    exact (((differentiableAt_id.const_mul c).const_sub 1).const_mul _).div
      (((differentiableAt_id.const_mul _).const_sub 1).const_mul _) (mul_ne_zero h1 h3)

end Mob

/-! ## 5. The Riemann surface `S_a` with its four marked points -/

section Surface

variable {a : ℂ}

lemma nodeSa_c_ne_one (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : nodeSa_c a ≠ 1 := by
  intro h; have := nodeSa_norm_c_lt ha0 ha; rw [h, norm_one] at this; norm_num at this

lemma nodeSa_c_ne_neg_one (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : nodeSa_c a ≠ -1 := by
  intro h; have := nodeSa_norm_c_lt ha0 ha; rw [h, norm_neg, norm_one] at this; norm_num at this

lemma nodeSa_c_ne_I (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : nodeSa_c a ≠ Complex.I := by
  intro h; have := nodeSa_norm_c_lt ha0 ha; rw [h, Complex.norm_I] at this; norm_num at this

variable (a) in
/-- **The identification `Ψ_a = M_{c(a)} ∘ Φ_a : S_a → S²`**: the gluing identification followed by
the Möbius map sending the images of the first three marked points to `e₀, -e₂, e₂`. -/
def nodeSa_Psi : nodeU_Sa nodeU_stdDisks (glLength a) → S2 := nodeSa_mob (nodeSa_c a) ∘ nodeSa_Phi a

/-- **`Ψ_a` is a bijection** for `0 < |a| < 1/2`. -/
theorem nodeSa_Psi_bijective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : Bijective (nodeSa_Psi a) :=
  (nodeSa_mob_bijective (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).comp
    (nodeSa_Phi_bijective ha0 ha)

variable (a) in
/-- **The marked points of `S_a` on the Riemann sphere**: in the coordinate `χ`, they are
`1, ∞, 0, κ(c(a))`, with `κ(c) = -2ic/(1 - c²)` the cross-ratio (`nodeSa_Psi_marked`). -/
def nodeSa_marked : Fin 4 → S2 :=
  ![pt 0, -pt 2, pt 2, nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))]

/-- **The marked points `M_a` of `S_a` go to `e₀, -e₂, e₂, χ⁻¹(κ(c(a)))`**: before the Möbius
normalization they are `χ⁻¹` of `1, i, c(a), -i c(a)` (`e₀, e₁` of the first sphere, and `e₀, e₁` of
the second sphere at `w = 1, i`, i.e. `z = c(a)/w`). -/
theorem nodeSa_Psi_marked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (i : Fin 4) :
    nodeSa_Psi a (nodeU_markedSa nodeU_stdDisks (glLength a) i) = nodeSa_marked a i := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hcm := nodeSa_c_ne_neg_one ha0 ha
  fin_cases i
  · change nodeSa_mob (nodeSa_c a) (pt 0) = pt 0
    rw [nodeSa_mob_of (pt_ne_neg 0) (fun h => absurd (pt_injective h) (by decide)),
      nodeU_chart_pt0, nodeSa_M_one hc1, nodeSa_chi_symm_one]
  · exact nodeSa_mob_pt1
  · change nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 0))) = pt 2
    rw [nodeSa_sig_pt0, mul_one]
    have hne : nodeU_chart.symm (nodeSa_c a) ≠ pt 1 := by
      intro h; have := congrArg nodeU_chart h
      rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this; exact hcI this
    rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) hne, nodeSa_chi_chi_symm, nodeSa_M_self hc1,
      nodeSa_chi_symm_zero]
  · change nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig (pt 1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))
    rw [nodeSa_sig_pt1]
    have hne : nodeU_chart.symm (nodeSa_c a * -Complex.I) ≠ pt 1 := by
      intro h; have := congrArg nodeU_chart h
      rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this
      apply hcm
      have h2 : Complex.I * Complex.I * nodeSa_c a = -Complex.I * Complex.I := by
        linear_combination (-Complex.I) * this
      linear_combination -h2 + (nodeSa_c a + 1) * Complex.I_sq
    rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) hne, nodeSa_chi_chi_symm, mul_comm,
      nodeSa_M_neg_I_mul hc1 hcm]

theorem nodeSa_marked_injective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : Injective (nodeSa_marked a) :=
  fun i j h => nodeU_markedSa_injective _ _ ((nodeSa_Psi_bijective ha0 ha).1
    (by rw [nodeSa_Psi_marked ha0 ha, nodeSa_Psi_marked ha0 ha, h]))

variable (a) in
/-- **The glued surface `S_a = (S_a, j(a), M_a, ∅)` as a noded Riemann surface** (Memoir pp. 13,
20, 63), for `0 < |a| < 1/2`: the Riemann sphere `(S², j)` with the marked points
`nodeSa_marked a`, the image of `M_a` under the identification `Ψ_a` (`nodeSa_Psi_marked`); the
single nodal pair has been glued, so `D_a = ∅`.  Its complex structure is that of the three pieces
of `S_a`, transported by `Ψ_a`, which is holomorphic in their coordinates (`nodeSa_Phi_charts`,
`nodeSa_mob_charts`). -/
def nodeSa_surf (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : NodalSurface 4 where
  S := S2
  j := jStd
  marked := ⟨nodeSa_marked a, nodeSa_marked_injective ha0 ha⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

end Surface

/-! ## 6. Isomorphisms of the glued surfaces -/

section Iso

lemma nodeSa_sig_symm_one : sig.symm 1 = pt 0 := by
  rw [← nodeSa_sig_pt0]
  exact sig.left_inv ((mem_sig_source_iff _).2 pt0_ne_pt2)

/-- **A `j`-preserving diffeomorphism of `S²` fixing `e₀`, `-e₂` and `e₂` is the identity**
(Liouville: in the chart `σ₁` it is affine, `chartMap_affine`, and it fixes `σ₁(-e₂) = 0` and
`σ₁(e₀) = 1`). -/
theorem nodeSa_eq_id_of_fix {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (h0 : ψ (pt 0) = pt 0) (hn : ψ (-pt 2) = -pt 2) (h2 : ψ (pt 2) = pt 2)
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x)) (x : S2) : ψ x = x := by
  obtain ⟨α, b, hab⟩ := chartMap_affine h2 hholo
  have e0 : chartMap ψ 0 = 0 := by
    unfold chartMap; rw [nodeSa_sig_symm_zero, hn, nodeSa_sig_neg_pt2]
  have e1 : chartMap ψ 1 = 1 := by
    unfold chartMap; rw [nodeSa_sig_symm_one, h0, nodeSa_sig_pt0]
  have hb : b = 0 := by
    have := hab 0; rw [e0, zero_mul, add_zero] at this; exact this.symm
  have hα : α = 1 := by
    have := hab 1; rw [e1, hb, zero_add, one_mul] at this; exact this.symm
  by_cases hx : x = pt 2
  · rw [hx, h2]
  · have hxs := (mem_sig_source_iff x).2 hx
    have h := hab (sig x)
    rw [hα, hb, zero_add, mul_one] at h
    unfold chartMap at h
    rw [sig.left_inv hxs] at h
    exact sig.injOn (mem_source_of_injective (ψ := ⇑ψ) ψ.injective h2 hxs) hxs h

variable {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}

/-- **An isomorphism `S_a → S_{a'}` of noded Riemann surfaces exists only for `a' = a`, and it
is the identity** (Definition 2.12, third condition, and Definition 3.6 (10), at this family:
`G = {1}`, `g_a = 1_a`).  It fixes `e₀, -e₂, e₂`, the images of the first three marked points, so
it is the identity (`nodeSa_eq_id_of_fix`); it maps the fourth marked point `χ⁻¹(κ(c(a)))` to
`χ⁻¹(κ(c(a')))`, so the cross-ratios agree and `a = a'` (`nodeSa_kappa_c_injective`). -/
theorem nodeSa_iso_eq (f : (nodeSa_surf a ha0 ha).Iso (nodeSa_surf a' ha0' ha')) :
    a = a' ∧ ∀ x, f.φ x = x := by
  have hid : ∀ x, f.φ x = x :=
    nodeSa_eq_id_of_fix (ψ := f.φ) (f.marked 0) (f.marked 1) (f.marked 2) f.holo
  refine ⟨?_, hid⟩
  have h3 : f.φ (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a')) := f.marked 3
  have h4 := (hid (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a)))).symm.trans h3
  exact nodeSa_kappa_c_injective ha0 ha ha0' ha' (nodeU_chart_symm_injective h4)

/-- Every automorphism of `S_a` is the identity. -/
theorem nodeSa_iso_eq_refl (f : (nodeSa_surf a ha0 ha).Iso (nodeSa_surf a ha0 ha)) :
    f = NodalSurface.Iso.refl _ :=
  NodalSurface.Iso.ext fun x => (nodeSa_iso_eq f).2 x

instance nodeSa_subsingleton_iso :
    Subsingleton ((nodeSa_surf a ha0 ha).Iso (nodeSa_surf a ha0 ha)) :=
  ⟨fun f g => (nodeSa_iso_eq_refl f).trans (nodeSa_iso_eq_refl g).symm⟩

/-- `S_a` is stable (Definition 1.3): its automorphism group is trivial. -/
theorem nodeSa_isStable : (nodeSa_surf a ha0 ha).IsStable := Finite.of_subsingleton

/-- `S_a` (`a ≠ 0`, no nodes) and the nodal surface `S₀ = twoSpheres` (one nodal pair) are not
isomorphic. -/
theorem nodeSa_not_iso_twoSpheres (f : (nodeSa_surf a ha0 ha).Iso twoSpheres) : False := by
  have hmem : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  rw [← f.nodes] at hmem
  obtain ⟨p, hp, -⟩ := hmem
  exact hp

end Iso

/-! ## 7. The family over `B_{1/2}` -/

section Family

/-- **The family `a ↦ α_a = (S_a, j(a), M_a, D_a)` over `|a| < 1/2`** at the node of
`twoSpheres`: `S₀ = twoSpheres` and `S_a = nodeSa_surf a` for `a ≠ 0`. -/
def nodeSa_family (a : ℂ) (ha : ‖a‖ < 1 / 2) : NodalSurface 4 :=
  if h : a = 0 then twoSpheres else nodeSa_surf a h ha

/-- **Definition 2.12, third condition (and Definition 3.6 (10)) for the family `a ↦ α_a`**:
`G = {1}`; if `α_a ≅ α_{a'}` for `|a|, |a'| < 1/2`, then `a' = a`, and every automorphism of
`α_a` is the identity `1_a`. -/
theorem memoir_definition_2_12_three_node {a a' : ℂ} (ha : ‖a‖ < 1 / 2) (ha' : ‖a'‖ < 1 / 2) :
    (Nonempty ((nodeSa_family a ha).Iso (nodeSa_family a' ha')) → a = a') ∧
      ∀ f : (nodeSa_family a ha).Iso (nodeSa_family a ha), f = NodalSurface.Iso.refl _ := by
  constructor
  · rintro ⟨f⟩
    unfold nodeSa_family at f
    by_cases h0 : a = 0 <;> by_cases h0' : a' = 0
    · rw [h0, h0']
    · rw [dif_pos h0, dif_neg h0'] at f
      exact (nodeSa_not_iso_twoSpheres f.symm).elim
    · rw [dif_neg h0, dif_pos h0'] at f
      exact (nodeSa_not_iso_twoSpheres f).elim
    · rw [dif_neg h0, dif_neg h0'] at f
      exact (nodeSa_iso_eq f).1
  · intro f
    have : Subsingleton ((nodeSa_family a ha).Iso (nodeSa_family a ha)) := by
      unfold nodeSa_family
      split
      · exact nodeU_subsingleton_iso
      · exact nodeSa_subsingleton_iso
    exact Subsingleton.elim _ _

end Family

end GWMemoir
