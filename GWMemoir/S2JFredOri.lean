import GWMemoir.S2JFredTh
import GWMemoir.NodeKT2Chart

/-!
# The frame `Θ = ½ (1 − j J)` is invertible for the frozen structures

For the frozen structures `J = Ψ_κ^* j` of `GWMemoir.NodeKTFreeze` (`nodeKT_jFrozen`) the frame
`Θ(y) = ½ (1 − j(y) J(y))` of `GWMemoir.S2DegLin.S2J.s2Th` is invertible at every point of `S²`
(`s2ThUnit_jFrozen`).  In the chart `χ` the structure is `v ↦ μ v + ν v̄`
(`GWMemoir.nodeKT2_jFrozen_chart`), and

  `w − i (μ w + ν w̄) = 2 ā (a w + b w̄) / D`,

with `Dψ_κ v = a v + b v̄` and `D = |a|² − |b|²` (`s2_one_sub_I_jstar`).  The Jacobian `D` does
not vanish (`GWMemoir.nodeKT2_D_ne`), is continuous and equals `1` far out; as `ℂ` is
connected, `D > 0` everywhere (`s2JacR_pos`), so `a ≠ 0` and the map above is injective.  Near
`∞` the structure is `j` and `Θ = 1`.

* `s2_isUnit_of_injective`;
* `s2JacR`, `s2JacR_eq`, `continuous_s2JacR`, `s2JacR_far`, **`s2JacR_pos`**, `nodeKS_a_ne`;
* `s2_one_sub_I_jstar`, `s2_jstar_inj`;
* **`s2ThUnit_jFrozen`**.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-- An injective endomorphism of `E2` is a unit. -/
lemma s2_isUnit_of_injective {L : E2 →L[ℝ] E2} (h : Injective L) : IsUnit L :=
  ⟨(LinearEquiv.ofInjectiveEndo (L : E2 →ₗ[ℝ] E2) h).toContinuousLinearEquiv.toUnit,
    ContinuousLinearMap.ext fun _ => rfl⟩

section Frozen

variable {κ₀ : ℂ} {h0 : κ₀ ≠ 0} {h1 : κ₀ ≠ 1} {κ : ℂ}

variable (h0 h1 κ) in
/-- The Jacobian `|a|² − |b|²` of `ψ_κ`, as a real function. -/
def s2JacR (z : ℂ) : ℝ :=
  Complex.normSq (nodeKS_a h0 h1 κ z) - Complex.normSq (nodeKS_b h0 h1 κ z)

lemma s2JacR_eq (z : ℂ) : nodeKS_D h0 h1 κ z = (s2JacR h0 h1 κ z : ℂ) := by
  simp only [nodeKS_D, s2JacR, Complex.mul_conj, Complex.ofReal_sub]

lemma continuous_s2JacR : Continuous (s2JacR h0 h1 κ) := by
  have hf := (nodeKS_beta_contDiff h0 h1).continuous_fderiv (by simp)
  have c1 : Continuous fun z => (fderiv ℝ (nodeKS_beta h0 h1) z 1 : ℂ) :=
    Complex.continuous_ofReal.comp (hf.clm_apply continuous_const)
  have cI : Continuous fun z => (fderiv ℝ (nodeKS_beta h0 h1) z Complex.I : ℂ) :=
    Complex.continuous_ofReal.comp (hf.clm_apply continuous_const)
  have ca : Continuous (nodeKS_a h0 h1 κ) := by
    unfold nodeKS_a nodeKS_bz
    exact continuous_const.add (continuous_const.mul
      (continuous_const.mul (c1.sub (continuous_const.mul cI))))
  have cb : Continuous (nodeKS_b h0 h1 κ) := by
    unfold nodeKS_b nodeKS_bzb
    exact continuous_const.mul (continuous_const.mul (c1.add (continuous_const.mul cI)))
  exact (Complex.continuous_normSq.comp ca).sub (Complex.continuous_normSq.comp cb)

/-- Far out `ψ_κ` is the identity and the Jacobian is `1`. -/
lemma s2JacR_far : s2JacR h0 h1 κ ((‖κ₀‖ + nodeKS_r κ₀ + 1 : ℝ) : ℂ) = 1 := by
  set R := ‖κ₀‖ + nodeKS_r κ₀
  have hR : 0 < R := nodeKT_R_pos h0 h1
  set z₁ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz₁ : R < ‖z₁‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hev : nodeKS_beta h0 h1 =ᶠ[𝓝 z₁] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₁] with w hw
    exact nodeKS_bump_far h0 h1 (le_of_lt hw)
  have hd : fderiv ℝ (nodeKS_beta h0 h1) z₁ = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  change s2JacR h0 h1 κ z₁ = 1
  simp only [s2JacR, nodeKS_a, nodeKS_b, nodeKS_bz, nodeKS_bzb, hd,
    zero_apply]
  simp

variable (hκ : ‖κ - κ₀‖ < nodeKT_eps h0 h1)

include hκ in
/-- **The Jacobian of `ψ_κ` is positive**: it does not vanish, is continuous, equals `1` far
out, and `ℂ` is connected. -/
lemma s2JacR_pos (z : ℂ) : 0 < s2JacR h0 h1 κ z := by
  by_contra hneg
  replace hneg := not_lt.1 hneg
  have hmem : (0 : ℝ) ∈ Icc (s2JacR h0 h1 κ z)
      (s2JacR h0 h1 κ ((‖κ₀‖ + nodeKS_r κ₀ + 1 : ℝ) : ℂ)) := by
    rw [s2JacR_far]; exact ⟨hneg, zero_le_one⟩
  obtain ⟨w, hw⟩ := intermediate_value_univ z _ continuous_s2JacR hmem
  apply nodeKT2_D_ne hκ w
  rw [s2JacR_eq, hw, Complex.ofReal_zero]

include hκ in
lemma nodeKS_a_ne (z : ℂ) : nodeKS_a h0 h1 κ z ≠ 0 := by
  intro ha
  have h := s2JacR_pos hκ z
  rw [s2JacR, ha, Complex.normSq_zero, zero_sub] at h
  linarith [Complex.normSq_nonneg (nodeKS_b h0 h1 κ z)]

include hκ in
/-- `w − i j*(κ) w = 2 ā (a w + b w̄) / D`. -/
lemma s2_one_sub_I_jstar (z w : ℂ) :
    w - Complex.I * nodeKS_jstar h0 h1 κ z w =
      2 * (starRingEnd ℂ) (nodeKS_a h0 h1 κ z) *
        (nodeKS_a h0 h1 κ z * w + nodeKS_b h0 h1 κ z * (starRingEnd ℂ) w) /
          nodeKS_D h0 h1 κ z := by
  have hD := nodeKT2_D_ne hκ z
  have hDdef : nodeKS_D h0 h1 κ z = nodeKS_a h0 h1 κ z * (starRingEnd ℂ) (nodeKS_a h0 h1 κ z) -
      nodeKS_b h0 h1 κ z * (starRingEnd ℂ) (nodeKS_b h0 h1 κ z) := rfl
  rw [nodeKS_jstar_apply, nodeKS_mu, nodeKS_nu]
  set D := nodeKS_D h0 h1 κ z
  field_simp
  rw [hDdef]
  ring_nf
  rw [Complex.I_sq]
  ring

include hκ in
/-- `w ↦ w − i j*(κ) w` is injective. -/
lemma s2_jstar_inj (z w : ℂ) (h : w - Complex.I * nodeKS_jstar h0 h1 κ z w = 0) : w = 0 := by
  have hD := nodeKT2_D_ne hκ z
  have ha := nodeKS_a_ne hκ z
  rw [s2_one_sub_I_jstar hκ] at h
  set a := nodeKS_a h0 h1 κ z
  set b := nodeKS_b h0 h1 κ z
  have hca : (starRingEnd ℂ) a ≠ 0 := (map_ne_zero _).2 ha
  have hX : a * w + b * (starRingEnd ℂ) w = 0 := by
    rcases div_eq_zero_iff.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (mul_ne_zero two_ne_zero hca)
      · exact h
    · exact absurd h hD
  have hcX := congrArg (starRingEnd ℂ) hX
  simp only [map_add, map_mul, Complex.conj_conj, map_zero] at hcX
  have hDw : nodeKS_D h0 h1 κ z * w = 0 := by
    have hDdef : nodeKS_D h0 h1 κ z = a * (starRingEnd ℂ) a - b * (starRingEnd ℂ) b := rfl
    rw [hDdef]
    linear_combination (starRingEnd ℂ) a * hX - b * hcX
  exact (mul_eq_zero.1 hDw).resolve_left hD

include hκ in
/-- **`Θ = ½ (1 − j J)` is invertible at every point for `J = Ψ_κ^* j`.** -/
theorem s2ThUnit_jFrozen : S2ThUnit (nodeKT_jFrozen hκ) := by
  intro y
  refine s2_isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have e : s2Th (nodeKT_jFrozen hκ) y v =
      (1 / 2 : ℝ) • (v - jStdMap y ((nodeKT_jFrozen hκ).J y v)) := rfl
  rw [e] at hv
  have hv' : v - jStdMap y ((nodeKT_jFrozen hκ).J y v) = 0 :=
    (smul_eq_zero.1 hv).resolve_left (by norm_num)
  by_cases hy : y = -pt 2
  · rw [nodeKT2_jFrozen_far hκ (Or.inl hy)] at hv'
    have hsq := congrArg (fun L => L v) (jStd.sq y)
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply] at hsq
    change v - jStd.J y (jStd.J y v) = 0 at hv'
    rw [hsq, sub_neg_eq_add, ← two_smul ℝ v, smul_eq_zero] at hv'
    exact hv'.resolve_left two_ne_zero
  · have hys : y ∈ (holChart (-1) (by norm_num)).source := (nodeSa_mem_chi_source_iff y).2 hy
    have h1 := congrArg (DsigS (-1) (by norm_num) y) hv'
    rw [map_sub, DsigS_j _ _ y hys, nodeKT2_jFrozen_chart hκ hy, map_zero] at h1
    have hw := s2_jstar_inj hκ _ _ h1
    have := DtauS_DsigS' (by norm_num) hys v
    rw [hw, map_zero] at this
    exact this.symm

end Frozen

end S2J

end S2DegLin

end GWMemoir
