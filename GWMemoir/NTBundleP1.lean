import GWMemoir.P1NCR
import GWMemoir.P1NGluReg
import GWMemoir.P1HolSec
import GWMemoir.NTBundle

/-!
# The glued centre of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` is not holomorphic over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50),
§3.1 (Definition 3.9, p. 70), (4.18) (p. 116), for Theorem 1.12 with genus `0`, three marked
points and `Q = ℙ¹ = S²`, in the chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)` of a
stratum `D_{ij}` (`GWMemoir.P1NodeGlue`), `u₀ = (id, e₂)` on `twoSpheres` (`p1NFold`).

The point `(a, 0)` of the chart lies in its retract `O` for every small `a`.  Its map is
`p1NMapSa L c β a 0 = M_c ∘ ⊕_a u₀ ∘ Ψ_a⁻¹`, and `⊕_a u₀` reads, in the chart `φ` of `S²` at
`e₂`, `y ↦ b(χ(y)) φ(y)`, `b` the cut-off of Theorem 2.49 in the neck (`p1NGl_eq_neck` with
`ζ = 0`): the identity of the main sphere cut off to the constant `e₂` across the neck.  This
map is not holomorphic, since a holomorphic map of `S²` that maps each `eᵢ` to itself and is
close to the identity is the identity (`GWMemoir.p1_hol_eq_id`), while `⊕_a u₀` takes the
value `e₂` at points of the neck other than `e₂`.

## Main results

* `nbGlC β a = ⊕_a u₀`; `nbGlC_eq`: `nbGlC β a y = φ⁻¹(b(χ(y)) φ(y))` for `y ≠ -e₂`;
  `nbGlC_far`: it is the identity at `-e₂` and on `‖φ‖ > 2 e^{-πR}`;
* `nbGlC_mdifferentiableAt`: it is differentiable at every point;
* `nb_norm_sub_le_phi`: `‖y - e₂‖ ≤ ‖φ(y)‖` (chord against stereographic length);
* `nbGlC_close_le`, `nb_exp_small`: for `0 < ‖a‖ < 1/2` it lies within `1/50` of the identity;
* `nbGlC_pt`: it maps each `eᵢ` to itself; `nbGlC_ne_id`: it is not the identity;
* **`nbGlC_not_holo`**: `∂̄_{jStd}(⊕_a u₀) ≠ 0` for `0 < ‖a‖ < 1/2`;
* `nbGlC_dbar_of_mob`: `∂̄(w ∘ Ψ_a⁻¹) = 0 → ∂̄ w = 0` (`Ψ_a` is holomorphic);
* **`p1NMapSa_zero_dbar_ne`**: for every local addition `L`, centre `c`, stratum `s` and
  cut-off `β`, and every `0 < ‖a‖ < 1/2`, the map of the chart over `(a, 0)` is not
  holomorphic: `∂̄_{jStd}(p1NMapSa L c β a 0) ≠ 0` on `S_a`;
* `p1NO_axis`: `(a, 0)` is a point of the retract `O` of the chart for `|a| < a₁`;
* **`nt_fill_glued_sphTree2`**: on the chart of `nt_exists_chart_sphTree2`, for
  `0 < ‖a‖ < min (ntA0 C) (1/2)`, `(a, 0)` is a zero of the filled section `ntFill C hcap 0` in
  its domain, while the map of the chart of `Z_{0,3}(ℙ¹)` over `(a, 0)` is not holomorphic.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Distances on `S²` read in the chart at `e₂` -/

section Dist

lemma nb_pt2_coe : ((pt 2 : S2) : E3) = EuclideanSpace.single 2 1 := rfl

/-- `|χ(y)|² (1 + y₂)² = y₀² + y₁²` for the holomorphic chart `χ = σ₋₁`. -/
lemma nb_norm_chi_sq {y : S2} (hy : y ≠ -pt 2) :
    ‖nodeU_chart y‖ ^ 2 * (1 + (y : E3) 2) ^ 2 = (y : E3) 0 ^ 2 + (y : E3) 1 ^ 2 := by
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have h1 : (-1 : ℝ) * (y : E3) 2 ≠ 1 := hs
  have hy2 : (1 + (y : E3) 2) ≠ 0 := fun h => h1 (by linarith)
  change ‖stereoC (-1) (y : E3)‖ ^ 2 * _ = _
  unfold stereoC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have e : ((y : E3) 0 : ℂ) - (-1 : ℝ) * Complex.I * ((y : E3) 1 : ℂ) =
      ⟨(y : E3) 0, (y : E3) 1⟩ := by
    apply Complex.ext <;> simp
  rw [e, Complex.sq_norm, Complex.normSq_mk]
  have : (1 - (-1 : ℝ) * (y : E3) 2) = 1 + (y : E3) 2 := by ring
  rw [this, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hy2), mul_one]
  ring

/-- `‖y - e₂‖² = 2 (1 - y₂)`. -/
lemma nb_norm_sub_pt2_sq (y : S2) : ‖(y : E3) - ((pt 2 : S2) : E3)‖ ^ 2 = 2 * (1 - (y : E3) 2) := by
  have hsq := S2_sq y
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  have p0 : ((pt 2 : S2) : E3) 0 = 0 := by simp [pt]
  have p1 : ((pt 2 : S2) : E3) 1 = 0 := by simp [pt]
  have p2 : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
  simp only [PiLp.sub_apply, p0, p1, p2, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **The chord to `e₂` is at most the length in the chart at `e₂`**: `‖y - e₂‖ ≤ ‖φ(y)‖`. -/
lemma nb_norm_sub_le_phi {y : S2} (hy : y ≠ -pt 2) :
    ‖(y : E3) - ((pt 2 : S2) : E3)‖ ≤ ‖φp y‖ := by
  have hs : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
  have h1 : (-1 : ℝ) * (y : E3) 2 ≠ 1 := hs
  have hsq := S2_sq y
  have h2le : (y : E3) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1), sq_nonneg ((y : E3) 2 - 1)]
  have h2ge : -1 ≤ (y : E3) 2 := by
    nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1), sq_nonneg ((y : E3) 2 + 1)]
  have hpos : 0 < 1 + (y : E3) 2 := by
    rcases h2ge.lt_or_eq with h | h
    · linarith
    · exact absurd (by rw [← h]; norm_num) h1
  rw [p1ng_norm_phi hy]
  have key : ‖(y : E3) - ((pt 2 : S2) : E3)‖ ^ 2 * (1 + (y : E3) 2) ^ 2 ≤
      (2 * ‖nodeU_chart y‖) ^ 2 * (1 + (y : E3) 2) ^ 2 := by
    have hc := nb_norm_chi_sq hy
    rw [nb_norm_sub_pt2_sq, mul_pow, mul_assoc (2 ^ 2 : ℝ), hc]
    nlinarith [mul_nonneg (sub_nonneg.2 h2le) (sub_nonneg.2 h2le), hpos]
  have h3 := le_of_mul_le_mul_right key (by positivity)
  nlinarith [norm_nonneg ((y : E3) - ((pt 2 : S2) : E3)), norm_nonneg (nodeU_chart y)]

end Dist


/-! ## 2. The glued centre `⊕_a u₀` -/

section Centre

variable (β : ℝ → ℝ) (a : ℂ)

/-- **The glued centre** `⊕_a u₀` on the sphere model of `S_a`, `u₀ = p1NFold`. -/
def nbGlC : S2 → S2 := p1NGl β a p1NFold

/-- `⊕_a exp_{u₀}(0) = ⊕_a u₀`, for every local addition. -/
lemma nbGlC_pre (L : LocalAddition E2 S2) : p1NGl β a (p1NPre L 0) = nbGlC β a := by
  rw [p1NPre_zero]; rfl

variable {β}

/-- **`⊕_a u₀` in the chart at `e₂`**: `⊕_a u₀(y) = φ⁻¹(b(χ(y)) φ(y))` for `y ≠ -e₂`. -/
lemma nbGlC_eq {y : S2} (hy : y ≠ -pt 2) :
    nbGlC β a y = (φp).symm (nodeSec_b β (glLength a) (nodeU_chart y) • φp y) := by
  unfold nbGlC p1NGl
  by_cases hb : nodeSec_b β (glLength a) (nodeU_chart y) = 1
  · rw [if_pos (Or.inr hb), hb, one_smul]
    exact (p1ng_symm_phi hy).symm
  · rw [if_neg (not_or.2 ⟨hy, hb⟩)]
    congr 1
    simp only [nodeSec_G, if_neg hy]
    split_ifs with h0
    · rw [h0, nodeSec_b, if_pos rfl, zero_smul]
      exact p1ng_phi_pt2
    · change nodeSec_b β (glLength a) (nodeU_chart y) • φp y +
          (1 - nodeSec_b β (glLength a) (nodeU_chart y)) • φp (pt 2) = _
      rw [p1ng_phi_pt2, smul_zero, add_zero]

/-- **Away from the neck `⊕_a u₀` is the identity**: at `-e₂` and on `‖φ‖ > 2 e^{-πR}`. -/
lemma nbGlC_far (hβ : IsCutoff β) {y : S2}
    (h : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) : nbGlC β a y = y :=
  p1NGl_of_far hβ a p1NFold h

/-- The cut-off `b` takes values in `[0, 1]`. -/
lemma nb_b_mem (hβ : IsCutoff β) (R : ℝ) (w : ℂ) : nodeSec_b β R w ∈ Icc (0 : ℝ) 1 := by
  unfold nodeSec_b
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hβ.mem _

/-- **`⊕_a u₀` is differentiable at every point.** -/
lemma nbGlC_mdifferentiableAt (hβ : IsCutoff β) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nbGlC β a) y := by
  by_cases hy : y = -pt 2
  · set K : Set S2 := {y | y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2 * Real.exp (-Real.pi * glLength a)}
    have hK : IsOpen Kᶜ := (p1ng_isClosed_disc _).isOpen_compl
    have hyK : y ∈ Kᶜ := fun h => h.1 hy
    refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK.mem_nhds hyK] with y' hy'
    refine nbGlC_far a hβ ?_
    by_cases h' : y' = -pt 2
    · exact Or.inl h'
    · exact Or.inr (not_le.1 fun hle => hy' ⟨h', hle⟩)
  · have hB := p1ng_contMDiffAt_bphi hβ (glLength a) hy
    have hS : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp).symm
        (nodeSec_b β (glLength a) (nodeU_chart y) • φp y) :=
      (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E2)) (pt 2 : S2)).contMDiffAt
        ((isOpen_extChartAt_target (pt 2 : S2)).mem_nhds (by rw [S2_target]; trivial))
    refine ((hS.comp y hB).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
    exact nbGlC_eq a hy'

/-- **`⊕_a u₀` moves no point by more than `4 e^{-πR}`.** -/
lemma nbGlC_close_le (hβ : IsCutoff β) (y : S2) :
    ‖(nbGlC β a y : E3) - (y : E3)‖ ≤ 4 * Real.exp (-Real.pi * glLength a) := by
  have h0 : 0 ≤ 4 * Real.exp (-Real.pi * glLength a) := by positivity
  by_cases hf : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖
  · rw [nbGlC_far a hβ hf, sub_self, norm_zero]; exact h0
  · obtain ⟨hy, hφ⟩ : y ≠ -pt 2 ∧ ‖φp y‖ ≤ 2 * Real.exp (-Real.pi * glLength a) := by
      push Not at hf; exact hf
    set b := nodeSec_b β (glLength a) (nodeU_chart y)
    have hb := nb_b_mem hβ (glLength a) (nodeU_chart y)
    rw [nbGlC_eq a hy]
    set z := (φp).symm (b • φp y)
    have hz : z ≠ -pt 2 := p1ng_symm_ne _
    have hφz : ‖φp z‖ ≤ ‖φp y‖ := by
      rw [p1ng_phi_symm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    have h1 := nb_norm_sub_le_phi hz
    have h2 := nb_norm_sub_le_phi hy
    calc ‖(z : E3) - (y : E3)‖
        = ‖((z : E3) - ((pt 2 : S2) : E3)) - ((y : E3) - ((pt 2 : S2) : E3))‖ := by
          congr 1; abel
      _ ≤ ‖(z : E3) - ((pt 2 : S2) : E3)‖ + ‖(y : E3) - ((pt 2 : S2) : E3)‖ := norm_sub_le _ _
      _ ≤ 4 * Real.exp (-Real.pi * glLength a) := by linarith

/-- For `0 < ‖a‖ < 1/2` the gluing length exceeds `4`. -/
lemma nb_glLength_gt {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : 4 < glLength a := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have h2 : 2 < ‖a‖⁻¹ := by
    rw [lt_inv_comm₀ two_pos hpos]; linarith
  have he := Real.exp_one_gt_d9
  have hexp : Real.exp 2 < Real.exp ‖a‖⁻¹ := Real.exp_lt_exp.2 h2
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  unfold glLength Neck.expProfile
  nlinarith

/-- For `0 < ‖a‖ < 1/2`, `4 e^{-πR} < 1/50`. -/
lemma nb_exp_small {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    4 * Real.exp (-Real.pi * glLength a) < p1HolEps := by
  have hR := nb_glLength_gt ha0 ha
  have hpi := Real.pi_gt_three
  have h12 : 12 < Real.pi * glLength a := by nlinarith
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have e12 : Real.exp 12 = Real.exp 3 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h256 : (256 : ℝ) ≤ Real.exp 12 := by
    rw [e12]
    calc (256 : ℝ) = 4 ^ 4 := by norm_num
      _ ≤ Real.exp 3 ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
  have hlt : Real.exp (-Real.pi * glLength a) < Real.exp (-12) :=
    Real.exp_lt_exp.2 (by linarith)
  have hinv : Real.exp (-12) * Real.exp 12 = 1 := by rw [← Real.exp_add]; norm_num
  unfold p1HolEps
  nlinarith [Real.exp_pos (-12 : ℝ), Real.exp_pos (-Real.pi * glLength a)]

/-- `‖φ(e₀)‖ = ‖φ(e₁)‖ = 2`. -/
lemma nb_norm_phi_pt (i : Fin 3) (hi : i ≠ 2) : ‖φp (pt i)‖ = 2 := by
  have hne : pt i ≠ -pt 2 := by
    intro h
    have := congrArg (fun y : S2 => (y : E3) 2) h
    fin_cases i <;> simp [pt] at this hi
  rw [p1ng_norm_phi hne]
  fin_cases i
  · simp [nodeU_chart_pt0]
  · simp [nodeU_chart_pt1]
  · exact absurd rfl hi

/-- **`⊕_a u₀` maps each `eᵢ` to itself**, for `R > 0`. -/
lemma nbGlC_pt (hβ : IsCutoff β) (hR : 0 < glLength a) (i : Fin 3) :
    nbGlC β a (pt i) = pt i := by
  by_cases hi : i = 2
  · subst hi
    rw [nbGlC_eq a (pt_ne_neg 2), p1ng_phi_pt2, smul_zero, ← p1ng_phi_pt2]
    exact p1ng_symm_phi (pt_ne_neg 2)
  · refine nbGlC_far a hβ (Or.inr ?_)
    rw [nb_norm_phi_pt i hi]
    have : Real.exp (-Real.pi * glLength a) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    linarith

/-- **`⊕_a u₀` is not the identity**: it takes the value `e₂` at the point
`χ⁻¹(e^{-2π(R/2 + 2)}) ≠ e₂` of the neck. -/
lemma nbGlC_ne_id (hβ : IsCutoff β) : nbGlC β a ≠ id := by
  intro h
  set r : ℝ := Real.exp (-2 * Real.pi * (glLength a / 2 + 2))
  have hr : 0 < r := Real.exp_pos _
  set y := nodeU_chart.symm (r : ℂ)
  have hys : y ∈ nodeU_chart.source := nodeU_chart.map_target (mem_univ _)
  have hy : y ≠ -pt 2 := (nodeSa_mem_chi_source_iff y).1 hys
  have hχ : nodeU_chart y = (r : ℂ) := nodeU_chart.right_inv (mem_univ _)
  have hb : nodeSec_b β (glLength a) (nodeU_chart y) = 0 := by
    rw [hχ]
    exact nodeSec_b_eq_zero hβ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
  have h2 : nbGlC β a y = pt 2 := by
    rw [nbGlC_eq a hy, hb, zero_smul, ← p1ng_phi_pt2]
    exact p1ng_symm_phi (pt_ne_neg 2)
  have hy2 : y ≠ pt 2 := by
    intro e
    have := (nodeSa_chi_eq_zero_iff hy).2 e
    rw [hχ] at this
    exact hr.ne' (Complex.ofReal_eq_zero.1 this)
  exact hy2 (h2.symm.trans (congrFun h y)).symm

end Centre


/-! ## 3. `⊕_a u₀` is not holomorphic, and neither is the map of the chart over `(a, 0)` -/

section Holo

variable {β : ℝ → ℝ} {a : ℂ}

/-- **`⊕_a u₀` is not holomorphic** for `0 < ‖a‖ < 1/2`: a holomorphic map of `S²` within
`1/50` of the identity which maps each `eᵢ` to itself is the identity (`p1_hol_eq_id`). -/
theorem nbGlC_not_holo (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    sphere3.dbar jStd (nbGlC β a) ≠ 0 := by
  intro h
  have hR := nb_glLength_gt ha0 ha
  exact nbGlC_ne_id a hβ (p1_hol_eq_id (nbGlC_mdifferentiableAt a hβ) h
    (fun y => (nbGlC_close_le a hβ y).trans_lt (nb_exp_small ha0 ha))
    (nbGlC_pt a hβ (by linarith)))

/-- **`∂̄` of `u ∘ M` for a holomorphic diffeomorphism `M` of `S²`**:
`∂̄(u ∘ M)(y) = ∂̄u(M y) ∘ dM(y)`, `u` differentiable at `M y`. -/
lemma nb_dbar_comp_holo (M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hM : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y).comp (jStdMap y) =
      (jStdMap (M y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y))
    {u w : S2 → S2} (hw : w = u ∘ M) {y : S2}
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (M y)) :
    sphere3.dbar jStd w y = (sphere3.dbar jStd u (M y)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y) := by
  subst hw
  have hMd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y :=
    M.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  set A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ M) y with hA
  set B : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (M y) with hB
  set D : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y with hD
  have hT : A = B.comp D := mfderiv_comp y hu hMd
  refine ContinuousLinearMap.ext fun v => ?_
  have hj : D (jStdMap y v) = jStdMap (M y) (D v) :=
    congrArg (fun L : E2 →L[ℝ] E2 => L v) (hM y)
  change (1 / 2 : ℝ) • (A v + jStdMap (u (M y)) (A (jStdMap y v))) =
    (1 / 2 : ℝ) • (B (D v) + jStdMap (u (M y)) (B (jStdMap (M y) (D v))))
  rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hj]

/-- **Holomorphy is unchanged by `Ψ_a⁻¹` on the domain**: if `w` is differentiable and
`w ∘ Ψ_a⁻¹` is holomorphic, then `w` is holomorphic (`Ψ_a = M_{c(a)}` is a holomorphic
diffeomorphism, `nodeSaMfd_mobC_holo`). -/
theorem nbGlC_dbar_of_mob (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {w : S2 → S2}
    (hw : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y)
    (h : sphere3.dbar jStd (w ∘ nodeSa_mobInv (nodeSa_c a)) = 0) : sphere3.dbar jStd w = 0 := by
  set M := nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)
  have hinv : ∀ y, nodeSa_mobInv (nodeSa_c a) y = M.symm y := fun y =>
    (p1ngMobInv_apply ha0 ha y).symm
  set u := w ∘ nodeSa_mobInv (nodeSa_c a)
  have huM : u ∘ M = w := funext fun y => by
    simp only [u, Function.comp_apply, hinv, Diffeomorph.symm_apply_apply]
  have hu : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (M y) := fun y => by
    have e : u = w ∘ M.symm := funext fun y => by simp only [u, Function.comp_apply, hinv]
    rw [e]
    exact (hw _).comp _ (M.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  funext y
  have e := nb_dbar_comp_holo M (nodeSaMfd_mobC_holo _ _) huM.symm (hu y)
  have h2 : sphere3.dbar jStd u (M y) = 0 := congrFun h (M y)
  change sphere3.dbar jStd w y = 0
  rw [e, h2]
  rfl

/-- **The map of the chart over `(a, 0)` is not holomorphic**: for every local addition `L`,
centre `c`, stratum `s`, cut-off `β` and `0 < ‖a‖ < 1/2`,
`∂̄_{jStd}(M_c ∘ ⊕_a exp_{u₀}(0) ∘ Ψ_a⁻¹) ≠ 0` on `S_a`. -/
theorem p1NMapSa_zero_dbar_ne (L : LocalAddition E2 S2) (s : Fin 3) (c : p1Conf3)
    (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa L c β a 0) ≠ 0 := by
  intro h
  rw [p1nc_dbar_mapSa_zero_iff, nbGlC_pre] at h
  have h' : sphere3.dbar jStd (nbGlC β a ∘ nodeSa_mobInv (nodeSa_c a)) = 0 := h
  exact nbGlC_not_holo hβ ha0 ha (nbGlC_dbar_of_mob ha0 ha (nbGlC_mdifferentiableAt a hβ) h')

end Holo


/-! ## 4. The point `(a, 0)` of the chart, and the filled section with `e = 0` -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`(a, 0)` is a point of the retract `O` of the chart** for `|a| < a₁` and `r > 0`. -/
lemma p1NO_axis {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : ‖a‖ < saA1 hG) :
    ((a, 0) : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) ∈
      p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r :=
  (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨ha, map_zero _, by simpa using hr⟩

end Chart

/-- **The zeros of the filled section with `e = 0` and the glued maps, on the chart at a ghost
bubble.**  For the chart of `nt_exists_chart_sphTree2` (local addition `p1NLoc`) and every
`0 < ‖a‖ < min (ntA0 C) (1/2)`, the point `(a, 0)` lies in the domain of the filled section and
is a zero of `ntFill C hcap 0`, while the map of the chart of `Z_{0,3}(ℙ¹)` over `(a, 0)`
(`η = 0`, a point of `O` by `p1NO_axis`) is not holomorphic on `S_a`, for every local addition,
centre, stratum and cut-off.  So "`f̃(a, x) = 0 ↔ ∂̄_{jStd}` of the glued map of `(a, x)` vanishes"
does not hold for the filled section with `e = 0`. -/
theorem nt_fill_glued_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      0 < ntA0 C ∧ ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2), ‖a‖ < ntA0 C →
        ((fun _ => a : Fin sphTree2.k → ℂ), (0 : (ntEuSc C) 0)) ∈ ntDom C hcap ∧
        ntFill C hcap (fun _ => 0) ((fun _ => a : Fin sphTree2.k → ℂ), 0) = 0 ∧
        ∀ (L : LocalAddition E2 S2) (c : p1Conf3) (s : Fin 3) (β : ℝ → ℝ), IsCutoff β →
          (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa L c β a 0) ≠ 0 := by
  obtain ⟨C, hcap, hL, hA0, H⟩ := ntFill_axis_sphTree2
  refine ⟨C, hcap, hL, hA0, fun a ha0 ha haC => ?_⟩
  obtain ⟨h1, h2⟩ := H (fun _ => a) ((pi_norm_const_le a).trans_lt haC)
  exact ⟨h1, h2, fun L c s β hβ => p1NMapSa_zero_dbar_ne L s c hβ ha0 ha⟩

end GWMemoir
