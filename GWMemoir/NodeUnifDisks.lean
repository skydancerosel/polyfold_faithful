import GWMemoir.NodeUnifAut
import GWMemoir.GluingSplicing

/-!
# The small disk structure at the node of `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (small disk
structures, p. 13), §2.4 (p. 43: the discs `D_x`, `D_y` with positive and negative holomorphic
polar coordinates `h_x : ℝ⁺ × S¹ → D_x \ {x}`, `h_y : ℝ⁻ × S¹ → D_y \ {y}`), and Definition 3.6
(1), at the nodal pair `{x, y} = {inl e₂, inr e₂}` of `twoSpheres`.

* `nodeU_Disks`: the data used by the uniformizer: the polar coordinates `σ_x`, `σ_y`, injective,
  continuous, with disjoint images missing the nodal points, `σ_x(s, t) → x` as `s → ∞` and
  `σ_y(s', t') → y` as `s' → -∞` uniformly in `t`, and the marked points outside the closed
  discs `D_x = {x} ∪ σ_x(ℝ⁺ × S¹)`, `D_y = {y} ∪ σ_y(ℝ⁻ × S¹)`.
* **Witness** `nodeU_stdDisks`: in the chart `σ₋₁` of `S²` centred at `e₂`,
  `σ_x(s, t) = σ₋₁⁻¹(e^{-2π(s + 1 + it)})` on the first sphere and
  `σ_y(s', t') = σ₋₁⁻¹(e^{-2π(-s' + 1 - it')})` on the second (`|z| ≤ e^{-2π}`; the marked
  points `e₀, e₁` sit at `|z| = 1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The data -/

/-- The nodal point `x = inl e₂`. -/
abbrev nodeU_x : twoSpheres.S := (Sum.inl (pt 2) : S22)

/-- The nodal point `y = inr e₂`. -/
abbrev nodeU_y : twoSpheres.S := (Sum.inr (pt 2) : S22)

/-- **A small disk structure at the nodal pair `{x, y}` of `twoSpheres`** (Memoir pp. 13, 43),
with positive polar coordinates `σ_x` on `D_x \ {x}` and negative ones `σ_y` on `D_y \ {y}`. -/
structure nodeU_Disks where
  σx : HalfP → twoSpheres.S
  σy : HalfN → twoSpheres.S
  injx : Injective σx
  injy : Injective σy
  disj : ∀ p p', σx p ≠ σy p'
  x_notx : ∀ p, σx p ≠ nodeU_x
  y_notx : ∀ p, σx p ≠ nodeU_y
  x_noty : ∀ p, σy p ≠ nodeU_x
  y_noty : ∀ p, σy p ≠ nodeU_y
  contx : Continuous σx
  conty : Continuous σy
  limx : ∀ U ∈ 𝓝 nodeU_x, ∃ S : ℝ, ∀ p : HalfP, S ≤ p.1.1 → σx p ∈ U
  limy : ∀ U ∈ 𝓝 nodeU_y, ∃ S : ℝ, ∀ p : HalfN, p.1.1 ≤ S → σy p ∈ U
  marked : ∀ i, twoSpheres.marked i ∉ insert nodeU_x (range σx) ∧
    twoSpheres.marked i ∉ insert nodeU_y (range σy)

namespace nodeU_Disks

variable (D : nodeU_Disks)

/-- The closed disc `D_x = {x} ∪ σ_x(ℝ⁺ × S¹)`. -/
def Dx : Set twoSpheres.S := insert nodeU_x (range D.σx)

/-- The closed disc `D_y = {y} ∪ σ_y(ℝ⁻ × S¹)`. -/
def Dy : Set twoSpheres.S := insert nodeU_y (range D.σy)

/-- Every point of `S` lies in the core `S \ (D_x ∪ D_y)`, is `x` or `y`, or is a value of
`σ_x` or `σ_y`. -/
lemma cases (z : twoSpheres.S) :
    (z ∉ D.Dx ∧ z ∉ D.Dy) ∨ z = nodeU_x ∨ z = nodeU_y ∨ (∃ p, D.σx p = z) ∨ ∃ p, D.σy p = z := by
  by_cases hx : z ∈ D.Dx
  · rcases hx with h | ⟨p, hp⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))
  · by_cases hy : z ∈ D.Dy
    · rcases hy with h | ⟨p, hp⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp⟩)))
    · exact Or.inl ⟨hx, hy⟩

end nodeU_Disks

/-! ## 2. The witness -/

section Witness

/-- `e^{-2π(s + 1 + it)}`, written with `S¹ = ℝ/ℤ` through `t ↦ e^{2πit}`. -/
def nodeU_ep (p : ℝ × S1) : ℂ :=
  (Real.exp (-2 * Real.pi * (p.1 + 1)) : ℂ) * ((AddCircle.toCircle (-p.2) : Circle) : ℂ)

lemma nodeU_norm_ep (p : ℝ × S1) : ‖nodeU_ep p‖ = Real.exp (-2 * Real.pi * (p.1 + 1)) := by
  rw [nodeU_ep, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

lemma nodeU_ep_ne_zero (p : ℝ × S1) : nodeU_ep p ≠ 0 := by
  intro h
  have := nodeU_norm_ep p
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne this

lemma nodeU_ep_injective : Injective nodeU_ep := by
  intro p p' h
  have hn : Real.exp (-2 * Real.pi * (p.1 + 1)) = Real.exp (-2 * Real.pi * (p'.1 + 1)) := by
    rw [← nodeU_norm_ep, ← nodeU_norm_ep, h]
  have hs : p.1 = p'.1 := by
    have := Real.exp_injective hn
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : -2 * Real.pi * (p.1 + 1) = -2 * Real.pi * (p'.1 + 1) := this
    nlinarith [Real.pi_pos, this]
  have hc : ((AddCircle.toCircle (-p.2) : Circle) : ℂ) = ((AddCircle.toCircle (-p'.2) : Circle) : ℂ) := by
    have h' := h
    unfold nodeU_ep at h'
    rw [hs] at h'
    have hne : (Real.exp (-2 * Real.pi * (p'.1 + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hne h'
  have ht : -p.2 = -p'.2 := AddCircle.injective_toCircle one_ne_zero (Circle.coe_inj.1 hc)
  exact Prod.ext hs (neg_injective ht)

lemma nodeU_norm_ep_lt_one {p : ℝ × S1} (hp : 0 ≤ p.1) : ‖nodeU_ep p‖ < 1 := by
  rw [nodeU_norm_ep]
  have h : -2 * Real.pi * (p.1 + 1) < 0 := by nlinarith [Real.pi_pos]
  exact (Real.exp_lt_exp.2 h).trans_eq Real.exp_zero

lemma nodeU_continuous_ep : Continuous nodeU_ep := by
  unfold nodeU_ep
  refine (Complex.continuous_ofReal.comp ?_).mul ?_
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_const))
  · exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd.neg)

/-- `‖e^{-2π(s+1+it)}‖ < ε` for `s` large. -/
lemma nodeU_ep_small {ε : ℝ} (hε : 0 < ε) : ∃ S : ℝ, ∀ p : ℝ × S1, S ≤ p.1 → ‖nodeU_ep p‖ < ε := by
  refine ⟨|Real.log ε| / (2 * Real.pi), fun p hp => ?_⟩
  rw [nodeU_norm_ep]
  have hpi := Real.pi_pos
  have h1 : |Real.log ε| ≤ 2 * Real.pi * p.1 := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hp
  calc Real.exp (-2 * Real.pi * (p.1 + 1)) < Real.exp (-|Real.log ε|) := by
        rw [Real.exp_lt_exp]; nlinarith
    _ ≤ Real.exp (Real.log ε) := by
        rw [Real.exp_le_exp]; linarith [neg_abs_le (Real.log ε)]
    _ = ε := Real.exp_log hε

/-- The chart `σ₋₁` of `S²` centred at `e₂`. -/
abbrev nodeU_chart : OpenPartialHomeomorph S2 ℂ := holChart (-1) (by norm_num)

lemma nodeU_chart_symm_injective : Injective nodeU_chart.symm := fun z z' h => by
  rw [← nodeU_chart.right_inv (mem_univ z), ← nodeU_chart.right_inv (mem_univ z'), h]

lemma nodeU_chart_symm_eq {z : ℂ} {y : S2} (_hy : y ∈ nodeU_chart.source) (h : nodeU_chart.symm z = y) :
    z = nodeU_chart y := by
  rw [← h, nodeU_chart.right_inv (mem_univ z)]

lemma nodeU_continuous_chart_symm : Continuous nodeU_chart.symm :=
  continuousOn_univ.1 nodeU_chart.continuousOn_symm

lemma nodeU_chart_pt0 : nodeU_chart (pt 0) = 1 := by
  change stereoC (-1) (pt 0) = 1
  simp [stereoC, pt]

lemma nodeU_chart_pt1 : nodeU_chart (pt 1) = Complex.I := by
  change stereoC (-1) (pt 1) = Complex.I
  simp [stereoC, pt]

lemma nodeU_pt_mem_source (i : Fin 3) (hi : i ≠ 2) : pt i ∈ nodeU_chart.source := by
  change (-1) * (pt i : E3) 2 ≠ 1
  fin_cases i
  · simp [pt]
  · simp [pt]
  · exact absurd rfl hi

lemma nodeU_symm_ep_ne_pt2 (p : ℝ × S1) : nodeU_chart.symm (nodeU_ep p) ≠ pt 2 := fun h => by
  have := nodeU_chart_symm_eq (by exact pt2_mem_holChart_neg_source) h
  rw [holChart_neg_pt2] at this
  exact nodeU_ep_ne_zero p this

lemma nodeU_symm_ep_ne_marked {p : ℝ × S1} (hp : 0 ≤ p.1) (i : Fin 3) (hi : i ≠ 2) :
    nodeU_chart.symm (nodeU_ep p) ≠ pt i := fun h => by
  have e := nodeU_chart_symm_eq (nodeU_pt_mem_source i hi) h
  have hn : ‖nodeU_ep p‖ = 1 := by
    rw [e]
    fin_cases i
    · simp [nodeU_chart_pt0]
    · simp [nodeU_chart_pt1]
    · exact absurd rfl hi
  exact (nodeU_norm_ep_lt_one hp).ne hn

/-- Positive polar coordinates at `x = inl e₂`. -/
def nodeU_stdσx (p : HalfP) : twoSpheres.S :=
  (Sum.inl (nodeU_chart.symm (nodeU_ep (p.1.1, p.2))) : S22)

/-- Negative polar coordinates at `y = inr e₂`: `σ_y(s', t') = σ₋₁⁻¹(e^{-2π(-s' + 1 - it')})`. -/
def nodeU_stdσy (p : HalfN) : twoSpheres.S :=
  (Sum.inr (nodeU_chart.symm (nodeU_ep (-p.1.1, -p.2))) : S22)

lemma nodeU_lim_symm {U : Set S2} (hU : U ∈ 𝓝 (pt 2)) :
    ∃ S : ℝ, ∀ p : ℝ × S1, S ≤ p.1 → nodeU_chart.symm (nodeU_ep p) ∈ U := by
  have hc : ContinuousAt nodeU_chart.symm 0 := nodeU_continuous_chart_symm.continuousAt
  have h0 : nodeU_chart.symm 0 = pt 2 := holChart_neg_symm_zero
  have hU' : nodeU_chart.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) := hc.preimage_mem_nhds (h0 ▸ hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
  obtain ⟨S, hS⟩ := nodeU_ep_small hε
  refine ⟨S, fun p hp => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hS p hp

/-- **Witness**: the small disk structure in the chart `σ₋₁`. -/
def nodeU_stdDisks : nodeU_Disks where
  σx := nodeU_stdσx
  σy := nodeU_stdσy
  injx p p' h := by
    have h1 := nodeU_ep_injective (nodeU_chart_symm_injective (Sum.inl_injective h))
    have e1 : p.1.1 = p'.1.1 := congrArg (fun r : ℝ × S1 => r.1) h1
    have e2 : p.2 = p'.2 := congrArg (fun r : ℝ × S1 => r.2) h1
    exact Prod.ext (Subtype.ext e1) e2
  injy p p' h := by
    have h1 := nodeU_ep_injective (nodeU_chart_symm_injective (Sum.inr_injective h))
    have e1 : -p.1.1 = -p'.1.1 := congrArg (fun r : ℝ × S1 => r.1) h1
    have e2 : -p.2 = -p'.2 := congrArg (fun r : ℝ × S1 => r.2) h1
    exact Prod.ext (Subtype.ext (neg_injective e1)) (neg_injective e2)
  disj _ _ h := Sum.inl_ne_inr h
  x_notx p h := nodeU_symm_ep_ne_pt2 _ (Sum.inl_injective h)
  y_notx _ h := Sum.inl_ne_inr h
  x_noty _ h := Sum.inr_ne_inl h
  y_noty p h := nodeU_symm_ep_ne_pt2 _ (Sum.inr_injective h)
  contx := continuous_inl.comp (nodeU_continuous_chart_symm.comp (nodeU_continuous_ep.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  conty := continuous_inr.comp (nodeU_continuous_chart_symm.comp (nodeU_continuous_ep.comp
    ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd.neg)))
  limx U hU := by
    have hU' : Sum.inl ⁻¹' U ∈ 𝓝 (pt 2) := continuous_inl.continuousAt.preimage_mem_nhds hU
    obtain ⟨S, hS⟩ := nodeU_lim_symm hU'
    exact ⟨S, fun p hp => hS (p.1.1, p.2) hp⟩
  limy U hU := by
    have hU' : Sum.inr ⁻¹' U ∈ 𝓝 (pt 2) := continuous_inr.continuousAt.preimage_mem_nhds hU
    obtain ⟨S, hS⟩ := nodeU_lim_symm hU'
    exact ⟨-S, fun p hp => hS (-p.1.1, -p.2) (by simp only; linarith)⟩
  marked i := by
    have hx : ∀ j : Fin 3, j ≠ 2 → (Sum.inl (pt j) : S22) ∉ insert nodeU_x (range nodeU_stdσx) := by
      rintro j hj (h | ⟨p, hp⟩)
      · exact hj (pt_injective (Sum.inl_injective h))
      · exact nodeU_symm_ep_ne_marked (p := (p.1.1, p.2)) p.1.2 j hj (Sum.inl_injective hp)
    have hy : ∀ j : Fin 3, j ≠ 2 → (Sum.inr (pt j) : S22) ∉ insert nodeU_y (range nodeU_stdσy) := by
      rintro j hj (h | ⟨p, hp⟩)
      · exact hj (pt_injective (Sum.inr_injective h))
      · refine nodeU_symm_ep_ne_marked (p := (-p.1.1, -p.2)) ?_ j hj (Sum.inr_injective hp)
        have := p.1.2
        simp only [mem_Iic] at this
        simp only; linarith
    have hxr : ∀ j : Fin 3, (Sum.inr (pt j) : S22) ∉ insert nodeU_x (range nodeU_stdσx) := by
      rintro j (h | ⟨p, hp⟩)
      · exact Sum.inr_ne_inl h
      · exact Sum.inl_ne_inr hp
    have hyl : ∀ j : Fin 3, (Sum.inl (pt j) : S22) ∉ insert nodeU_y (range nodeU_stdσy) := by
      rintro j (h | ⟨p, hp⟩)
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl hp
    fin_cases i
    · exact ⟨hx 0 (by decide), hyl 0⟩
    · exact ⟨hx 1 (by decide), hyl 1⟩
    · exact ⟨hxr 0, hy 0 (by decide)⟩
    · exact ⟨hxr 1, hy 1 (by decide)⟩

end Witness

end GWMemoir
