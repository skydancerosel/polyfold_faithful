import GWMemoir.Torus4GlobM1
import GWMemoir.GwIsoIsoCore
import GWMemoir.SaUnifInj
import GWMemoir.SaSpliceCore

/-!
# The splicing isomorphism at the node of `twoSpheres`, `a ≠ 0`: the section spliced from a map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the total gluing
`(⊕_a, ⊖_a)` is an isomorphism, pp. 45–50, Theorem 2.49), at the constant map from two spheres
joined at a node (`twoSpheres`), for `0 < |a| < 1/2`.

The glued map of a section `η` over `a` is read on the sphere through `Φ_a`: it is
`nodeSec_G β a η : S² → E` (`⊕_a η = nodeSec_G ∘ Φ_a`, `nodeSec_glued_eq`).  Conversely, from a
map `G : S² → E` the memoir's inverse `(⊕_a, ⊖_a)⁻¹(G, 0)` is written with the average `[·]_a`
and the cut-off `β_a`.  In the coordinate `z = χ(y) = e^{-2π(s + 1 + it)}` of the first sphere,
with `b = β_a(s)` (`nodeSec_b`) and `F₃(b) = b/(b² + (1 - b)²)`, `F₄(b) = (1 - b)/(b² + (1 - b)²)`,
`c = ∫₀¹ G(χ⁻¹(e^{-2π(R/2 + 1 + it)})) dt` (`t4mC`, the average over the middle circle):

* on the first sphere `η(y) = c + F₃(b(χ y)) (G(y) - c)` (`t4mG1`);
* on the second sphere `η(y) = c + F₄(b(c(a)/χ y)) (G(χ⁻¹(c(a)/χ y)) - c)` (`t4mG2`), the point
  `χ⁻¹(c(a)/χ y)` of the first sphere being the one glued to `y`.

* `t4m_F_glue`, `t4m_F_anti`, `t4m_anti_weight`: `b F₃ + (1 - b) F₄ = 1` and
  `(b - 1) F₃ + b F₄ = 0`, also with the cut-offs of the neck representatives;
* **`t4m_glue`**: `nodeSec_G β a η = G`, i.e. `⊕_a η = G ∘ Φ_a`;
* `t4mG1_pt2`, `t4mG2_pt2`: `η` takes the value `c` at both nodal points;
* **`t4mEta_hloc`**: for `G` locally `H³` on `S²`, `η` is locally `H³` at every point of the two
  spheres (the readings in the charts `χ`, `σ`, as in `GWMemoir.SobInvGlued`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The weights -/

section Weight

lemma t4m_F3_one : F3 1 = 1 := by norm_num [F3]

lemma t4m_F4_zero : F4 0 = 1 := by norm_num [F4]

/-- `b F₃(b) + (1 - b) F₄(b) = 1`. -/
lemma t4m_F_glue (b : ℝ) : b * F3 b + (1 - b) * F4 b = 1 := by
  have h := gam_ne b
  simp only [F3, F4]
  field_simp

/-- `(b - 1) F₃(b) + b F₄(b) = 0`. -/
lemma t4m_F_anti (b : ℝ) : (b - 1) * F3 b + b * F4 b = 0 := by
  have h := gam_ne b
  simp only [F3, F4]
  field_simp
  ring

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **The anti-gluing identity of the weights in the neck**, with the cut-offs `st(s)`,
`st(R - s)` of the two neck representatives, for `R ≥ 4`. -/
lemma t4m_anti_weight {R : ℝ} (hR : 4 ≤ R) (s : ℝ) :
    Real.smoothTransition s * ((βa β R s - 1) * F3 (βa β R s)) +
      Real.smoothTransition (R - s) * (βa β R s * F4 (βa β R s)) = 0 := by
  rcases le_or_gt s (R / 2 - 1) with h1 | h1
  · rw [βa_one hβ h1, F4_one]; ring
  rcases le_or_gt (R / 2 + 1) s with h2 | h2
  · rw [βa_zero hβ h2, F3_zero]; ring
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]
  exact t4m_F_anti _

include hβ in
/-- The cut-off `b = β_a(s)` in the coordinate `z` is smooth on all of `ℂ` (it vanishes near
`0`). -/
lemma t4m_contDiffAt_b (R : ℝ) (w : ℂ) : ContDiffAt ℝ ∞ (nodeSec_b β R) w := by
  by_cases hw : w = 0
  · subst hw
    have hr : 0 < Real.exp (-2 * Real.pi * (R / 2 + 2)) := Real.exp_pos _
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with y hy
    rw [mem_ball_zero_iff] at hy
    exact nodeSec_b_eq_zero hβ hy.le
  · exact nodeSec_contDiffAt_b hβ hw

end Weight

/-! ## 2. The spliced section -/

section Eta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (β : ℝ → ℝ) (a : ℂ) (Gm : S2 → E)

/-- **The constant of the spliced section**: the average of `G` over the middle circle
`s = R/2` of the neck. -/
def t4mC : E := ∫ t in Ioc (0 : ℝ) 1, Gm (nodeU_chart.symm (expPolar (glLength a / 2 + 1, t)))

open Classical in
/-- **The spliced section on the first sphere**: `c + F₃(b(χ y)) (G(y) - c)`, `G(-e₂)` at `-e₂`. -/
def t4mG1 (y : S2) : E :=
  if y = -pt 2 then Gm (-pt 2)
  else t4mC a Gm + F3 (nodeSec_b β (glLength a) (nodeU_chart y)) • (Gm y - t4mC a Gm)

open Classical in
/-- **The spliced section on the second sphere**: `c + F₄(b(c(a)/χ y)) (G(χ⁻¹(c(a)/χ y)) - c)`;
`c` at the nodal point `e₂`, `G(e₂)` at `-e₂`. -/
def t4mG2 (y : S2) : E :=
  if y = -pt 2 then Gm (pt 2)
  else if nodeU_chart y = 0 then t4mC a Gm
  else t4mC a Gm + F4 (nodeSec_b β (glLength a) (nodeSa_c a / nodeU_chart y)) •
    (Gm (nodeU_chart.symm (nodeSa_c a / nodeU_chart y)) - t4mC a Gm)

/-- **The spliced section** on `twoSpheres`. -/
def t4mEta : twoSpheres.S → E := Sum.elim (t4mG1 β a Gm) (t4mG2 β a Gm)

variable {β a Gm}

local notation "c₀" => t4mC a Gm

lemma t4mG1_chi (w : ℂ) : t4mG1 β a Gm (nodeU_chart.symm w) =
    c₀ + F3 (nodeSec_b β (glLength a) w) • (Gm (nodeU_chart.symm w) - c₀) := by
  rw [t4mG1, if_neg (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

lemma t4mG2_chi {w : ℂ} (hw : w ≠ 0) : t4mG2 β a Gm (nodeU_chart.symm w) =
    c₀ + F4 (nodeSec_b β (glLength a) (nodeSa_c a / w)) •
      (Gm (nodeU_chart.symm (nodeSa_c a / w)) - c₀) := by
  rw [t4mG2, if_neg (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm, if_neg hw]

lemma t4mG2_chi_zero : t4mG2 β a Gm (nodeU_chart.symm 0) = c₀ := by
  rw [t4mG2, if_neg (nodeSa_chi_symm_ne 0), nodeSa_chi_chi_symm, if_pos rfl]

/-- The spliced section takes the value `c` at the nodal point of the first sphere. -/
lemma t4mG1_pt2 : t4mG1 β a Gm (pt 2) = c₀ := by
  rw [← nodeSa_chi_symm_zero, t4mG1_chi, nodeSec_b, if_pos rfl, F3_zero, zero_smul, add_zero]

/-- The spliced section takes the value `c` at the nodal point of the second sphere. -/
lemma t4mG2_pt2 : t4mG2 β a Gm (pt 2) = c₀ := by
  rw [← nodeSa_chi_symm_zero, t4mG2_chi_zero]

lemma t4mG1_neg : t4mG1 β a Gm (-pt 2) = Gm (-pt 2) := if_pos rfl

lemma t4mG2_neg : t4mG2 β a Gm (-pt 2) = Gm (pt 2) := if_pos rfl

/-- **`⊕_a η = G ∘ Φ_a`**: the glued section of the spliced section, read on the sphere, is
`G`. -/
theorem t4m_glue : nodeSec_G β a (t4mEta β a Gm) = Gm := by
  funext y
  by_cases hy : y = -pt 2
  · subst hy
    simp [nodeSec_G, t4mEta, t4mG1]
  · rw [← nodeSa_chi_symm_chi hy, nodeSec_G_chi]
    set w := nodeU_chart y
    split_ifs with hw
    · change t4mG2 β a Gm (-pt 2) = Gm (nodeU_chart.symm w)
      rw [hw, nodeSa_chi_symm_zero, t4mG2_neg]
    · change nodeSec_b β (glLength a) w • t4mG1 β a Gm (nodeU_chart.symm w) +
        (1 - nodeSec_b β (glLength a) w) •
          t4mG2 β a Gm (nodeU_chart.symm (nodeSa_c a / w)) = _
      have hc0 := nodeSa_c_ne_zero a
      have hcw : nodeSa_c a / w ≠ 0 := div_ne_zero hc0 hw
      have e : nodeSa_c a / (nodeSa_c a / w) = w := by field_simp
      rw [t4mG1_chi, t4mG2_chi hcw, e]
      have key := t4m_F_glue (nodeSec_b β (glLength a) w)
      linear_combination (norm := module) key • (Gm (nodeU_chart.symm w) - c₀)

/-! ## 3. Local `H³` -/

variable (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hGm : ∀ y, SobInvHloc 3 Gm y)

include hGm in
lemma t4m_Gm_chi (w : ℂ) : SobInvAt sobInv_Lℂ 3 (fun w => Gm (nodeU_chart.symm w)) w := by
  have := (sobInvHloc_iff_hol (-1) (by norm_num) (nodeSa_chi_symm_mem w) Gm).1 (hGm _)
  rwa [nodeSa_chi_chi_symm] at this

include hGm in
lemma t4m_Gm_sig (ζ : ℂ) : SobInvAt sobInv_Lℂ 3 (fun ζ => Gm (sig.symm ζ)) ζ := by
  have := (sobInvHloc_iff_hol 1 (by norm_num) (sobInv_sig_symm_mem ζ) Gm).1 (hGm _)
  rwa [sobInv_sig_sig_symm] at this

include hβ hGm in
/-- The first sphere in the chart `χ`. -/
theorem t4mG1_sobInvAt_chi (w : ℂ) :
    SobInvAt sobInv_Lℂ 3 (fun w => t4mG1 β a Gm (nodeU_chart.symm w)) w := by
  have h1 : SobInvAt sobInv_Lℂ 3 (fun w => Gm (nodeU_chart.symm w) - c₀) w :=
    ((t4m_Gm_chi hGm w).add (sobInvAt_const sobInv_Lℂ (-c₀) w)).congr
      (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])
  have h2 := h1.smul (h := fun w => F3 (nodeSec_b β (glLength a) w))
    (Eventually.of_forall fun y => contDiff_F3.contDiffAt.comp y (t4m_contDiffAt_b hβ _ y))
  exact ((sobInvAt_const sobInv_Lℂ c₀ w).add h2).congr
    (Eventually.of_forall fun y => (t4mG1_chi y).symm)

include hβ ha0 ha hGm in
/-- The first sphere in the chart `σ`, at `-e₂`. -/
theorem t4mG1_sobInvAt_sig :
    SobInvAt sobInv_Lℂ 3 (fun ζ => t4mG1 β a Gm (sig.symm ζ)) 0 := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  refine (t4m_Gm_sig hGm 0).congr ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ'
  rw [mem_ball_zero_iff] at hζ'
  by_cases h0 : ζ = 0
  · subst h0; rw [nodeSa_sig_symm_zero, t4mG1_neg]
  · rw [← nodeSa_chi_symm_inv h0, t4mG1_chi]
    have hb : nodeSec_b β (glLength a) ζ⁻¹ = 1 := by
      refine nodeSec_b_eq_one hβ (inv_ne_zero h0) ?_
      rw [norm_inv]
      have h1 : 1 < ‖ζ‖⁻¹ := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, hζ'⟩
      refine le_trans ?_ h1.le
      rw [Real.exp_le_one_iff]
      nlinarith
    rw [hb, t4m_F3_one, one_smul, add_sub_cancel]

include hβ ha0 ha hGm in
/-- The second sphere in the chart `χ`. -/
theorem t4mG2_sobInvAt_chi (w : ℂ) :
    SobInvAt sobInv_Lℂ 3 (fun w => t4mG2 β a Gm (nodeU_chart.symm w)) w := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hc0 := nodeSa_c_ne_zero a
  by_cases hw : w = 0
  · subst hw
    refine (sobInvAt_const sobInv_Lℂ c₀ 0).congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (norm_pos_iff.2 hc0)] with y hy
    rw [mem_ball_zero_iff] at hy
    by_cases hy0 : y = 0
    · subst hy0; rw [t4mG2_chi_zero]
    · rw [t4mG2_chi hy0]
      have hb : nodeSec_b β (glLength a) (nodeSa_c a / y) = 1 := by
        refine nodeSec_b_eq_one hβ (div_ne_zero hc0 hy0) ?_
        rw [norm_div]
        have h1 : 1 < ‖nodeSa_c a‖ / ‖y‖ :=
          (one_lt_div (norm_pos_iff.2 hy0)).2 hy
        refine le_trans ?_ h1.le
        rw [Real.exp_le_one_iff]
        nlinarith
      rw [hb, F4_one, zero_smul, add_zero]
  · have h1 : SobInvAt sobInv_Lℂ 3 (fun w => Gm (nodeU_chart.symm w) - c₀)
        (nodeSa_c a / w) :=
      ((t4m_Gm_chi hGm _).add (sobInvAt_const sobInv_Lℂ (-c₀) _)).congr
        (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])
    have h2 := sobInv_comp (L₁ := sobInv_Lℂ) h1 (ψ := fun w => nodeSa_c a / w)
      (φ := fun w => nodeSa_c a / w)
      (h := fun w => F4 (nodeSec_b β (glLength a) (nodeSa_c a / w))) rfl (by
        filter_upwards [isOpen_ne.mem_nhds hw] with y hy
        exact ⟨sobInv_cdiv_const _ hy,
          contDiff_F4.contDiffAt.comp y ((t4m_contDiffAt_b hβ _ _).comp y
            (sobInv_cdiv_const _ hy)),
          by field_simp, (sobInv_cdiv_const _ (div_ne_zero hc0 hy)).differentiableAt (by simp)⟩)
    refine ((sobInvAt_const sobInv_Lℂ c₀ w).add h2).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy
    exact (t4mG2_chi hy).symm

include hβ ha0 ha hGm in
/-- The second sphere in the chart `σ`, at `-e₂`. -/
theorem t4mG2_sobInvAt_sig :
    SobInvAt sobInv_Lℂ 3 (fun ζ => t4mG2 β a Gm (sig.symm ζ)) 0 := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hc0 := nodeSa_c_ne_zero a
  have hcn : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 hc0
  set r := Real.exp (-2 * Real.pi * (glLength a / 2 + 2))
  have hr : 0 < r / ‖nodeSa_c a‖ := div_pos (Real.exp_pos _) hcn
  have h := (t4m_Gm_chi hGm (nodeSa_c a * 0)).comp (L₁ := sobInv_Lℂ)
    (ψ := fun ζ => nodeSa_c a * ζ) (φ := fun z => z / nodeSa_c a) rfl
    (Eventually.of_forall fun y => ⟨sobInv_contDiffAt_const_mul _ y, by field_simp,
      by fun_prop⟩)
  refine h.congr ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ζ hζ
  rw [mem_ball_zero_iff, lt_div_iff₀ hcn] at hζ
  simp only [Function.comp_apply]
  by_cases h0 : ζ = 0
  · subst h0; rw [mul_zero, nodeSa_chi_symm_zero, nodeSa_sig_symm_zero, t4mG2_neg]
  · rw [← nodeSa_chi_symm_inv h0, t4mG2_chi (inv_ne_zero h0), div_inv_eq_mul]
    have hb : nodeSec_b β (glLength a) (nodeSa_c a * ζ) = 0 := by
      refine nodeSec_b_eq_zero hβ ?_
      rw [norm_mul]
      linarith
    rw [hb, t4m_F4_zero, one_smul, add_sub_cancel]

include hβ ha0 ha hGm in
/-- **The first sphere is locally `H³` at every point.** -/
theorem t4mG1_hloc (y : S2) : SobInvHloc 3 (t4mG1 β a Gm) y := by
  by_cases hn : y = -pt 2
  · subst hn
    have hs : -pt 2 ∈ (holChart 1 (by norm_num)).source :=
      nodeSa_sig_symm_zero ▸ sobInv_sig_symm_mem 0
    refine (sobInvHloc_iff_hol 1 (by norm_num) hs _).2 ?_
    have e : holChart 1 (by norm_num) (-pt 2) = 0 := nodeSa_sig_neg_pt2
    rw [e]
    exact t4mG1_sobInvAt_sig hβ ha0 ha hGm
  · exact (sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn) _).2
      (t4mG1_sobInvAt_chi hβ hGm _)

include hβ ha0 ha hGm in
/-- **The second sphere is locally `H³` at every point.** -/
theorem t4mG2_hloc (y : S2) : SobInvHloc 3 (t4mG2 β a Gm) y := by
  by_cases hn : y = -pt 2
  · subst hn
    have hs : -pt 2 ∈ (holChart 1 (by norm_num)).source :=
      nodeSa_sig_symm_zero ▸ sobInv_sig_symm_mem 0
    refine (sobInvHloc_iff_hol 1 (by norm_num) hs _).2 ?_
    have e : holChart 1 (by norm_num) (-pt 2) = 0 := nodeSa_sig_neg_pt2
    rw [e]
    exact t4mG2_sobInvAt_sig hβ ha0 ha hGm
  · exact (sobInvHloc_iff_hol (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hn) _).2
      (t4mG2_sobInvAt_chi hβ ha0 ha hGm _)

include hβ ha0 ha hGm in
/-- **The spliced section is locally `H³` at every point of the two spheres.** -/
theorem t4mEta_hloc (z : twoSpheres.S) : SobInvHloc 3 (t4mEta β a Gm) z := by
  rcases z with y | y
  · exact (sobInvHloc_inl_iff _ y).2 (t4mG1_hloc hβ ha0 ha hGm y)
  · exact (sobInvHloc_inr_iff _ y).2 (t4mG2_hloc hβ ha0 ha hGm y)

end Eta

end GWMemoir
