import GWMemoir.P1NGluReg
import GWMemoir.NodeTwoSurf
import GWMemoir.GwIsoAut

/-!
# The one-node gluing `p1NGl` of any pair of maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14) and Theorem 2.49 (p. 50), for the glued map `p1NGl β a W` of
`GWMemoir.P1NodeGlue` with an arbitrary map `W : S² ⊔ S² → S²` (not only `exp_{u₀}(η)` with
the identity on the first sphere).  The corner charts glue a main sphere to a ghost and a ghost
to a ghost with this one construction (`GWMemoir.P1CornerGlue`).

Let `φ` be the chart of `S²` at `e₂`, `χ = σ₋₁`, `R = glLength a`, `b = nodeSec_b β R ∘ χ`.

* `p1cgTheta a = M_{c(a)} ∘ R` (`R : χ ↦ 1/χ`): the partner `χ⁻¹(c(a)/χ(y))` of a point `y` of
  the first sphere on the second sphere, `-e₂` at `y = e₂` (`p1cgTheta_chi`, `p1cgTheta_pt2`);
  it is continuous.
* `p1cg_G_eq`: `nodeSec_G β a f y = b(y) f(y) + (1 - b(y)) f(Θ_a y)` for `y ≠ -e₂`;
* **`p1cg_gl_far`**, **`p1cg_gl_inner`**: the glued map is `W` on the first sphere where `b = 1`,
  and `W ∘ Θ_a` on the second sphere where `b = 0`;
* **`p1cg_gl_core1`**, **`p1cg_gl_core2`**: on the two cores of `S_a` (`nodeSa_Phi`) the glued
  map is `W`;
* **`p1cg_gl_eq_read`**: if `φ ∘ W = F + ζ` at `y` on the first sphere and `φ ∘ W = ζ` at
  `Θ_a y` on the second, then `⊕_a W(y) = φ⁻¹(b(y) F(y) + nodeSec_G ζ(y))`;
  **`p1cg_gl_eq_ghost`**: for two constant-centred sides (`F = 0`) this holds at every point;
* **`p1cg_continuous_gl`**: `⊕_a W` is continuous if `W` is, if `W` avoids `-e₂` on the second
  sphere and on a disc `‖χ‖ < r` of the first sphere with `e^{-πR} < r`;
* `p1cg_gl_fold`, `p1cg_gl_const`, `p1cg_gl_eq_pt2`: the gluing of `u₀ = (id, e₂)` is
  `φ⁻¹(b φ)`, the gluing of the constant `e₂` is `e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The partner point on the second sphere -/

lemma p1cg_R_chi {w : ℂ} (hw : w ≠ 0) : gwIso_R (nodeU_chart.symm w) = nodeU_chart.symm w⁻¹ := by
  rw [gwIso_R_apply, nodeSaMfd_inv_eq (sdlJ_chi_symm_ne_pt2 hw), one_mul, sdlJ_sig_chi_symm hw]

/-- **The partner on the second sphere**: `Θ_a = M_{c(a)} ∘ R`, `χ(Θ_a y) = c(a)/χ(y)`. -/
def p1cgTheta (a : ℂ) (y : S2) : S2 :=
  sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a) (gwIso_R y)

lemma p1cgTheta_chi (a : ℂ) {w : ℂ} (hw : w ≠ 0) :
    p1cgTheta a (nodeU_chart.symm w) = nodeU_chart.symm (nodeSa_c a / w) := by
  rw [p1cgTheta, p1cg_R_chi hw, sdlJ_scale_chi, div_eq_mul_inv]

lemma p1cgTheta_pt2 (a : ℂ) : p1cgTheta a (pt 2) = -pt 2 := by
  rw [p1cgTheta, gwIso_R_pt2]
  exact nodeTwo_scale_neg _ _

lemma p1cgTheta_of (a : ℂ) {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    p1cgTheta a y = nodeU_chart.symm (nodeSa_c a / nodeU_chart y) := by
  conv_lhs => rw [← nodeSa_chi_symm_chi hy]
  exact p1cgTheta_chi a h0

theorem continuous_p1cgTheta (a : ℂ) : Continuous (p1cgTheta a) :=
  (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).continuous.comp gwIso_R.continuous

/-- **The glued section through the partner point**: for `y ≠ -e₂`,
`nodeSec_G β a f y = b(χ y) f(y) + (1 - b(χ y)) f(Θ_a y)`. -/
lemma p1cg_G_eq (β : ℝ → ℝ) (a : ℂ) (f : twoSpheres.S → E2) {y : S2} (hy : y ≠ -pt 2) :
    nodeSec_G β a f y = nodeSec_b β (glLength a) (nodeU_chart y) • f (Sum.inl y) +
      (1 - nodeSec_b β (glLength a) (nodeU_chart y)) • f (Sum.inr (p1cgTheta a y)) := by
  by_cases h0 : nodeU_chart y = 0
  · have hy2 : y = pt 2 := (nodeSa_chi_eq_zero_iff hy).1 h0
    have hb : nodeSec_b β (glLength a) (nodeU_chart y) = 0 := by
      rw [h0, nodeSec_b, if_pos rfl]
    rw [hb, zero_smul, zero_add, sub_zero, one_smul, hy2, p1cgTheta_pt2]
    simp only [nodeSec_G, if_neg (pt_ne_neg 2)]
    rw [if_pos (by rw [← hy2]; exact h0)]
  · simp only [nodeSec_G, if_neg hy, if_neg h0]
    rw [p1cgTheta_of a hy h0]

lemma p1cg_G_zero (β : ℝ → ℝ) (a : ℂ) (y : S2) :
    nodeSec_G β a (0 : twoSpheres.S → E2) y = 0 := by
  unfold nodeSec_G
  split_ifs
  · rfl
  · rfl
  · change nodeSec_b β _ _ • (0 : E2) + (1 - nodeSec_b β _ _) • (0 : E2) = 0
    simp

/-- The cut-off `b = nodeSec_b β R` is continuous on `ℂ`. -/
theorem p1cg_continuous_b {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) :
    Continuous (nodeSec_b β R) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2 * Real.pi * (R / 2 + 2)))] with w hw
    exact (nodeSec_b_eq_zero hβ (mem_ball_zero_iff.1 hw).le).symm
  · exact (nodeSec_contDiffAt_b hβ hw).continuousAt

/-! ## 2. The glued map in the two regions and on the cores -/

section Regions

variable {β : ℝ → ℝ}

/-- **Away from the neck the glued map is the map of the first sphere**: at `-e₂` and where
`e^{-πR} ≤ ‖χ‖`. -/
theorem p1cg_gl_far (hβ : IsCutoff β) (a : ℂ) (W : twoSpheres.S → S2) {y : S2}
    (h : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a) ≤ ‖nodeU_chart y‖) :
    p1NGl β a W y = W (Sum.inl y) := by
  by_cases hy : y = -pt 2
  · exact if_pos (Or.inl hy)
  · have h' := h.resolve_left hy
    have h0 : nodeU_chart y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) h')
    exact p1NGl_of_one W (nodeSec_b_eq_one hβ h0 h')

/-- **The glued map where the cut-off vanishes** is the map of the second sphere at the
partner point, if that value avoids `-e₂`. -/
theorem p1cg_gl_inner (hβ : IsCutoff β) (a : ℂ) (W : twoSpheres.S → S2) {y : S2}
    (hy : y ≠ -pt 2)
    (h : ‖nodeU_chart y‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)))
    (hW : W (Sum.inr (p1cgTheta a y)) ≠ -pt 2) :
    p1NGl β a W y = W (Sum.inr (p1cgTheta a y)) := by
  have hb : nodeSec_b β (glLength a) (nodeU_chart y) = 0 := nodeSec_b_eq_zero hβ h
  rw [p1NGl, if_neg (not_or.2 ⟨hy, by rw [hb]; exact zero_ne_one⟩), p1cg_G_eq β a _ hy, hb]
  simp only [zero_smul, zero_add, sub_zero, one_smul]
  exact p1ng_symm_phi hW

lemma p1cg_exp_le (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
  Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, Neck.four_lt_glLength ha0 ha])

lemma p1cg_exp_le' (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-2 * Real.pi * (glLength a + 1)) ≤
      Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) :=
  Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, Neck.four_lt_glLength ha0 ha])

/-- **On the core of the first sphere the glued map is `W`.** -/
theorem p1cg_gl_core1 (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (W : twoSpheres.S → S2) (p : S2) (hp : ¬ nodeSa_disc p) :
    p1NGl β a W (nodeSa_Phi a (Sum.inl (nodeSa_core1 p hp))) = W (Sum.inl p) := by
  rw [nodeSa_Phi_core1]
  refine p1cg_gl_far hβ a W ?_
  rcases (nodeSa_not_disc_iff p).1 hp with h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr ((p1cg_exp_le ha0 ha).trans h.le)

/-- The partner of a core point of the second sphere is that point. -/
lemma p1cgTheta_core2 (a : ℂ) {p : S2} (hp : ¬ nodeSa_disc p) :
    p1cgTheta a (nodeU_chart.symm (nodeSa_c a * sig p)) = p := by
  by_cases hn : p = -pt 2
  · subst hn
    rw [nodeSa_sig_neg_pt2, mul_zero, nodeSa_chi_symm_zero, p1cgTheta_pt2]
  · have h2 : p ≠ pt 2 := fun h => hp (h ▸ nodeSa_disc_pt2)
    have hs : sig p = (nodeU_chart p)⁻¹ := nodeSa_sig_eq_inv hn h2
    have hχ : nodeU_chart p ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hn).1 h)
    rw [p1cgTheta_chi a (mul_ne_zero (nodeSa_c_ne_zero a) (by rw [hs]; exact inv_ne_zero hχ)),
      hs, div_mul_eq_div_div, div_self (nodeSa_c_ne_zero a), one_div, inv_inv,
      nodeSa_chi_symm_chi hn]

/-- **On the core of the second sphere the glued map is `W`**, if its value avoids `-e₂`. -/
theorem p1cg_gl_core2 (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (W : twoSpheres.S → S2) (p : S2) (hp : ¬ nodeSa_disc p) (hW : W (Sum.inr p) ≠ -pt 2) :
    p1NGl β a W (nodeSa_Phi a (Sum.inl (nodeSa_core2 p hp))) = W (Sum.inr p) := by
  rw [nodeSa_Phi_core2]
  have hθ := p1cgTheta_core2 a hp
  rw [p1cg_gl_inner hβ a W (nodeSa_chi_symm_ne _) ?_ (by rw [hθ]; exact hW), hθ]
  rw [nodeSa_chi_chi_symm]
  exact (nodeSa_norm_core2 a hp).le.trans (p1cg_exp_le' ha0 ha)

end Regions

/-! ## 3. The glued map in the chart at `e₂` -/

section Read

variable {β : ℝ → ℝ}

/-- **The glued map in the chart at `e₂`**: where the values at `y` and at its partner avoid
`-e₂`, `⊕_a W(y) = φ⁻¹(nodeSec_G (φ ∘ W)(y))`. -/
theorem p1cg_gl_eq_chart (a : ℂ) {W : twoSpheres.S → S2} {y : S2} (hy : y ≠ -pt 2)
    (hl : W (Sum.inl y) ≠ -pt 2) :
    p1NGl β a W y = (φe).symm (nodeSec_G β a (fun x => φe (W x)) y) := by
  by_cases hb : nodeSec_b β (glLength a) (nodeU_chart y) = 1
  · rw [p1NGl_of_one W hb, p1cg_G_eq β a _ hy, hb]
    simp only [one_smul, sub_self, zero_smul, add_zero]
    exact (p1ng_symm_phi hl).symm
  · exact if_neg (not_or.2 ⟨hy, hb⟩)

/-- **The neck formula**: if `φ ∘ W = F + ζ` at `y` on the first sphere and `φ ∘ W = ζ` at the
partner `Θ_a y` on the second, with values off `-e₂`, then
`⊕_a W(y) = φ⁻¹(b(χ y) F(y) + nodeSec_G ζ(y))`. -/
theorem p1cg_gl_eq_read (a : ℂ) {W : twoSpheres.S → S2} {F : S2 → E2}
    {ζ : twoSpheres.S → E2} {y : S2} (hy : y ≠ -pt 2)
    (hl : W (Sum.inl y) ≠ -pt 2 ∧ φe (W (Sum.inl y)) = F y + ζ (Sum.inl y))
    (hr : φe (W (Sum.inr (p1cgTheta a y))) = ζ (Sum.inr (p1cgTheta a y))) :
    p1NGl β a W y = (φe).symm (nodeSec_b β (glLength a) (nodeU_chart y) • F y +
      nodeSec_G β a ζ y) := by
  rw [p1cg_gl_eq_chart a hy hl.1, p1cg_G_eq β a _ hy, p1cg_G_eq β a _ hy, hl.2, hr, smul_add,
    add_assoc]

/-- **The neck formula for two constant-centred sides**: if `φ ∘ W = ζ` with values off `-e₂`,
then `⊕_a W = φ⁻¹ ∘ nodeSec_G ζ` on all of `S²`. -/
theorem p1cg_gl_eq_ghost (a : ℂ) {W : twoSpheres.S → S2} {ζ : twoSpheres.S → E2}
    (hW : ∀ x, W x ≠ -pt 2 ∧ φe (W x) = ζ x) (y : S2) :
    p1NGl β a W y = (φe).symm (nodeSec_G β a ζ y) := by
  by_cases hy : y = -pt 2
  · subst hy
    rw [p1NGl, if_pos (Or.inl rfl), nodeSec_G, if_pos rfl]
    have h := hW (Sum.inl (-pt 2) : twoSpheres.S)
    rw [← h.2, p1ng_symm_phi h.1]
  · have h := p1cg_gl_eq_read (β := β) (F := fun _ => 0) a hy
      ⟨(hW (Sum.inl y : twoSpheres.S)).1,
        (hW (Sum.inl y : twoSpheres.S)).2.trans (zero_add _).symm⟩
      (hW (Sum.inr (p1cgTheta a y) : twoSpheres.S)).2
    rw [h, smul_zero, zero_add]

end Read

/-! ## 4. Continuity -/

/-- **The glued map is continuous** if `W` is continuous, avoids `-e₂` on the second sphere and
on a disc `‖χ‖ < r` of the first sphere, `e^{-πR} < r`. -/
theorem p1cg_continuous_gl {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) {W : twoSpheres.S → S2}
    (hW : Continuous W) {r : ℝ} (hr : Real.exp (-Real.pi * glLength a) < r)
    (hl : ∀ y, y ≠ -pt 2 → ‖nodeU_chart y‖ < r → W (Sum.inl y) ≠ -pt 2)
    (hg : ∀ z, W (Sum.inr z) ≠ -pt 2) : Continuous (p1NGl β a W) := by
  set K : Set S2 := {y | y ≠ -pt 2 ∧ ‖φe y‖ ≤ 2 * Real.exp (-Real.pi * glLength a)} with hKd
  have hK : IsClosed K := p1ng_isClosed_disc _
  set O : Set S2 := {y | y ≠ -pt 2 ∧ ‖φe y‖ < 2 * r} with hOd
  have hO : IsOpen O := p1ng_isOpen_disc _
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hyK : y ∈ K
  · have hyO : y ∈ O := ⟨hyK.1, hyK.2.trans_lt (by linarith)⟩
    set g : S2 → S2 := fun y' => (φe).symm
      (nodeSec_b β (glLength a) (nodeU_chart y') • φe (W (Sum.inl y')) +
        (1 - nodeSec_b β (glLength a) (nodeU_chart y')) • φe (W (Sum.inr (p1cgTheta a y'))))
      with hg_def
    have heq : ∀ y' ∈ O, p1NGl β a W y' = g y' := by
      intro y' hy'
      have hn : ‖nodeU_chart y'‖ < r := by
        have := hy'.2
        rw [p1ng_norm_phi hy'.1] at this
        linarith
      rw [p1cg_gl_eq_chart a hy'.1 (hl y' hy'.1 hn), p1cg_G_eq β a _ hy'.1]
    have hχ : ContinuousAt nodeU_chart y :=
      nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff y).2 hyO.1)
    have hb : ContinuousAt (fun y' => nodeSec_b β (glLength a) (nodeU_chart y')) y :=
      (p1cg_continuous_b hβ _).continuousAt.comp hχ
    have hn : ‖nodeU_chart y‖ < r := by
      have := hyO.2
      rw [p1ng_norm_phi hyO.1] at this
      linarith
    have h1 : ContinuousAt (fun y' => φe (W (Sum.inl y'))) y :=
      (continuousAt_extChartAt' (p1ng_mem_source (hl y hyO.1 hn))).comp
        (f := fun y' : S2 => W (Sum.inl y')) (hW.comp continuous_inl).continuousAt
    have h2 : ContinuousAt (fun y' => φe (W (Sum.inr (p1cgTheta a y')))) y :=
      (continuousAt_extChartAt' (p1ng_mem_source (hg (p1cgTheta a y)))).comp
        (f := fun y' : S2 => W (Sum.inr (p1cgTheta a y')))
        (hW.comp (continuous_inr.comp (continuous_p1cgTheta a))).continuousAt
    have hgc : ContinuousAt g y :=
      p1ng_continuous_symm.continuousAt.comp ((hb.smul h1).add
        ((continuousAt_const.sub hb).smul h2))
    refine hgc.congr ?_
    filter_upwards [hO.mem_nhds hyO] with y' hy'
    exact (heq y' hy').symm
  · refine (hW.comp continuous_inl).continuousAt.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hyK] with y' hy'
    refine (p1NGl_of_far hβ a W ?_).symm
    by_cases h : y' = -pt 2
    · exact Or.inl h
    · exact Or.inr (not_le.1 fun h' => hy' ⟨h, h'⟩)

/-! ## 5. The gluing of the centres -/

section Centre

variable (β : ℝ → ℝ)

lemma p1cg_symm_zero : (φe).symm 0 = pt 2 := by
  rw [← p1ng_phi_pt2, p1ng_symm_phi (pt_ne_neg 2)]

/-- **Where both values are `e₂`, the glued value is `e₂`.** -/
theorem p1cg_gl_eq_pt2 (a : ℂ) {W : twoSpheres.S → S2} {y : S2} (hy : y ≠ -pt 2)
    (hl : W (Sum.inl y) = pt 2) (hr : W (Sum.inr (p1cgTheta a y)) = pt 2) :
    p1NGl β a W y = pt 2 := by
  rw [p1cg_gl_eq_chart a hy (by rw [hl]; exact pt_ne_neg 2), p1cg_G_eq β a _ hy, hl, hr,
    p1ng_phi_pt2, smul_zero, smul_zero, add_zero, p1cg_symm_zero]

/-- **The gluing of the constant `e₂` is `e₂`.** -/
theorem p1cg_gl_const (a : ℂ) (y : S2) : p1NGl β a (fun _ => pt 2) y = pt 2 := by
  by_cases hy : y = -pt 2
  · exact if_pos (Or.inl hy)
  · exact p1cg_gl_eq_pt2 β a hy rfl rfl

/-- **The gluing of `u₀ = (id, e₂)`**: `⊕_a u₀(y) = φ⁻¹(b(χ y) φ(y))` for `y ≠ -e₂`. -/
theorem p1cg_gl_fold (a : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    p1NGl β a p1NFold y =
      (φe).symm (nodeSec_b β (glLength a) (nodeU_chart y) • φe y) := by
  have h := p1cg_gl_eq_read (β := β) (W := p1NFold) (F := fun y => φe y)
    (ζ := 0) a hy ⟨hy, (add_zero _).symm⟩ p1ng_phi_pt2
  rw [h, p1cg_G_zero, add_zero]

lemma p1cg_gl_fold_neg (a : ℂ) : p1NGl β a p1NFold (-pt 2) = -pt 2 := if_pos (Or.inl rfl)

end Centre

end GWMemoir
