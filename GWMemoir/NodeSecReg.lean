import GWMemoir.NodeSecSmooth

/-!
# The glued map `⊕_a exp_u(η)` is of the class of Memoir Definition 1.4

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued maps,
pp. 43–53), Definitions 1.1, 1.4 (pp. 3–4) and 3.9 (p. 68), at the constant map `u ≡ q` from two
spheres joined at a node (`twoSpheres`), with the target a model space `E` (`Q = E`, the chart
`ψ` of Definition 3.6 (2) the identity, so `exp_q(v) = q + v`).

The library's `StableMap` asks of `u` the fields `nodal` (`IsClassNear k δ` at the nodal points)
and `regular` (`IsHlocNear k` at the other points).  Here this is proved for the glued maps of the
good uniformizing family, on the smooth sections `η` (`NodeSecSmooth`: smooth on each sphere).

* Over `a = 0` the family is `exp_u(η) = q + η` on `twoSpheres` (`nodeU_glued0`): it is smooth,
  of class `H^k_loc` everywhere and of class `(k, δ)` at both nodal points for `δ < 2π`
  (`nodeSec_regular_zero`).
* For `0 < |a| < 1/2`, `S_a` is the Riemann sphere through `Ψ_a = M_{c(a)} ∘ Φ_a`
  (`GWMemoir.NodeSaSphere`).  `nodeSec_G` is the glued section read on the first sphere's
  coordinate `z = χ`: `b(z) η(z) + (1 - b(z)) η(c(a)/z)`, `b(z) = β_a(s)` for
  `z = e^{-2π(s + 1 + it)}`; **`nodeSec_glued_eq`**: `⊕_a exp_u(η) = q + nodeSec_G ∘ Φ_a` on all
  of `S_a` (on the core of the first sphere `b = 1`, on the core of the second `b = 0`, on `Z_a`
  the gluing relation `z w = c(a)`).  `nodeSec_u a = q + nodeSec_G ∘ M_{c(a)}⁻¹` is then the
  map `S² → E` with `nodeSec_u a ∘ Ψ_a = ⊕_a exp_u(η)` (`nodeSec_u_Psi`).
* **`nodeSec_contMDiff_u`**: `nodeSec_u a` is smooth on `S²`.  In the chart `χ` the section is
  smooth off `z = 0` (where `b` is a smooth function of `log |z|`) and equals `η(σ⁻¹(z/c(a)))`
  near `z = 0`; the Möbius map is read in the charts `χ`, `σ` near its three special points.
* **`memoir_glued_regular_node`**: the glued map is of the class the library's `StableMap`
  requires, `(k, δ₀)` for every `k` (in particular `k = 3`) and `δ₀ < 2π`: on `twoSpheres` for
  `a = 0`, on `S_a = nodeSa_surf a` for `a ≠ 0`.

The condition `(a, η) ∈ K` is not needed for the regularity: it holds for every smooth `η`.
The regularity for sections `η` of class `H^{3,δ₀}` only (not smooth) is not covered: it needs
the invariance of `H³` under smooth changes of coordinates, which is not formalized.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Smooth sections and the case `a = 0` -/

/-- **The smooth sections** along the nodal constant map, in the trivialization of `Q = E`:
`η : S → E` smooth on each sphere.  (The matching of the nodal values belongs to the core `K`.) -/
def NodeSecSmooth (η : twoSpheres.S → E) : Prop :=
  ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y : S2 => η (Sum.inl y : S22)) ∧
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y : S2 => η (Sum.inr y : S22))

lemma nodeSec_exp (q v : E) : nodeU_exp (Equiv.refl E) q v = q + v := rfl

lemma nodeSec_glued0_eq (q : E) (η : twoSpheres.S → E) :
    nodeU_glued0 (Equiv.refl E) q η =
      Sum.elim (fun y => q + η (Sum.inl y : S22)) (fun y => q + η (Sum.inr y : S22)) := by
  funext z; rcases z with y | y <;> rfl

/-- Over `a = 0` the family `exp_u(η) = q + η` is smooth on `twoSpheres`. -/
theorem nodeSec_contMDiff_zero {η : twoSpheres.S → E} (hη : NodeSecSmooth η) (q : E) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (nodeU_glued0 (Equiv.refl E) q η) := by
  rw [nodeSec_glued0_eq]
  exact (contMDiff_const.add hη.1).sumElim (contMDiff_const.add hη.2)

/-- **The regularity over `a = 0`**: `exp_u(η) = q + η` is continuous, of class `H^k_loc` near
every point and of class `(k, δ)` at both nodal points (`δ < 2π`). -/
theorem nodeSec_regular_zero {η : twoSpheres.S → E} (hη : NodeSecSmooth η) (q : E) (k : ℕ)
    {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    Continuous (nodeU_glued0 (Equiv.refl E) q η) ∧
      (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p,
        twoSpheres.IsClassNear (E := E) k δ (nodeU_glued0 (Equiv.refl E) q η) x) ∧
      ∀ x, twoSpheres.IsHlocNear (E := E) k (nodeU_glued0 (Equiv.refl E) q η) x := by
  have hc := nodeSec_contMDiff_zero hη q
  refine ⟨hc.continuous, fun p hp x hx => ?_, fun x => nodeSec_isHlocNear twoSpheres
    twoSpheres_target hc k x⟩
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact nodeSec_isClassNear_inl (nodeSec_contDiff_chart hη.1 (-1) (by norm_num)) q
      (fun _ => rfl) k hδ
  · exact nodeSec_isClassNear_inr (nodeSec_contDiff_chart hη.2 (-1) (by norm_num)) q
      (fun _ => rfl) k hδ

/-! ## 2. The glued section read on the sphere -/

section Glued

variable (β : ℝ → ℝ) (R : ℝ)

/-- The cut-off `b(z) = β_a(s)` in the coordinate `z = e^{-2π(s + 1 + it)}` (`b(0) = 0`). -/
def nodeSec_b (w : ℂ) : ℝ :=
  if w = 0 then 0 else βa β R (-Real.log ‖w‖ / (2 * Real.pi) - 1)

variable {β R}

lemma nodeSec_b_ep (s : ℝ) (t : S1) : nodeSec_b β R (nodeU_ep (s, t)) = βa β R s := by
  rw [nodeSec_b, if_neg (nodeU_ep_ne_zero _), nodeU_norm_ep, Real.log_exp]
  congr 1
  field_simp
  ring

lemma nodeSec_b_eq_one (hβ : IsCutoff β) {w : ℂ} (hw0 : w ≠ 0)
    (h : Real.exp (-Real.pi * R) ≤ ‖w‖) : nodeSec_b β R w = 1 := by
  rw [nodeSec_b, if_neg hw0]
  refine βa_one hβ ?_
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hl : -Real.pi * R ≤ Real.log ‖w‖ := by rwa [Real.le_log_iff_exp_le hpos]
  have hpi := Real.pi_pos
  rw [div_sub' (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

lemma nodeSec_b_eq_zero (hβ : IsCutoff β) {w : ℂ}
    (h : ‖w‖ ≤ Real.exp (-2 * Real.pi * (R / 2 + 2))) : nodeSec_b β R w = 0 := by
  rw [nodeSec_b]
  split_ifs with hw0
  · rfl
  refine βa_zero hβ ?_
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hl : Real.log ‖w‖ ≤ -2 * Real.pi * (R / 2 + 2) := by
    rwa [Real.log_le_iff_le_exp hpos]
  have hpi := Real.pi_pos
  rw [div_sub' (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

lemma nodeSec_contDiffAt_b (hβ : IsCutoff β) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (nodeSec_b β R) w := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw
  have hl : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) w :=
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w hn
  have hs : ContDiffAt ℝ ∞ (fun w : ℂ => βa β R (-Real.log ‖w‖ / (2 * Real.pi) - 1)) w := by
    unfold βa
    exact hβ.smooth.contDiffAt.comp w (((hl.neg.div_const _).sub contDiffAt_const).sub
      contDiffAt_const)
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
  simp [nodeSec_b, hw']

variable (β) in
open scoped Classical in
/-- **The glued section read on the first sphere**: `η(-e₂)` at `-e₂` (first sphere),
`η(-e₂)` of the second sphere at `z = 0`, and `b(z) η(z) + (1 - b(z)) η(χ⁻¹(c(a)/z))` otherwise,
`z = χ(y)`. -/
def nodeSec_G (a : ℂ) (η : twoSpheres.S → E) (y : S2) : E :=
  if y = -pt 2 then η (Sum.inl (-pt 2) : S22)
  else if nodeU_chart y = 0 then η (Sum.inr (-pt 2) : S22)
  else nodeSec_b β (glLength a) (nodeU_chart y) • η (Sum.inl y : S22) +
    (1 - nodeSec_b β (glLength a) (nodeU_chart y)) •
      η (Sum.inr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y)) : S22)

lemma nodeSec_G_chi (a : ℂ) (η : twoSpheres.S → E) (w : ℂ) :
    nodeSec_G β a η (nodeU_chart.symm w) =
      if w = 0 then η (Sum.inr (-pt 2) : S22)
      else nodeSec_b β (glLength a) w • η (Sum.inl (nodeU_chart.symm w) : S22) +
        (1 - nodeSec_b β (glLength a) w) •
          η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w)) : S22) := by
  simp only [nodeSec_G, nodeSa_chi_symm_ne, if_false, nodeSa_chi_chi_symm]

/-- **The glued map read on the sphere**: `⊕_a exp_u(η) = q + nodeSec_G ∘ Φ_a` on
`S_a = (S \ (D_x ∪ D_y)) ∪ Z_a`, for `0 < |a| < 1/2`. -/
theorem nodeSec_glued_eq (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (q : E)
    (η : twoSpheres.S → E) (z : nodeU_Sa nodeU_stdDisks (glLength a)) :
    nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z = q + nodeSec_G β a η (nodeSa_Phi a z) := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  rcases z with z | z
  · rcases nodeSa_core_cases z with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · change q + η (Sum.inl p : S22) = q + nodeSec_G β a η p
      congr 1
      by_cases hp2 : p = -pt 2
      · subst hp2; simp [nodeSec_G]
      · obtain ⟨-, hlt⟩ := ((nodeSa_not_disc_iff p).1 hp).resolve_left hp2
        have hw0 : nodeU_chart p ≠ 0 := by
          intro h; rw [h, norm_zero] at hlt; exact absurd hlt (not_lt.2 (Real.exp_pos _).le)
        have hb : nodeSec_b β (glLength a) (nodeU_chart p) = 1 := by
          refine nodeSec_b_eq_one hβ hw0 (le_trans ?_ hlt.le)
          exact Real.exp_le_exp.2 (by nlinarith)
        simp only [nodeSec_G, hp2, hw0, if_false, hb, sub_self, zero_smul, add_zero, one_smul]
    · change q + η (Sum.inr p : S22) = q + nodeSec_G β a η
        (nodeU_chart.symm (nodeSa_c a * sig p))
      congr 1
      rw [nodeSec_G_chi]
      by_cases hp2 : p = -pt 2
      · subst hp2; simp [nodeSa_sig_neg_pt2]
      · have hp2' : p ≠ pt 2 := by rintro rfl; exact hp nodeSa_disc_pt2
        have hs : sig p = (nodeU_chart p)⁻¹ := nodeSa_sig_eq_inv hp2 hp2'
        have hχ : nodeU_chart p ≠ 0 := fun h => hp2' ((nodeSa_chi_eq_zero_iff hp2).1 h)
        have hw0 : nodeSa_c a * sig p ≠ 0 :=
          mul_ne_zero (nodeSa_c_ne_zero a) (by rw [hs]; exact inv_ne_zero hχ)
        have hb : nodeSec_b β (glLength a) (nodeSa_c a * sig p) = 0 := by
          refine nodeSec_b_eq_zero hβ (le_trans (nodeSa_norm_core2 a hp).le ?_)
          exact Real.exp_le_exp.2 (by nlinarith)
        have hcw : nodeSa_c a / (nodeSa_c a * sig p) = nodeU_chart p := by
          rw [hs, div_mul_eq_div_div, div_self (nodeSa_c_ne_zero a), one_div, inv_inv]
        simp only [hw0, if_false, hb, zero_smul, zero_add, sub_zero, one_smul, hcw,
          nodeSa_chi_symm_chi hp2]
  · rw [memoir_glued_neck_node, nodeSec_exp, nodeSa_Phi_cyl]
    congr 1
    obtain ⟨⟨s, hs0, hsR⟩, t⟩ := z
    rw [nodeSec_G_chi, if_neg (nodeU_ep_ne_zero _), nodeSec_b_ep]
    simp only [glue, nodeU_pair, sh]
    rw [extP_of_nonneg _ hs0, extN_of_nonpos _ (by linarith : s - glLength a ≤ 0)]
    have hrel := nodeSa_gluing_relation a (⟨s, hs0, hsR⟩, t)
    have hc : nodeSa_c a / nodeU_ep (s, t) =
        nodeU_ep (-(s - glLength a), -(t - (glTwist a : S1))) := by
      rw [← hrel, mul_div_cancel_left₀ _ (nodeU_ep_ne_zero _)]
      rfl
    rw [hc]
    rfl

variable (β) in
/-- **The glued map on the sphere** `S_a ≅ S²`: `q + nodeSec_G ∘ M_{c(a)}⁻¹`. -/
def nodeSec_u (a : ℂ) (q : E) (η : twoSpheres.S → E) (y : S2) : E :=
  q + nodeSec_G β a η (nodeSa_mobInv (nodeSa_c a) y)

/-- `nodeSec_u a ∘ Ψ_a = ⊕_a exp_u(η)`. -/
theorem nodeSec_u_Psi (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (q : E)
    (η : twoSpheres.S → E) (z : nodeU_Sa nodeU_stdDisks (glLength a)) :
    nodeSec_u β a q η (nodeSa_Psi a z) = nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z := by
  rw [nodeSec_u, nodeSa_Psi, Function.comp_apply,
    nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha),
    nodeSec_glued_eq hβ ha0 ha]

end Glued

/-! ## 3. Smoothness -/

section Smooth

variable {β : ℝ → ℝ} {a : ℂ} {η : twoSpheres.S → E}

lemma nodeSec_cdiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℂ} {x : F}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => f w / g w) x := by
  simpa [div_eq_mul_inv] using hf.mul (hg.inv hx)

/-- **The glued section is smooth in the chart `χ`.** -/
theorem nodeSec_contDiff_G_chi (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hη : NodeSecSmooth η) : ContDiff ℝ ∞ (nodeSec_G β a η ∘ nodeU_chart.symm) := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hc0 := nodeSa_c_ne_zero a
  have f1 := nodeSec_contDiff_chart hη.1 (-1) (by norm_num)
  have f2 := nodeSec_contDiff_chart hη.2 (-1) (by norm_num)
  have g2 := nodeSec_contDiff_chart hη.2 1 (by norm_num)
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have hr : 0 < Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := Real.exp_pos _
    have hlin : ContDiffAt ℝ ∞ (fun w : ℂ => w / nodeSa_c a) 0 :=
      (contDiffAt_id.mul contDiffAt_const : ContDiffAt ℝ ∞ (fun w : ℂ => w * (nodeSa_c a)⁻¹) 0)
    refine (g2.contDiffAt.comp (0 : ℂ) hlin).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw'
    rw [mem_ball_zero_iff] at hw'
    simp only [Function.comp_apply, nodeSec_G_chi]
    split_ifs with h0
    · subst h0; simp [nodeSa_sig_symm_zero]
    · rw [nodeSec_b_eq_zero hβ hw'.le, zero_smul, zero_add, sub_zero, one_smul,
        ← nodeSa_chi_symm_inv (div_ne_zero h0 hc0), inv_div]
  · have hs : ContDiffAt ℝ ∞ (fun w : ℂ => nodeSec_b β (glLength a) w •
        η (Sum.inl (nodeU_chart.symm w) : S22) + (1 - nodeSec_b β (glLength a) w) •
          η (Sum.inr (nodeU_chart.symm (nodeSa_c a / w)) : S22)) w := by
      have hb := nodeSec_contDiffAt_b (R := glLength a) hβ hw
      have hdiv : ContDiffAt ℝ ∞ (fun w : ℂ => nodeSa_c a / w) w :=
        nodeSec_cdiv contDiffAt_const contDiffAt_id hw
      exact (hb.smul f1.contDiffAt).add ((contDiffAt_const.sub hb).smul
        (f2.contDiffAt.comp w hdiv))
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    simp only [Function.comp_apply, nodeSec_G_chi, if_neg hw']

/-- **The glued section is smooth in the chart `σ`.** -/
theorem nodeSec_contDiff_G_sig (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hη : NodeSecSmooth η) : ContDiff ℝ ∞ (nodeSec_G β a η ∘ sig.symm) := by
  have hR := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hχ := nodeSec_contDiff_G_chi hβ ha0 ha hη
  have g1 := nodeSec_contDiff_chart hη.1 1 (by norm_num)
  rw [contDiff_iff_contDiffAt]
  intro ζ
  by_cases hζ : ζ = 0
  · subst hζ
    refine g1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ'
    rw [mem_ball_zero_iff] at hζ'
    simp only [Function.comp_apply]
    by_cases h0 : ζ = 0
    · subst h0; simp [nodeSec_G, nodeSa_sig_symm_zero]
    · rw [← nodeSa_chi_symm_inv h0, nodeSec_G_chi, if_neg (inv_ne_zero h0)]
      have hb : nodeSec_b β (glLength a) ζ⁻¹ = 1 := by
        refine nodeSec_b_eq_one hβ (inv_ne_zero h0) ?_
        rw [norm_inv]
        have h1 : 1 < ‖ζ‖⁻¹ := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, hζ'⟩
        refine le_trans ?_ h1.le
        rw [Real.exp_le_one_iff]
        nlinarith
      rw [hb, sub_self, zero_smul, add_zero, one_smul]
  · refine (hχ.contDiffAt.comp ζ (contDiffAt_inv ℝ hζ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hζ] with ζ' hζ'
    simp only [Function.comp_apply, nodeSa_chi_symm_inv hζ']

/-- **The glued map `S² → E` is smooth.** -/
theorem nodeSec_contMDiff_u (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (q : E)
    (hη : NodeSecSmooth η) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (nodeSec_u β a q η) := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  set c := nodeSa_c a with hcdef
  have h1c : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have h1I := nodeSa_one_sub_I_ne
  have hIc : Complex.I - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcI)
  have hχ := nodeSec_contDiff_G_chi hβ ha0 ha hη
  have hσ := nodeSec_contDiff_G_sig hβ ha0 ha hη
  refine contMDiff_const.add ?_
  intro y
  by_cases hy : y = -pt 2
  · -- near `-e₂`, in the chart `σ`: `M⁻¹ = χ⁻¹ ∘ Mt ∘ σ`
    subst hy
    let Mt : ℂ → ℂ := fun ζ => (Complex.I * (1 - c) - c * (1 - Complex.I) * ζ) /
      ((1 - c) - (1 - Complex.I) * ζ)
    have hden0 : (1 - c) - (1 - Complex.I) * sig (-pt 2) ≠ 0 := by
      rw [nodeSa_sig_neg_pt2, mul_zero, sub_zero]; exact h1c
    have hMt : ContDiffAt ℝ ∞ Mt (sig (-pt 2)) :=
      nodeSec_cdiv (by fun_prop) (by fun_prop) hden0
    have hsrc : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    refine nodeSec_contMDiffAt_sig nodeSa_pt2_ne_neg.symm (hχ.contDiffAt.comp _ hMt) ?_
    have hcont : ContinuousAt (fun y : S2 => (1 - c) - (1 - Complex.I) * sig y) (-pt 2) :=
      continuousAt_const.sub (continuousAt_const.mul (sig.continuousAt hsrc))
    filter_upwards [sig.open_source.mem_nhds hsrc, hcont.eventually (isOpen_ne.mem_nhds hden0)]
      with y hys hyd
    simp only [Function.comp_apply]
    by_cases hy2 : y = -pt 2
    · subst hy2
      have : Mt (sig (-pt 2)) = Complex.I := by
        simp only [Mt, nodeSa_sig_neg_pt2, mul_zero, sub_zero]; field_simp
      rw [this, nodeSa_chi_symm_I]
      simp [nodeSa_mobInv]
    · have hy2' : y ≠ pt 2 := (mem_sig_source_iff y).1 hys
      have hsy := nodeSa_sig_eq_inv hy2 hy2'
      have hw0 : nodeU_chart y ≠ 0 := fun h => hy2' ((nodeSa_chi_eq_zero_iff hy2).1 h)
      have hinf : nodeU_chart y ≠ nodeSa_Minf c := by
        intro h
        apply hyd
        rw [hsy, h, nodeSa_Minf, inv_div]
        field_simp
        ring
      have hmob : nodeSa_mobInv c y = nodeU_chart.symm (nodeSa_Minv c (nodeU_chart y)) := by
        simp [nodeSa_mobInv, hy2, hinf]
      rw [hmob]
      congr 2
      simp only [Mt, nodeSa_Minv, hsy]
      have hd : (1 - c) - (1 - Complex.I) * (nodeU_chart y)⁻¹ ≠ 0 := by rwa [hsy] at hyd
      have hd' : nodeU_chart y * (1 - c) - (1 - Complex.I) ≠ 0 := by
        intro h; apply hd
        field_simp
        linear_combination h
      field_simp
  by_cases hinf : nodeU_chart y = nodeSa_Minf c
  · -- near `χ⁻¹(M_c(∞))`, from `χ` to `σ`: `M⁻¹ = σ⁻¹ ∘ Mr ∘ χ`
    let Mr : ℂ → ℂ := fun w => (w * (1 - c) - (1 - Complex.I)) /
      (Complex.I * w * (1 - c) - c * (1 - Complex.I))
    have hden0 : Complex.I * nodeU_chart y * (1 - c) - c * (1 - Complex.I) ≠ 0 := by
      rw [hinf, nodeSa_Minf]
      field_simp
      intro h
      apply mul_ne_zero h1I hIc
      linear_combination h
    have hMr : ContDiffAt ℝ ∞ Mr (nodeU_chart y) := nodeSec_cdiv (by fun_prop) (by fun_prop) hden0
    have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    refine nodeSec_contMDiffAt_chi hy (hσ.contDiffAt.comp _ hMr) ?_
    have hcont : ContinuousAt (fun y : S2 =>
        Complex.I * nodeU_chart y * (1 - c) - c * (1 - Complex.I)) y :=
      ((continuousAt_const.mul (nodeU_chart.continuousAt hsrc)).mul continuousAt_const).sub
        continuousAt_const
    filter_upwards [nodeU_chart.open_source.mem_nhds hsrc,
      hcont.eventually (isOpen_ne.mem_nhds hden0)] with y' hys hyd
    have hy' : y' ≠ -pt 2 := (nodeSa_mem_chi_source_iff y').1 hys
    simp only [Function.comp_apply]
    by_cases h' : nodeU_chart y' = nodeSa_Minf c
    · have : Mr (nodeU_chart y') = 0 := by
        simp only [Mr, h', nodeSa_Minf]
        rw [div_mul_cancel₀ _ h1c, sub_self, zero_div]
      rw [this, nodeSa_sig_symm_zero]
      simp [nodeSa_mobInv, hy', h', ← hcdef]
    · have hmob : nodeSa_mobInv c y' = nodeU_chart.symm (nodeSa_Minv c (nodeU_chart y')) := by
        simp [nodeSa_mobInv, hy', h']
      have hnum : nodeU_chart y' * (1 - c) - (1 - Complex.I) ≠ 0 := by
        intro h; apply h'; rw [nodeSa_Minf, eq_div_iff h1c]; linear_combination h
      have hMr0 : Mr (nodeU_chart y') ≠ 0 := div_ne_zero hnum hyd
      have hinv : nodeSa_Minv c (nodeU_chart y') = (Mr (nodeU_chart y'))⁻¹ := by
        simp only [Mr, nodeSa_Minv, inv_div]
      rw [hmob, hinv, nodeSa_chi_symm_inv hMr0]
  · -- generic points, in the chart `χ`: `M⁻¹ = χ⁻¹ ∘ M_c⁻¹ ∘ χ`
    have hden0 : nodeU_chart y * (1 - c) - (1 - Complex.I) ≠ 0 := by
      intro h; apply hinf; rw [nodeSa_Minf, eq_div_iff h1c]; linear_combination h
    have hM : ContDiffAt ℝ ∞ (nodeSa_Minv c) (nodeU_chart y) := by
      unfold nodeSa_Minv
      exact nodeSec_cdiv (by fun_prop) (by fun_prop) hden0
    have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    refine nodeSec_contMDiffAt_chi hy (hχ.contDiffAt.comp _ hM) ?_
    have hcont : ContinuousAt (fun y : S2 => nodeU_chart y) y := nodeU_chart.continuousAt hsrc
    filter_upwards [nodeU_chart.open_source.mem_nhds hsrc,
      hcont.eventually (isOpen_ne.mem_nhds hinf)] with y' hys hyd
    have hy' : y' ≠ -pt 2 := (nodeSa_mem_chi_source_iff y').1 hys
    simp [nodeSa_mobInv, hy', hyd, ← hcdef]

end Smooth

/-! ## 4. The regularity of the glued maps -/

/-- **The glued maps of the good uniformizing family at the nodal constant map are of the class
of the library's `StableMap`** (Memoir Definitions 1.1, 1.4, 3.9; `k = 3` is the memoir's class
`(3, δ₀)`): for a cut-off `β`, `q ∈ E`, a smooth section `η` and `δ₀ < 2π`,
1. over `a = 0`, `exp_u(η)` on `twoSpheres` is continuous, of class `(k, δ₀)` at the nodal points
   and of class `H^k_loc` near every point;
2. for `0 < |a| < 1/2`, the map `u : S² → E` with `u ∘ Ψ_a = ⊕_a exp_u(η)` (unique, `Ψ_a` is a
   bijection) is smooth, hence continuous, and of class `H^k_loc` near every point of
   `S_a = nodeSa_surf a` (which has no nodal pairs). -/
theorem memoir_glued_regular_node {β : ℝ → ℝ} (hβ : IsCutoff β) (q : E) {η : twoSpheres.S → E}
    (hη : NodeSecSmooth η) (k : ℕ) {δ₀ : ℝ} (hδ : δ₀ < 2 * Real.pi) :
    (Continuous (nodeU_glued0 (Equiv.refl E) q η) ∧
      (∀ p ∈ twoSpheres.nodes, ∀ x ∈ p,
        twoSpheres.IsClassNear (E := E) k δ₀ (nodeU_glued0 (Equiv.refl E) q η) x) ∧
      ∀ x, twoSpheres.IsHlocNear (E := E) k (nodeU_glued0 (Equiv.refl E) q η) x) ∧
    ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
      (∀ z, nodeSec_u β a q η (nodeSa_Psi a z) =
        nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z) ∧
      (∀ u : S2 → E, (∀ z, u (nodeSa_Psi a z) =
        nodeU_glued (Equiv.refl E) q nodeU_stdDisks β a η z) → u = nodeSec_u β a q η) ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (nodeSec_u β a q η) ∧
      ∀ x, (nodeSa_surf a ha0 ha).IsHlocNear (E := E) k (nodeSec_u β a q η) x := by
  refine ⟨nodeSec_regular_zero hη q k hδ, fun a ha0 ha => ⟨nodeSec_u_Psi hβ ha0 ha q η,
    fun u hu => funext fun y => ?_, nodeSec_contMDiff_u hβ ha0 ha q hη, fun x =>
      nodeSec_isHlocNear (nodeSa_surf a ha0 ha) S2_target
        (nodeSec_contMDiff_u hβ ha0 ha q hη) k x⟩⟩
  obtain ⟨z, rfl⟩ := (nodeSa_Psi_bijective ha0 ha).2 y
  rw [hu, nodeSec_u_Psi hβ ha0 ha]

end GWMemoir
