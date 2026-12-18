import GWMemoir.P1NN15
import GWMemoir.P1NZeroBound

/-!
# Two ghost-bubble charts of one stratum: the readings on the far neck for small sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nn_far_rep_tau` identifies the far neck map with the neck block of the new section
`η'` of the transition over `a = 0`, under the readings `GWMemoir.P1NNReadAt` on the far neck and
at the node.  This file shows that these readings hold for every section `η_x` with `‖x‖` small,
for a fixed smooth map `g` of `S²` that sends the disc `|φ| < 1` of the chart `φ` at `e₂` into
the domain of `φ` (for `g = M_{c'}⁻¹ ∘ M_c` this holds for `c' = c`, `g = id`), and with `G` a
smooth extension of `φ ∘ g ∘ φ⁻¹` from the disc `|φ| ≤ 1/2` to `ℝ²` (`p1nnGExt`).

The points involved are small in the chart: on the far neck the domain map moves the first
polar coordinate by at most `3/8` (`GWMemoir.p1nn_lift_fst`), so `D y` lies at `s ≥ 17/8`, where
`|φ(u₀(D y))| = 2e^{−2πs} ≤ 1/4`; and `|Γ η_x(D y)| ≤ 2K‖x‖` by the bounds of
`GWMemoir.p1NEta_bound`.

## Main results

* `p1nnGExt`, **`contDiff_p1nnGExt`**, `p1nnGExt_eq`: the extension `G` of `φ ∘ g ∘ φ⁻¹`;
* `p1nn_readAt_of`: the readings at a point from a bound on the chart points;
* `p1nn_eta_far_bound`: `‖Γ η_x‖ ≤ 2K‖x‖` on `s ≥ 2` of the neck at `inl e₂`;
* `p1nn_far_dom_shift`: the domain map `D_q` of the family `P1NNFam1` moves `s` by at most `3/8`;
* **`p1nn_readAt_small`**: the readings on the far neck and at the node for `‖x‖ < r`;
* **`p1nn_far_rep_tau_small`**: `GWMemoir.p1nn_far_rep_tau` for `g = M_{c'}⁻¹ ∘ M_c`,
  `G = p1nnGExt`, `‖x‖ < r`, without the reading hypotheses;
* `p1nn_mobG_witness`: the hypothesis on `g` holds for `c' = c`; **`p1nn_mobG_nhds`**: it holds
  for every `c'` in a neighbourhood of `c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The extension of the chart reading of a fixed map -/

section Ext

variable (gf : S2 → S2)

/-- The chart points `v` at which `g(φ⁻¹ v)` lies in the domain of `φ`. -/
def p1nnGO : Set E2 := {v | gf ((φ₂).symm v) ∈ (φ₂).source}

/-- The chart reading `φ ∘ g ∘ φ⁻¹`. -/
def p1nnGRd (v : E2) : E2 := φ₂ (gf ((φ₂).symm v))

/-- The bump function at `0`: `1` on the closed ball of radius `1/2`, `0` off the ball of radius
`3/4`. -/
def p1nnGψ : ContDiffBump (0 : E2) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- **The extension** `G(w, v) = v + ψ(v)·(φ(g(φ⁻¹ v)) − v)` (independent of `w`). -/
def p1nnGExt (d : ℕ) (q : (Fin d → ℝ) × E2) : E2 :=
  q.2 + p1nnGψ q.2 • (p1nnGRd gf q.2 - q.2)

variable {gf}

lemma isOpen_p1nnGO (hgs : Continuous gf) : IsOpen (p1nnGO gf) :=
  (hgs.comp (contMDiff_s2_symm (pt 2 : S2)).continuous).isOpen_preimage _
    (isOpen_extChartAt_source _)

lemma contDiffOn_p1nnGRd (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) :
    ContDiffOn ℝ ∞ (p1nnGRd gf) (p1nnGO gf) := by
  have hin : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun v : E2 => gf ((φ₂).symm v) :=
    hgs.comp (contMDiff_s2_symm _)
  have h : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1nnGRd gf) (p1nnGO gf) :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (x := (pt 2 : S2))).comp hin.contMDiffOn
      fun v hv => by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hv
  exact contMDiffOn_iff_contDiffOn.1 h

/-- **The extension is `C^∞`** when `g` is smooth and sends the disc `|φ| < 1` into the domain
of `φ`. -/
theorem contDiff_p1nnGExt (hgs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf)
    (hg : ∀ v : E2, ‖v‖ < 1 → gf ((φ₂).symm v) ∈ (φ₂).source) (d : ℕ) :
    ContDiff ℝ ∞ (p1nnGExt gf d) := by
  have h : ContDiff ℝ ∞ fun v : E2 => v + p1nnGψ v • (p1nnGRd gf v - v) := by
    refine contDiff_id.add ?_
    refine p1mc_contDiff_smul_of_closed (K := closedBall (0 : E2) (3 / 4)) p1nnGψ.contDiff
      (fun y hy => ?_) isClosed_closedBall (isOpen_p1nnGO hgs.continuous) ?_
      ((contDiffOn_p1nnGRd hgs).sub contDiffOn_id)
    · refine p1nnGψ.zero_of_le_dist ?_
      rw [mem_closedBall, not_le] at hy
      exact hy.le
    · intro v hv
      exact hg v (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hv) (by norm_num))
  exact h.comp contDiff_snd

/-- **`G = φ ∘ g ∘ φ⁻¹` on the disc `|v| ≤ 1/2`.** -/
theorem p1nnGExt_eq {d : ℕ} (w : Fin d → ℝ) {v : E2} (hv : ‖v‖ ≤ 1 / 2) :
    p1nnGExt gf d (w, v) = p1nnGRd gf v := by
  have h1 : p1nnGψ v = 1 :=
    p1nnGψ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hv)
  simp only [p1nnGExt, h1, one_smul, add_sub_cancel]

end Ext

/-! ## 2. The readings at a point -/

section ReadAt

variable {gf : S2 → S2} {d : ℕ}

/-- **The readings at `y`** hold when `u₀ y` lies in the disc `|φ| < 1` and the chart point
`φ(u₀(D y)) + Γ η(D y)` and `φ(u₀(D y))` have norms summing to at most `1/2`. -/
theorem p1nn_readAt_of (hg : ∀ v : E2, ‖v‖ < 1 → gf ((φ₂).symm v) ∈ (φ₂).source)
    (w : Fin d → ℝ) {Dm : S22 → S22} {η : Section E2 twoSpheres} {y : S22}
    (hy : p1NFold y ∈ (φ₂).source) (hy1 : ‖φ₂ (p1NFold y)‖ < 1)
    (hD : p1NFold (Dm y) ∈ (φ₂).source)
    (hb : ‖φ₂ (p1NFold (Dm y))‖ + ‖p1nnGm (Dm y) (η (Dm y))‖ ≤ 1 / 2) :
    P1NNReadAt (p1nnGExt gf d) w gf Dm η y := by
  have hn := norm_nonneg (p1nnGm (Dm y) (η (Dm y)))
  have hD1 : ‖φ₂ (p1NFold (Dm y))‖ < 1 := by linarith
  have hpt : ‖φ₂ (p1NFold (Dm y)) + p1nnGm (Dm y) (η (Dm y))‖ ≤ 1 / 2 :=
    (norm_add_le _ _).trans hb
  refine ⟨hy, hy1, hD, hD1, ?_, ?_⟩
  · rw [p1NLoc_chart hD (p1lCen_of_chart_lt hD hD1)]
    exact hg _ (lt_of_le_of_lt hpt (by norm_num))
  · rw [p1nnGExt_eq _ hpt]
    rfl

end ReadAt

/-! ## 3. The bounds on the neck at `inl e₂` -/

section Bounds

/-- The polar point `σ(p)` of the neck at `inl e₂` lies in the chart at `e₂`, with
`|φ(σ(p))| = 2e^{−2πs}`. -/
lemma p1nn_phi_polar (p : ℝ × ℝ) :
    p1NFold (twoSpheres.polar holChartInl p) ∈ (φ₂).source ∧
      ‖φ₂ (p1NFold (twoSpheres.polar holChartInl p))‖ = 2 * Real.exp (-2 * Real.pi * p.1) := by
  rw [p1nn_polar_inl]
  refine ⟨p1ns_mem_source (nodeSa_chi_symm_ne _), ?_⟩
  change ‖φ₂ (nodeU_chart.symm (expPolar p))‖ = _
  rw [p1np_norm_phi_symm]
  have hn : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by
    rw [← p1nn_E_expPolar, p1nn_norm_E]; simp
  rw [hn]

/-- `2e^{−2πs} ≤ 1/4` for `s ≥ 2`. -/
lemma p1nn_two_exp_le {s : ℝ} (hs : 2 ≤ s) : 2 * Real.exp (-2 * Real.pi * s) ≤ 1 / 4 := by
  have hpi := Real.pi_gt_three
  have h1 : 12 ≤ 2 * Real.pi * s := by nlinarith
  have h2 : 1 + 2 * Real.pi * s ≤ Real.exp (2 * Real.pi * s) := by
    have := Real.add_one_le_exp (2 * Real.pi * s); linarith
  have h3 : Real.exp (-2 * Real.pi * s) = (Real.exp (2 * Real.pi * s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h3]
  have h4 : (Real.exp (2 * Real.pi * s))⁻¹ ≤ 1 / 13 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  linarith

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **The bounds of `η_x` on the neck at `inl e₂`** (`s₀ = 1`): `‖η_x(node)‖ ≤ K‖x‖` and
`‖Γ η_x(σ(p))‖ ≤ 2K‖x‖` for `s ≥ 2`. -/
theorem p1nn_eta_far_bound {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : (p1NEuSc hA δ h0 hmono hD) 0,
      ‖p1NEta hA δ h0 hmono hD x (Sum.inl (pt 2))‖ ≤ K * ‖x‖ ∧
      ∀ p : ℝ × ℝ, 2 ≤ p.1 →
        ‖p1nnGm (twoSpheres.polar holChartInl p)
          (p1NEta hA δ h0 hmono hD x (twoSpheres.polar holChartInl p))‖ ≤ 2 * K * ‖x‖ := by
  obtain ⟨K, hK, hb⟩ := p1NEta_bound hA δ h0 hmono hD
  refine ⟨K, hK, fun x => ?_⟩
  have hhol : A.hol j = holChartInl := by rw [hA j, hj]; rfl
  obtain ⟨h1, h2⟩ := (hb x).2 j
  rw [hj] at h1
  refine ⟨h1, fun p hp => ?_⟩
  have h3 := h2 p (by rw [hs]; linarith)
  rw [hhol, hj] at h3
  change ‖p1nnGm (twoSpheres.polar holChartInl p)
      (p1NEta hA δ h0 hmono hD x (twoSpheres.polar holChartInl p)) -
      p1NEta hA δ h0 hmono hD x (Sum.inl (pt 2))‖ ≤ K * ‖x‖ at h3
  have h4 := norm_le_insert' (p1nnGm (twoSpheres.polar holChartInl p)
      (p1NEta hA δ h0 hmono hD x (twoSpheres.polar holChartInl p)))
    (p1NEta hA δ h0 hmono hD x (Sum.inl (pt 2)))
  linarith

end Bounds

/-! ## 4. The domain map of the family on the far neck -/

section Dom

variable {z : S2} {κ₀ : E2} {ρ : ℝ} {Λ dd : ℂ × E2 → ℂ}

/-- **`D_q` moves the first polar coordinate by at most `3/8`** on the far neck, and sends the
node to itself. -/
theorem p1nn_far_dom_shift (s : Fin 3) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
    (hF : P1NNFam1 z κ₀ ρ Λ dd) {w : E2} (hw : w ∈ ball κ₀ ρ)
    (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 0) (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 2) :
    (∀ xx : ℝ × ℝ, 3 / 2 ≤ xx.1 → ∃ p : ℝ × ℝ, xx.1 - 3 / 8 ≤ p.1 ∧
      (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm w) hq0 hq2).φ
          (twoSpheres.polar holChartInl (xx.1 + 1, xx.2)) =
        twoSpheres.polar holChartInl (p.1 + 1, p.2)) ∧
      (p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm w) hq0 hq2).φ (Sum.inl (pt 2)) =
        Sum.inl (pt 2) := by
  obtain ⟨hDm, hdd⟩ := p1nn_far_dom_family s hΛb hF hw hq0 hq2
  refine ⟨fun xx hxx => ?_, by rw [p1nnDom_inl, p1nnMu_e2]⟩
  refine ⟨Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), w), xx), ?_,
    hDm xx (by linarith)⟩
  have h := p1nn_lift_fst hΛb dd ((0 : ℂ), w) xx
  have h2 := (abs_le.1 h).1
  linarith

end Dom

/-! ## 5. The readings for small sections -/

section Small

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **The readings for small sections**: there is `r > 0` such that for `‖x‖ < r`, every map `g`
sending the disc `|φ| < 1` into the domain of `φ`, and every domain map `D` with `D(node) = node`
that moves the first polar coordinate of the far neck by at most `3/8`, the readings
`P1NNReadAt` with `G = p1nnGExt g` hold on the far neck `s ≥ 3/2` and at the node. -/
theorem p1nn_readAt_small {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      ∀ {gf : S2 → S2}, (∀ v : E2, ‖v‖ < 1 → gf ((φ₂).symm v) ∈ (φ₂).source) →
      ∀ {d : ℕ} (w : Fin d → ℝ) {Dm : S22 → S22},
      (∀ xx : ℝ × ℝ, 3 / 2 ≤ xx.1 → ∃ p : ℝ × ℝ, xx.1 - 3 / 8 ≤ p.1 ∧
        Dm (twoSpheres.polar holChartInl (xx.1 + 1, xx.2)) =
          twoSpheres.polar holChartInl (p.1 + 1, p.2)) →
      Dm (Sum.inl (pt 2)) = Sum.inl (pt 2) →
      (∀ xx : ℝ × ℝ, 3 / 2 ≤ xx.1 →
        P1NNReadAt (p1nnGExt gf d) w gf Dm (p1NEta hA δ h0 hmono hD x)
          (twoSpheres.polar holChartInl (xx.1 + 1, xx.2))) ∧
      P1NNReadAt (p1nnGExt gf d) w gf Dm (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 2)) := by
  obtain ⟨K, hK, hb⟩ := p1nn_eta_far_bound hA δ h0 hmono hD hj hs
  refine ⟨1 / (8 * (K + 1)), by positivity, fun x hx gf hg d w Dm hDm hnode => ?_⟩
  have hx0 := norm_nonneg x
  have hKx : 2 * K * ‖x‖ ≤ 1 / 4 := by
    have h1 : 2 * K * ‖x‖ ≤ 2 * K * (1 / (8 * (K + 1))) :=
      mul_le_mul_of_nonneg_left hx.le (by positivity)
    have h2 : 2 * K * (1 / (8 * (K + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨hn, hfar⟩ := hb x
  refine ⟨fun xx hxx => ?_, ?_⟩
  · obtain ⟨p, hp, hDp⟩ := hDm xx hxx
    obtain ⟨hy, hy1⟩ := p1nn_phi_polar (xx.1 + 1, xx.2)
    obtain ⟨hD', hD1⟩ := p1nn_phi_polar (p.1 + 1, p.2)
    have hp2 : (2 : ℝ) ≤ (p.1 + 1, p.2).1 := by simp only; linarith
    refine p1nn_readAt_of hg w hy ?_ ?_ ?_
    · rw [hy1]
      have := p1nn_two_exp_le (s := (xx.1 + 1, xx.2).1) (by simp only; linarith)
      linarith
    · rw [hDp]; exact hD'
    · rw [hDp, hD1]
      have e1 := p1nn_two_exp_le hp2
      have e2 := hfar _ hp2
      linarith
  · have hs2 : (pt 2 : S2) ∈ (φ₂).source := mem_extChartAt_source _
    have h00 : φ₂ (pt 2 : S2) = 0 := gwIso_extChartAt_self _
    have hF : p1NFold (Sum.inl (pt 2) : S22) = pt 2 := rfl
    refine p1nn_readAt_of hg w hs2 (by rw [hF, h00, norm_zero]; exact one_pos)
      (by rw [hnode]; exact hs2) ?_
    rw [hnode, hF, h00, norm_zero, zero_add]
    have e : p1nnGm (Sum.inl (pt 2) : S22) (p1NEta hA δ h0 hmono hD x (Sum.inl (pt 2))) =
        p1NEta hA δ h0 hmono hD x (Sum.inl (pt 2)) :=
      tangentCoordChange_self hs2
    rw [e]
    nlinarith

end Small

/-! ## 6. The far neck block of the transition for small sections -/

section Tau

/-- The map `g = M_{c'}⁻¹ ∘ M_c` is smooth. -/
lemma p1nn_contMDiff_mobG (c c' : p1Conf3) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1MobInv c' ∘ p1Mob c) :=
  (contMDiff_p1MobInv_left c').comp (contMDiff_p1Mob_left c)

/-- **Witness**: for `c' = c`, `g = M_c⁻¹ ∘ M_c = id` sends the disc `|φ| < 1` into the domain
of `φ`. -/
theorem p1nn_mobG_witness (c : p1Conf3) :
    ∀ v : E2, ‖v‖ < 1 → (p1MobInv c ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source := fun v _ => by
  rw [Function.comp_apply, p1MobInv_p1Mob]
  exact s2_symm_mem_source _ v

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **The far neck block of the transition over `a = 0` for small sections**: there is `r > 0`
such that for `‖x‖ < r`, with `g = M_{c'}⁻¹ ∘ M_c` sending the disc `|φ| < 1` into the domain of
`φ`, `G = p1nnGExt g`, and `x'` related to `x` by the formula of the transition with
`D = D_q`, `q = ψ_z⁻¹(g y)`, `g y ∈ ball κ₀ ρ` in the family `P1NNFam1`, the far neck map at the
old neck block of `x` gives the neck block of `x'` on `s ≥ 3/2`: the constant, and the remainder
almost everywhere.  (`GWMemoir.p1nn_far_rep_tau` with its reading hypotheses discharged.) -/
theorem p1nn_far_rep_tau_small (s : Fin 3) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    (hs : A.s0 j = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x x' : (p1NEuSc hA δ h0 hmono hD) 0), ‖x‖ < r →
      ∀ {c c' : p1Conf3}
        (hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {Y : ScBanach} {d : ℕ} {g : Y 0 → (ScBanach.const E2) 0}
        {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} {z : S2} {κ₀ : E2} {ρ : ℝ}
        {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρ Λ dd)
        (hδ : ∀ n, δ n < 2 * Real.pi)
        (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (_hyb : g yb.1 ∈ ball κ₀ ρ)
        (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 0)
        (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 2)
        (_hτ : ∀ y, p1NEta hA δ h0 hmono hD x' y = p1NLocInv (p1NFold y)
          (p1MobInv c' (p1nnU0 c x
            ((p1nnDom s ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ y))))
        (_hyb2 : yb.2 = p1nnOldB δ h0 hmono j x.1) (k : Fin p1mcN),
      (p1nnFar δ h0 hmono (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g (p1nnBg hA δ h0 hmono hδ j) yb k).1 =
        neckConst (p1NAtlas A hA) j k (p1NEta hA δ h0 hmono hD x') ∧
      ∀ᵐ x₁ ∂cyl, 3 / 2 ≤ x₁.1 →
        (H.val (p1nnFar δ h0 hmono (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
            (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g
            (p1nnBg hA δ h0 hmono hδ j) yb k).2 : ℝ × ℝ → ℝ) x₁ =
          neckRep (p1NAtlas A hA) j k (p1NEta hA δ h0 hmono hD x') x₁ := by
  obtain ⟨r, hr, hR⟩ := p1nn_readAt_small hA δ h0 hmono hD hj hs
  refine ⟨r, hr, fun x x' hx c c' hg Y d g wf z κ₀ ρ Λ dd hd hΛ hΛb hF hδ yb hyb hq0 hq2 hτ
    hyb2 k => ?_⟩
  obtain ⟨hDm, hnode⟩ := p1nn_far_dom_shift s hΛb hF hyb hq0 hq2
  obtain ⟨hfar, hn⟩ := hR x hx hg (wf yb.1) hDm hnode
  exact p1nn_far_rep_tau hA δ h0 hmono hD (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
    hd hΛ hΛb hF hδ s hj hs yb hyb hq0 hq2 hτ hyb2 hfar hn k

end Tau

/-! ## 7. Nearby configurations -/

section Near

/-- **The hypothesis on `g = M_{c'}⁻¹ ∘ M_c` holds for `c'` near `c`**: `g` sends the disc
`|φ| < 1` into the domain of `φ` for every `c'` in a neighbourhood of `c` (compactness of the
closed disc; at `c' = c`, `g = id`). -/
theorem p1nn_mobG_nhds (c : p1Conf3) :
    ∀ᶠ c' in 𝓝 c, ∀ v : E2, ‖v‖ < 1 →
      (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source := by
  have hK : IsCompact (closedBall (0 : E2) 1) := isCompact_closedBall _ _
  have hp : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : p1Conf3 × E2 => ((q.1, p1Mob c ((φ₂).symm q.2)) : p1Conf3 × S2)) :=
    contMDiff_fst.prodMk ((contMDiff_p1Mob_left c).comp
      ((contMDiff_s2_symm (pt 2 : S2)).comp contMDiff_snd))
  have hm : ContMDiff (p1I3.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun q : p1Conf3 × E2 => ((q.1, p1Mob c ((φ₂).symm q.2)) : p1Conf3 × S2))) :=
    ContMDiff.comp (I' := p1I3.prod 𝓘(ℝ, E2)) contMDiff_p1MobInv hp
  have hcont : Continuous fun q : p1Conf3 × E2 => p1MobInv q.1 (p1Mob c ((φ₂).symm q.2)) :=
    hm.continuous
  have hopen : IsOpen ((fun q : p1Conf3 × E2 => p1MobInv q.1 (p1Mob c ((φ₂).symm q.2))) ⁻¹'
      (φ₂).source) :=
    hcont.isOpen_preimage _ (isOpen_extChartAt_source _)
  have h := hK.eventually_forall_of_forall_eventually (x₀ := c)
    (P := fun c' v => p1MobInv c' (p1Mob c ((φ₂).symm v)) ∈ (φ₂).source) fun v _ => by
      refine hopen.mem_nhds ?_
      change p1MobInv c (p1Mob c ((φ₂).symm v)) ∈ (φ₂).source
      rw [p1MobInv_p1Mob]
      exact s2_symm_mem_source _ v
  filter_upwards [h] with c' hc' v hv
  exact hc' v (mem_closedBall_zero_iff.2 hv.le)

end Near

end GWMemoir
