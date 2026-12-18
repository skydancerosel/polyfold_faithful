import GWMemoir.P1NN18

/-!
# Two ghost-bubble charts of one stratum: the reading on the near part of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the far part of the neck at the node `inl e₂` the new section of the transition over `a = 0`
is the far neck map of the old neck block (`GWMemoir.p1nn_far_rep_tau_small`).  On the near part
(polar coordinate `s ∈ [1, 5/2]`, the representative coordinate `x₁ ∈ [0, 3/2]`) the domain map
sends the point to polar coordinate `s' ∈ [5/8, 23/8]`, where the old section is read through
the moved section `Z` of `GWMemoir.P1NN18` (with the cut-off `p1nnPhiB`, `1` at `s' ≤ 3`).  There

  `Γ η'(y) = G(φ(μ y) + Z(y)) − φ(y)`,

`G = p1nnGExt g` the extension of `φ ∘ g ∘ φ⁻¹`, `φ` the chart at `e₂`, `Γ` the change of charts
of `S²` from `y` to `e₂` (**`p1nn_near_read`**), whenever `|Z(y)| ≤ 1/4`.  This is the formula
that the near part of the new neck block is built from.

* `p1nn_two_exp_le_near`: `2e^{−2πs} ≤ 1/4` for `s ≥ 5/8`;
* `p1nn_phiB_ht`: at polar coordinate `s' ∈ [0, 3]` the cut-off is `1` and the height `≥ 0`;
* **`p1nn_near_read`**: the reading on the near part;
* `p1nn_near_read_witness`: its hypotheses hold for `g = id`, `D = id`, `x = x' = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Bounds at the polar points -/

section Bounds

/-- `2e^{−2πs} ≤ 1/4` for `s ≥ 5/8`. -/
lemma p1nn_two_exp_le_near {s : ℝ} (hs : 5 / 8 ≤ s) : 2 * Real.exp (-2 * Real.pi * s) ≤ 1 / 4 := by
  have hpi := Real.pi_gt_three
  have h1 : 15 / 4 ≤ 2 * Real.pi * s := by nlinarith
  have h2 : (23 / 8 : ℝ) ≤ Real.exp (15 / 8) := by
    have := Real.add_one_le_exp (15 / 8 : ℝ); linarith
  have h3 : Real.exp (15 / 4) = Real.exp (15 / 8) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (529 / 64 : ℝ) ≤ Real.exp (2 * Real.pi * s) := by
    have h5 : Real.exp (15 / 4) ≤ Real.exp (2 * Real.pi * s) := Real.exp_le_exp.2 h1
    have h6 : (23 / 8 : ℝ) ^ 2 ≤ Real.exp (15 / 8) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [h3] at h5
    nlinarith
  have h7 : Real.exp (-2 * Real.pi * s) = (Real.exp (2 * Real.pi * s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h7]
  have h8 : (Real.exp (2 * Real.pi * s))⁻¹ ≤ 64 / 529 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  linarith

lemma p1nn_norm_expPolar (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by
  rw [← p1nn_E_expPolar, p1nn_norm_E]; simp

/-- At the point `χ⁻¹(e^{−2π(s + it)})` of `S²`: in the chart at `e₂`, `|φ| = 2e^{−2πs}`. -/
lemma p1nn_phi_pt (p : ℝ × ℝ) :
    nodeU_chart.symm (expPolar p) ∈ (φ₂).source ∧
      ‖φ₂ (nodeU_chart.symm (expPolar p))‖ = 2 * Real.exp (-2 * Real.pi * p.1) := by
  refine ⟨p1ns_mem_source (nodeSa_chi_symm_ne _), ?_⟩
  rw [p1np_norm_phi_symm, p1nn_norm_expPolar]

/-- **At polar coordinate `s ∈ [0, 3]`** the cut-off `p1nnPhiB` is `1` and the height is `≥ 0`. -/
lemma p1nn_phiB_ht (p : ℝ × ℝ) (h0 : 0 ≤ p.1) (h3 : p.1 ≤ 3) :
    p1nnPhiB (nodeU_chart.symm (expPolar p)) = 1 ∧ 0 ≤ p1nsHt (nodeU_chart.symm (expPolar p)) := by
  have hpi := Real.pi_pos
  refine ⟨p1nnPhiB_polar ?_, ?_⟩
  · rw [p1nn_norm_expPolar]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [p1nsHt_symm, p1nn_norm_expPolar]
    have h1 : Real.exp (-2 * Real.pi * p.1) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := Real.exp_pos (-2 * Real.pi * p.1)
    apply div_nonneg _ (by positivity)
    nlinarith

end Bounds

/-! ## 2. The reading on the near part of the neck -/

section Near

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {Qf : ℂ → S2}

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The reading on the near part of the neck**: for `η'` given by the formula of the transition
with a domain map `D` equal to `μ = p1nnMuQ Q_f(κ)` at `inl y`, `y` at polar coordinate `s ≥ 1`,
`μ y` at polar coordinate `s' ∈ [5/8, 3]`, a map `g` sending the disc `|φ| < 1` into the domain of
`φ`, and `|Z(y)| ≤ 1/4`:
`Γ_{y → e₂} η'(inl y) = G(w, φ(μ y) + Z(y)) − φ(y)`, `G = p1nnGExt g`. -/
theorem p1nn_near_read {gf : S2 → S2}
    (hg : ∀ v : E2, ‖v‖ < 1 → gf ((φ₂).symm v) ∈ (φ₂).source) {d : ℕ} (w : Fin d → ℝ)
    (q : ((ScBanach.const ℂ).prod EU) 0) {η' : Section E2 twoSpheres} {Dm : S22 → S22}
    (hT : ∀ y, η' y = p1NLocInv (p1NFold y)
      (gf (p1NLoc.ex ⟨p1NFold (Dm y), p1NEta hA δ h0 hmono hD q.2 (Dm y)⟩)))
    {p p' : ℝ × ℝ} (hp : 1 ≤ p.1) (hDy : Dm (Sum.inl (nodeU_chart.symm (expPolar p))) =
      Sum.inl (p1nnMuQ Qf q.1 (nodeU_chart.symm (expPolar p))))
    (hμ : p1nnMuQ Qf q.1 (nodeU_chart.symm (expPolar p)) = nodeU_chart.symm (expPolar p'))
    (hp' : 5 / 8 ≤ p'.1) (hp'3 : p'.1 ≤ 3)
    (hZ : ‖p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q (nodeU_chart.symm (expPolar p))‖ ≤ 1 / 4) :
    p1nnGm (Sum.inl (nodeU_chart.symm (expPolar p)))
        (η' (Sum.inl (nodeU_chart.symm (expPolar p)))) =
      p1nnGExt gf d (w, φ₂ (p1nnMuQ Qf q.1 (nodeU_chart.symm (expPolar p))) +
          p1nnZq hA δ h0 hmono hD Qf p1nnPhiB q (nodeU_chart.symm (expPolar p))) -
        φ₂ (nodeU_chart.symm (expPolar p)) := by
  set y := nodeU_chart.symm (expPolar p) with hydef
  set η := p1NEta hA δ h0 hmono hD q.2 with hηdef
  -- the moved section is the reading of `η` at `μ y`
  obtain ⟨hφ1, hht⟩ := p1nn_phiB_ht p' (by linarith) hp'3
  rw [← hμ] at hφ1 hht
  have hZf := p1nnZq_far hA δ h0 hmono hD p1nnPhiB q hφ1 hht
  -- the points
  obtain ⟨hy, hy1⟩ := p1nn_phi_pt p
  obtain ⟨hμs, hμ1⟩ := p1nn_phi_pt p'
  rw [← hμ] at hμs hμ1
  have hy1' : ‖φ₂ y‖ < 1 := by
    rw [hy1]
    have := p1nn_two_exp_le_near (s := p.1) (by linarith)
    linarith
  have hμb : ‖φ₂ (p1nnMuQ Qf q.1 y)‖ ≤ 1 / 4 := by
    rw [hμ1]; exact p1nn_two_exp_le_near hp'
  have hF : ∀ z : S2, p1NFold (Sum.inl z : S22) = z := fun _ => rfl
  have hR := p1nn_readAt_of (d := d) hg w (Dm := Dm) (η := η) (y := Sum.inl y)
    (by rw [hF]; exact hy) (by rw [hF]; exact hy1') (by rw [hDy, hF]; exact hμs)
    (by rw [hDy, hF, ← hZf]; linarith)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  have hr := p1nn_read_of_ex h1 h2 h3 h4 h5
  rw [hT (Sum.inl y)]
  rw [← h6] at hr
  rw [hr, hDy, hF, hF, hZf]

/-- **Witness**: for `g = id`, `D = id`, `κ` with `Q_f(κ) = e₁` (`μ = id`), `x = 0`, `η' = 0` and
`y = χ⁻¹(e^{−2π})` (polar coordinate `1`), the hypotheses of `p1nn_near_read` hold. -/
theorem p1nn_near_read_witness {κ : ℂ} (hQ : Qf κ = pt 1) :
    (∀ v : E2, ‖v‖ < 1 → id ((φ₂).symm v) ∈ (φ₂).source) ∧
    (∀ y, (0 : Section E2 twoSpheres) y = p1NLocInv (p1NFold y)
      (id (p1NLoc.ex ⟨p1NFold (id y),
        p1NEta hA δ h0 hmono hD ((κ, 0) : ((ScBanach.const ℂ).prod EU) 0).2 (id y)⟩))) ∧
    id (Sum.inl (nodeU_chart.symm (expPolar ((1 : ℝ), (0 : ℝ))))) =
      (Sum.inl (p1nnMuQ Qf κ (nodeU_chart.symm (expPolar ((1 : ℝ), (0 : ℝ))))) : S22) ∧
    ‖p1nnZq hA δ h0 hmono hD Qf p1nnPhiB ((κ, 0) : ((ScBanach.const ℂ).prod EU) 0)
      (nodeU_chart.symm (expPolar ((1 : ℝ), (0 : ℝ))))‖ ≤ 1 / 4 := by
  have hμ : ∀ y, p1nnMuQ Qf κ y = y := fun y => by
    rw [p1nnMuQ_eq (by rw [hQ]; exact p1nn_pt01.symm) (by rw [hQ]; exact p1nn_pt12)]
    have e := p1nnMu_one y
    convert e using 2
  have hη0 : p1NEta hA δ h0 hmono hD 0 = 0 := p1NEta_zero hA δ h0 hmono hD
  refine ⟨fun v _ => s2_symm_mem_source _ v, fun y => ?_, ?_, ?_⟩
  · change (0 : E2) = p1NLocInv (p1NFold y) (p1NLoc.ex ⟨p1NFold y,
      p1NEta hA δ h0 hmono hD 0 y⟩)
    rw [hη0]
    exact (p1NLocInv_ex _ 0).symm
  · rw [hμ]; rfl
  · have e : p1nnZq hA δ h0 hmono hD Qf p1nnPhiB ((κ, 0) : ((ScBanach.const ℂ).prod EU) 0)
        (nodeU_chart.symm (expPolar ((1 : ℝ), (0 : ℝ)))) = 0 := by
      simp only [p1nnZq, hη0]
      have hz : ∀ z : S2, p1nsZeta p1nsChit (0 : Section E2 twoSpheres) (Sum.inl z) = 0 :=
        fun z => by
          change p1nsChit z • tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z (0 : E2) = 0
          rw [map_zero, smul_zero]
      rw [hz, hz, smul_zero, smul_zero, add_zero]
    rw [e, norm_zero]; norm_num

end Near

end GWMemoir
