import GWMemoir.Torus4GlobF5

/-!
# The transfers between the nodal and the sphere atlas, I: the two spheres and the disc pieces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §2.6
(Theorem 2.55, p. 56) and §3.1 (the norms of `H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms,
p. 66).

The transfers `T4kTransIn`, `T4kTransOut` of `GWMemoir.Torus4GlobF2`, `F4` carry block
representatives between an atlas of `sphere3` and an atlas of `twoSpheres` for sections
multiplied by a smooth `φ` which vanishes near `e₂`.  Every piece is read on one sphere `S²`:

* `t4kk_extChartAt_inl`, …, **`t4kk_discPt_inl`**, `t4kk_discPt_inr`: the disc charts of
  `twoSpheres` centred on one sphere are those of `S²`, put on that sphere;
  `t4kk_mem_discSet_inl`, …: the same for the discs `discSet`;
* `t4kkH`, `t4kkP`: the chart `σ₋₁` of `S²` centred at `e₂` and its polar coordinates
  `(s, t) ↦ σ₋₁⁻¹(e^{-2π(s+α + i(t+β))})`, the neck coordinates of the standard neck charts
  of `twoSpheres` (`t4kk_polar_std`);
* **`t4kk_discPiece`**: the change from a disc chart `(z', ε')` of `S²` to a disc chart
  `(z, ε)`, with a smooth `ρ` supported in the first disc: a `ChartChange` `D` and a smooth
  coefficient `a` with `a · (f ∘ ψ) = β · ρ · F` on the disc `(z, ε)` whenever `f` is the disc
  representative `β · (F ∘ discPt)` of a function `F` on `S²`.  On compact support the weights of
  the source and the target play no role (`ChartChange.op`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The disc charts of the two spheres -/

section Sides

lemma t4kk_extChartAt_inl (z y : S2) :
    extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) = extChartAt 𝓘(ℝ, E2) z y := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inl,
    Sum.inl_injective.extend_apply]

lemma t4kk_extChartAt_inl_symm (z : S2) (v : E2) :
    (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).symm v =
      Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm v) := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inl]

lemma t4kk_extChartAt_inr (z y : S2) :
    extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr y) = extChartAt 𝓘(ℝ, E2) z y := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inr,
    Sum.inr_injective.extend_apply]

lemma t4kk_extChartAt_inr_symm (z : S2) (v : E2) :
    (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).symm v =
      Sum.inr ((extChartAt 𝓘(ℝ, E2) z).symm v) := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inr]

lemma t4kk_source_inl (z y : S2) :
    (Sum.inl y : S22) ∈ (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).source ↔
      y ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inl]

lemma t4kk_source_inr (z y : S2) :
    (Sum.inr y : S22) ∈ (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).source ↔
      y ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inr]

lemma t4kk_source_inl_inr (z y : S2) :
    (Sum.inr y : S22) ∉ (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).source := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inl]

lemma t4kk_source_inr_inl (z y : S2) :
    (Sum.inl y : S22) ∉ (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).source := by
  simp [extChartAt, OpenPartialHomeomorph.extend, ChartedSpace.sum_chartAt_inr]

/-- **The disc charts of `twoSpheres` centred on the first sphere.** -/
lemma t4kk_discPt_inl (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inl z : S22) ε p = Sum.inl (sphere3.discPt z ε p) := by
  change (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).symm
    (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl z) + _) = _
  rw [t4kk_extChartAt_inl_symm, t4kk_extChartAt_inl]
  rfl

/-- **The disc charts of `twoSpheres` centred on the second sphere.** -/
lemma t4kk_discPt_inr (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (Sum.inr z : S22) ε p = Sum.inr (sphere3.discPt z ε p) := by
  change (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).symm
    (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr z) + _) = _
  rw [t4kk_extChartAt_inr_symm, t4kk_extChartAt_inr]
  rfl

lemma t4kk_mem_discSet_inl (z y : S2) (ε : ℝ) :
    (Sum.inl y : S22) ∈ discSet (X := twoSpheres) (Sum.inl z) ε ↔
      y ∈ discSet (X := sphere3) z ε := by
  simp only [discSet]
  change (Sum.inl y : S22) ∈ (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22)).source ∧
      placeInv (X := twoSpheres) (Sum.inl z) ε
        (extChartAt 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y)) ∈ discD ↔
    y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧
      placeInv (X := sphere3) z ε (extChartAt 𝓘(ℝ, E2) z y) ∈ discD
  rw [t4kk_source_inl, t4kk_extChartAt_inl]
  simp only [placeInv]
  erw [t4kk_extChartAt_inl z z]
  exact Iff.rfl

lemma t4kk_mem_discSet_inr (z y : S2) (ε : ℝ) :
    (Sum.inr y : S22) ∈ discSet (X := twoSpheres) (Sum.inr z) ε ↔
      y ∈ discSet (X := sphere3) z ε := by
  simp only [discSet]
  change (Sum.inr y : S22) ∈ (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22)).source ∧
      placeInv (X := twoSpheres) (Sum.inr z) ε
        (extChartAt 𝓘(ℝ, E2) (Sum.inr z : S22) (Sum.inr y)) ∈ discD ↔
    y ∈ (extChartAt 𝓘(ℝ, E2) z).source ∧
      placeInv (X := sphere3) z ε (extChartAt 𝓘(ℝ, E2) z y) ∈ discD
  rw [t4kk_source_inr, t4kk_extChartAt_inr]
  simp only [placeInv]
  erw [t4kk_extChartAt_inr z z]
  exact Iff.rfl

lemma t4kk_not_mem_discSet_inl_inr (z y : S2) (ε : ℝ) :
    (Sum.inr y : S22) ∉ discSet (X := twoSpheres) (Sum.inl z) ε := fun h =>
  t4kk_source_inl_inr z y h.1

lemma t4kk_not_mem_discSet_inr_inl (z y : S2) (ε : ℝ) :
    (Sum.inl y : S22) ∉ discSet (X := twoSpheres) (Sum.inr z) ε := fun h =>
  t4kk_source_inr_inl z y h.1

end Sides

/-! ## 2. The chart `σ₋₁` at `e₂` and its polar coordinates -/

section Hol

/-- The chart `σ₋₁` of `S²` centred at `e₂`, onto `ℂ`. -/
abbrev t4kkH : OpenPartialHomeomorph S2 ℂ := holChart (-1) (by norm_num)

/-- The shifted polar coordinates `(s, t) ↦ σ₋₁⁻¹(e^{-2π(s + α + i(t + β))})`. -/
def t4kkP (α β : ℝ) (y : ℝ × ℝ) : S2 := t4kkH.symm (expPolar (y.1 + α, y.2 + β))

lemma t4kkH_target : t4kkH.target = univ := rfl

lemma t4kkH_pt2 : t4kkH (pt 2) = 0 := holChart_neg_pt2

lemma t4kkH_symm_zero : t4kkH.symm 0 = pt 2 := by
  rw [← t4kkH_pt2]; exact t4kkH.left_inv pt2_mem_holChart_neg_source

lemma t4kkH_contMDiffAt {y : S2} (hy : y ∈ t4kkH.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ t4kkH y :=
  contMDiffAt_holChart (-1) (by norm_num) hy

lemma t4kkH_symm_contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ t4kkH.symm :=
  contMDiff_holChart_symm (-1) (by norm_num)

lemma t4kkP_contMDiff (α β : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (t4kkP α β) :=
  t4kkH_symm_contMDiff.comp (contDiff_expPolar_sh α β).contMDiff

lemma t4kkP_continuous (α β : ℝ) : Continuous (t4kkP α β) := (t4kkP_contMDiff α β).continuous

lemma t4kkP_mem_source (α β : ℝ) (y : ℝ × ℝ) : t4kkP α β y ∈ t4kkH.source :=
  t4kkH.map_target (by rw [t4kkH_target]; trivial)

lemma t4kkH_t4kkP (α β : ℝ) (y : ℝ × ℝ) :
    t4kkH (t4kkP α β y) = expPolar (y.1 + α, y.2 + β) :=
  t4kkH.right_inv (by rw [t4kkH_target]; trivial)

lemma t4kkP_add_int (α β s t : ℝ) (n : ℤ) : t4kkP α β (s, t + n) = t4kkP α β (s, t) := by
  simp only [t4kkP]
  rw [show t + n + β = (t + β) + n by ring, expPolar_add_int]

/-- **The standard neck charts read on one sphere**: `σ_j(p) = ι(σ₋₁⁻¹(e^{-2π p}))`. -/
lemma t4kk_polar_std_inl (p : ℝ × ℝ) :
    twoSpheres.polar (nodeChart (Sum.inl (pt 2))) p = Sum.inl (t4kkP 0 0 p) := by
  rw [polar_nodeChart_inl, t4kkP]; simp only [add_zero]; rfl

lemma t4kk_polar_std_inr (p : ℝ × ℝ) :
    twoSpheres.polar (nodeChart (Sum.inr (pt 2))) p = Sum.inr (t4kkP 0 0 p) := by
  rw [polar_nodeChart_inr, t4kkP]; simp only [add_zero]; rfl

/-- A function on `S²` vanishing near `e₂` vanishes far out in the polar coordinates. -/
lemma t4kk_far_zero {g : S2 → ℝ} (hg : ∀ᶠ y in 𝓝 (pt 2), g y = 0) (α : ℝ) :
    ∃ S₁ : ℝ, ∀ (β : ℝ) (y : ℝ × ℝ), S₁ < y.1 → g (t4kkP α β y) = 0 := by
  have hc : ContinuousAt t4kkH.symm 0 := t4kkH_symm_contMDiff.continuous.continuousAt
  rw [ContinuousAt, t4kkH_symm_zero] at hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc hg)
  refine ⟨-Real.log r / (2 * Real.pi) - α, fun β y hs => ?_⟩
  have hπ := Real.pi_pos
  have hlt : ‖expPolar (y.1 + α, y.2 + β)‖ < r := by
    rw [norm_expPolar]
    have : -2 * Real.pi * (y.1 + α) < Real.log r := by
      have h1 : -Real.log r / (2 * Real.pi) < y.1 + α := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    calc Real.exp (-2 * Real.pi * (y.1 + α)) < Real.exp (Real.log r) := Real.exp_lt_exp.2 this
      _ = r := Real.exp_log hr
  have hm : expPolar (y.1 + α, y.2 + β) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hlt
  exact hball hm

/-- The polar coordinates after the shift-rotation `shT 0 ϑ`. -/
lemma t4kkP_shT (α ϑ : ℝ) (x : ℝ × ℝ) : t4kkP α ϑ (Neck.shT 0 ϑ x) = t4kkP α 0 x := by
  obtain ⟨n, hn⟩ := Neck.rot_int ϑ x.2
  simp only [t4kkP, Neck.shT, sub_zero, hn, add_zero]
  rw [show x.2 - ϑ + n + ϑ = x.2 + n by ring, expPolar_add_int]

end Hol

/-! ## 3. The change from one disc chart of `S²` to another -/

section DiscPiece

/-- **A disc piece**: for a smooth `ρ` supported in the disc of `(z', ε')`, a change of charts
`D` and a smooth coefficient `a` supported in `D.K`, with `a · (f ∘ ψ) = β · ρ · F` on the disc
of `(z, ε)` for every disc representative `f = β · (F ∘ discPt_{z',ε'})`. -/
theorem t4kk_discPiece {z z' : S2} {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    {ρ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε') :
    ∃ D : ChartChange, ∃ a : ℝ × ℝ → ℝ, ∃ (_ : ContDiff ℝ ∞ a) (_ : tsupport a ⊆ D.K),
      ∀ (F : S2 → ℝ) (f : ℝ × ℝ → ℝ),
        f =ᵐ[cyl] (fun q => discCut q * F (sphere3.discPt z' ε' q)) →
        (fun p => a p * f (D.ψ p)) =ᵐ[cyl]
          fun p => discCut p * ρ (sphere3.discPt z ε p) * F (sphere3.discPt z ε p) := by
  obtain ⟨D, hDK, hDψ⟩ := exists_chartChange (X := sphere3) sphere3_chartsOnto (ρ := ρ) (z := z)
    hε hε' hρ
  have hs : tsupport (coefS (X := sphere3) ρ z ε z' ε') ⊆ D.K :=
    hDK.symm ▸ tsupport_coefS_sub sphere3_chartsOnto _ _ _ _ _
  refine ⟨D, coefS (X := sphere3) ρ z ε z' ε',
    contDiff_coefS sphere3_chartsOnto ρ _ _ _ _ hρ, hs, fun F f hf => ?_⟩
  refine (D.comp_congr hs hf).trans (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ pieceK (X := sphere3) ρ z ε
  · have hpD := pieceK_sub hρ hp
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    change coefS (X := sphere3) ρ z ε z' ε' p *
        (discCut (D.ψ p) * F (sphere3.discPt z' ε' (D.ψ p))) = _
    rw [hDψ p (hDK ▸ hp), discPt_trans hε' (pieceDom_sub hpD).1]
    unfold coefS
    field_simp
  · have h0 : coefS (X := sphere3) ρ z ε z' ε' p = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hp (tsupport_coefS_sub sphere3_chartsOnto _ _ _ _ _ h)
    change coefS (X := sphere3) ρ z ε z' ε' p * _ =
      discCut p * ρ (sphere3.discPt z ε p) * F (sphere3.discPt z ε p)
    rw [h0, zero_mul, piece_zero hp, zero_mul]

end DiscPiece

end GWMemoir
