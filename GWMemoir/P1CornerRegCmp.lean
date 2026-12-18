import GWMemoir.P1CornerRegLoc

/-!
# The components of `M ∘ exp_{c.fold}(η)` on a tree, and the class `(3, δ)` by transport

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3) and
§3.1 (pp. 66–68), for the maps `M ∘ exp_{c.fold}(η)` on a tree of spheres
(`GWMemoir.NTObjCoreReg`) read on one component `v`, `z ↦ M (exp_{c.fold}(η) (comp v z))`.

## Main results

* `p1cr_sobInvHloc_comp_iff`: the class `H³_loc` on `NTSph k` at `comp v z` is that of the
  restriction to the component `v` at `z`;
* **`p1cr_loc_cmp`**: for a small section represented by a block tuple, the component `v` has
  the local form (`P1NGluLocal`) at every point `z` with `comp v z` off the nodal points;
* `p1cr_flip_chi_symm`: `r ∘ χ⁻¹ = σ₁⁻¹` for the half-turn `r`, so the chart `σ₁` at `-e₂` is
  `χ` turned by `r`;
* **`p1cr_class_cmp_at`**, **`p1cr_class_cmp`**: at a nodal point `endPt (v, b)` the
  component `v`, read in the holomorphic coordinate `ntSgnHol b`, is of class `(3, δ₀)` (the
  content of `ntoc_class_chart`);
* **`p1cr_isClassNear_of`**: the class `(3, δ)` of the library at a point `y` of a noded surface
  from a holomorphic chart `ψ` at `y` with `ψ.target = ℂ` and a polar reading `g` with
  `u ∘ ψ⁻¹ = g` on a disc around `0`; the cut-off is moved by `p1nz_recut_full`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The class `H³_loc` on a component -/

/-- **The class `H³_loc` at `comp v z` is that of the restriction to the component `v`.** -/
theorem p1cr_sobInvHloc_comp_iff {k : ℕ} (v : Fin (k + 1)) (z : S2) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : NTSph k → F) :
    SobInvHloc 3 f (NTSph.comp k v z) ↔ SobInvHloc 3 (fun y => f (NTSph.comp k v y)) z := by
  unfold SobInvHloc
  rw [ntExtChart_symm, ntExtChart_apply]
  rfl

section Cmp

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 T.X}
  {v₀ : (blocks C.A C.δ C.h0 C.hmono) 0} (hc : IsContSection c.fold η)
  (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v₀)
  (hs : P1nzSmall L C.ntAtlas η)

include hM hc hs in
/-- The component `v` of `M ∘ exp_{c.fold}(η)` is continuous. -/
theorem p1cr_continuous_cmp (v : Fin (T.k + 1)) :
    Continuous fun z => M (ntExp c L η (NTSph.comp T.k v z)) :=
  (ntoc_continuous C L hM hc hs).comp (NTSph.continuous_comp _ _)

include hM hc hr hs in
/-- **The component `v` of `M ∘ exp_{c.fold}(η)` has the local form** at every point off the
nodal points. -/
theorem p1cr_loc_cmp (v : Fin (T.k + 1)) {z : S2}
    (hz : NTSph.comp T.k v z ∉ T.X.nodalPts) :
    P1NGluLocal (fun z' => M (ntExp c L η (NTSph.comp T.k v z'))) z := by
  refine p1cr_loc_of_hloc (p1cr_continuous_cmp C L hM hc hs v) ?_
  exact (p1cr_sobInvHloc_comp_iff v z
    (fun y => extChartAt 𝓘(ℝ, E2) (M (ntExp c L η (NTSph.comp T.k v z))) (M (ntExp c L η y)))).1
    (ntoc_sobInvHloc_chart C L hM hc hr hs hz _ (mem_extChartAt_source _))

/-- A nodal point of the tree is the nodal point of a neck of the atlas, and the polar
coordinates of that neck are those of `ntSgnHol b` on the component `v`. -/
lemma p1cr_exists_node {vb : Fin (T.k + 1) × Bool} (hn : T.endPt vb ∈ T.X.nodalPts) :
    ∃ j, C.A.node j = T.endPt vb ∧ ∀ p : ℝ × ℝ,
      T.X.polar (C.A.hol j) p = NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm (expPolar p)) := by
  obtain ⟨q, hq, hx⟩ := hn
  obtain ⟨j, hj⟩ := C.A.nodal_node q hq _ hx
  exact ⟨j, hj, fun p => ntoc_polar_eq C.hA j hj p⟩

variable (hstd : NTOCStd c)

include hM hc hr hs hstd in
/-- **The class `(3, δ₀)` of the component `v` at its nodal point `ntSignPt b`**, read in the
holomorphic coordinate `ntSgnHol b` and the chart of `S²` at a point `q'` whose chart contains
the value. -/
theorem p1cr_class_cmp_at (hδ : C.δ 0 < 2 * Real.pi) {vb : Fin (T.k + 1) × Bool}
    (hn : T.endPt vb ∈ T.X.nodalPts) (q' : S2)
    (hq' : M (ntExp c L η (T.endPt vb)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ∃ s₁ : ℝ, (∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        M (ntExp c L η (NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm (expPolar p)))) ∈
          (extChartAt 𝓘(ℝ, E2) q').source) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 (C.δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₁) *
        ℓ (extChartAt 𝓘(ℝ, E2) q'
            (M (ntExp c L η (NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm (expPolar p))))) -
          extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (T.endPt vb)))) := by
  obtain ⟨j, hj, hpol⟩ := p1cr_exists_node C hn
  obtain ⟨s₁, h1, h2⟩ := ntoc_class_chart C L hM hc hr hs hstd C.h0 hδ j q' (by rw [hj]; exact hq')
  refine ⟨s₁, fun p hp => ?_, fun ℓ => ?_⟩
  · rw [← hpol]; exact h1 p hp
  · refine memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_)
    simp only [hpol, hj]

include hM hc hr hs hstd in
/-- **The class `(3, δ₀)` of the component `v` at its nodal point `ntSignPt b`**, read in the
holomorphic coordinate `ntSgnHol b` and the chart of `S²` at the value. -/
theorem p1cr_class_cmp (hδ : C.δ 0 < 2 * Real.pi) {vb : Fin (T.k + 1) × Bool}
    (hn : T.endPt vb ∈ T.X.nodalPts) :
    ∃ s₁ : ℝ, (∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        M (ntExp c L η (NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm (expPolar p)))) ∈
          (extChartAt 𝓘(ℝ, E2) (M (ntExp c L η (T.endPt vb)))).source) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 (C.δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₁) *
        ℓ (extChartAt 𝓘(ℝ, E2) (M (ntExp c L η (T.endPt vb)))
            (M (ntExp c L η (NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm (expPolar p))))) -
          extChartAt 𝓘(ℝ, E2) (M (ntExp c L η (T.endPt vb))) (M (ntExp c L η (T.endPt vb)))) :=
  p1cr_class_cmp_at C L hM hc hr hs hstd hδ hn _ (mem_extChartAt_source _)

end Cmp

/-! ## 2. The half-turn and the chart at `-e₂` -/

/-- **`r ∘ χ⁻¹ = σ₁⁻¹`**: the chart `σ₁` centred at `-e₂` is `χ` turned by the half-turn `r`. -/
theorem p1cr_flip_chi_symm (w : ℂ) :
    rotS ntFlip (nodeU_chart.symm w) = (holChart 1 (by norm_num)).symm w := by
  have hs : rotS ntFlip (nodeU_chart.symm w) ∈ (holChart 1 (by norm_num)).source := by
    rw [nt_holChart_one_source_iff, p1cg_flip_flip]
    exact nodeU_chart.map_target (mem_univ w)
  have e : holChart 1 (by norm_num) (rotS ntFlip (nodeU_chart.symm w)) = w := by
    rw [nt_holChart_one_eq_rot, p1cg_flip_flip]
    exact nodeU_chart.right_inv (mem_univ w)
  calc rotS ntFlip (nodeU_chart.symm w)
      = (holChart 1 (by norm_num)).symm
          (holChart 1 (by norm_num) (rotS ntFlip (nodeU_chart.symm w))) :=
        ((holChart 1 (by norm_num)).left_inv hs).symm
    _ = _ := by rw [e]

lemma p1cr_sgnHol_false_symm (w : ℂ) :
    (ntSgnHol false).symm w = rotS ntFlip (nodeU_chart.symm w) :=
  (p1cr_flip_chi_symm w).symm

lemma p1cr_sgnHol_true_symm (w : ℂ) : (ntSgnHol true).symm w = nodeU_chart.symm w := rfl

/-! ## 3. The class `(3, δ)` by transport -/

section Class

variable {m : ℕ} {Y : NodalSurface m}

/-- **The class `(3, δ)` from a polar reading.**  Let `ψ` be a holomorphic chart of `Y` at `y`
onto `ℂ`, `g : ℂ → S²` continuous with `u ∘ ψ⁻¹ = g` on the disc `|w| < ρ`, and let the polar
reading of `g` in the chart of `S²` at `g(0)` be of class `H^{3,δ}` with a cut-off at `s₁`.  Then
`u` is of class `(3, δ)` at `y`. -/
theorem p1cr_isClassNear_of {ψ : OpenPartialHomeomorph Y.S ℂ} {y : Y.S}
    (hψ : Y.IsHolChart ψ y) (hψt : ψ.target = univ) {u : Y.S → S2} {g : ℂ → S2}
    (hg : Continuous g) {ρ : ℝ} (hρ : 0 < ρ) (hug : ∀ w : ℂ, ‖w‖ < ρ → u (ψ.symm w) = g w)
    {δ : ℝ} (hδ : 0 ≤ δ) {s₁ : ℝ}
    (h1 : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → g (expPolar p) ∈ (extChartAt 𝓘(ℝ, E2) (g 0)).source)
    (h2 : ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 δ fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₁) *
      ℓ (extChartAt 𝓘(ℝ, E2) (g 0) (g (expPolar p)) - extChartAt 𝓘(ℝ, E2) (g 0) (g 0))) :
    Y.IsClassNear (E := E2) 3 δ u y := by
  have hψ0 : ψ.symm 0 = y := by rw [← hψ.2.1]; exact ψ.left_inv hψ.1
  have huy : u y = g 0 := by rw [← hψ0]; exact hug 0 (by rw [norm_zero]; exact hρ)
  obtain ⟨s₃, hs₃⟩ := AreaR.areaR_exists_s_mem (Metric.ball_mem_nhds (0 : ℂ) hρ)
  set s₀ := max (s₁ + 1) s₃ with hs₀
  set φq := extChartAt 𝓘(ℝ, E2) (g 0) with hφq
  set S : Set ℂ := g ⁻¹' φq.source with hS
  have hSo : IsOpen S := (isOpen_extChartAt_source _).preimage hg
  have h0S : (0 : ℂ) ∈ S := mem_extChartAt_source _
  have hgS : ∀ ℓ : E2 →L[ℝ] ℝ, ContinuousOn (fun w => ℓ (φq (g w) - φq (g 0))) S :=
    fun ℓ => ℓ.continuous.comp_continuousOn
      (((continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (g 0)).comp hg.continuousOn
        fun _ h => h).sub continuousOn_const)
  have hin : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → u (Y.polar ψ p) = g (expPolar p) := fun p hp => by
    rw [NodalSurface.polar_eq]
    exact hug _ (mem_ball_zero_iff.1 (hs₃ p ((le_max_right _ _).trans hp)))
  refine ⟨ψ, hψ, s₀, fun p hp => ⟨by rw [hψt]; trivial, ?_⟩, fun ℓ => ?_⟩
  · rw [hin p hp, huy]
    exact h1 p (by linarith [le_max_left (s₁ + 1) s₃])
  · have hr := (p1nz_recut_full hδ hSo h0S (le_max_left (s₁ + 1) s₃) h1 (hgS ℓ) (h2 ℓ)).1
    refine memH_congr hr (Eventually.of_forall fun p => ?_)
    by_cases hp : p.1 ≤ s₀
    · simp only
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
    · push Not at hp
      simp only
      rw [hin p hp.le, huy]

end Class

end GWMemoir
