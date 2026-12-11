import GWMemoir.P1NAreaInterp

/-!
# The collar condition of the interpolated map from `C¹` closeness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4).
In the setting of `P1NAInterp X q c R x U P β w w₀` (`GWMemoir.P1NAreaInterp`) the collar is
the set of points of `U` where `β` is neither `0` nor `1` on a neighbourhood (`p1naCollar`).
There the chart reading of the interpolated map is `V̂ = V + β (V₀ - V)`, and

  `V̂ - V₀ = (1 - β) (V - V₀)`,  `dV̂ - dV₀ = (1 - β) (dV - dV₀) + dβ ⊗ (V₀ - V)`.

So if `‖V - V₀‖ ≤ ε₀`, `‖dV - dV₀‖ ≤ ε₁` and `‖dβ‖ ≤ L` on the collar, then `(V̂, dV̂)` lies in the
`ρ`-ball around `(V₀, dV₀)` for `ε₁ + L ε₀ ≤ ρ` and `ε₀ ≤ ρ` (`p1na_col_core`).  If every pair
`(V', A)` in that ball satisfies `ω_q(V')(A v, A (j v)) ≥ 0`, the collar condition `hcol` of
`P1NAInterp.area_nonneg` follows.

The derivatives are measured either in the tangent coordinates at each point
(`P1NAInterp.hcol_of_bounds`) or in one chart `φ_i` of the surface which contains the collar
(`P1NAInterp.hcol_of_bounds_chart`: `D(V ∘ φ_i⁻¹)`, `D(V₀ ∘ φ_i⁻¹)`, `D(β ∘ φ_i⁻¹)` and the
almost complex structure `areaJ i` read in `φ_i`).  In the second form the radius `ρ` exists for
the target `S²` and every `w₀` which is `C¹` and holomorphic with injective differential on a
compact set `K_c` inside the chart `φ_i` (**`p1na_col_exists_rho`**): the function
`(V', A, y, a) ↦ ω_q(V')(A a, A (J_i(y) a))` is continuous and positive on the compact set
`{(V₀(y), DV₀(y), y, a) : y ∈ φ_i(K_c), ‖a‖ = 1}`.  The radius depends on `w₀`, `K_c`, `i`, `q`
only.

* `p1naCollar`, `p1na_col_core`;
* `p1na_continuousAt_areaJ`: `areaJ i` is continuous on the target of `φ_i`;
* **`P1NAInterp.hcol_of_bounds`**, **`P1NAInterp.hcol_of_bounds_chart`**: the collar condition;
* **`p1na_col_exists_rho`**: the radius for `S²`;
* **`P1NAInterp.area_nonneg_of_holo_col`**, **`P1NAInterp.area_pos_of_holo_col`**: area `≥ 0`
  and area `> 0` with the collar condition replaced by the bounds in a chart;
* **`p1na_sphere3_id_area_pos_col`**: the hypotheses of `P1NAInterp.area_pos_of_holo_col` hold
  for `w = w₀ = id` on `sphere3`, with `U` a disc of the chart at a point `q`, a cut-off `β`
  supported in `U`, `ε₀ = ε₁ = 0` and `ρ` from `p1na_col_exists_rho`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-- **The interpolation stays in the `ρ`-ball**: for `t ∈ [0, 1]`, `‖V - V₀‖ ≤ ε₀`,
`‖A - A₀‖ ≤ ε₁`, `‖b‖ ≤ L`, `ε₁ + L ε₀ ≤ ρ` and `ε₀ ≤ ρ`, the point `V + t (V₀ - V)` and the map
`A + t (A₀ - A) + b ⊗ (V₀ - V)` are `ρ`-close to `V₀` and `A₀`. -/
lemma p1na_col_core {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V V₀ : F}
    {A A₀ : E2 →L[ℝ] F} {b : E2 →L[ℝ] ℝ} {t ρ ε₀ ε₁ L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : ‖V - V₀‖ ≤ ε₀) (h1 : ‖A - A₀‖ ≤ ε₁) (hL : ‖b‖ ≤ L) (hs1 : ε₁ + L * ε₀ ≤ ρ)
    (hs0 : ε₀ ≤ ρ) :
    ‖(V + t • (V₀ - V)) - V₀‖ ≤ ρ ∧
      ‖(A + (t • (A₀ - A) + b.smulRight (V₀ - V))) - A₀‖ ≤ ρ := by
  have ht1 : |1 - t| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
  constructor
  · have e : (V + t • (V₀ - V)) - V₀ = (1 - t) • (V - V₀) := by module
    rw [e, norm_smul, Real.norm_eq_abs]
    calc |1 - t| * ‖V - V₀‖ ≤ 1 * ε₀ :=
          mul_le_mul ht1 h0 (norm_nonneg _) zero_le_one
      _ ≤ ρ := by linarith
  · have e : (A + (t • (A₀ - A) + b.smulRight (V₀ - V))) - A₀ =
        (1 - t) • (A - A₀) + b.smulRight (V₀ - V) := by module
    rw [e]
    have hL0 : 0 ≤ L := (norm_nonneg b).trans hL
    calc ‖(1 - t) • (A - A₀) + b.smulRight (V₀ - V)‖
        ≤ ‖(1 - t) • (A - A₀)‖ + ‖b.smulRight (V₀ - V)‖ := norm_add_le _ _
      _ = |1 - t| * ‖A - A₀‖ + ‖b‖ * ‖V - V₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply,
            norm_sub_rev V₀ V]
      _ ≤ 1 * ε₁ + L * ε₀ :=
          add_le_add (mul_le_mul ht1 h1 (norm_nonneg _) zero_le_one)
            (mul_le_mul hL h0 (norm_nonneg _) hL0)
      _ ≤ ρ := by linarith

/-- Continuity of `z ↦ f(z.2.1)` at `(d₀, (y, a))` from continuity of `f` at `y`. -/
lemma p1na_continuousAt_mid {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {f : β → γ} {y : β} (hf : ContinuousAt f y)
    (d₀ : α) (a : δ) : ContinuousAt (fun z : α × (β × δ) => f z.2.1) (d₀, (y, a)) :=
  ContinuousAt.comp (g := f) (f := fun z : α × (β × δ) => z.2.1) hf
    (continuous_fst.comp continuous_snd).continuousAt

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

variable {m : ℕ} (X : NodalSurface m)

/-- The collar of a cut-off `β`: the points where `β` is neither `0` nor `1` on a
neighbourhood. -/
def p1naCollar (β : X.S → ℝ) (y : X.S) : Prop :=
  ¬ (∀ᶠ z in 𝓝 y, β z = 0) ∧ ¬ (∀ᶠ z in 𝓝 y, β z = 1)

/-! ## 1. The chart of the surface -/

/-- **The almost complex structure read in the chart at `x₀` is continuous** on the target. -/
lemma p1na_continuousAt_areaJ {x₀ : X.S} {y₀ : E2}
    (hy₀ : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) : ContinuousAt (X.areaJ x₀) y₀ := by
  set x₁ := X.areaPt x₀ y₀
  have hx₁ : x₁ ∈ (extChartAt 𝓘(ℝ, E2) x₀).source := NodalSurface.areaPt_mem hy₀
  have hx₁₁ := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x₁
  set g : X.S → E2 →L[ℝ] E2 := fun x => (tangentCoordChange 𝓘(ℝ, E2) x₁ x₀ x).comp
    ((inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id X.j.J x₁ x).comp
      (tangentCoordChange 𝓘(ℝ, E2) x₀ x₁ x)) with hgdef
  have hN : (extChartAt 𝓘(ℝ, E2) x₁).source ∩ (extChartAt 𝓘(ℝ, E2) x₀).source ∈ 𝓝 x₁ :=
    ((isOpen_extChartAt_source x₁).inter (isOpen_extChartAt_source x₀)).mem_nhds ⟨hx₁₁, hx₁⟩
  have hN' : (extChartAt 𝓘(ℝ, E2) x₀).source ∩ (extChartAt 𝓘(ℝ, E2) x₁).source ∈ 𝓝 x₁ :=
    ((isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source x₁)).mem_nhds ⟨hx₁, hx₁₁⟩
  have hg : ContinuousAt g x₁ := by
    have h1 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) x₁ x₀) x₁ :=
      (continuousOn_tangentCoordChange x₁ x₀).continuousAt hN
    have h3 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) x₀ x₁) x₁ :=
      (continuousOn_tangentCoordChange x₀ x₁).continuousAt hN'
    have h2 : ContinuousAt (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id X.j.J x₁) x₁ :=
      (X.j.smooth x₁).continuousAt
    exact h1.clm_comp (h2.clm_comp h3)
  have heq : ∀ x ∈ (extChartAt 𝓘(ℝ, E2) x₀).source ∩ (extChartAt 𝓘(ℝ, E2) x₁).source,
      g x = (tangentCoordChange 𝓘(ℝ, E2) x x₀ x).comp ((X.j.J x).comp
        (tangentCoordChange 𝓘(ℝ, E2) x₀ x x)) := by
    intro x hx
    have hxx := mem_extChartAt_source (I := 𝓘(ℝ, E2)) x
    refine ContinuousLinearMap.ext fun a => ?_
    simp only [hgdef]
    rw [inTangentCoordinates_eq _ _ _ (by simpa [← extChartAt_source (I := 𝓘(ℝ, E2))] using hx.2)
      (by simpa [← extChartAt_source (I := 𝓘(ℝ, E2))] using hx.2)]
    simp only [ContinuousLinearMap.comp_apply, id_eq]
    change tangentCoordChange 𝓘(ℝ, E2) x₁ x₀ x (tangentCoordChange 𝓘(ℝ, E2) x x₁ x
      (X.j.J x (tangentCoordChange 𝓘(ℝ, E2) x₁ x x (tangentCoordChange 𝓘(ℝ, E2) x₀ x₁ x
        a)))) = _
    rw [tangentCoordChange_comp ⟨⟨hx.1, hx.2⟩, hxx⟩, tangentCoordChange_comp ⟨⟨hxx, hx.2⟩, hx.1⟩]
  have hpre : ∀ᶠ y in 𝓝 y₀, X.areaPt x₀ y ∈
      (extChartAt 𝓘(ℝ, E2) x₀).source ∩ (extChartAt 𝓘(ℝ, E2) x₁).source := by
    have hc : ContinuousAt (X.areaPt x₀) y₀ := continuousAt_extChartAt_symm'' hy₀
    exact hc.preimage_mem_nhds
      (((isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source x₁)).mem_nhds ⟨hx₁, hx₁₁⟩)
  have hc : ContinuousAt (g ∘ X.areaPt x₀) y₀ :=
    ContinuousAt.comp (g := g) hg (continuousAt_extChartAt_symm'' hy₀)
  refine hc.congr ?_
  filter_upwards [hpre] with y hy
  simp only [Function.comp_apply, heq _ hy]
  rfl

/-- `T (J_i a) = j (T a)` for the tangent coordinate change `T` of the chart at `i`. -/
lemma p1na_areaT_areaJ {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) (a : E2) :
    X.areaT i y (X.areaJ i y a) = X.j.J (X.areaPt i y) (X.areaT i y a) :=
  (p1na_areaT_inv X hy _).1

/-- `D(g ∘ φ_i⁻¹)(y) = T_x g ∘ T`. -/
lemma p1na_fderiv_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X.S → F}
    {i : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g (X.areaPt i y)) :
    fderiv ℝ (g ∘ X.areaPt i) y = (X.areaMD g (X.areaPt i y)).comp (X.areaT i y) :=
  (NodalSurface.hasFDerivAt_comp_areaPt hy hg).fderiv

/-! ## 2. The collar condition from the bounds -/

variable {X}
variable {q : Q} {c : E} {R : ℝ} {x : X.S} {U : Set X.S} {P : Finset X.S} {β : X.S → ℝ}
  {w w₀ : X.S → Q}

namespace P1NAInterp

variable (h : P1NAInterp X q c R x U P β w w₀)
include h

lemma notMem_punct_of_collar {y : X.S} (hy : p1naCollar X β y) : y ∉ P :=
  fun hp => hy.2 (h.punct y hp)

lemma mdiff_chart {y : X.S} (hy : y ∈ U) (hyP : y ∉ P) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => extChartAt 𝓘(ℝ, E) q (w z)) y :=
  ((contMDiffAt_extChartAt' (n := 1)
    ((extChartAt_source 𝓘(ℝ, E) q) ▸ h.mem_source y hy)).comp y
      (h.contMDiffAt y (h.subset_comp hy) hyP)).mdifferentiableAt one_ne_zero

lemma mdiff_chart₀ {y : X.S} (hy : y ∈ U) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) y :=
  ((contMDiffAt_extChartAt' (n := 1)
    ((extChartAt_source 𝓘(ℝ, E) q) ▸ h.mem_source₀ y hy)).comp y
      (h.contMDiffAt₀ y (h.subset_comp hy))).mdifferentiableAt one_ne_zero

/-- **The collar condition from bounds in the tangent coordinates at each point.**  Let `ρ` be
such that on the collar every `(V', A)` with `‖V' - V₀(y)‖ ≤ ρ` and `‖A - dV₀(y)‖ ≤ ρ` satisfies
`ω_q(V')(A v, A (j v)) ≥ 0`.  If on the collar `‖V - V₀‖ ≤ ε₀`, `‖dV - dV₀‖ ≤ ε₁`, `‖dβ‖ ≤ L`,
and `ε₁ + L ε₀ ≤ ρ`, `ε₀ ≤ ρ`, then the collar condition of `P1NAInterp.area_nonneg` holds. -/
theorem hcol_of_bounds (om : SymplecticForm E Q) {ρ ε₀ ε₁ L : ℝ}
    (hrob : ∀ y ∈ U, p1naCollar X β y → ∀ (V' : E) (A : E2 →L[ℝ] E),
      ‖V' - extChartAt 𝓘(ℝ, E) q (w₀ y)‖ ≤ ρ →
      ‖A - X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) y‖ ≤ ρ →
      ∀ v, 0 ≤ inChart om.form q V' (A v) (A (X.j.J y v)))
    (h0 : ∀ y ∈ U, p1naCollar X β y →
      ‖extChartAt 𝓘(ℝ, E) q (w y) - extChartAt 𝓘(ℝ, E) q (w₀ y)‖ ≤ ε₀)
    (h1 : ∀ y ∈ U, p1naCollar X β y →
      ‖X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w z)) y -
        X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) y‖ ≤ ε₁)
    (hL : ∀ y ∈ U, p1naCollar X β y → ‖X.areaMD β y‖ ≤ L)
    (hs1 : ε₁ + L * ε₀ ≤ ρ) (hs0 : ε₀ ≤ ρ) :
    ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart om.form q (p1naInterpV E X q β w w₀ y)
        (X.areaMD (p1naInterpV E X q β w w₀) y v)
        (X.areaMD (p1naInterpV E X q β w w₀) y (X.j.J y v)) := by
  intro y hyU n0 n1 v
  have hc : p1naCollar X β y := ⟨n0, n1⟩
  rw [h.areaMD_interpV hyU (h.notMem_punct_of_collar hc)]
  obtain ⟨c0, c1⟩ := p1na_col_core (h.mem_Icc y) (h0 y hyU hc) (h1 y hyU hc) (hL y hyU hc)
    hs1 hs0
  exact hrob y hyU hc _ _ c0 c1 v

/-- **The collar condition from bounds in one chart `φ_i` of the surface** which contains the
collar.  The derivatives are those of `V ∘ φ_i⁻¹`, `V₀ ∘ φ_i⁻¹`, `β ∘ φ_i⁻¹` at `φ_i(y)`, and
the almost complex structure is `areaJ i` at `φ_i(y)`. -/
theorem hcol_of_bounds_chart (om : SymplecticForm E Q) (i : X.S)
    (hi : ∀ y ∈ U, p1naCollar X β y → y ∈ (extChartAt 𝓘(ℝ, E2) i).source) {ρ ε₀ ε₁ L : ℝ}
    (hrob : ∀ y ∈ U, p1naCollar X β y → ∀ (V' : E) (A : E2 →L[ℝ] E),
      ‖V' - extChartAt 𝓘(ℝ, E) q (w₀ y)‖ ≤ ρ →
      ‖A - fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) ∘ X.areaPt i)
        (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ ρ →
      ∀ a, 0 ≤ inChart om.form q V' (A a) (A (X.areaJ i (extChartAt 𝓘(ℝ, E2) i y) a)))
    (h0 : ∀ y ∈ U, p1naCollar X β y →
      ‖extChartAt 𝓘(ℝ, E) q (w y) - extChartAt 𝓘(ℝ, E) q (w₀ y)‖ ≤ ε₀)
    (h1 : ∀ y ∈ U, p1naCollar X β y →
      ‖fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E) q (w z)) ∘ X.areaPt i) (extChartAt 𝓘(ℝ, E2) i y) -
        fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) ∘ X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ ε₁)
    (hL : ∀ y ∈ U, p1naCollar X β y →
      ‖fderiv ℝ (β ∘ X.areaPt i) (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ L)
    (hs1 : ε₁ + L * ε₀ ≤ ρ) (hs0 : ε₀ ≤ ρ) :
    ∀ y ∈ U, ¬ (∀ᶠ z in 𝓝 y, β z = 0) → ¬ (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      0 ≤ inChart om.form q (p1naInterpV E X q β w w₀ y)
        (X.areaMD (p1naInterpV E X q β w w₀) y v)
        (X.areaMD (p1naInterpV E X q β w w₀) y (X.j.J y v)) := by
  intro y hyU n0 n1 v
  have hc : p1naCollar X β y := ⟨n0, n1⟩
  have hyP := h.notMem_punct_of_collar hc
  have hyi := hi y hyU hc
  have hr := hrob y hyU hc
  have h0' := h0 y hyU hc
  have h1' := h1 y hyU hc
  have hL' := hL y hyU hc
  obtain ⟨y', hy't, rfl⟩ : ∃ y' ∈ (extChartAt 𝓘(ℝ, E2) i).target, X.areaPt i y' = y :=
    ⟨extChartAt 𝓘(ℝ, E2) i y, (extChartAt 𝓘(ℝ, E2) i).map_source hyi,
      (extChartAt 𝓘(ℝ, E2) i).left_inv hyi⟩
  rw [NodalSurface.extChartAt_areaPt hy't] at hr h1' hL'
  have hVd := h.mdiff_chart hyU hyP
  have hV₀d := h.mdiff_chart₀ hyU
  have hβd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) β (X.areaPt i y') :=
    (h.smooth _).mdifferentiableAt (by simp)
  rw [p1na_fderiv_chart X hy't hV₀d] at hr h1'
  rw [p1na_fderiv_chart X hy't hVd] at h1'
  rw [p1na_fderiv_chart X hy't hβd] at hL'
  obtain ⟨c0, c1⟩ := p1na_col_core (h.mem_Icc (X.areaPt i y')) h0' h1' hL' hs1 hs0
  have key := hr _ _ c0 c1
  have hÂ : (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w z)) (X.areaPt i y')).comp
        (X.areaT i y') +
      (β (X.areaPt i y') •
          ((X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w₀ z)) (X.areaPt i y')).comp
              (X.areaT i y') -
            (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (w z)) (X.areaPt i y')).comp
              (X.areaT i y')) +
        ((X.areaMD β (X.areaPt i y')).comp (X.areaT i y')).smulRight
          (extChartAt 𝓘(ℝ, E) q (w₀ (X.areaPt i y')) -
            extChartAt 𝓘(ℝ, E) q (w (X.areaPt i y')))) =
      (X.areaMD (p1naInterpV E X q β w w₀) (X.areaPt i y')).comp (X.areaT i y') := by
    rw [h.areaMD_interpV hyU hyP]
    refine ContinuousLinearMap.ext fun a => ?_
    simp
  rw [hÂ] at key
  obtain hTa := (p1na_areaT_inv X hy't v).1
  have k := key (tangentCoordChange 𝓘(ℝ, E2) (X.areaPt i y') i (X.areaPt i y') v)
  simp only [ContinuousLinearMap.comp_apply] at k
  rw [p1na_areaT_areaJ X hy't, hTa] at k
  exact k

end P1NAInterp

end General

/-! ## 3. The radius for the target `S²` -/

section Sphere

variable {m : ℕ} (X : NodalSurface m)

/-- **The radius `ρ` for the target `S²`.**  Let `K_c` be a compact subset of the chart `φ_i` of
the surface, and `w₀ : S → S²` be `C¹` at the points of `K_c`, with values in the chart `φ_q`
there, holomorphic and with injective differential there.  Then there is `ρ > 0` such that for
all `y ∈ K_c`, all `V'` with `‖V' - V₀(y)‖ ≤ ρ` and all linear `A` with
`‖A - D(V₀ ∘ φ_i⁻¹)(φ_i(y))‖ ≤ ρ`, `ω_q(V')(A a, A (J_i a)) ≥ 0` for all `a`
(`V₀ = φ_q ∘ w₀`, `J_i = areaJ i (φ_i(y))`). -/
theorem p1na_col_exists_rho (i : X.S) (q : S2) {Kc : Set X.S} (hKc : IsCompact Kc)
    (hKi : Kc ⊆ (extChartAt 𝓘(ℝ, E2) i).source) {w₀ : X.S → S2}
    (hw1 : ∀ z ∈ Kc, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w₀ z)
    (hws : ∀ z ∈ Kc, w₀ z ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hh : ∀ z ∈ Kc, ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z (X.j.J z v) =
      jStdMap (w₀ z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z v))
    (hinj : ∀ z ∈ Kc, ∀ v, v ≠ 0 → mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z v ≠ 0) :
    ∃ ρ > 0, ∀ z ∈ Kc, ∀ (V' : E2) (A : E2 →L[ℝ] E2),
      ‖V' - extChartAt 𝓘(ℝ, E2) q (w₀ z)‖ ≤ ρ →
      ‖A - fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w₀ z)) ∘ X.areaPt i)
        (extChartAt 𝓘(ℝ, E2) i z)‖ ≤ ρ →
      ∀ a, 0 ≤ inChart omS2.form q V' (A a) (A (X.areaJ i (extChartAt 𝓘(ℝ, E2) i z) a)) := by
  set V₀ : X.S → E2 := fun z => extChartAt 𝓘(ℝ, E2) q (w₀ z) with hV₀
  set f₀ : E2 → E2 := V₀ ∘ X.areaPt i with hf₀
  set K' : Set E2 := extChartAt 𝓘(ℝ, E2) i '' Kc with hK'
  have hK'c : IsCompact K' :=
    hKc.image_of_continuousOn ((continuousOn_extChartAt i).mono hKi)
  -- the points of `K'`
  have hpt : ∀ y ∈ K', y ∈ (extChartAt 𝓘(ℝ, E2) i).target ∧ X.areaPt i y ∈ Kc := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, E2) i).map_source (hKi hz), ?_⟩
    rw [NodalSurface.areaPt_extChartAt (hKi hz)]; exact hz
  have hV₀1 : ∀ z ∈ Kc, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 V₀ z := fun z hz =>
    (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E2) q) ▸ hws z hz)).comp z
      (hw1 z hz)
  have hf₀1 : ∀ y ∈ K', ContDiffAt ℝ 1 f₀ y := by
    intro y hy
    obtain ⟨hyt, hyK⟩ := hpt y hy
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (X.areaPt i) y :=
      ((contMDiffOn_extChartAt_symm (n := ∞) i).contMDiffAt
        ((isOpen_extChartAt_target i).mem_nhds hyt)).of_le (by simp)
    exact contMDiffAt_iff_contDiffAt.1 ((hV₀1 _ hyK).comp y h1)
  set G : (E2 × (E2 →L[ℝ] E2)) → E2 × E2 → ℝ := fun d p =>
    inChart omS2.form q (f₀ p.1 + d.1) ((fderiv ℝ f₀ p.1 + d.2) p.2)
      ((fderiv ℝ f₀ p.1 + d.2) (X.areaJ i p.1 p.2)) with hG
  -- positivity at the centre
  have hpos : ∀ y ∈ K', ∀ a : E2, a ≠ 0 → 0 < G 0 (y, a) := by
    intro y hy a ha
    obtain ⟨hyt, hyK⟩ := hpt y hy
    set z := X.areaPt i y with hz
    have hV₀d : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) V₀ z :=
      (hV₀1 z hyK).mdifferentiableAt one_ne_zero
    have hTa : X.areaT i y a ≠ 0 := fun h0 => by
      have h2 := (p1na_areaT_inv X hyt a).2
      rw [h0, map_zero] at h2
      exact ha h2.symm
    have hp := congrArg (fun L : E2 →L[ℝ] E2 →L[ℝ] ℝ =>
        L (X.areaT i y a) (X.j.J z (X.areaT i y a)))
      (p1na_pull_chart X omS2 q (hw1 z hyK).continuousAt (hws z hyK))
    have hval : G 0 (y, a) = omS2.form (w₀ z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z (X.areaT i y a))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z (X.j.J z (X.areaT i y a))) := by
      simp only [hG, Prod.fst_zero, Prod.snd_zero, add_zero]
      rw [hf₀, p1na_fderiv_chart X hyt hV₀d]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [p1na_areaT_areaJ X hyt]
      exact hp.symm
    rw [hval]
    exact (p1na_omS2_holo X (hh z hyK) _).2 (hinj z hyK _ hTa)
  -- continuity at the centre
  have hcont : ∀ y ∈ K', ∀ a : E2,
      ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) => G z.1 z.2) (0, (y, a)) := by
    intro y hy a
    obtain ⟨hyt, hyK⟩ := hpt y hy
    have cf : ContinuousAt f₀ y := (hf₀1 y hy).continuousAt
    have cdf : ContinuousAt (fderiv ℝ f₀) y :=
      ((hf₀1 y hy).fderiv_right (m := 0) (by simp)).continuousAt
    have cJ : ContinuousAt (X.areaJ i) y := p1na_continuousAt_areaJ X hyt
    have hfy : f₀ y ∈ (extChartAt 𝓘(ℝ, E2) q).target :=
      (extChartAt 𝓘(ℝ, E2) q).map_source (hws _ hyK)
    have cΩ : ContinuousAt (inChart omS2.form q) (f₀ y) :=
      (omS2.smooth q).continuousOn.continuousAt ((isOpen_extChartAt_target q).mem_nhds hfy)
    have pa : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) => z.2.2) (0, (y, a)) :=
      (continuous_snd.comp continuous_snd).continuousAt
    have p1 : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) => z.1.1) (0, (y, a)) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have p2 : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) => z.1.2) (0, (y, a)) :=
      (continuous_snd.comp continuous_fst).continuousAt
    have hV : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) =>
        f₀ z.2.1 + z.1.1) (0, (y, a)) :=
      (p1na_continuousAt_mid cf _ _).add p1
    have hA : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) =>
        fderiv ℝ f₀ z.2.1 + z.1.2) (0, (y, a)) :=
      (p1na_continuousAt_mid cdf _ _).add p2
    have hJ : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) =>
        X.areaJ i z.2.1) (0, (y, a)) :=
      p1na_continuousAt_mid cJ _ _
    have hΩ : ContinuousAt (fun z : (E2 × (E2 →L[ℝ] E2)) × (E2 × E2) =>
        inChart omS2.form q (f₀ z.2.1 + z.1.1))
        (0, (y, a)) := by
      refine ContinuousAt.comp (g := inChart omS2.form q) ?_ hV
      simpa using cΩ
    exact (hΩ.clm_apply (hA.clm_apply pa)).clm_apply (hA.clm_apply (hJ.clm_apply pa))
  -- the tube
  have hS : IsCompact (K' ×ˢ sphere (0 : E2) 1) := hK'c.prod (isCompact_sphere _ _)
  have hev : ∀ᶠ d : (E2 × (E2 →L[ℝ] E2)) in 𝓝 0, ∀ p ∈ K' ×ˢ sphere (0 : E2) 1, 0 < G d p := by
    refine hS.eventually_forall_of_forall_eventually fun p hp => ?_
    obtain ⟨y, a⟩ := p
    have ha : a ≠ 0 := fun h0 => by
      have := hp.2
      rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at this
      exact zero_ne_one this
    exact (hcont y hp.1 a).eventually (lt_mem_nhds (hpos y hp.1 a ha))
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r / 2, by positivity, fun z hz V' A hV' hA' a => ?_⟩
  set y := extChartAt 𝓘(ℝ, E2) i z with hy
  have hyK' : y ∈ K' := ⟨z, hz, rfl⟩
  have hfy : f₀ y = V₀ z := by
    simp only [hf₀, Function.comp_apply, hy]
    rw [NodalSurface.areaPt_extChartAt (hKi hz)]
  set d : (E2 × (E2 →L[ℝ] E2)) := (V' - V₀ z, A - fderiv ℝ f₀ y) with hd
  have hdr : dist d 0 < r := by
    rw [dist_zero_right, Prod.norm_def]
    exact lt_of_le_of_lt (max_le hV' hA') (by linarith)
  have hGd : ∀ u ∈ sphere (0 : E2) 1, 0 < inChart omS2.form q V' (A u) (A (X.areaJ i y u)) := by
    intro u hu
    have e1 : f₀ y + (V' - V₀ z) = V' := by rw [hfy]; abel
    have e2 : fderiv ℝ f₀ y + (A - fderiv ℝ f₀ y) = A := by abel
    have := hrP hdr (y, u) ⟨hyK', hu⟩
    change 0 < inChart omS2.form q (f₀ y + (V' - V₀ z))
      ((fderiv ℝ f₀ y + (A - fderiv ℝ f₀ y)) u)
      ((fderiv ℝ f₀ y + (A - fderiv ℝ f₀ y)) (X.areaJ i y u)) at this
    rwa [e1, e2] at this
  by_cases ha : a = 0
  · subst ha; simp
  · have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
    set u : E2 := ‖a‖⁻¹ • a with hu
    have hus : u ∈ sphere (0 : E2) 1 := by
      rw [mem_sphere_iff_norm, sub_zero, hu, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hna.ne']
    have hau : a = ‖a‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hna.ne', one_smul]
    have := hGd u hus
    rw [hau]
    simp only [map_smul, smul_eq_mul, _root_.smul_apply]
    positivity

variable {X}
variable {q : S2} {c : E2} {R : ℝ} {x : X.S} {U : Set X.S} {P : Finset X.S} {β : X.S → ℝ}
  {w w₀ : X.S → S2}

/-- **Area `≥ 0` for the target `S²` from bounds on the collar**, read in a chart `φ_i` of the
surface which contains the collar: the collar condition of `P1NAInterp.area_nonneg_of_holo` is
replaced by the radius `ρ` (as given by `p1na_col_exists_rho`), `‖V - V₀‖ ≤ ε₀`,
`‖D(V ∘ φ_i⁻¹) - D(V₀ ∘ φ_i⁻¹)‖ ≤ ε₁`, `‖D(β ∘ φ_i⁻¹)‖ ≤ L`, `ε₁ + L ε₀ ≤ ρ` and `ε₀ ≤ ρ`. -/
theorem P1NAInterp.area_nonneg_of_holo_col (h : P1NAInterp X q c R x U P β w w₀) (i : X.S)
    (hi : ∀ y ∈ U, p1naCollar X β y → y ∈ (extChartAt 𝓘(ℝ, E2) i).source) {ρ ε₀ ε₁ L : ℝ}
    (hrob : ∀ y ∈ U, p1naCollar X β y → ∀ (V' : E2) (A : E2 →L[ℝ] E2),
      ‖V' - extChartAt 𝓘(ℝ, E2) q (w₀ y)‖ ≤ ρ →
      ‖A - fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w₀ z)) ∘ X.areaPt i)
        (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ ρ →
      ∀ a, 0 ≤ inChart omS2.form q V' (A a) (A (X.areaJ i (extChartAt 𝓘(ℝ, E2) i y) a)))
    (h0 : ∀ y ∈ U, p1naCollar X β y →
      ‖extChartAt 𝓘(ℝ, E2) q (w y) - extChartAt 𝓘(ℝ, E2) q (w₀ y)‖ ≤ ε₀)
    (h1 : ∀ y ∈ U, p1naCollar X β y →
      ‖fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w z)) ∘ X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i y) -
        fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w₀ z)) ∘ X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ ε₁)
    (hL : ∀ y ∈ U, p1naCollar X β y →
      ‖fderiv ℝ (β ∘ X.areaPt i) (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ L)
    (hs1 : ε₁ + L * ε₀ ≤ ρ) (hs0 : ε₀ ≤ ρ)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ omS2.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (X.j.J y v)))
    (hh : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y (X.j.J y v) =
        jStdMap (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y v)) :
    0 ≤ X.area omS2 w x :=
  h.area_nonneg_of_holo hcore hh (h.hcol_of_bounds_chart omS2 i hi hrob h0 h1 hL hs1 hs0)

/-- **Area `> 0` for the target `S²` from bounds on the collar**: under the conditions of
`P1NAInterp.area_nonneg_of_holo_col`, if `w₀` has injective differential at one point `z` of the
component with `β = 1` near `z`. -/
theorem P1NAInterp.area_pos_of_holo_col (h : P1NAInterp X q c R x U P β w w₀) (i : X.S)
    (hi : ∀ y ∈ U, p1naCollar X β y → y ∈ (extChartAt 𝓘(ℝ, E2) i).source) {ρ ε₀ ε₁ L : ℝ}
    (hrob : ∀ y ∈ U, p1naCollar X β y → ∀ (V' : E2) (A : E2 →L[ℝ] E2),
      ‖V' - extChartAt 𝓘(ℝ, E2) q (w₀ y)‖ ≤ ρ →
      ‖A - fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w₀ z)) ∘ X.areaPt i)
        (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ ρ →
      ∀ a, 0 ≤ inChart omS2.form q V' (A a) (A (X.areaJ i (extChartAt 𝓘(ℝ, E2) i y) a)))
    (h0 : ∀ y ∈ U, p1naCollar X β y →
      ‖extChartAt 𝓘(ℝ, E2) q (w y) - extChartAt 𝓘(ℝ, E2) q (w₀ y)‖ ≤ ε₀)
    (h1 : ∀ y ∈ U, p1naCollar X β y →
      ‖fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w z)) ∘ X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i y) -
        fderiv ℝ ((fun z => extChartAt 𝓘(ℝ, E2) q (w₀ z)) ∘ X.areaPt i)
          (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ ε₁)
    (hL : ∀ y ∈ U, p1naCollar X β y →
      ‖fderiv ℝ (β ∘ X.areaPt i) (extChartAt 𝓘(ℝ, E2) i y)‖ ≤ L)
    (hs1 : ε₁ + L * ε₀ ≤ ρ) (hs0 : ε₀ ≤ ρ)
    (hcore : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 0) → ∀ v,
      0 ≤ omS2.form (w y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y (X.j.J y v)))
    (hh : ∀ y ∈ connectedComponent x, (∀ᶠ z in 𝓝 y, β z = 1) → ∀ v,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y (X.j.J y v) =
        jStdMap (w₀ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ y v))
    (hinj : ∃ z ∈ connectedComponent x, (∀ᶠ y in 𝓝 z, β y = 1) ∧
      ∀ v, v ≠ 0 → mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w₀ z v ≠ 0) :
    0 < X.area omS2 w x :=
  h.area_pos_of_holo hcore hh (h.hcol_of_bounds_chart omS2 i hi hrob h0 h1 hL hs1 hs0) hinj

end Sphere

/-! ## 4. The identity of `S²` with a cut-off on a disc -/

/-- **The hypotheses of `P1NAInterp.area_pos_of_holo_col` hold for `w = w₀ = id` on
`sphere3`**, with `U` the preimage of a ball of the chart at `q`, a cut-off `β` supported in `U`
with `β = 1` near `q`, the radius `ρ` of `p1na_col_exists_rho` on the support of `β`,
`ε₀ = ε₁ = 0`, and `L` a bound of `D(β ∘ φ_q⁻¹)` on the support of `β`. -/
theorem p1na_sphere3_id_area_pos_col (q : S2) : 0 < sphere3.area omS2 (id : S2 → S2) q := by
  have hid : ∀ y : S2,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y = ContinuousLinearMap.id ℝ E2 :=
    fun y => mfderiv_id
  have hholo : ∀ (y : S2) (v : E2),
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y (sphere3.j.J y v) =
        jStdMap (id y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y v) := by
    intro y v
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y (jStdMap y v) =
      jStdMap y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y v)
    rw [hid y]; rfl
  have hinj : ∀ (y : S2) (v : E2), v ≠ 0 →
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y v ≠ 0 := by
    intro y v hv
    rw [hid y]; exact hv
  set φ := extChartAt 𝓘(ℝ, E2) q with hφ
  obtain ⟨R, hR0, hR⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target q) (φ q)
    (mem_extChartAt_target q)
  set U : Set S2 := φ.source ∩ φ ⁻¹' ball (φ q) R with hUdef
  have hU : IsOpen U :=
    (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball
  have hqU : q ∈ U := ⟨mem_extChartAt_source q, mem_preimage.2 (mem_ball_self hR0)⟩
  obtain ⟨β, hβ, hβ1, hβU, hβ01⟩ := p1na_exists_cutoff sphere3 (K := {q}) isClosed_singleton hU
    (singleton_subset_iff.2 hqU)
  have hC : ∀ y : S2, y ∈ connectedComponent q := fun y => by
    rw [PreconnectedSpace.connectedComponent_eq_univ (X := S2) q]; trivial
  have hI : P1NAInterp sphere3 q (φ q) R q U ∅ β (id : S2 → S2) id :=
    p1naInterp_self sphere3 q hR id q (fun y _ => contMDiffAt_id) hU (fun y _ => hC y)
      (fun y hy => hy.1) (fun y hy => hy.2) hβ hβ01 hβU
  have hcolK : ∀ y, p1naCollar sphere3 β y → y ∈ tsupport β := fun y hy => by
    by_contra hn
    exact hy.1 (notMem_tsupport_iff_eventuallyEq.1 hn)
  have hKs : tsupport β ⊆ φ.source := fun y hy => (hβU hy).1
  obtain ⟨ρ, hρ, hrob⟩ := p1na_col_exists_rho sphere3 q q (isClosed_tsupport β).isCompact hKs
    (w₀ := (id : S2 → S2)) (fun z _ => contMDiffAt_id) (fun z hz => hKs hz)
    (fun z _ v => hholo z v) (fun z _ => hinj z)
  have hcd : ContinuousOn (fderiv ℝ (β ∘ sphere3.areaPt q)) φ.target :=
    (NodalSurface.contDiffOn_comp_areaPt le_rfl hβ q).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target q) (by simp)
  have hKc' : IsCompact (φ '' tsupport β) :=
    (isClosed_tsupport β).isCompact.image_of_continuousOn ((continuousOn_extChartAt q).mono hKs)
  obtain ⟨L, hL⟩ := hKc'.exists_bound_of_continuousOn
    (hcd.mono (by rintro _ ⟨z, hz, rfl⟩; exact φ.map_source (hKs hz)))
  exact hI.area_pos_of_holo_col q (fun y _ hy => hKs (hcolK y hy)) (ρ := ρ) (ε₀ := 0) (ε₁ := 0)
    (L := L) (fun y _ hy => hrob y (hcolK y hy))
    (fun y _ _ => le_of_eq (norm_eq_zero.2 (sub_self _)))
    (fun y _ _ => le_of_eq (norm_eq_zero.2 (sub_self _)))
    (fun y _ hy => hL _ ⟨y, hcolK y hy, rfl⟩) (by simpa using hρ.le) hρ.le
    (fun y _ _ v => (p1na_omS2_holo sphere3 (hholo y) v).1) (fun y _ _ v => hholo y v)
    ⟨q, hC q, hβ1 q rfl, hinj q⟩

end GWMemoir
