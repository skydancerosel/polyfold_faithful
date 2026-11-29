import GWMemoir.S2MapChart

/-!
# The section `f_u` at `u = id` read in a chart of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102): on
`sphere3`, `Q = S²`, `u = id` (`GWMemoir.ncMU`), the radial local addition and any almost complex
structure `J` of `S²`, the form `f_u(η)(y) = Γ(ex(y, η(y)), y)⁻¹ ∂̄_J(ex(·, η))(y)` is read in the
chart `ψ` of `S²` at a point `z` (the same chart on the surface and on the target, since
`u = id`).

* `s2C z η x = Γ_{q → z} η(q)`, `q = ψ⁻¹ x`: the section `η` in the chart;
* **`s2_mfderiv_of_chart`**: if `f = ψ⁻¹ ∘ F ∘ ψ` near `ψ⁻¹ x` with `F` differentiable at `x`,
  then `f` is differentiable there and `Γ_{f(q) → z} ∘ Tf(q) ∘ Γ_{z → q} = DF(x)`;
* **`s2_formAt_eq`**: where `(x, c̃(x)) ∈ s2Dom z` and `c̃ = s2C z η` is differentiable at `x`,
  the form read in the chart is
  `s2Gam (x, c̃ x)⁻¹ ∘ ½ (D + J̃(s2E (x, c̃ x)) ∘ D ∘ j̃(x))`,
  `D = D₁ s2E (x, c̃ x) + D₂ s2E (x, c̃ x) ∘ Dc̃(x)`, `J̃ = s2J J z`, `j̃ = s2J jStd z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Algebra -/

section Alg

/-- `(a x b)⁻¹ = b⁻¹ x⁻¹ a⁻¹` for units `a`, `b` and any `x` (with `Ring.inverse`). -/
lemma s2_inverse_conj {M₀ : Type*} [MonoidWithZero M₀] (a b : M₀ˣ) (x : M₀) :
    Ring.inverse ((a : M₀) * x * b) = ↑b⁻¹ * Ring.inverse x * ↑a⁻¹ := by
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    rw [← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
      mul_inv_rev]
    simp only [Units.val_mul, mul_assoc]
  · have h' : ¬ IsUnit ((a : M₀) * x * b) := by
      intro h'
      apply h
      have := ((a⁻¹).isUnit.mul h').mul (b⁻¹).isUnit
      simpa [mul_assoc] using this
    rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h']
    simp

/-- The change of trivialization `Γ_{b → a}` at `b` as a unit, with inverse `Γ_{a → b}`. -/
def s2TccUnit (a b : S2) (hb : b ∈ (extChartAt 𝓘(ℝ, E2) a).source) : (E2 →L[ℝ] E2)ˣ where
  val := tangentCoordChange 𝓘(ℝ, E2) b a b
  inv := tangentCoordChange 𝓘(ℝ, E2) a b b
  val_inv := ContinuousLinearMap.ext fun w => s2_tcc_inv' a b hb w
  inv_val := ContinuousLinearMap.ext fun w => s2_tcc_inv a b hb w

/-- The algebra behind `s2_formAt_eq`. -/
lemma s2_form_alg (A T B B' Γ L Je jq : E2 →L[ℝ] E2) (hTA : ∀ w, T (A w) = w)
    (hB : ∀ w, B' (B w) = w)
    (hinv : Ring.inverse (B ∘L Γ ∘L T) = A ∘L Ring.inverse Γ ∘L B') :
    A ∘L (Ring.inverse Γ ∘L ((1 / 2 : ℝ) • (L + Je ∘L L ∘L jq))) ∘L T =
      Ring.inverse (B ∘L Γ ∘L T) ∘L ((1 / 2 : ℝ) • (B ∘L L ∘L T +
        (B ∘L Je ∘L B') ∘L (B ∘L L ∘L T) ∘L (A ∘L jq ∘L T))) := by
  rw [hinv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
    map_smul, map_add, hB, hTA]

end Alg

/-! ## 2. Derivatives of maps of `S²` read in a chart -/

section Chart

/-- **Reading a derivative in the chart at `z`**: if `f(ψ⁻¹ x') = ψ⁻¹(F x')` near `x` with `F`
differentiable at `x`, then `f` is differentiable at `q = ψ⁻¹ x` and
`Γ_{f(q) → z} ∘ Tf(q) ∘ Γ_{z → q} = DF(x)`. -/
theorem s2_mfderiv_of_chart (z : S2) {f : S2 → S2} {F : E2 → E2} {x : E2}
    (hF : DifferentiableAt ℝ F x)
    (hE : ∀ᶠ x' in 𝓝 x, f ((extChartAt 𝓘(ℝ, E2) z).symm x') =
      (extChartAt 𝓘(ℝ, E2) z).symm (F x')) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ((extChartAt 𝓘(ℝ, E2) z).symm x) ∧
      (tangentCoordChange 𝓘(ℝ, E2) (f ((extChartAt 𝓘(ℝ, E2) z).symm x)) z
          (f ((extChartAt 𝓘(ℝ, E2) z).symm x))).comp
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ((extChartAt 𝓘(ℝ, E2) z).symm x)).comp
          (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
            ((extChartAt 𝓘(ℝ, E2) z).symm x))) = fderiv ℝ F x := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set q := ψ.symm x
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have hψq : ψ q = x := ψ.right_inv (s2_mem_target z x)
  have hfq : f q = ψ.symm (F x) := hE.self_of_nhds
  have hfe : f =ᶠ[𝓝 q] (ψ.symm ∘ F ∘ ψ) := by
    have h1 : ∀ᶠ y in 𝓝 q, f (ψ.symm (ψ y)) = ψ.symm (F (ψ y)) :=
      (continuousAt_extChartAt' hq).eventually (by rw [hψq]; exact hE)
    filter_upwards [h1, (isOpen_extChartAt_source z).mem_nhds hq] with y h1 h2
    rw [ψ.left_inv h2] at h1
    exact h1
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ q := s2_mdifferentiableAt_chart z q hq
  have hF' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (ψ q) := by
    rw [hψq]; exact hF.mdifferentiableAt
  have hFc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F ∘ ψ) q := hF'.comp q hc
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm ((F ∘ ψ) q) :=
    s2_mdifferentiableAt_symm z _
  refine ⟨(hs.comp q hFc).congr_of_eventuallyEq hfe, ?_⟩
  rw [hfe.mfderiv_eq, mfderiv_comp q hs hFc, mfderiv_comp q hF' hc, mfderiv_eq_fderiv,
    Function.comp_apply]
  rw [s2_mfderiv_symm, s2_mfderiv_chart z q hq, hψq, ← hfq]
  refine ContinuousLinearMap.ext fun v => ?_
  change tangentCoordChange 𝓘(ℝ, E2) (f q) z (f q) (tangentCoordChange 𝓘(ℝ, E2) z (f q) (f q)
    (fderiv ℝ F x (tangentCoordChange 𝓘(ℝ, E2) q z q (tangentCoordChange 𝓘(ℝ, E2) z q q v)))) = _
  rw [s2_tcc_inv' z _ (by rw [hfq]; exact s2_symm_mem_source z _), s2_tcc_inv' z q hq]

end Chart

/-! ## 3. The section in the chart -/

section Form

variable (J : AlmostComplexStructure E2 S2)

/-- The section `η` read in the chart at `z`: `c̃(x) = Γ_{q → z} η(q)`, `q = ψ⁻¹ x`. -/
def s2C (z : S2) (η : Section E2 sphere3) (x : E2) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
    ((extChartAt 𝓘(ℝ, E2) z).symm x) (η ((extChartAt 𝓘(ℝ, E2) z).symm x))

lemma s2C_tcc (z : S2) (η : Section E2 sphere3) (x : E2) :
    tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
      ((extChartAt 𝓘(ℝ, E2) z).symm x) (s2C z η x) = η ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
  s2_tcc_inv z _ (s2_symm_mem_source z x) _

lemma s2Ex_s2C (z : S2) (η : Section E2 sphere3) (x : E2) :
    s2Ex z (x, s2C z η x) = ncM_localAddition.ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm x,
      η ((extChartAt 𝓘(ℝ, E2) z).symm x)⟩ := by
  rw [s2Ex_eq]
  exact congrArg (fun v => ncM_ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm x, v⟩) (s2C_tcc z η x)

/-- The local addition along `η`, read in the chart: `W(x) = s2E (x, c̃ x)`. -/
def s2W (z : S2) (η : Section E2 sphere3) (x : E2) : E2 := s2E z (x, s2C z η x)

/-- The derivative `DW(x) = D₁ s2E (x, c̃ x) + D₂ s2E (x, c̃ x) ∘ Dc̃(x)`. -/
lemma fderiv_s2W (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) (hd : DifferentiableAt ℝ (s2C z η) x) :
    DifferentiableAt ℝ (s2W z η) x ∧ fderiv ℝ (s2W z η) x =
      s2D1 z (x, s2C z η x) + (s2D2 z (x, s2C z η x)).comp (fderiv ℝ (s2C z η) x) := by
  have hp : HasFDerivAt (fun x' => (x', s2C z η x'))
      ((ContinuousLinearMap.id ℝ E2).prod (fderiv ℝ (s2C z η) x)) x :=
    (hasFDerivAt_id x).prodMk hd.hasFDerivAt
  have hE := (differentiableAt_s2E z hdom).hasFDerivAt
  have h := hE.comp x hp
  refine ⟨h.differentiableAt, ?_⟩
  rw [show s2W z η = s2E z ∘ fun x' => (x', s2C z η x') from rfl, h.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, _root_.add_apply, s2D1, s2D2,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Near `x`, the local addition along `η` is `ψ⁻¹ ∘ W ∘ ψ`. -/
lemma s2W_eventually (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) (hc : ContinuousAt (s2C z η) x) :
    ∀ᶠ x' in 𝓝 x, ncM_localAddition.ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm x',
      η ((extChartAt 𝓘(ℝ, E2) z).symm x')⟩ = (extChartAt 𝓘(ℝ, E2) z).symm (s2W z η x') := by
  have h1 : ∀ᶠ x' in 𝓝 x, (x', s2C z η x') ∈ s2Dom z :=
    (continuousAt_id.prodMk hc).preimage_mem_nhds ((isOpen_s2Dom z).mem_nhds hdom)
  filter_upwards [h1] with x' hx'
  rw [s2W, s2E_symm z hx', s2Ex_s2C]

/-- **The section `f_u(η)` at `u = id` read in the chart at `z`**: where `(x, c̃ x) ∈ s2Dom z`
and `c̃ = s2C z η` is differentiable at `x`,
`f_u(η)` in the chart at `q = ψ⁻¹ x` is `s2Gam (x, c̃ x)⁻¹ ∘ ½ (D + J̃(W x) ∘ D ∘ j̃(x))`, with
`D = DW(x)`. -/
theorem s2_formAt_eq (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) (hd : DifferentiableAt ℝ (s2C z η) x) :
    formAt ncMU z (s2Fu J ncMU η) ((extChartAt 𝓘(ℝ, E2) z).symm x) =
      Ring.inverse (s2Gam J z (x, s2C z η x)) ∘L ((1 / 2 : ℝ) • (fderiv ℝ (s2W z η) x +
        (s2J J z (s2W z η x)) ∘L (fderiv ℝ (s2W z η) x) ∘L s2J jStd z x)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set q := ψ.symm x
  set w : S2 → S2 := fun y => ncM_localAddition.ex ⟨ncMU y, η y⟩
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have he : s2Ex z (x, s2C z η x) = w q := s2Ex_s2C z η x
  have hes : w q ∈ ψ.source := by rw [← he]; exact hdom
  obtain ⟨-, hD⟩ := s2_mfderiv_of_chart z (f := w) (fderiv_s2W z η hdom hd).1
    (s2W_eventually z η hdom hd.continuousAt)
  -- the transport in the chart
  have hG : s2Gam J z (x, s2C z η x) = (s2TccUnit z (w q) hes : E2 →L[ℝ] E2) *
      ncM_localAddition.transport J q (η q) * ((s2TccUnit z q hq)⁻¹ : (E2 →L[ℝ] E2)ˣ) := by
    rw [s2Gam_eq J z hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (w q) z (w q)).comp
      ((ncM_localAddition.transport J q (η q)).comp (tangentCoordChange 𝓘(ℝ, E2) z q q))
    simp only [s2C_tcc, he]
    rfl
  have hinv : Ring.inverse (s2Gam J z (x, s2C z η x)) =
      (tangentCoordChange 𝓘(ℝ, E2) q z q).comp
        ((Ring.inverse (ncM_localAddition.transport J q (η q))).comp
          (tangentCoordChange 𝓘(ℝ, E2) z (w q) (w q))) := by
    rw [hG, s2_inverse_conj, inv_inv]
    rfl
  -- the complex structures in the chart
  have hJe : s2J J z (s2W z η x) = (tangentCoordChange 𝓘(ℝ, E2) (w q) z (w q)).comp
      ((J.J (w q)).comp (tangentCoordChange 𝓘(ℝ, E2) z (w q) (w q))) := by
    rw [s2J, s2W, s2E_symm z hdom, he]; rfl
  have hjq : s2J jStd z x = (tangentCoordChange 𝓘(ℝ, E2) q z q).comp
      ((jStd.J q).comp (tangentCoordChange 𝓘(ℝ, E2) z q q)) := rfl
  rw [hinv, hJe, hjq, ← hD]
  have h := s2_form_alg (tangentCoordChange 𝓘(ℝ, E2) q z q) (tangentCoordChange 𝓘(ℝ, E2) z q q)
    (tangentCoordChange 𝓘(ℝ, E2) (w q) z (w q)) (tangentCoordChange 𝓘(ℝ, E2) z (w q) (w q))
    (ncM_localAddition.transport J q (η q)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w q) (J.J (w q))
    (jStd.J q) (s2_tcc_inv z q hq) (s2_tcc_inv z (w q) hes) (by rw [← hinv, hG]; rfl)
  have hinv' : Ring.inverse ((tangentCoordChange 𝓘(ℝ, E2) (w q) z (w q)).comp
      ((ncM_localAddition.transport J q (η q)).comp (tangentCoordChange 𝓘(ℝ, E2) z q q))) =
      Ring.inverse (s2Gam J z (x, s2C z η x)) := by rw [hG]; rfl
  rw [hinv', hinv] at h
  exact h

end Form

end GWMemoir
