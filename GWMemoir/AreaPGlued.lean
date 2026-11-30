import GWMemoir.AreaPSobolev

/-!
# The glued maps over `a = 0` for sections of class `(3, δ₀)` at the nodal points

Over `a = 0` the glued map of a section `η` along the nodal constant map `u ≡ q` is
`q + η : twoSpheres → E`.  For `η` of class `H^{k,δ₀}` (`SobInvSec k δ₀`, `k ≥ 3`) this map is
`C¹` off the two nodal points.  At the nodal points it is of class `(3, δ₀)` in the polar
coordinates `e^{-2π(s+it)}` of the standard charts (`AreaPClassStd`); it is not assumed `C¹`
there.  For `0 < δ₀ ≤ 2π` it decays at the nodal points of order `δ₀ / 2π`
(`areaP_decayAt_inl`, `areaP_decayAt_inr`), so Stokes with punctures applies and its area
vanishes on every component.

* `AreaPClassIn φ k δ η x`: the class `(k, δ)` of `η` at `x` read in the polar coordinates of
  the holomorphic chart `φ`; with `φ` holomorphic at `x` and onto `ℂ` it gives the library's
  `IsClassNear` (`AreaPClassIn.isClassNear`).
* `areaPClassStd_of_smooth`: smooth sections are of class `(k, δ)` in the standard charts for
  `δ < 2π`.
* **`areaP_adm_glued0`**: `q + η` is of the class `AreaPAdm` of Stokes with punctures, with the
  two nodal points as punctures.
* **`areaP_glued0_area`**: its area vanishes on every component, for every symplectic form.
* **`areaPGlued0`**: the glued map over `a = 0` as a `StableMap`.
* **`areaP_glued_stableMap_node_sob`**: for every `(a, η)` in the splicing core with `η` of class
  `H^{k,δ₀}` and, when `a = 0`, of class `(3, δ₀)` in the standard charts at the nodal points,
  there is a stable map of class `(k, δ₀)` representing `α_{(a,η)}`; its area vanishes on every
  component.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Decay in the chart of the sphere -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Decay on the sphere**: a continuous `g : S² → E`, `C¹` off `e₂`, whose reading in the polar
coordinates of `σ₋₁` is of class `(3, δ)`, `0 < δ ≤ 2π`, decays at `e₂` in the chart of `S²`. -/
theorem areaP_decay_sphere {g : S2 → E} (hg : Continuous g)
    (hC1 : ∀ y, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 g y) {δ s₀ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi)
    (hH : ∀ ℓ : E →L[ℝ] ℝ, MemH 3 δ (areaPPolar (g ∘ nodeU_chart.symm) s₀ ℓ)) :
    AreaPDecayAt (g ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm) (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2)) := by
  have hsm := contMDiff_holChart_symm (-1) (by norm_num)
  set f : ℂ → E := g ∘ nodeU_chart.symm with hfdef
  have hf : Continuous f := hg.comp hsm.continuous
  have hfC1 : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ 1 f w := fun w hw =>
    contMDiffAt_iff_contDiffAt.1
      ((hC1 _ (sobInv_chi_symm_ne_pt2 hw)).comp w (hsm.contMDiffAt.of_le (by simp)))
  have hdec := areaP_decayAt_of_polar hf hfC1 hδ hδ' hH
  set y₀ := extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) with hy₀
  set τ : E2 → ℂ := fun y => nodeU_chart ((extChartAt 𝓘(ℝ, E2) (pt 2)).symm y) with hτdef
  set σ : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) (pt 2) (nodeU_chart.symm w) with hσdef
  have hsrc : pt 2 ∈ nodeU_chart.source := pt2_mem_holChart_neg_source
  have hsymm0 : (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y₀ = pt 2 := extChartAt_to_inv _
  have hsrc' : (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y₀ ∈ nodeU_chart.source := by
    rw [hsymm0]; exact hsrc
  have htgt : (extChartAt 𝓘(ℝ, E2) (pt 2)).target ∈ 𝓝 y₀ := by
    rw [S2_target]; exact univ_mem
  have hsymmC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y₀ :=
    (contMDiffOn_extChartAt_symm (pt 2)).contMDiffAt htgt
  have hτ : ContDiffAt ℝ 1 τ y₀ :=
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffAt_holChart (-1) (by norm_num) hsrc').comp y₀ hsymmC).of_le (by simp))
  have hext : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (pt 2))
      (nodeU_chart.symm 0) := by
    rw [nodeSa_chi_symm_zero]; exact contMDiffAt_extChartAt
  have hσ : ContDiffAt ℝ 1 σ 0 :=
    contMDiffAt_iff_contDiffAt.1 ((hext.comp 0 hsm.contMDiffAt).of_le (by simp))
  have h0 : τ y₀ = 0 := by
    simp only [τ]; rw [hsymm0]; exact holChart_neg_pt2
  have hnear : ∀ᶠ y in 𝓝 y₀, (extChartAt 𝓘(ℝ, E2) (pt 2)).symm y ∈ nodeU_chart.source :=
    hsymmC.continuousAt.preimage_mem_nhds (nodeU_chart.open_source.mem_nhds hsrc')
  have hστ : ∀ᶠ y in 𝓝 y₀, σ (τ y) = y := by
    filter_upwards [hnear] with y hy
    simp only [σ, τ]
    rw [nodeU_chart.left_inv hy]
    exact PartialEquiv.right_inv _ (by rw [S2_target]; trivial)
  refine (hdec.comp hτ hσ h0 hστ).congr ?_
  filter_upwards [hnear] with y hy
  simp only [Function.comp, f, τ]
  rw [nodeU_chart.left_inv hy]

end Sphere

/-! ## 2. The class `(k, δ)` in the standard charts -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {δ : ℝ} {η : twoSpheres.S → E}

/-- **The class `(k, δ)` of `η` at `x` in the polar coordinates of a given chart `φ`**: for some
`s₀`, `β(s - s₀) ℓ(η(φ⁻¹(e^{-2π(s+it)})) - η(x)) ∈ H^{k,δ}` for every linear form `ℓ`. -/
def AreaPClassIn (φ : OpenPartialHomeomorph twoSpheres.S ℂ) (k : ℕ) (δ : ℝ)
    (η : twoSpheres.S → E) (x : twoSpheres.S) : Prop :=
  ∃ s₀ : ℝ, ∀ ℓ : E →L[ℝ] ℝ, MemH k δ fun p =>
    Real.smoothTransition (p.1 - s₀) * ℓ (η (twoSpheres.polar φ p) - η x)

/-- For a holomorphic chart at `x` onto `ℂ`, `AreaPClassIn` gives the library's `IsClassNear`. -/
lemma AreaPClassIn.isClassNear {φ : OpenPartialHomeomorph twoSpheres.S ℂ} {x : twoSpheres.S}
    (hφ : twoSpheres.IsHolChart φ x) (ht : φ.target = univ) (h : AreaPClassIn φ k δ η x) :
    twoSpheres.IsClassNear (E := E) k δ η x := by
  obtain ⟨s₀, hs⟩ := h
  refine ⟨φ, hφ, s₀, fun p _ => ⟨by rw [ht]; trivial, by
    rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hs ℓ

lemma AreaPClassIn.mono {φ : OpenPartialHomeomorph twoSpheres.S ℂ} {x : twoSpheres.S}
    {k' : ℕ} (hk : k' ≤ k) (h : AreaPClassIn φ k δ η x) : AreaPClassIn φ k' δ η x :=
  let ⟨s₀, hs⟩ := h; ⟨s₀, fun ℓ a b hab => hs ℓ a b (hab.trans hk)⟩

/-- **The class `(k, δ)` at both nodal points in the standard charts** `σ₋₁` of the spheres. -/
def AreaPClassStd (k : ℕ) (δ : ℝ) (η : twoSpheres.S → E) : Prop :=
  AreaPClassIn holChartInl k δ η (Sum.inl (pt 2)) ∧ AreaPClassIn holChartInr k δ η (Sum.inr (pt 2))

lemma AreaPClassStd.isClassNear (h : AreaPClassStd k δ η) :
    ∀ p ∈ twoSpheres.nodes, ∀ x ∈ p, twoSpheres.IsClassNear (E := E) k δ η x := by
  intro p hp x hx
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact h.1.isClassNear isHolChart_inl nodeSec_holChartInl_target
  · exact h.2.isClassNear isHolChart_inr nodeSec_holChartInr_target

/-- Smooth sections are of class `(k, δ)` in the standard charts, `δ < 2π`. -/
theorem areaPClassStd_of_smooth (hη : NodeSecSmooth η) (hδ : δ < 2 * Real.pi) :
    AreaPClassStd k δ η := by
  constructor
  · refine ⟨0, fun ℓ => ?_⟩
    have h := nodeSec_memH_neck (nodeSec_contDiff_chart hη.1 (-1) (by norm_num)) ℓ k hδ
    convert h using 1
    funext p
    have hp : twoSpheres.polar holChartInl p = (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) :=
      (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInl_symm _)
    rw [sub_zero, hp]
    simp only [Function.comp]
    rw [nodeSa_chi_symm_zero]
  · refine ⟨0, fun ℓ => ?_⟩
    have h := nodeSec_memH_neck (nodeSec_contDiff_chart hη.2 (-1) (by norm_num)) ℓ k hδ
    convert h using 1
    funext p
    have hp : twoSpheres.polar holChartInr p = (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) :=
      (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInr_symm _)
    rw [sub_zero, hp]
    simp only [Function.comp]
    rw [nodeSa_chi_symm_zero]

/-! ## 3. Decay at the nodal points of `twoSpheres` -/

lemma AreaPDecay.const_add {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {y₀ : F} {γ : ℝ}
    (hf : AreaPDecay f y₀ γ) (c : G) : AreaPDecay (fun y => c + f y) y₀ γ := by
  obtain ⟨C, r, hC, hr, h⟩ := hf
  refine ⟨C, r, hC, hr, fun y hy hyr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h y hy hyr
  exact ⟨h1.const_add c, by simpa using h2, by rwa [fderiv_const_add]⟩

lemma AreaPDecayAt.const_add {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {y₀ : F}
    (hf : AreaPDecayAt f y₀) (c : G) : AreaPDecayAt (fun y => c + f y) y₀ :=
  let ⟨γ, h0, h1, hd⟩ := hf; ⟨γ, h0, h1, hd.const_add c⟩

/-- **Decay at `inl e₂`** of a section of class `H^{k,δ}`, `k ≥ 3`, of class `(3, δ)` in the
chart `σ₋₁`, `0 < δ ≤ 2π`, in the chart of `twoSpheres` at `inl e₂`. -/
theorem areaP_decayAt_inl (hk : 3 ≤ k) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hcl : AreaPClassIn holChartInl 3 δ η (Sum.inl (pt 2))) :
    AreaPDecayAt (η ∘ twoSpheres.areaPt (Sum.inl (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2))) := by
  obtain ⟨s₀, hs⟩ := hcl
  have hC1 : ∀ y, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun y => η (Sum.inl y)) y :=
    fun y hy => contMDiffAt_inl_iff.1 (twoSpheres.contMDiffAt_of_isHlocNear twoSpheres_target hk
      hη.1 (hη.2.2 _ (sobInv_inl_not_nodal hy)))
  have h := areaP_decay_sphere (g := fun y => η (Sum.inl y)) (hη.1.comp continuous_inl) hC1
    (s₀ := s₀) hδ hδ' fun ℓ => by
      convert hs ℓ using 1
      funext p
      have hp : twoSpheres.polar holChartInl p = (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) :=
        (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInl_symm _)
      simp only [areaPPolar, Function.comp]
      rw [hp, nodeSa_chi_symm_zero]
  have e1 : η ∘ twoSpheres.areaPt (Sum.inl (pt 2)) =
      (fun y => η (Sum.inl y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact congrArg η (congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) (pt 2)) y)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inl_apply
  rw [e1, hpt]
  exact h

/-- **Decay at `inr e₂`**, as `areaP_decayAt_inl`. -/
theorem areaP_decayAt_inr (hk : 3 ≤ k) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hcl : AreaPClassIn holChartInr 3 δ η (Sum.inr (pt 2))) :
    AreaPDecayAt (η ∘ twoSpheres.areaPt (Sum.inr (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2))) := by
  obtain ⟨s₀, hs⟩ := hcl
  have hC1 : ∀ y, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (fun y => η (Sum.inr y)) y :=
    fun y hy => contMDiffAt_inr_iff.1 (twoSpheres.contMDiffAt_of_isHlocNear twoSpheres_target hk
      hη.1 (hη.2.2 _ (sobInv_inr_not_nodal hy)))
  have h := areaP_decay_sphere (g := fun y => η (Sum.inr y)) (hη.1.comp continuous_inr) hC1
    (s₀ := s₀) hδ hδ' fun ℓ => by
      convert hs ℓ using 1
      funext p
      have hp : twoSpheres.polar holChartInr p = (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) :=
        (twoSpheres.polar_eq _ p).trans (nodeSec_holChartInr_symm _)
      simp only [areaPPolar, Function.comp]
      rw [hp, nodeSa_chi_symm_zero]
  have e1 : η ∘ twoSpheres.areaPt (Sum.inr (pt 2)) =
      (fun y => η (Sum.inr y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact congrArg η (congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (pt 2)) y)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inr_apply
  rw [e1, hpt]
  exact h

/-! ## 4. The glued map over `a = 0` -/

open Classical in
/-- The two nodal points of `twoSpheres`. -/
def areaPNodes : Finset twoSpheres.S :=
  @insert twoSpheres.S (Finset twoSpheres.S) _ nodeU_x {nodeU_y}

lemma mem_areaPNodes {x : twoSpheres.S} :
    x ∈ areaPNodes ↔ x = Sum.inl (pt 2) ∨ x = Sum.inr (pt 2) := by
  classical
  unfold areaPNodes
  rw [Finset.mem_insert, Finset.mem_singleton]

/-- **The glued map over `a = 0` is of the class of Stokes with punctures**: continuous, `C¹`
off the two nodal points and of power decay at them, for `η` of class `H^{k,δ}`, `k ≥ 3`, and of
class `(3, δ)` in the standard charts at the nodal points, `0 < δ ≤ 2π`. -/
theorem areaP_adm_glued0 (hk : 3 ≤ k) (q : E) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hcl : AreaPClassStd 3 δ η) :
    twoSpheres.AreaPAdm areaPNodes (nodeU_glued0 (Equiv.refl E) q η) := by
  have e : nodeU_glued0 (Equiv.refl E) q η = fun z => q + η z := rfl
  obtain ⟨hc, -, hH⟩ := sobInv_regular_zero hη q
  refine ⟨hc, fun x hx => ?_, fun p hp => ?_⟩
  · have hx' : ∀ p ∈ twoSpheres.nodes, x ∉ p := by
      intro p hp hxp
      obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
      exact hx (mem_areaPNodes.2 (Sym2.mem_iff.1 hxp))
    exact twoSpheres.contMDiffAt_of_isHlocNear twoSpheres_target hk hc (hH x hx')
  · rw [e]
    rcases mem_areaPNodes.1 hp with rfl | rfl
    · exact (areaP_decayAt_inl hk hη hδ hδ' hcl.1).const_add q
    · exact (areaP_decayAt_inr hk hη hδ hδ' hcl.2).const_add q

variable (om : SymplecticForm E E) (k)

/-- **The area of the glued map over `a = 0` vanishes on every component**, for every symplectic
form `ω` on `E`, `η` of class `H^{k,δ}` (`k ≥ 3`) and of class `(3, δ)` in the standard charts at
the nodal points, `0 < δ ≤ 2π`; `η` is not assumed `C¹` at the nodal points. -/
theorem areaP_glued0_area (hk : 3 ≤ k) (q : E) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hcl : AreaPClassStd 3 δ η) (x : twoSpheres.S) :
    twoSpheres.area om (nodeU_glued0 (Equiv.refl E) q η) x = 0 :=
  twoSpheres.area_eq_zero_of_punct om (areaP_adm_glued0 hk q hη hδ hδ' hcl) x

/-- **The glued map over `a = 0`** for a section of class `H^{k,δ}`, of class `(3, δ)` in the
standard charts at the nodal points and matching at the node, as a stable map on `twoSpheres`
into `(E, ω)`, `ω` any symplectic form. -/
def areaPGlued0 (hk : 3 ≤ k) (q : E) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hcl : AreaPClassStd 3 δ η) (hm : η nodeU_x = η nodeU_y) :
    StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeU_glued0 (Equiv.refl E) q η
  continuous := (sobInv_regular_zero hη q).1
  nodal := (sobInv_regular_zero hη q).2.1
  regular := (sobInv_regular_zero hη q).2.2
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    rw [nodeSec_glued0_eq]
    have hm' : η (Sum.inl (pt 2)) = η (Sum.inr (pt 2)) := hm
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hm']
    · simp [hm']
  area_nonneg z := (areaP_glued0_area k om hk q hη hδ hδ' hcl z).symm.le
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued maps of the sections of class `H^{k,δ₀}` are stable maps** (Memoir Definitions
1.4, 3.9, at the nodal constant map `u ≡ q`, target `(E, ω)` with `ω` any symplectic form): for a
cut-off `β`, `k ≥ 3`, `0 < δ₀ ≤ 2π` and every `(a, η)` in the splicing core `K` with `η` of class
`H^{k,δ₀}` and, when `a = 0`, of class `(3, δ₀)` in the standard charts at the nodal points
(not assumed `C¹` there), there is a stable map of class `(k, δ₀)` representing `α_{(a,η)}`; its
area vanishes on every component. -/
theorem areaP_glued_stableMap_node_sob {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : E)
    {a : ℂ} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hcl : a = 0 → AreaPClassStd 3 δ η) :
    ∃ α : StableMap om 4 k δ, nodeSa_IsFam (Equiv.refl E) q β α a hK.1 η ∧
      ∀ x, α.dom.area om α.u x = 0 := by
  have hm : η nodeU_x = η nodeU_y := hK.2.1.2.2.2.2
  by_cases h0 : a = 0
  · refine ⟨areaPGlued0 k om hk q hη hδ hδ' (hcl h0) hm, ?_,
      areaP_glued0_area k om hk q hη hδ hδ' (hcl h0)⟩
    unfold nodeSa_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨areaHGluedSa k om hβ hk a h0 hK.1 q hη, ?_,
      (nodeSa_surf a h0 hK.1).area_eq_zero_of_C1 om (areaH_contMDiff_u hβ hk h0 hK.1 q hη)⟩
    unfold nodeSa_IsFam
    rw [dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0 hK.1 q η z⟩

end GWMemoir
