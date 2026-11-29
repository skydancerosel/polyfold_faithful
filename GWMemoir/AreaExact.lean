import GWMemoir.AreaStokes
import GWMemoir.NodeSecFamily

/-!
# The area of maps into `(E, ω₀)` with `ω₀` constant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1 (Definition 1.4: the
conditions `∫_C u*ω ≥ 0` on every component and `∫_C u*ω > 0` on the unstable ones), for the
target `Q = E` a model space whose symplectic form has constant coefficients (`ω₀ = dx ∧ dy` on
`ℝ²`, `omE2`).  `ω₀ = dλ` is exact, so `∫_C u*ω₀ = 0` on every component `C` of every compact
surface, for every `C²` map `u` (`AreaStokes`).

* `SymplecticForm.IsConstant`: `ω` has the same coefficients at every point; `omE2_isConstant`.
* **`NodalSurface.area_eq_zero_of_isConstant`**: `area om u x = 0` (the memoir's `∫_C u*ω`, as
  `NodalSurface.area` reads it through a partition of unity) for every `C²` map `u : S → E`
  and every point `x`.
* `StableMap.not_isUnstableComponent_of_isConstant`: so a stable map into `(E, ω₀)` with a `C²`
  map has no unstable domain component (the condition `∫_C u*ω > 0` cannot hold).
* The glued maps `⊕_a exp_u(η)` at the nodal constant map, for **every** smooth section `η`
  (not only those with values on a line): `areaGlued0` on `twoSpheres` (`a = 0`, `η` matching at
  the node) and `areaGluedSa` on `S_a` (`a ≠ 0`) are stable maps of class `(k, δ₀)`;
  **`memoir_glued_stableMap_node`**: for `(a, η)` in the core `K` with `η` smooth there is a
  stable map representing `α_{(a,η)}` (`nodeSa_IsFam`), with `area_nonneg` from
  `area_eq_zero_of_isConstant`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ω` has constant coefficients** on the model space `E`. -/
def SymplecticForm.IsConstant (om : SymplecticForm E E) : Prop := ∀ p, om.form p = om.form 0

/-- The standard form `ω₀ = dx ∧ dy` of `ℝ²` has constant coefficients. -/
theorem omE2_isConstant : omE2.IsConstant := fun _ => rfl

namespace NodalSurface

/-- **The area of a `C²` map into `(E, ω₀)`, `ω₀` constant, vanishes on every component**:
`∫_C u*ω₀ = 0` (`ω₀ = dλ`, Stokes on the compact surface). -/
theorem area_eq_zero_of_isConstant {m : ℕ} (X : NodalSurface m) {om : SymplecticForm E E}
    (hom : om.IsConstant) {u : X.S → E} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 u) (x : X.S) :
    X.area om u x = 0 := by
  classical
  haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsClosed C := isClosed_connectedComponent
  set uC : X.S → E := C.indicator u with huCdef
  have huC_C : ∀ y ∈ C, uC =ᶠ[𝓝 y] u := fun y hy => by
    filter_upwards [hCo.mem_nhds hy] with z hz
    simp [huCdef, indicator_of_mem hz]
  have huC_N : ∀ y ∉ C, uC =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz
    simp [huCdef, indicator_of_notMem hz]
  have huC : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 uC := fun y => by
    by_cases hy : y ∈ C
    · exact (hu y).congr_of_eventuallyEq (huC_C y hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (huC_N y hy)
  have hω : ∀ a b, om.form 0 a b = -om.form 0 b a := om.antisymm 0
  have key := surfaceIntegral_pull_eq_zero (X := X) huC hω
  unfold area
  convert key using 2
  funext y
  by_cases hy : y ∈ C
  · rw [indicator_of_mem hy]
    simp only [areaPull, areaMD]
    rw [hom (u y), (huC_C y hy).mfderiv_eq]
  · rw [indicator_of_notMem hy]
    simp only [areaPull, areaMD]
    rw [(huC_N y hy).mfderiv_eq, mfderiv_const]
    ext a b
    change (0 : ℝ) = om.form 0 (0 : E) (0 : E)
    simp

end NodalSurface

/-- **A stable map into `(E, ω₀)`, `ω₀` constant, with a `C²` map has no unstable domain
component**: the area of every component vanishes, so the condition `∫_C u*ω > 0` of
Definition 1.4 on the unstable components can only hold when there are none. -/
theorem StableMap.not_isUnstableComponent_of_isConstant {om : SymplecticForm E E}
    (hom : om.IsConstant) {m k : ℕ} {δ : ℝ} (α : StableMap om m k δ)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 2 α.u) (x : α.dom.S) : ¬ α.dom.IsUnstableComponent x :=
  fun h => by
    have := α.stable x h
    rw [α.dom.area_eq_zero_of_isConstant hom hu] at this
    exact lt_irrefl _ this

/-! ## The glued maps of every smooth section at the nodal constant map -/

section Glued

variable (om : SymplecticForm E E) (hom : om.IsConstant) (k : ℕ) {δ : ℝ}
  (hδ : δ < 2 * Real.pi)

lemma area_two_le_top : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- **The glued map over `a = 0`** for a smooth section `η` matching at the node, as a stable
map on `twoSpheres`: `exp_u(η) = q + η`. -/
def areaGlued0 (q : E) {η : twoSpheres.S → E} (hη : NodeSecSmooth η)
    (hm : η nodeU_x = η nodeU_y) : StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeU_glued0 (Equiv.refl E) q η
  continuous := (nodeSec_regular_zero hη q k hδ).1
  nodal := (nodeSec_regular_zero hη q k hδ).2.1
  regular z _ := (nodeSec_regular_zero hη q k hδ).2.2 z
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    rw [nodeSec_glued0_eq]
    have hm' : η (Sum.inl (pt 2)) = η (Sum.inr (pt 2)) := hm
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hm']
    · simp [hm']
  area_nonneg z := (twoSpheres.area_eq_zero_of_isConstant hom
    ((nodeSec_contMDiff_zero hη q).of_le area_two_le_top) z).symm.le
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued map over `a ≠ 0`** for a smooth section `η`, as a stable map on
`S_a = nodeSa_surf a`: `nodeSec_u a`, with `nodeSec_u a ∘ Ψ_a = ⊕_a exp_u(η)`. -/
def areaGluedSa {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (q : E)
    {η : twoSpheres.S → E} (hη : NodeSecSmooth η) : StableMap om 4 k δ where
  dom := nodeSa_surf a ha0 ha
  u := nodeSec_u β a q η
  continuous := (nodeSec_contMDiff_u hβ ha0 ha q hη).continuous
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular z _ := ((memoir_glued_regular_node hβ q hη k hδ).2 a ha0 ha).2.2.2 z
  matching _ _ hz := absurd hz (Set.notMem_empty _)
  area_nonneg z := ((nodeSa_surf a ha0 ha).area_eq_zero_of_isConstant hom
    ((nodeSec_contMDiff_u hβ ha0 ha q hη).of_le area_two_le_top) z).symm.le
  stable z h := absurd h (nodeSa_not_unstable z)

/-- **The glued map** `⊕_a exp_u(η)` on `S_a`, `|a| < 1/2`, for a smooth section matching at the
node. -/
def areaGlued {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (ha : ‖a‖ < 1 / 2) (q : E)
    {η : twoSpheres.S → E} (hη : NodeSecSmooth η) (hm : η nodeU_x = η nodeU_y) :
    StableMap om 4 k δ :=
  if h : a = 0 then areaGlued0 om hom k hδ q hη hm else areaGluedSa om hom k hδ hβ a h ha q hη

include hom hδ in
/-- **The glued maps of every smooth section are stable maps** (Memoir Definitions 1.4, 3.9, at
the nodal constant map `u ≡ q`, target `(E, ω₀)` with `ω₀` constant): for a cut-off `β`, every
`k`, `δ₀ < 2π` and every `(a, η)` in the splicing core `K` with `η` smooth on each sphere, there
is a stable map of class `(k, δ₀)` representing `α_{(a,η)}`; its area vanishes on every
component of `S_a`. -/
theorem memoir_glued_stableMap_node {β : ℝ → ℝ} (hβ : IsCutoff β) (q : E)
    {a : ℂ} {η : twoSpheres.S → E} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β)
    (hη : NodeSecSmooth η) :
    ∃ α : StableMap om 4 k δ, nodeSa_IsFam (Equiv.refl E) q β α a hK.1 η ∧
      ∀ x, α.dom.area om α.u x = 0 := by
  have hm : η nodeU_x = η nodeU_y := hK.2.1.2.2.2.2
  by_cases h0 : a = 0
  · refine ⟨areaGlued0 om hom k hδ q hη hm, ?_, twoSpheres.area_eq_zero_of_isConstant hom
      ((nodeSec_contMDiff_zero hη q).of_le area_two_le_top)⟩
    unfold nodeSa_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨areaGluedSa om hom k hδ hβ a h0 hK.1 q hη, ?_,
      (nodeSa_surf a h0 hK.1).area_eq_zero_of_isConstant hom
        ((nodeSec_contMDiff_u hβ h0 hK.1 q hη).of_le area_two_le_top)⟩
    unfold nodeSa_IsFam
    rw [dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0 hK.1 q η z⟩

variable {om hom k hδ}

/-- `areaGlued a η` represents `α_{(a,η)}` (Definition 3.9, `nodeSa_IsFam`). -/
theorem areaGlued_isFam {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (ha : ‖a‖ < 1 / 2) (q : E)
    {η : twoSpheres.S → E} (hη : NodeSecSmooth η) (hm : η nodeU_x = η nodeU_y) :
    nodeSa_IsFam (Equiv.refl E) q β (areaGlued om hom k hδ hβ a ha q hη hm) a ha η := by
  unfold nodeSa_IsFam
  split_ifs with h0
  · rw [areaGlued, dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · rw [areaGlued, dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0 ha q η z⟩

end Glued

end GWMemoir
