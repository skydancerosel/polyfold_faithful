import Polyfold.Chapter6.LinSet
import Polyfold.Chapter6.CornerCoordinates
import Polyfold.Chapter6.SectionOrientation
import Polyfold.Chapter8.SigmaPolyfold

/-!
# A finite-dimensional base forces finite-dimensional fibres of an sc-Fredholm section

The book (*Polyfold and Fredholm Theory*, Springer 2021), Definition 6.2.1 (`Lin(f, x)`) and
Proposition 3.1.5: the linearizations of an sc-Fredholm section at a smooth point are Fredholm
operators `T_xX → Y_x`.  When the tangent spaces of the base are finite-dimensional, the
cokernel of such an operator is finite-dimensional only if `Y_x` is.

## What is formalized (namespace `GWMemoir`)

* `Index46GFinBase PX`: every point of the M-polyfold `PX` lies in the domain of a chart whose
  model space is finite-dimensional (a finite-dimensional manifold, `manifoldMPolyfold`, and the
  disjoint unions of such, `index46GFinBase_sigma`).
* `index46G_finiteDimensional_T`: then `T_zO` is finite-dimensional at every chart point of
  every strong bundle over `PX` (the chart change of
  `MPolyfold.finiteDimensional_tangentSpace_chart_change`).
* `index46G_finiteDimensional_K`, `index46G_finiteDimensional_fiber`: for an sc-Fredholm section
  with sc⁺-sections through the points, `K_z = ρ(z)F` and the fibre `P⁻¹(x)` are then
  finite-dimensional at every smooth point (a member of `Lin(f, x)` is Fredholm, and the fibre
  map of a strong bundle chart is injective and linear into `K_z`).
* `index46G_not_isScFredholmSection`: a strong bundle over such a base with one smooth point of
  infinite-dimensional fibre carries no sc-Fredholm section, when sc⁺-sections through the points
  exist.
-/

set_option linter.unusedSectionVars false

open Set Function Module ContinuousLinearMap

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongRetr

universe u v

/-! ## Finite-dimensional bases -/

section Base

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **A finite-dimensional base**: every point is in the domain of a chart of `PX` whose model
space (level `0`) is finite-dimensional. -/
def Index46GFinBase (PX : MPolyfold X) : Prop :=
  ∀ x : X, ∃ φ : MChart X, PX.IsChart φ ∧ x ∈ φ.source ∧ FiniteDimensional ℝ (φ.model.E 0)

/-- **The disjoint union of finite-dimensional bases is one** (the charts `sigmaChart`). -/
theorem index46GFinBase_sigma {ι : Type*} {Xi : ι → Type u} [∀ i, TopologicalSpace (Xi i)]
    [∀ i, T2Space (Xi i)] [∀ i, ParacompactSpace (Xi i)] {P : ∀ i, MPolyfold (Xi i)}
    (h : ∀ i, Index46GFinBase (P i)) : Index46GFinBase (MPolyfold.sigma P) := by
  rintro ⟨i, x⟩
  obtain ⟨φ, hφ, hx, hfin⟩ := h i x
  exact ⟨MPolyfold.sigmaChart i φ, hφ.sigmaChart, ⟨x, hx, rfl⟩, hfin⟩

end Base

/-! ## Chart points over a finite-dimensional base -/

section Chart

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- `T_zO` of a chart point is the span of the tangent space of the retract `O` of its chart. -/
theorem index46G_T_eq {x : X} (p : ChartPoint B x) :
    (p.T : Set (p.c.φ.model.E 0)) =
      Submodule.span ℝ (tangentSpace p.c.φ.model.E p.c.φ.model.C
        (p.c.φ '' (p.c.φ.source ∩ univ)) p.z) := by
  set R₀ := p.c.isRetraction.baseRetraction p.c.relOpen
  have hO : p.c.φ '' (p.c.φ.source ∩ univ) = R₀.retract := by
    rw [inter_univ, p.c.φ.image_source, ← p.c.base_retract]
  have hz : p.z ∈ p.c.φ.model.E.lvlSet R₀.retract 1 := by
    rw [ScBanach.mem_lvlSet, p.c.base_retract, p.toBase_z]
    exact p.c.φ.mapsTo_model x p.mem_source
  rw [hO, tangentSpace_eq_range R₀ hz]
  let L : p.c.φ.model.E 0 →ₗ[ℝ] p.c.φ.model.E 0 := (scDeriv R₀.U R₀ p.z).toLinearMap
  change (LinearMap.range L : Set (p.c.φ.model.E 0)) = Submodule.span ℝ (Set.range L)
  rw [← LinearMap.coe_range, Submodule.span_eq]

/-- **`T_zO` is finite-dimensional over a finite-dimensional base** (at a smooth point). -/
theorem index46G_finiteDimensional_T (hB : Index46GFinBase PX) {x : X} (hx : x ∈ PX.smoothSet)
    (p : ChartPoint B x) : FiniteDimensional ℝ p.T := by
  obtain ⟨φ, hφ, hxφ, hfin⟩ := hB x
  have hx1 : x ∈ PX.levelSet 1 := mem_iInter.1 hx 1
  have hz₀ : φ.model.E.toBase 1 (MPolyfold.levelLift φ 1 x) = φ x := PX.toBase_levelLift hφ hxφ hx1
  have hQ : IsScRetract φ.model.E φ.model.C (φ '' (φ.source ∩ univ)) := by
    rw [inter_univ, φ.image_source]; exact φ.model.isScRetract
  have hQ' : IsScRetract p.c.φ.model.E p.c.φ.model.C (p.c.φ '' (p.c.φ.source ∩ univ)) := by
    rw [inter_univ, p.c.φ.image_source]; exact p.c.φ.model.isScRetract
  have : FiniteDimensional ℝ (Submodule.span ℝ
      (tangentSpace φ.model.E φ.model.C (φ '' (φ.source ∩ univ)) (MPolyfold.levelLift φ 1 x))) :=
    FiniteDimensional.finiteDimensional_submodule _
  have h := PX.finiteDimensional_tangentSpace_chart_change hφ p.c.isChart φ.isOpen_source
    p.c.φ.isOpen_source subset_rfl subset_rfl hQ hQ' (mem_univ x) hxφ p.mem_source hx hz₀
    p.toBase_z
  have e : p.T = Submodule.span ℝ (tangentSpace p.c.φ.model.E p.c.φ.model.C
      (p.c.φ '' (p.c.φ.source ∩ univ)) p.z) := SetLike.coe_injective (index46G_T_eq p)
  rw [e]
  exact h

/-- **A Fredholm operator on a finite-dimensional space has a finite-dimensional target.** -/
theorem index46G_finiteDimensional_of_isFredholm {M N : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ M]
    {L : M →L[ℝ] N} (h : L.IsFredholm) : FiniteDimensional ℝ N := by
  have h1 : FiniteDimensional ℝ (N ⧸ L.range) := h.finite_coker
  have h2 : FiniteDimensional ℝ L.range := LinearMap.finiteDimensional_range _
  exact Module.Finite.of_submodule_quotient L.range

/-- **`K_z` is finite-dimensional when `T_zO` is**, for an sc-Fredholm section with
sc⁺-sections through the points: a member of `Lin(f, x)` is a Fredholm operator `T_zO → K_z`. -/
theorem index46G_finiteDimensional_K (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {x : X} (hx : x ∈ PX.smoothSet) (p : ChartPoint B x)
    [FiniteDimensional ℝ p.T] : FiniteDimensional ℝ p.K := by
  obtain ⟨L, hL⟩ := p.linSet_nonempty hf hx hsec
  exact index46G_finiteDimensional_of_isFredholm (p.isFredholm_isIndexAt_of_mem_linSet hf hL).1

/-- The fibre map of the chart of a chart point, `P⁻¹(x) → K_z`, as a linear map. -/
def index46GFiberMap {x : X} (p : ChartPoint B x) : (P ⁻¹' {x}) →ₗ[ℝ] p.K where
  toFun v := ⟨(p.c v).2, by
    have hsrc : (v : Y) ∈ p.c.toPartialEquiv.source := by
      rw [p.c.source_eq, mem_preimage, show P v = x from v.2]; exact p.mem_source
    have hK : p.c v ∈ p.c.R '' (p.c.U ×ˢ univ) := by
      rw [← p.c.target_eq]; exact p.c.toPartialEquiv.map_source hsrc
    have h1 : (p.c v).1 = p.c.φ.model.E.toBase 1 p.z := by
      rw [p.toBase_z, p.c.covers _ hsrc, show P v = x from v.2]
    have hK' : (p.c.φ.model.E.toBase 1 p.z, (p.c v).2) ∈ p.c.R '' (p.c.U ×ˢ univ) := by
      rw [← h1]; exact hK
    exact ⟨(p.c v).2, ρ_eq_self_of_mem_K p.c.isRetraction p.mem_U hK'⟩⟩
  map_add' a b := Subtype.ext ((p.c.fiber_linear x p.mem_source).map_add a b)
  map_smul' t a := Subtype.ext ((p.c.fiber_linear x p.mem_source).map_smul t a)

theorem index46GFiberMap_injective {x : X} (p : ChartPoint B x) :
    Injective (index46GFiberMap p) := by
  intro v w hvw
  have h2 : (p.c v).2 = (p.c w).2 := congrArg Subtype.val hvw
  have hsrc : ∀ u : P ⁻¹' {x}, (u : Y) ∈ p.c.toPartialEquiv.source := fun u => by
    rw [p.c.source_eq, mem_preimage, show P u = x from u.2]; exact p.mem_source
  have h1 : (p.c v).1 = (p.c w).1 := by
    rw [p.c.covers _ (hsrc v), p.c.covers _ (hsrc w), show P v = x from v.2,
      show P w = x from w.2]
  exact Subtype.ext (p.c.toPartialEquiv.injOn (hsrc v) (hsrc w) (Prod.ext h1 h2))

/-- **The fibre is finite-dimensional when `K_z` is.** -/
theorem index46G_finiteDimensional_fiber_of_K {x : X} (p : ChartPoint B x)
    [FiniteDimensional ℝ p.K] : FiniteDimensional ℝ (P ⁻¹' {x}) :=
  Module.Finite.of_injective (index46GFiberMap p) (index46GFiberMap_injective p)

/-- A chart point at every smooth point (a chart of the atlas and the level-`1` lift). -/
theorem index46G_nonempty_chartPoint {x : X} (hx : x ∈ PX.smoothSet) :
    Nonempty (ChartPoint B x) := by
  have hxs := mem_orChart (B := B) x
  obtain ⟨z, hz⟩ := (PX.mem_levelSet_iff (orChart B x).isChart hxs).1 (mem_iInter.1 hx 1)
  exact ⟨⟨orChart B x, isChart_orChart x, hxs, z, hz⟩⟩

/-- **Over a finite-dimensional base, an sc-Fredholm section has finite-dimensional fibres at
the smooth points** (given sc⁺-sections through the points). -/
theorem index46G_finiteDimensional_fiber (hB : Index46GFinBase PX)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) {x : X}
    (hx : x ∈ PX.smoothSet) : FiniteDimensional ℝ (P ⁻¹' {x}) := by
  obtain ⟨p⟩ := index46G_nonempty_chartPoint (B := B) hx
  have := index46G_finiteDimensional_T hB hx p
  have := index46G_finiteDimensional_K hf hsec hx p
  exact index46G_finiteDimensional_fiber_of_K p

/-- **No sc-Fredholm section over a finite-dimensional base with an infinite-dimensional fibre**
at a smooth point (given sc⁺-sections through the points). -/
theorem index46G_not_isScFredholmSection (hB : Index46GFinBase PX)
    (hsec : B.HasScPlusSectionsThrough) {x : X} (hx : x ∈ PX.smoothSet)
    (hinf : ¬ FiniteDimensional ℝ (P ⁻¹' {x})) : ¬ B.IsScFredholmSection f :=
  fun hf => hinf (index46G_finiteDimensional_fiber hB hf hsec hx)

end Chart

end GWMemoir
