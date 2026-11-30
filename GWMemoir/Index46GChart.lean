import GWMemoir.Index46GObstruct
import GWMemoir.Index46FBridge

/-!
# Fillings at a zero over a finite-dimensional base

The book (*Polyfold and Fredholm Theory*, Springer 2021), Definition 3.1.4 and Proposition 3.1.5:
for a filling `g` of the principal part of a section at a zero `x₀`, in a chart centred at `x₀`,
`Dg(0)` is Fredholm exactly when its restriction `T₀O → K₀` is.  Over a finite-dimensional base
`T₀O` is finite-dimensional, so a Fredholm `Dg(0)` forces `K₀`, and with it the fibre `P⁻¹(x₀)`,
to be finite-dimensional.  No sc⁺-section is used.

## What is formalized (namespace `GWMemoir`)

* **`index46G_finiteDimensional_fiber_of_filling`**: a zero `x₀` at a smooth point, a centred
  chart and a filling with `Dg(0)` Fredholm, over a finite-dimensional base (`Index46GFinBase`),
  give a finite-dimensional fibre `P⁻¹(x₀)`.
* `index46G_finiteDimensional_fiber_of_fillerIndex`: the same from `Index46FFillerIndex`.
* **`index46G_not_chartProps`**: at a zero with infinite-dimensional fibre over a
  finite-dimensional base, `ChartProps f x₀` (Propositions 4.7, 4.23, 4.25 in a centred chart)
  does not hold.
-/

set_option linter.unusedSectionVars false

open Set Function Topology Filter

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

universe u v

section Fill

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **A Fredholm filling at a zero over a finite-dimensional base has a finite-dimensional
fibre** (Proposition 3.1.5 of the book: the restriction `T₀O → K₀` of `Dg(0)` is Fredholm). -/
theorem index46G_finiteDimensional_fiber_of_filling (hB : Index46GFinBase PX)
    (hfs : IsSection P f) {x₀ : X} (hx₀ : x₀ ∈ PX.smoothSet) (hz : IsZeroAt P f x₀)
    {c : StrongBundleChart PX P} (hc : B.IsChart c) (hxV : x₀ ∈ c.φ.source)
    (hφ0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U) {g : c.φ.model.E 0 → c.F 0}
    (hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g)
    (hg : IsScSmooth c.U g) (hF : (scDeriv c.U g 0).IsFredholm) :
    FiniteDimensional ℝ (P ⁻¹' {x₀}) := by
  have hU := c.relOpen
  have hR := c.isRetraction
  obtain ⟨h0O, hfb0, hfK⟩ := c.zero_data hfs hxV hφ0 hz
  have hfillG := hfill.isFillingGerm
  have hg00 : c.principal f 0 = g 0 := hfillG.eq_on.self_of_nhds h0O
  have hg0 : g 0 = 0 := by rw [← hg00]; exact hfb0
  set G₁ := ScNbhdGerm.ofSet hU.relOpen h0 with hG₁
  have hDg : IsSc1GermWith G₁ g (scDeriv c.U g) := hg.isSc1.isSc1GermWith_ofSet hU.relOpen h0
  have hG : G₁.U 0 ⊆ c.U := fun y hy => by
    rw [hG₁, ScNbhdGerm.ofSet_U, ScBanach.mem_lvlSet] at hy
    exact hy
  obtain ⟨h1, -, hFiff, -⟩ := hfillG.proposition_3_1_5 hU hR h0 hg0 h0O hfK hG hDg
  have hF₀ := hFiff.2 hF
  let p : ChartPoint B x₀ :=
    { c := c
      isChart := hc
      mem_source := hxV
      z := 0
      toBase_z := by rw [map_zero, hφ0] }
  have hT : FiniteDimensional ℝ p.T := index46G_finiteDimensional_T hB hx₀ p
  set F₀ := fillerRestrict (scDeriv c.U (r c.R) 0) (ρCLM hR h0) (scDeriv c.U g 0) h1
  have hc1 : FiniteDimensional ℝ (_ ⧸ F₀.range) := hF₀.finite_coker
  have hc2 : FiniteDimensional ℝ F₀.range := LinearMap.finiteDimensional_range _
  have hK0 : FiniteDimensional ℝ (rangeS (ρCLM hR h0)) :=
    Module.Finite.of_submodule_quotient F₀.range
  have hρ : ∀ (u v : c.φ.model.E 0) (hu : u ∈ c.U) (hv : v ∈ c.U), u = v →
      rangeS (ρCLM hR hu) = rangeS (ρCLM hR hv) := by
    rintro u _ hu hv rfl; rfl
  have hK : FiniteDimensional ℝ p.K := by
    change FiniteDimensional ℝ (rangeS (ρCLM hR p.mem_U))
    rw [hρ _ _ p.mem_U h0 (map_zero _)]
    exact hK0
  exact index46G_finiteDimensional_fiber_of_K p

/-- The same from the data of `Index46FFillerIndex`. -/
theorem index46G_finiteDimensional_fiber_of_fillerIndex (hB : Index46GFinBase PX)
    (hfs : IsSection P f) {x₀ : X} (hx₀ : x₀ ∈ PX.smoothSet) (hz : IsZeroAt P f x₀) {i : ℤ}
    (h : Index46FFillerIndex B f x₀ i) : FiniteDimensional ℝ (P ⁻¹' {x₀}) := by
  obtain ⟨c, hc, hxV, hφ0, h0, g, hfill, hg, hF, -⟩ := h
  exact index46G_finiteDimensional_fiber_of_filling hB hfs hx₀ hz hc hxV hφ0 h0 hfill hg hF

end Fill

section ChartProps

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **`ChartProps` at a zero with infinite-dimensional fibre over a finite-dimensional base does
not hold**: Proposition 4.23 (1) asks `Dg(0)` Fredholm, and the restriction of `Dg(0)` maps the
finite-dimensional `T₀O` onto a subspace of finite codimension of `K₀ ≅ P⁻¹(x₀)`. -/
theorem index46G_not_chartProps (hB : Index46GFinBase PX) (hfs : IsSection P f) {x₀ : X}
    (hx₀ : x₀ ∈ PX.smoothSet) (hz : IsZeroAt P f x₀)
    (hinf : ¬ FiniteDimensional ℝ (P ⁻¹' {x₀})) : ¬ ChartProps (B := B) f x₀ := by
  intro h
  obtain ⟨i, hi⟩ := index46F_fillerIndex_of_chartProps h
  exact hinf (index46G_finiteDimensional_fiber_of_fillerIndex hB hfs hx₀ hz hi)

end ChartProps

end GWMemoir
