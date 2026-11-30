import GWMemoir.Index46Reduce
import Polyfold.Chapter3.GlobalIFTIndexG
import Polyfold.Chapter3.GermFillerLinearization
import Polyfold.Chapter3.FredholmSectionsG
import Polyfold.Chapter12.ScPlusSectionFunctor

/-!
# The index at a smooth point from a filling in a centred chart

HWZ, *Polyfold and Fredholm Theory* (2021), Definition 3.1.4, Proposition 3.1.5, Lemma 3.1.20 and
Definition 6.2.1, applied to the charts of `GWMemoir.ChartProps` (memoir §4.2, pp. 104–118).

## The statement

Let `f` be an sc-Fredholm section of a strong bundle with sc⁺-sections through every point, `x₀`
a smooth point, and `c` a strong bundle chart centred at `x₀` (`φ(x₀) = 0`) with a filling `g` of
the principal part `f̂` (Definition 3.1.4), `g` sc-smooth on `U`.  If `Dg(0)` is Fredholm, then
`f` has index `ind Dg(0)` at `x₀` in the sense of Definition 6.2.1 (**`index46F_isIndexAt`**).
`g(0)` need not vanish.

## The argument

* An sc⁺-section `S` through `−f(x₀)` gives the zero `(f + S)(x₀) = 0`.
* `g' = g + Ŝ ∘ r ∘ r` fills `f̂ + Ŝ`, the principal part of `f + S` (Lemma 3.1.20 in the germ
  reading, `IsFillingGerm.add_section`), and `g'(0) = 0`.
* Proposition 3.1.5 (`IsFillingGerm.proposition_3_1_5`): `Tg'(0) = Dg'(0)|_{T₀O} : T₀O → K₀` is
  Fredholm of index `ind Dg'(0)`, and `Tg'(0) = Lin(f + S)(0)` (`fillerRestrict_eq_linAt`), a
  member of `Lin(f, x₀)`.  So `GWMemoir.Index46ChartModel` holds at `x₀` with `D = Tg'(0)`.
* `Dg'(0) = Dg(0) + ι ∘ D(Ŝ₁ ∘ r ∘ r)(0)` with `ι : F¹ → F` compact
  (`scDeriv_add_toBase_one_apply`), so `ind Dg'(0) = ind Dg(0)`.

## Main results

* **`index46F_isIndexAt`**: the index at `x₀` is `ind Dg(0)`;
* `Index46FFillerIndex B f x₀ i`: there are a centred chart at `x₀` and a filling `g`, sc-smooth
  on `U`, with `Dg(0)` Fredholm of index `i`; **`index46F_isIndexAt_iff`**: for any such data,
  `B.IsIndexAt f x₀ j ↔ j = i`;
* **`index46F_fillerIndex_of_chartProps`**: `ChartProps f x₀` (Propositions 4.7, 4.23, 4.25 in a
  centred chart, the data of `GWMemoir.CRProps`) gives such data, with `Dg(0)` sc-Fredholm.
-/

open Set Function Topology Filter

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

universe u v

section Bridge

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **The index at a smooth point from a filling in a centred chart** (Definitions 3.1.4 and
6.2.1, Proposition 3.1.5 and Lemma 3.1.20 of the book): for `f` sc-Fredholm with sc⁺-sections
through every point, a chart `c` centred at the smooth point `x₀` and a filling `g` of `f̂`,
sc-smooth on `U`, with `Dg(0)` Fredholm, `f` has index `ind Dg(0)` at `x₀`. -/
theorem index46F_isIndexAt (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {x₀ : X} (hx₀ : x₀ ∈ PX.smoothSet) {c : StrongBundleChart PX P} (hc : B.IsChart c)
    (hxV : x₀ ∈ c.φ.source) (hφ0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    {g : c.φ.model.E 0 → c.F 0}
    (hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g)
    (hg : IsScSmooth c.U g) (hF : (scDeriv c.U g 0).IsFredholm) :
    B.IsIndexAt f x₀ (fredholmIndex (scDeriv c.U g 0)) := by
  classical
  have hU := c.relOpen
  have hR := c.isRetraction
  have hfs : IsSection P f := hf.isScSmooth.1
  -- an sc⁺-section `S` through `−f(x₀)`
  have he : f x₀ ∈ B.toMPolyfold0.smoothSet :=
    mem_iInter.2 fun m => hf.isScSmooth.2.mapsTo_levelSet m (mem_iInter.1 hx₀ m)
  obtain ⟨s₀, hs₀, hs₀x⟩ := hsec x₀ hx₀ (f x₀) he (hfs x₀)
  set S := sectionSmul P (fun _ => (-1 : ℝ)) s₀ with hSdef
  have hS : B.IsScPlusSection S := hs₀.smul_left (isScSmoothMap_real_const (-1))
  have hz : IsZeroAt P (sectionAdd P f S) x₀ := by
    unfold IsZeroAt
    rw [sectionAdd_apply hfs hS.1]
    have h1 : (⟨S x₀, hS.1 x₀⟩ : P ⁻¹' {x₀}) = (-1 : ℝ) • ⟨s₀ x₀, hs₀.1 x₀⟩ :=
      Subtype.ext (sectionSmul_apply (f := fun _ => (-1 : ℝ)) hs₀.1 x₀)
    have h2 : (⟨s₀ x₀, hs₀.1 x₀⟩ : P ⁻¹' {x₀}) = ⟨f x₀, hfs x₀⟩ := Subtype.ext hs₀x
    rw [h1, h2, neg_one_smul, add_neg_cancel]
    rfl
  have hf's : B.IsScSmoothSection (sectionAdd P f S) := hf.isScSmooth.sectionAdd hS
  obtain ⟨h0O, hfb0, hfK⟩ := c.zero_data hf's.1 hxV hφ0 hz
  have hrU : MapsTo (r c.R) c.U c.U := fun u hu => r_mem hR hu
  have hr : IsScSmooth c.U (r c.R) := (hR.baseRetraction hU).isScSmooth
  -- `Ŝ ∘ r` and its lift to `F¹`
  have hSs : B.IsScSmoothSection S := hS.isScSmoothSection'
  have hsS : IsScSmooth c.U (c.principal S ∘ r c.R) :=
    (((hSs.isScSmoothRetractMap hc).comp_isScSmooth (hR.baseRetraction hU)
      c.base_retract).snd hU.isScDomain).congr hU.isScDomain fun _ _ => rfl
  have hlift : IsScSmooth (F := c.F.shift) c.U (c.principalLift S ∘ r c.R) :=
    (((hS.isScSmoothRetractMap_one hc).comp_isScSmooth (hR.baseRetraction hU)
      c.base_retract).snd hU.isScDomain).congr hU.isScDomain fun _ _ => rfl
  have hsK : ∀ x ∈ r c.R '' c.U, (x, (c.principal S ∘ r c.R) x) ∈ c.R '' (c.U ×ˢ univ) := by
    intro x hx
    have hxO : x ∈ c.φ.model.O := by rw [← c.r_image]; exact hx
    rw [Function.comp_apply, r_eq_self hR hx]
    exact hS.mem_K hc hxO
  -- the filling `g' = g + Ŝ ∘ r ∘ r` of the principal part of `f + S`
  have hfillG := hfill.isFillingGerm
  have hfill1 := hfillG.add_section hU hR h0 hsS hsK
  set g' : c.φ.model.E 0 → c.F 0 := fun y => g y + (c.principal S ∘ r c.R) (r c.R y)
    with hg'def
  have hfill2 : IsFillingGerm hU hR h0 (c.principal (sectionAdd P f S)) g' := by
    refine hfill1.congr hU hR h0 (fun x hx => ?_) fun _ _ => rfl
    have hxO : x ∈ c.φ.model.O := by rw [← c.r_image]; exact hx
    rw [c.principal_sectionAdd hfs hS.1 hxO, Function.comp_apply, r_eq_self hR hx]
  have hr0 : r c.R 0 = 0 := r_eq_self hR h0O
  have h0O' : (0 : c.φ.model.E 0) ∈ c.φ.model.O := by rw [← c.r_image]; exact h0O
  have hg00 : c.principal f 0 = g 0 := hfillG.eq_on.self_of_nhds h0O
  have hg'0 : g' 0 = 0 := by
    simp only [hg'def, Function.comp_apply, hr0]
    rw [← hg00, ← c.principal_sectionAdd hfs hS.1 h0O']
    exact hfb0
  have hsr : IsScSmooth c.U ((c.principal S ∘ r c.R) ∘ r c.R) :=
    IsScSmooth.comp hU.isScDomain hU.isScDomain hsS hr hrU
  have hg's : IsScSmooth c.U g' := hg.add hU.isScDomain hsr
  set G₁ := ScNbhdGerm.ofSet hU.relOpen h0 with hG₁
  have hDg' : IsSc1GermWith G₁ g' (scDeriv c.U g') := hg's.isSc1.isSc1GermWith_ofSet hU.relOpen h0
  have hG : G₁.U 0 ⊆ c.U := fun y hy => by
    rw [hG₁, ScNbhdGerm.ofSet_U, ScBanach.mem_lvlSet] at hy
    exact hy
  -- Proposition 3.1.5
  obtain ⟨h1, -, hFiff, hind⟩ := hfill2.proposition_3_1_5 hU hR h0 hg'0 h0O hfK hG hDg'
  set F₀ := fillerRestrict (scDeriv c.U (r c.R) 0) (ρCLM hR h0) (scDeriv c.U g' 0) h1
    with hF₀
  -- `Dg'(0) = Dg(0) + ι ∘ D(Ŝ₁ ∘ r ∘ r)(0)`
  set hh : c.φ.model.E 0 → c.F.shift 0 := fun y => (c.principalLift S ∘ r c.R) (r c.R y)
    with hhdef
  have hhs : IsScSmooth (F := c.F.shift) c.U ((c.principalLift S ∘ r c.R) ∘ r c.R) :=
    IsScSmooth.comp hU.isScDomain hU.isScDomain hlift hr hrU
  have hz1 : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet c.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hsum : ∀ v, scDeriv c.U g' 0 v =
      scDeriv c.U g 0 v + c.F.toBase 1 (scDeriv (F := c.F.shift) c.U hh 0 v) :=
    scDeriv_add_toBase_one_apply hU hg.isSc1 hg's.isSc1 hhs.isSc1 (fun u hu => by
      simp only [hg'def, Function.comp_apply]
      rw [hS.toBase_principalLift hc (c.r_mem_O (hrU hu))]) hz1
  set K := (c.F.toBase 1).comp (scDeriv (F := c.F.shift) c.U hh 0) with hKdef
  have hKc : IsCompactOperator K := (c.F.incl_isCompactOperator 0).comp_clm _
  have heq : scDeriv c.U g' 0 = scDeriv c.U g 0 + K := ContinuousLinearMap.ext fun v => hsum v
  have hF' : (scDeriv c.U g' 0).IsFredholm := by
    rw [heq]; exact isFredholm_add_isCompactOperator hF hKc
  have hind' : fredholmIndex (scDeriv c.U g' 0) = fredholmIndex (scDeriv c.U g 0) := by
    rw [heq]; exact fredholmIndex_add_isCompactOperator hF hKc
  have hF₀F : F₀.IsFredholm := hFiff.2 hF'
  -- the chart point at `x₀` with `z = 0`, and `Lin(f + S)(0) = Tg'(0)`
  let p : ChartPoint B x₀ :=
    { c := c
      isChart := hc
      mem_source := hxV
      z := 0
      toBase_z := by rw [map_zero, hφ0] }
  have hL : p.stabT hf hS hz ∈ p.linSet f := p.stabT_mem_linSet hf hS hz hx₀
  obtain ⟨e, he⟩ := exists_rangeS_ρCLM_equiv hR h0 p.mem_U (map_zero _).symm
  have hfr : IsSc1 c.U (c.principal (sectionAdd P f S) ∘ r c.R) :=
    hf's.principal_comp_r_isSc1 hc
  have hlin := hfill2.fillerRestrict_eq_linAt hU hR h0O hfr hDg' h1
  have hmodel : Index46ChartModel B f x₀ F₀ := by
    refine ⟨p, p.stabT hf hS hz, hL, LinearEquiv.refl ℝ _, e.symm.toLinearEquiv, fun v => ?_⟩
    apply Subtype.ext
    have h2 := he (e.symm (p.stabT hf hS hz v))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    change ((e.symm (p.stabT hf hS hz v) : ↥(rangeS (ρCLM hR h0))) : c.F 0) = (F₀ v : c.F 0)
    rw [← h2, hlin v]
    rfl
  have := index46_isIndexAt_of_chartModel hf hF₀F hmodel
  rwa [hind, hind'] at this

variable (B f) in
/-- **The index of a filling at a smooth point**: a strong bundle chart `c` centred at `x₀`, a
filling `g` of `f̂` (Definition 3.1.4) sc-smooth on `U`, and `Dg(0)` Fredholm of index `i`. -/
def Index46FFillerIndex (x₀ : X) (i : ℤ) : Prop :=
  ∃ (c : StrongBundleChart PX P) (_ : B.IsChart c) (_ : x₀ ∈ c.φ.source) (_ : c.φ x₀ = 0)
    (h0 : (0 : c.φ.model.E 0) ∈ c.U) (g : c.φ.model.E 0 → c.F 0)
    (_ : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g) (_ : IsScSmooth c.U g),
    (scDeriv c.U g 0).IsFredholm ∧ fredholmIndex (scDeriv c.U g 0) = i

/-- **The index at `x₀` is the index of any filling there**: with `Index46FFillerIndex B f x₀ i`,
`f` has index `j` at `x₀` iff `j = i`. -/
theorem index46F_isIndexAt_iff (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {x₀ : X} (hx₀ : x₀ ∈ PX.smoothSet) {i : ℤ}
    (h : Index46FFillerIndex B f x₀ i) (j : ℤ) : B.IsIndexAt f x₀ j ↔ j = i := by
  obtain ⟨c, hc, hxV, hφ0, h0, g, hfill, hg, hF, rfl⟩ := h
  have hi := index46F_isIndexAt hf hsec hx₀ hc hxV hφ0 h0 hfill hg hF
  exact ⟨fun hj => hj.unique hf hi, fun hj => hj ▸ hi⟩

end Bridge

section ChartProps

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **The chart data of `ChartProps` give a filling index**: the chart and the filling of
`ChartProps f x₀` (Propositions 4.7, 4.23 and 4.25 in a centred chart), with `Dg(0)` sc-Fredholm
by Proposition 4.23 (1). -/
theorem index46F_fillerIndex_of_chartProps {x₀ : X} (h : ChartProps (B := B) f x₀) :
    ∃ i : ℤ, Index46FFillerIndex B f x₀ i := by
  obtain ⟨c, hc, hxV, hφ0, h0, -, g, hfill, A, H, h47, h423, -⟩ := h
  have hz1 : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet c.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hs1 : (0 : c.φ.model.E 1) ∈ c.φ.model.E.smoothLvl 1 := by
    change c.φ.model.E.toBase 1 0 ∈ c.φ.model.E.smooth
    rw [map_zero]; exact c.φ.model.E.smooth.zero_mem
  have hD := (isScFredholm_iff.1 (h423.1.1 0 hz1 hs1)).1
  rw [derivOpAt_zero] at hD
  exact ⟨_, c, hc, hxV, hφ0, h0, g, hfill, h47.1, hD, rfl⟩

/-- **At a point with the data of `ChartProps`, the index exists and is that of the filling.** -/
theorem index46F_isIndexAt_of_chartProps (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {x₀ : X} (hx₀ : x₀ ∈ PX.smoothSet)
    (h : ChartProps (B := B) f x₀) :
    ∃ i : ℤ, Index46FFillerIndex B f x₀ i ∧ B.IsIndexAt f x₀ i := by
  obtain ⟨i, hi⟩ := index46F_fillerIndex_of_chartProps h
  exact ⟨i, hi, (index46F_isIndexAt_iff hf hsec hx₀ hi i).2 rfl⟩

end ChartProps

end GWMemoir
