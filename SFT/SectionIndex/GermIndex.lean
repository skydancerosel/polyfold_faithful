import SFT.Filler.SectionGaugeBundle
import Polyfold.Chapter5.FredholmPullbackIso
import Polyfold.Chapter5.IndexAlongPaths
import Polyfold.Chapter3.FredholmGermIndexG

/-!
# The index of an sc-Fredholm germ from the data of the germ

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.11 and 6.2.1, Proposition 3.1.10.

The data of an sc-Fredholm germ are a chart, a filled section `g`, an sc⁺-section `s` with `s(0) = g(0)` and a conjugation of `g - s` to a basic germ `C × W → ℝᴺ ⊕ W`, `C ⊆ ℝᵐ`. The index of the germ is `m - N`. Here this number is
kept together with the germ, so that it can be computed in one chart and used in every other one.

* **`HasConjIndex U k i`**: `k` is conjugate to a basic germ with `m - N = i`. `HasConjIndex.fredholmIndex_eq`: the linearization of `k` at `0` has the index `i`; `hasConjIndex_of_isConjugate`: so `i` is the index of the linearization;
  `HasConjIndex.of_subset`, `HasConjIndex.congr`, `HasConjIndex.of_strongBundleIso`, `HasConjIndex.family`.
* **`StrongBundle.HasGermIndex B f x i`**: the germ of `f` at `x` with the number `i`.
* **`StrongBundle.HasGermIndex.isIndexAt`**: then `i` is the index of `f` at `x` in the sense of Definition 6.2.1, if there are bump functions.
* **`StrongBundle.LocalIso.hasGermIndex`**: the number does not change under local strong bundle isomorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module

noncomputable section

namespace Polyfold

/-! ## 1. Conjugation to a basic germ, with the index -/

section Conj

variable {E F : ScBanach} {C U : Set (E 0)} {k : E 0 → F 0} {i : ℤ}

/-- **`k` is conjugate to a basic germ of index `i`**: `i = m - N` for the dimension `m` of the parameters and the dimension `N` of the finite-dimensional part of the target. -/
def HasConjIndex (U : Set (E 0)) (k : E 0 → F 0) (i : ℤ) : Prop := ∃ d : ConjugationData U k, (finrank ℝ d.Pn : ℤ) - finrank ℝ d.Q = i

theorem HasConjIndex.isConjugate (h : HasConjIndex U k i) : IsConjugateToBasicGerm U k := isConjugateToBasicGerm_iff_nonempty.2 ⟨h.choose⟩

/-- The linearization at `0` has the index `i`. -/
theorem HasConjIndex.fredholmIndex_eq (h : HasConjIndex U k i) (hU : IsRelOpenInQuadrant E C U) (h0 : (0 : E 0) ∈ U) (hk : IsScSmooth U k) (hk0 : k 0 = 0) :
    (scDeriv U k 0).IsFredholm ∧ fredholmIndex (scDeriv U k 0) = i := by
  obtain ⟨d, rfl⟩ := h
  exact d.scDeriv_isFredholm_index_wholeChart hU h0 hk hk0

/-- **The index of the conjugation is the index of the linearization at `0`.** -/
theorem hasConjIndex_of_isConjugate (h : IsConjugateToBasicGerm U k) (hU : IsRelOpenInQuadrant E C U) (h0 : (0 : E 0) ∈ U) (hk : IsScSmooth U k) (hk0 : k 0 = 0) :
    HasConjIndex U k (fredholmIndex (scDeriv U k 0)) := by
  obtain ⟨d⟩ := isConjugateToBasicGerm_iff_nonempty.1 h
  exact ⟨d, (d.scDeriv_isFredholm_index_wholeChart hU h0 hk hk0).2.symm⟩

theorem HasConjIndex.of_subset (h : HasConjIndex U k i) (hU : IsRelOpenInQuadrant E C U) (h0 : (0 : E 0) ∈ U) {U₀ : Set (E 0)} (hU₀ : IsRelOpenInQuadrant E C U₀) (hsub : U₀ ⊆ U)
    (h0₀ : (0 : E 0) ∈ U₀) : HasConjIndex U₀ k i := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d.ofSubset hU h0 hU₀ hsub h0₀, hd⟩

theorem HasConjIndex.congr (h : HasConjIndex U k i) {k' : E 0 → F 0} (hk : ∀ᶠ u in 𝓝 (0 : E 0), u ∈ U → k u = k' u) : HasConjIndex U k' i := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d.congr hk, hd⟩

/-- **Strong bundle isomorphisms** `Φ : U ◁ F → U₁ ◁ F₁` with `φ(0) = 0` keep the index. -/
theorem HasConjIndex.of_strongBundleIso {E₁ F₁ : ScBanach} {C₁ : Set (E₁ 0)} {U₁ : Set (E₁ 0)} (hU : IsRelOpenInQuadrant E C U)
    (hU₁ : IsRelOpenInQuadrant E₁ C₁ U₁) (h0U : (0 : E 0) ∈ U) {Φ : E 0 × F 0 → E₁ 0 × F₁ 0} {Φ' : E₁ 0 × F₁ 0 → E 0 × F 0} (hΦ : IsStrongBundleIso U U₁ Φ Φ') (h0 : IsStrongBundleMap.base Φ 0 = 0)
    {k₁ : E₁ 0 → F₁ 0} (hk : ∀ᶠ u in 𝓝 (0 : E 0), u ∈ U → (Φ (u, k u)).2 = k₁ (IsStrongBundleMap.base Φ u)) (h : HasConjIndex U₁ k₁ i) : HasConjIndex U k i := by
  obtain ⟨⟨Pn, Q, W, Ct, U'', Ψ, Ψ', G, hb, Bc, hCt, hU'', hΨ, h0Ψ, hG, hh, hev⟩, hd⟩ := h
  have hb1 : ∀ u ∈ U, IsStrongBundleMap.base Φ u ∈ U₁ := fun u hu => (hΦ.toFun.mapsTo (x := (u, 0)) ⟨hu, mem_univ _⟩).1
  have hcomp : ∀ u ∈ U, ∀ v, (Ψ (Φ (u, v))).1 = IsStrongBundleMap.base Ψ (IsStrongBundleMap.base Φ u) := fun u hu v => by
    have e : Φ (u, v) = (IsStrongBundleMap.base Φ u, (Φ (u, v)).2) := Prod.ext (hΦ.toFun.fst_independent u hu v 0) rfl
    rw [e]; exact hΨ.toFun.fst_independent _ (hb1 u hu) _ _
  refine ⟨⟨Pn, Q, W, Ct, U'', _, _, G, hb, Bc, hCt, hU'', IsStrongBundleIso.trans hU hU₁ hU'' hΦ hΨ, ?_, hG, hh, ?_⟩, hd⟩
  · change (Ψ (Φ (0, 0))).1 = 0
    rw [hcomp 0 h0U, h0, h0Ψ]
  · have hcont : Tendsto (IsStrongBundleMap.base Φ) (𝓝[U] 0) (𝓝 0) := by
      have h1 : ContinuousOn Φ (U ×ˢ univ) := hΦ.toFun.isScSmooth_zero.isSc1.isSc0.continuousOn_base
      have h4 : ContinuousWithinAt (fun u : E 0 => ((u, 0) : E 0 × F 0)) U 0 := (continuous_id.prodMk continuous_const).continuousWithinAt
      have h5 : ContinuousWithinAt (fun u : E 0 => Φ (u, 0)) U 0 := ContinuousWithinAt.comp (t := U ×ˢ (univ : Set (F 0))) (h1 (0, 0) ⟨h0U, mem_univ _⟩) h4 fun u hu => ⟨hu, mem_univ _⟩
      have h2 : ContinuousWithinAt (IsStrongBundleMap.base Φ) U 0 := h5.fst
      have h3 := h2.tendsto
      rwa [h0] at h3
    filter_upwards [hk, eventually_nhdsWithin_iff.1 (hcont.eventually hev)] with u e1 e2 hu
    have e : Φ (u, k u) = (IsStrongBundleMap.base Φ u, k₁ (IsStrongBundleMap.base Φ u)) := Prod.ext (hΦ.toFun.fst_independent u hu _ _) (e1 hu)
    change (Ψ (Φ (u, k u))).2 = hb (Ψ (Φ (u, 0))).1
    rw [hcomp u hu, e]
    exact e2 hu (hb1 u hu)

/-- **A family of isomorphisms of the fibres** keeps the index. -/
theorem HasConjIndex.family {T T' : E 0 → ScOperator F F} (hU : IsRelOpenInQuadrant E C U) (h0 : (0 : E 0) ∈ U) (hT : SFT.Filler.IsSmoothFam U T) (hT' : SFT.Filler.IsSmoothFam U T')
    (h1 : ∀ u ∈ U, ∀ y, T' u 0 (T u 0 y) = y) (h2 : ∀ u ∈ U, ∀ y, T u 0 (T' u 0 y) = y) {f : E 0 → F 0} (hk : ∀ u ∈ U, T' u 0 (f u) = k u) (h : HasConjIndex U k i) : HasConjIndex U f i :=
  h.of_strongBundleIso hU hU h0 (SFT.Filler.isStrongBundleIso_family hU hT' hT h2 h1) rfl (Eventually.of_forall fun u hu => hk u hu)

end Conj

/-! ## 2. Germs of sections, with the index -/

section Bundle

universe u v u' v'

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {i : ℤ}

namespace StrongBundle

variable (B) in
/-- **The germ of `f` at `x₀` has the index `i`**: the data of `IsScFredholmGerm` with a conjugation to a basic germ of index `i`. -/
def HasGermIndex (f : X → Y) (x₀ : X) (i : ℤ) : Prop :=
  x₀ ∈ PX.smoothSet ∧
  ∃ (c : StrongBundleChart PX P) (_ : B.IsChart c) (_ : x₀ ∈ c.φ.source) (_ : c.φ x₀ = 0)
    (h0 : (0 : c.φ.model.E 0) ∈ c.U) (g : c.φ.model.E 0 → c.F 0) (s : c.φ.model.E 0 → c.F 1),
    IsFillingGerm c.relOpen c.isRetraction h0 (c.principal f) g ∧
    IsScPlusGerm c.φ.model.C c.U s ∧ c.F.toBase 1 (s 0) = g 0 ∧
    HasConjIndex c.U (fun u => g u - c.F.toBase 1 (s u)) i

theorem HasGermIndex.isScFredholmGerm {x : X} (h : B.HasGermIndex f x i) : B.IsScFredholmGerm f x := by
  obtain ⟨hs, c, hc, hxV, hφ0, h0, g, s, hfill, hsm, hs0, hconj⟩ := h
  exact ⟨hs, c, hc, hxV, hφ0, h0, g, s, hfill, hsm, hs0, hconj.isConjugate⟩

/-- Every sc-Fredholm germ has an index. -/
theorem IsScFredholmGerm.exists_hasGermIndex {x : X} (h : B.IsScFredholmGerm f x) : ∃ i, B.HasGermIndex f x i := by
  obtain ⟨hs, c, hc, hxV, hφ0, h0, g, s, hfill, hsm, hs0, hconj⟩ := h
  obtain ⟨d⟩ := isConjugateToBasicGerm_iff_nonempty.1 hconj
  exact ⟨_, hs, c, hc, hxV, hφ0, h0, g, s, hfill, hsm, hs0, d, rfl⟩

/-- **The number `i` is the index of `f` at `x`** in the sense of Definition 6.2.1, if there are bump functions: one adds an sc⁺-section which cancels the value at `x`; this changes the filled section and the sc⁺-section of the germ by
the same summand, so the conjugation stays the same. -/
theorem HasGermIndex.isIndexAt (hbump : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSection f) {x : X} (h : B.HasGermIndex f x i) : B.IsIndexAt f x i := by
  obtain ⟨hx, c, hc, hxV, hφ0, h0U, g, t₀, hfill, ht₀, ht₀0, dc, rfl⟩ := h
  obtain ⟨-, s, hs, hzero, -⟩ := StrongBundle.exists_isIndexAt hbump hf hx
  have hfs : IsSection P f := hf.isScSmooth.1
  obtain ⟨h1, h2, h3, -⟩ := StrongBundle.sectionAdd_chartData_germ hfs hs hc h0U hfill ht₀ ht₀0 (isConjugateToBasicGerm_iff_nonempty.2 ⟨dc⟩)
  let dc' := dc.congr (k' := fun u => (g u + c.principal s (StrongRetr.r c.R u)) -
      c.F.toBase 1 (c.principalLift s (StrongRetr.r c.R u) + t₀ u))
    (Eventually.of_forall fun u hu => by
      simp only [map_add]
      rw [hs.toBase_principalLift hc (c.r_mem_O hu)]
      abel)
  exact ⟨s, hs, hzero, StrongBundle.isLinOfIndex_of_conjugationData (theorem_3_1_18_preprint hf hs).isScSmooth hzero hc hxV hφ0 h0U h1 h2 h3 dc'⟩

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f' : X' → Y'} {U : Set X} {U' : Set X'}

/-- **The index does not change under a local strong bundle isomorphism.** -/
theorem LocalIso.hasGermIndex (L : LocalIso B B' U U') (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
    (hx : x ∈ U) (h : B'.HasGermIndex f' (L.ϕ x) i) : B.HasGermIndex f x i := by
  obtain ⟨hs, c', hc', hxc', hφ0, h0, g, s, hfill, hsm, hs0, hconj⟩ := h
  have hU' := L.isOpen_U'
  have hsub : (c'.restrictInter hU').φ.source ⊆ U' := c'.restrictInter_source_subset hU'
  have hxU' : L.ϕ x ∈ U' := L.base.mapsTo hx
  have h0₁ := c'.zero_mem_restrictInter_U hU' hxc' hφ0 hxU'
  obtain ⟨hfill₁, hsm₁, -⟩ := c'.germData_restrictInter hU' hxc' hφ0 hxU' h0 hfill hsm hconj.isConjugate
  have hconj₁ := hconj.of_subset c'.relOpen h0 (c'.restrictInter hU').relOpen (c'.restrictInter_U_subset hU') h0₁
  refine ⟨(L.mem_smoothSet_iff hx).2 hs, L.transportChart (c'.restrictInter hU') hsub,
    L.isChart_transportChart _ hsub (hc'.restrictInter hU'),
    ⟨hx, c'.mem_restrictInter_source hU' hxc' hxU'⟩, hφ0, h0₁, g, s, ?_, hsm₁, hs0, hconj₁⟩
  refine { hfill₁ with eq_on := ?_ }
  filter_upwards [hfill₁.eq_on] with z hz hzO
  rw [← hz hzO]
  exact L.principal_transportChart _ hsub hf hf' ((c'.restrictInter hU').r_image ▸ hzO)

end StrongBundle

end Bundle

end Polyfold
