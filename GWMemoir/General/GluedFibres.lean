import GWMemoir.General.FormsStructureChange
import GWMemoir.General.HolAtlasExists
import GWMemoir.General.DiskStructureExists

/-!
# The fibres over the glued surfaces, on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3, p. 68, and §3.6,
pp. 91–93; the fibres of `W → Z` in Theorem 1.10 for the structure `(S_a, j(a, v), M_a, D_a)`.

For an arbitrary nodal surface and a map `u` with equal values at the nodal pairs there are a small
disk structure and an atlas along `u` with which the gluing at all the nodes is defined.  On every
level `n` the gluing `⊕_a` is then a linear bijection from the sections `η` with `π_a η = η` of
class `(3 + n, δ_n)` onto the sections of this class along `⊕_a u` over `S_a`.  The map
`ξ ↦ ⊕̂_a(ξ) ∘ δ(a, v)` is a linear bijection from the `(0,1)`-forms `ξ` with `ρ_a ξ = ξ` of class
`(2 + n, δ_n)` onto the `(0,1)`-forms of this class along `⊕_a u` over `(S_a, j(a, v), M_a, D_a)`.

## Main results

* `SmallDiskStructure.exists_isGluingData_of_charts`, **`exists_isGluingData`**: the data of the
  gluing exist, with discs in given neighbourhoods and away from a given closed set.
* `sectionLevel`, `formLevel`: the sections and the forms of class `(k, δ)` along a map.
* **`SmallDiskStructure.glueSectionLevelEquiv`**, **`SmallDiskStructure.glueFormLevelEquiv`**: the
  gluing and the hat gluing on the levels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}

/-! ## 1. Existence of the data -/

/-- **An atlas for a given small disk structure and given charts of `Q`**, onto `E` and equal at the
nodal pairs. -/
theorem SmallDiskStructure.exists_isGluingData_of_charts (𝒟 : SmallDiskStructure X)
    (hu : Continuous u) (ψ : nodalPts X → OpenPartialHomeomorph Q E)
    (hψ : ∀ x, ψ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψt : ∀ x, (ψ x).target = univ)
    (hψu : ∀ x, ∀ p ∈ (𝒟.chart x).source, u p ∈ (ψ x).source)
    (hψp : ∀ x, ψ (partner x) = ψ x)
    (hsep : ∀ x x' : nodalPts X, x'.1 ∈ (𝒟.chart x).source → x' = x) :
    ∃ A : HolAtlas (E := E) X u, 𝒟.IsGluingData A ∧ A.neckQ = ψ ∧ A.IsSeparated := by
  obtain ⟨A, h1, h2, -⟩ := HolAtlas.exists_extending (E := E) hu 𝒟.chart 𝒟.hol 𝒟.mem 𝒟.zero
    𝒟.target ψ hψ hψu (fun x y hxy => by rw [mem_nodes_iff.1 hxy, hψp])
    (fun y => chartAt E (u y)) (fun y _ => ⟨HolAtlas.chartAt_mem _, mem_chart_source E _⟩)
    (fun _ => univ) fun _ _ => univ_mem
  exact ⟨A, ⟨fun x => by rw [h1], fun x => by rw [h2]; exact hψt x⟩, h2,
    fun x x' h => hsep x x' (by rwa [h1] at h)⟩

/-- **The data of the gluing at all the nodes exist** for every nodal surface and every continuous
map with equal values at the nodal pairs: a small disk structure with discs in given neighbourhoods
of the nodal points, an atlas with the same coordinates and with charts of `Q` onto `E`, and `σ`
such that the parts `s ≥ σ` of the necks do not meet a given closed set `T` without nodal points. -/
theorem exists_isGluingData [T2Space Q] (hu : Continuous u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) {N : nodalPts X → Set X.S}
    (hN : ∀ x, N x ∈ 𝓝 x.1) {T : Set X.S} (hT : IsClosed T) (hTn : Disjoint T (nodalPts X)) :
    ∃ (𝒟 : SmallDiskStructure X) (A : HolAtlas (E := E) X u) (σ : ℝ), 𝒟.IsGluingData A ∧
      A.IsSeparated ∧ A.DeepNecks σ T ∧ ∀ x, (𝒟.chart x).source ⊆ N x := by
  obtain ⟨ψ, hψ, -⟩ := exists_disjoint_centred_charts (E := E) (Q := Q) (W := ∅) finite_empty
  obtain ⟨W, hW, hd⟩ := (finite_nodalPts X).t2_separation
  obtain ⟨𝒟, h𝒟⟩ := exists_smallDiskStructure X
    (N := fun x => N x ∩ (W x.1 ∩ u ⁻¹' (ψ (u x.1)).source)) fun x =>
      inter_mem (hN x) (inter_mem ((hW x.1).2.mem_nhds (hW x.1).1)
        (hu.continuousAt.preimage_mem_nhds ((ψ (u x.1)).open_source.mem_nhds (hψ _).2.1)))
  obtain ⟨A, h1, -, h3⟩ := 𝒟.exists_isGluingData_of_charts hu (fun x => ψ (u x.1))
    (fun x => (ψ (u x.1)).mem_maximalAtlas_of_contMDiffOn (hψ _).1.smooth
      (hψ _).1.smooth_symm) (fun x => (hψ _).2.2.2)
    (fun x p hp => (h𝒟 x hp).2.2) (fun x => by rw [hun _ _ (pair_mem x)])
    fun x x' h => by
      by_contra hne
      exact (hd x.2 x'.2 fun e => hne (Subtype.ext e).symm).le_bot ⟨(h𝒟 x h).2.1, (hW _).1⟩
  obtain ⟨σ, hσ⟩ := HolAtlas.exists_deepNecks_of_isSeparated h3 hT hTn
  exact ⟨𝒟, A, σ, h1, h3, hσ, fun x => (h𝒟 x).trans inter_subset_left⟩

/-! ## 2. The levels -/

/-- **The sections of class `(k, δ)`** along `w` with equal values at the nodal pairs. -/
def sectionLevel (X : NodalSurface m) {w : X.S → Q} (hk : 3 ≤ k) (hδ : 0 ≤ δ)
    (hw : MapClass (E := E) k δ w) : Submodule ℝ (contSections (E := E) X w) where
  carrier := {η | SecClass k δ w η.1}
  zero_mem' := SecClass.zero hδ
  add_mem' h h' := SecClass.add hk hw h h'
  smul_mem' c _ h := SecClass.smul h c

/-- **The `(0,1)`-forms of class `(k, δ)`** along a smooth map. -/
def formLevel (JJ : ComplexAlong (E := E) u) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (k : ℕ)
    (hδ : 0 ≤ δ) : Submodule ℝ (contForms JJ hu) where
  carrier := {ξ | FormClass u k δ ξ.1}
  zero_mem' := FormClass.zero hδ
  add_mem' {ξ ξ'} h h' := formClass_iff_forall.2 fun y =>
    (formClass_iff_forall.1 h y).add hu ξ'.2.anti (formClass_iff_forall.1 h' y)
  smul_mem' c _ h := formClass_iff_forall.2 fun y => (formClass_iff_forall.1 h y).smul c

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {κ : AlmostComplexStructure E2 X.S} {σ : ℝ} {T : Set X.S}
  (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hD : A.DeepNecks σ T)
  (hs : HolAtlas.SmallFor σ a.1) (hκ : 𝒟.AgreesOn κ)

/-- **The gluing `⊕_a` on the levels**: a linear bijection from the sections `η` along `u` with
`π_a η = η` and equal values at the nodal pairs, of class `(k, δ)`, onto the sections along the
glued map over the noded surface `S_a` with equal values at the remaining nodal pairs, of class
`H^k_loc` and `(k, δ)` at the remaining nodal points.  The level `n` is `k = 3 + n`, `δ = δ_n`. -/
def glueSectionLevelEquiv (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    HolAtlas.fixedSectionLevel hβ hD hs hk hδ hu ≃ₗ[ℝ]
      sectionLevel (𝒟.glue a κ hκ) (w := 𝒟.gluedMap a.toPlumbing β A.neckQ u) hk hδ
        (mapClass_gluedMap hκ hβ h.glueCharts (longNecks_toPlumbing a) hk hu) :=
  (glueSectionEquiv h hβ hD hs hκ hu.continuous hun).ofSubmodules _ _ (by
    ext Z
    constructor
    · rintro ⟨η, hη, rfl⟩
      exact (secClass_glueSection_iff h hβ hD hs hκ hk hδ hu η.2).2 hη
    · intro hZ
      obtain ⟨η, rfl⟩ := (glueSectionEquiv h hβ hD hs hκ hu.continuous hun).surjective Z
      exact ⟨η, (secClass_glueSection_iff h hβ hD hs hκ hk hδ hu η.2).1 hZ, rfl⟩)

variable {JJ : ComplexAlong (E := E) u}
  {JW : ComplexAlong (E := E) (X := 𝒟.glue a X.j agreesOn_j)
    (𝒟.gluedMap a.toPlumbing β A.neckQ u)}

/-- **The hat gluing `ξ ↦ ⊕̂_a(ξ) ∘ δ(a, v)` on the levels**: a linear bijection from the
`(0,1)`-forms `ξ` along `u` with `ρ_a ξ = ξ`, of class `(k, δ)`, onto the `(0,1)`-forms along the
glued map over the noded surface `(S_a, j(a, v), M_a, D_a)`, of class `H^k_loc` and `(k, δ)` at the
remaining nodal points.  The level `n` is `k = 2 + n`, `δ = δ_n`. -/
def glueFormLevelEquiv (hJ : FitsAlong JJ _ JW) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hS : A.IsSeparated) (hi : ∀ y, Function.Injective (shiftJ X.j κ y)) (hδ : 0 ≤ δ) :
    HolAtlas.fixedFormLevel hβ hD hs JJ h.disjointNecks k hδ hu ≃ₗ[ℝ]
      formLevel (X := 𝒟.glue a κ hκ) (glueAlong JW hκ) (contMDiff_gluedMap_of h hβ hu) k hδ :=
  (glueFormShiftEquiv hκ h hβ hD hs hJ hu hS hi).ofSubmodules _ _ (by
    ext Z
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact (formClass_glueFormShift_iff hκ h hβ hD hs hJ hu hS hi hδ ξ.2).2 hξ
    · intro hZ
      obtain ⟨ξ, rfl⟩ := (glueFormShiftEquiv hκ h hβ hD hs hJ hu hS hi).surjective Z
      exact ⟨ξ, (formClass_glueFormShift_iff hκ h hβ hD hs hJ hu hS hi hδ ξ.2).1 hZ, rfl⟩)

lemma glueSectionLevelEquiv_apply (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : HolAtlas.fixedSectionLevel hβ hD hs hk hδ hu) :
    (glueSectionLevelEquiv h hβ hD hs hκ hk hδ hu hun η).1.1 = 𝒟.glueSection A β a η.1.1 := rfl

lemma glueFormLevelEquiv_apply (hJ : FitsAlong JJ _ JW) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hS : A.IsSeparated) (hi : ∀ y, Function.Injective (shiftJ X.j κ y)) (hδ : 0 ≤ δ)
    (ξ : HolAtlas.fixedFormLevel hβ hD hs JJ h.disjointNecks k hδ hu) :
    (glueFormLevelEquiv h hβ hD hs hκ hJ hu hS hi hδ ξ).1.1 = glueFormShift JW hκ ξ.1.1 := rfl

end SmallDiskStructure

end GWMemoir.General
