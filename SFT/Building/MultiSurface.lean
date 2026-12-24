import GWMemoir.Skeleton
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Noded Riemann surfaces, connected or not

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4: the domains of buildings
are closed Riemann surfaces with finitely many nodal pairs, which need not be connected after the identification of the
nodal pairs.

## Main definitions

* `sigmaCharted`, `sigmaManifold`: the disjoint union `Σ i, M i` of manifolds with the same model space is a manifold;
  `contMDiffAt_sigma_iff`, `mfderiv_sigma`: maps on it are smooth, and have the derivatives, of their restrictions.
* **`NodedSurface`**: a closed Riemann surface with finitely many disjoint nodal pairs. This is `GWMemoir.NodalSurface`
  without the marked points and without the condition of connectedness; `NodedSurface.ofNodal` forgets both.
* `NodedSurface.Iso`: biholomorphic maps which preserve the nodal pairs; `refl`, `symm`, `trans`.
* `NodedSurface.sigma Y`: the disjoint union of a finite family `Y : I → NodalSurface 0`.
* `IsHolChart`, `polar`, `IsPolar`, `IsClassNear`, `IsHlocNear`, `surfaceIntegral`: the notions of
  `GWMemoir/Skeleton.lean` for a `NodedSurface`, with the same formulas.
* `NodedSurface.conn`: the same surface with other nodal pairs, for which it is a `NodalSurface`. The notions above do not
  depend on the nodal pairs, so the results of `GWMemoir` about them apply.

## Main results

* **`NodedSurface.exists_iso_sigma`**: every `NodedSurface` is isomorphic to the disjoint union of a finite family of
  connected noded surfaces (in the sense of `NodalSurface`: connected after the identification of the nodal pairs).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Disjoint unions of manifolds -/

section Sigma

variable {I : Type*} {H₀ : Type*} [TopologicalSpace H₀] [hne : Nonempty H₀] {M : I → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H₀ (M i)]

/-- The disjoint union of a family of charted spaces. -/
instance sigmaCharted : ChartedSpace H₀ (Σ i, M i) where
  atlas := {e | ∃ i, ∃ f ∈ atlas H₀ (M i), e = f.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))}
  chartAt x := (chartAt H₀ x.2).lift_openEmbedding IsOpenEmbedding.sigmaMk
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨x.2, mem_chart_source H₀ x.2, rfl⟩
  chart_mem_atlas x := ⟨x.1, _, chart_mem_atlas H₀ x.2, rfl⟩

theorem sigma_chartAt (i : I) (x : M i) : chartAt H₀ (⟨i, x⟩ : Σ i, M i) =
    (chartAt H₀ x).lift_openEmbedding IsOpenEmbedding.sigmaMk := rfl

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] (J₀ : ModelWithCorners ℝ E₀ H₀)

instance sigmaManifold {n : WithTop ℕ∞} [∀ i, IsManifold J₀ n (M i)] : IsManifold J₀ n (Σ i, M i) where
  compatible {e e'} he he' := by
    obtain ⟨i, f, hf, rfl⟩ := he
    obtain ⟨j, g, hg, rfl⟩ := he'
    by_cases hij : i = j
    · subst hij
      rw [f.lift_openEmbedding_trans g IsOpenEmbedding.sigmaMk]
      exact (show IsManifold J₀ n (M i) from inferInstance).compatible hf hg
    · apply ContDiffGroupoid.mem_of_source_eq_empty
      ext x
      refine ⟨fun ⟨hx₁, hx₂⟩ => ?_, fun hx => hx.elim⟩
      obtain ⟨y, -, hy⟩ := hx₂
      exact hij (congrArg Sigma.fst hy).symm

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  (J₁ : ModelWithCorners ℝ E₁ H₁) {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N]

theorem extChartAt_sigma_symm (i : I) (x : M i) :
    ⇑(extChartAt J₀ (⟨i, x⟩ : Σ i, M i)).symm = Sigma.mk i ∘ (extChartAt J₀ x).symm := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe_symm, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
    sigma_chartAt, OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

theorem extChartAt_sigma_apply (i : I) (x y : M i) :
    extChartAt J₀ (⟨i, x⟩ : Σ i, M i) ⟨i, y⟩ = extChartAt J₀ x y := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe, extChartAt, OpenPartialHomeomorph.extend_coe, sigma_chartAt]
  exact congrArg J₀ (OpenPartialHomeomorph.lift_openEmbedding_apply _ _)

theorem extChartAt_sigma_target (i : I) (x : M i) :
    (extChartAt J₀ (⟨i, x⟩ : Σ i, M i)).target = (extChartAt J₀ x).target := by
  rw [extChartAt_target, extChartAt_target, sigma_chartAt, OpenPartialHomeomorph.lift_openEmbedding_target]

theorem extChartAt_sigma_source (i : I) (x : M i) :
    (extChartAt J₀ (⟨i, x⟩ : Σ i, M i)).source = Sigma.mk i '' (extChartAt J₀ x).source := by
  rw [extChartAt_source, extChartAt_source, sigma_chartAt, OpenPartialHomeomorph.lift_openEmbedding_source]

theorem mem_chart_source_sigma {i : I} {x₀ x : M i} (hx : x ∈ (chartAt H₀ x₀).source) :
    (⟨i, x⟩ : Σ i, M i) ∈ (chartAt H₀ (⟨i, x₀⟩ : Σ i, M i)).source := by
  rw [sigma_chartAt, OpenPartialHomeomorph.lift_openEmbedding_source]; exact ⟨x, hx, rfl⟩

theorem continuousAt_sigma_iff {Z : Type*} [TopologicalSpace Z] {f : (Σ i, M i) → Z} {i : I} {x : M i} :
    ContinuousAt f ⟨i, x⟩ ↔ ContinuousAt (f ∘ Sigma.mk i) x :=
  (IsOpenEmbedding.sigmaMk (i := i)).continuousAt_iff.symm

theorem writtenInExtChartAt_sigma (f : (Σ i, M i) → N) (i : I) (x : M i) :
    writtenInExtChartAt J₀ J₁ (⟨i, x⟩ : Σ i, M i) f = writtenInExtChartAt J₀ J₁ x (f ∘ Sigma.mk i) := by
  simp only [writtenInExtChartAt, extChartAt_sigma_symm]
  rfl

variable {J₀ J₁}

/-- **Smoothness on a disjoint union.** -/
theorem contMDiffAt_sigma_iff {f : (Σ i, M i) → N} {i : I} {x : M i} {n : WithTop ℕ∞} :
    ContMDiffAt J₀ J₁ n f ⟨i, x⟩ ↔ ContMDiffAt J₀ J₁ n (f ∘ Sigma.mk i) x := by
  rw [contMDiffAt_iff, contMDiffAt_iff, continuousAt_sigma_iff, extChartAt_sigma_apply, extChartAt_sigma_symm]
  rfl

theorem contMDiff_sigma_iff {f : (Σ i, M i) → N} {n : WithTop ℕ∞} :
    ContMDiff J₀ J₁ n f ↔ ∀ i, ContMDiff J₀ J₁ n (f ∘ Sigma.mk i) :=
  ⟨fun h _ _ => contMDiffAt_sigma_iff.1 (h _), fun h x => contMDiffAt_sigma_iff.2 (h x.1 x.2)⟩

theorem contMDiff_sigmaMk (i : I) {n : WithTop ℕ∞} : ContMDiff J₀ J₀ n (Sigma.mk i : M i → Σ i, M i) :=
  contMDiff_sigma_iff.1 (contMDiff_id (I := J₀) (M := Σ i, M i)) i

theorem mdifferentiableAt_sigma_iff {f : (Σ i, M i) → N} {i : I} {x : M i} :
    MDifferentiableAt J₀ J₁ f ⟨i, x⟩ ↔ MDifferentiableAt J₀ J₁ (f ∘ Sigma.mk i) x := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, continuousAt_sigma_iff, extChartAt_sigma_apply,
    writtenInExtChartAt_sigma]

/-- **Derivatives on a disjoint union.** -/
theorem mfderiv_sigma (f : (Σ i, M i) → N) (i : I) (x : M i) :
    (mfderiv J₀ J₁ f (⟨i, x⟩ : Σ i, M i) : E₀ →L[ℝ] E₁) = mfderiv J₀ J₁ (f ∘ Sigma.mk i) x := by
  by_cases h : MDifferentiableAt J₀ J₁ (f ∘ Sigma.mk i) x
  · simp only [mfderiv, mdifferentiableAt_sigma_iff, h, writtenInExtChartAt_sigma, extChartAt_sigma_apply]
    split_ifs <;> rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt (mt mdifferentiableAt_sigma_iff.1 h),
      mfderiv_zero_of_not_mdifferentiableAt h]
    rfl

theorem mfderiv_sigmaMk (i : I) (x : M i) :
    (mfderiv J₀ J₀ (Sigma.mk i : M i → Σ i, M i) x : E₀ →L[ℝ] E₀) = ContinuousLinearMap.id ℝ E₀ :=
  (mfderiv_sigma (J₀ := J₀) (J₁ := J₀) (id : (Σ i, M i) → Σ i, M i) i x).symm.trans mfderiv_id

theorem tangentCoordChange_sigma [∀ i, IsManifold J₀ 1 (M i)] (i : I) (a b c : M i) :
    tangentCoordChange J₀ (⟨i, a⟩ : Σ i, M i) ⟨i, b⟩ ⟨i, c⟩ = tangentCoordChange J₀ a b c := by
  rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_sigma_symm, extChartAt_sigma_apply]
  congr 1
  funext y
  exact extChartAt_sigma_apply J₀ i b _

omit hne [∀ i, ChartedSpace H₀ (M i)] in
/-- The connected components of a disjoint union. -/
theorem connectedComponent_sigma (i : I) (x : M i) :
    connectedComponent (⟨i, x⟩ : Σ i, M i) = Sigma.mk i '' connectedComponent x := by
  refine Subset.antisymm ?_ (continuous_sigmaMk.image_connectedComponent_subset x)
  have h1 : connectedComponent (⟨i, x⟩ : Σ i, M i) ⊆ range (Sigma.mk i) :=
    isClopen_range_sigmaMk.connectedComponent_subset ⟨x, rfl⟩
  have h2 : IsPreconnected ((Sigma.mk i : M i → Σ i, M i) ⁻¹' connectedComponent ⟨i, x⟩) :=
    isPreconnected_connectedComponent.preimage_of_isOpenMap sigma_mk_injective isOpenMap_sigmaMk h1
  intro p hp
  obtain ⟨p', rfl⟩ := h1 hp
  exact ⟨p', h2.subset_connectedComponent mem_connectedComponent hp, rfl⟩

end Sigma

section ACS

variable {I : Type} {M : I → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E2 (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E2) ∞ (M i)]

/-- The almost complex structure of a disjoint union. -/
def sigmaACS (j : ∀ i, AlmostComplexStructure E2 (M i)) : AlmostComplexStructure E2 (Σ i, M i) where
  J x := (j x.1).J x.2
  sq x := (j x.1).sq x.2
  smooth := by
    rintro ⟨i, x₀⟩
    rw [contMDiffAt_sigma_iff]
    refine ((j i).smooth x₀).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    have hx' := mem_chart_source_sigma (M := M) hx
    simp only [Function.comp_apply]
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx',
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx]
    have h (a b c : M i) : (tangentBundleCore 𝓘(ℝ, E2) (Σ i, M i)).coordChange (achart E2 ⟨i, a⟩) (achart E2 ⟨i, b⟩)
      ⟨i, c⟩ = (tangentBundleCore 𝓘(ℝ, E2) (M i)).coordChange (achart E2 a) (achart E2 b) c :=
      tangentCoordChange_sigma i a b c
    simp only [id, h]

end ACS

/-! ## 2. Open subsets -/

section OpenSub

open TopologicalSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {U : Opens S}

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem extChartAt_opens_apply (a x : U) : extChartAt 𝓘(ℝ, E2) a x = extChartAt 𝓘(ℝ, E2) a.1 x.1 := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe, extChartAt, OpenPartialHomeomorph.extend_coe, Opens.chartAt_eq]
  rfl

omit [IsManifold 𝓘(ℝ, E2) ∞ S] in
theorem extChartAt_opens_symm {a c : U} (hc : c ∈ (chartAt E2 a).source) :
    ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E2) a c),
      ((extChartAt 𝓘(ℝ, E2) a).symm y).1 = (extChartAt 𝓘(ℝ, E2) a.1).symm y := by
  have h1 : (chartAt E2 a).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) a c) :=
    (chartAt E2 a).open_target.mem_nhds ((chartAt E2 a).map_source hc)
  filter_upwards [h1] with y hy
  rw [Opens.chartAt_eq] at hy
  have h := (chartAt E2 a.1).subtypeRestr_symm_eqOn ⟨a⟩ hy
  rw [extChartAt, OpenPartialHomeomorph.extend_coe_symm, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
    Opens.chartAt_eq]
  exact h.symm

theorem tangentCoordChange_opens {a b c : U} (hc : c ∈ (chartAt E2 a).source) :
    tangentCoordChange 𝓘(ℝ, E2) a b c = tangentCoordChange 𝓘(ℝ, E2) a.1 b.1 c.1 := by
  rw [tangentCoordChange_def, tangentCoordChange_def, ← extChartAt_opens_apply]
  refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [extChartAt_opens_symm hc] with y hy
    rw [Function.comp_apply, Function.comp_apply, extChartAt_opens_apply, hy]
  · rw [Function.comp_apply, Function.comp_apply, extChartAt_opens_apply, (extChartAt_opens_symm hc).self_of_nhds]

theorem mfderiv_opens_val (x : U) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : U → S) x : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : U → S) x :=
    (contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)
  have h2 : tangentCoordChange 𝓘(ℝ, E2) x.1 x.1 x.1 = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source _)
  rw [h1.mfderiv]
  refine Eq.trans ?_ h2
  rw [tangentCoordChange_def, ← extChartAt_opens_apply]
  refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [extChartAt_opens_symm (mem_chart_source E2 x)] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, hy]
  · simp only [writtenInExtChartAt, Function.comp_apply, (extChartAt_opens_symm (mem_chart_source E2 x)).self_of_nhds]

/-- The almost complex structure of an open subset. -/
def opensACS (j : AlmostComplexStructure E2 S) (U : Opens S) : AlmostComplexStructure E2 U where
  J x := j.J x.1
  sq x := j.sq x.1
  smooth := by
    intro x₀
    have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
        (fun x : U => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id j.J x₀.1 x.1) x₀ :=
      contMDiffAt_subtype_iff.2 (j.smooth x₀.1)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    have hx' : x.1 ∈ (chartAt E2 x₀.1).source := by
      rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hx; exact hx
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx,
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx']
    have h1 : (tangentBundleCore 𝓘(ℝ, E2) U).coordChange (achart E2 x) (achart E2 x₀) x =
      (tangentBundleCore 𝓘(ℝ, E2) S).coordChange (achart E2 x.1) (achart E2 x₀.1) x.1 :=
      tangentCoordChange_opens (mem_chart_source E2 x)
    have h2 : (tangentBundleCore 𝓘(ℝ, E2) U).coordChange (achart E2 x₀) (achart E2 x) x =
      (tangentBundleCore 𝓘(ℝ, E2) S).coordChange (achart E2 x₀.1) (achart E2 x.1) x.1 :=
      tangentCoordChange_opens hx
    simp only [id, h1, h2]

end OpenSub

/-! ## 3. Noded surfaces -/

/-- **A closed Riemann surface with finitely many disjoint nodal pairs**, connected or not. -/
structure NodedSurface where
  /-- the surface -/
  S : Type
  [top : TopologicalSpace S]
  [t2 : T2Space S]
  [cpt : CompactSpace S]
  [cs : ChartedSpace E2 S]
  [mf : IsManifold 𝓘(ℝ, E2) ∞ S]
  /-- the almost complex structure -/
  j : AlmostComplexStructure E2 S
  /-- the nodal pairs -/
  nodes : Set (Sym2 S)
  finite_nodes : nodes.Finite
  not_diag : ∀ p ∈ nodes, ¬ p.IsDiag
  disjoint : ∀ p ∈ nodes, ∀ q ∈ nodes, ∀ x, x ∈ p → x ∈ q → p = q

attribute [instance] NodedSurface.top NodedSurface.t2 NodedSurface.cpt NodedSurface.cs NodedSurface.mf

namespace NodedSurface

/-- **Isomorphisms of noded surfaces**: biholomorphic maps which preserve the nodal pairs. -/
structure Iso (X Y : NodedSurface) where
  φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞
  holo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x).comp (X.j.J x) =
    (Y.j.J (φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x)
  nodes : Sym2.map φ '' X.nodes = Y.nodes

namespace Iso

variable {X Y Z : NodedSurface}

@[ext] theorem ext {f g : Iso X Y} (h : ∀ x, f.φ x = g.φ x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

theorem mdiff (f : Iso X Y) (x : X.S) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x :=
  (f.φ.contMDiff x).mdifferentiableAt (by simp)

/-- The derivative `Tφ(x)` as a map of the model space. -/
def D (f : Iso X Y) (x : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x

theorem D_J (f : Iso X Y) (x : X.S) (v : E2) : f.D x (X.j.J x v) = Y.j.J (f.φ x) (f.D x v) :=
  DFunLike.congr_fun (f.holo x) v

variable (X) in
/-- The identity. -/
def refl : Iso X X where
  φ := Diffeomorph.refl _ _ _
  holo x := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) X.S ∞) x = ContinuousLinearMap.id ℝ E2 :=
      mfderiv_id
    rw [h]; rfl
  nodes := by
    have : ⇑(Diffeomorph.refl 𝓘(ℝ, E2) X.S ∞) = id := rfl
    rw [this, Sym2.map_id, image_id]

/-- Composition. -/
def trans (f : Iso X Y) (g : Iso Y Z) : Iso X Z where
  φ := f.φ.trans g.φ
  holo x := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f.φ.trans g.φ) x =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (f.φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x) :=
      mfderiv_comp x (g.mdiff _) (f.mdiff x)
    rw [h]
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := f.D_J x v
    have h2 := g.D_J (f.φ x) (f.D x v)
    exact (congrArg (g.D (f.φ x)) h1).trans h2
  nodes := by
    have : ⇑(f.φ.trans g.φ) = g.φ ∘ f.φ := rfl
    rw [this, Sym2.map_comp, image_comp, f.nodes, g.nodes]

theorem D_trans (f : Iso X Y) (g : Iso Y Z) (x : X.S) : (f.trans g).D x = (g.D (f.φ x)).comp (f.D x) :=
  mfderiv_comp x (g.mdiff _) (f.mdiff x)

theorem D_refl (x : X.S) : (refl X).D x = ContinuousLinearMap.id ℝ E2 := mfderiv_id

private theorem symm_comp (f : Iso X Y) (y : Y.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.symm y).comp (f.D (f.φ.symm y)) = ContinuousLinearMap.id ℝ E2 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.symm (f.φ (f.φ.symm y)) :=
    (f.φ.symm.contMDiff _).mdifferentiableAt (by simp)
  have h := mfderiv_comp (f.φ.symm y) h1 (f.mdiff _)
  have h2 : f.φ.symm ∘ f.φ = id := funext fun x => f.φ.symm_apply_apply x
  rw [h2, mfderiv_id, f.φ.apply_symm_apply] at h
  exact h.symm

private theorem comp_symm (f : Iso X Y) (y : Y.S) :
    (f.D (f.φ.symm y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.symm y) = ContinuousLinearMap.id ℝ E2 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.symm y :=
    (f.φ.symm.contMDiff _).mdifferentiableAt (by simp)
  have h := mfderiv_comp y (f.mdiff (f.φ.symm y)) h1
  have h2 : f.φ ∘ f.φ.symm = id := funext fun x => f.φ.apply_symm_apply x
  rw [h2, mfderiv_id] at h
  exact h.symm

/-- The inverse. -/
def symm (f : Iso X Y) : Iso Y X where
  φ := f.φ.symm
  holo y := by
    refine ContinuousLinearMap.ext fun v => ?_
    set A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ.symm y with hA
    have h1 : ∀ w, A (f.D (f.φ.symm y) w) = w := DFunLike.congr_fun (symm_comp f y)
    have h2 : ∀ w, f.D (f.φ.symm y) (A w) = w := DFunLike.congr_fun (comp_symm f y)
    have h3 := f.D_J (f.φ.symm y) (A v)
    rw [f.φ.apply_symm_apply, h2] at h3
    exact (congrArg A h3).symm.trans (h1 _)
  nodes := by
    rw [← f.nodes, ← image_comp, ← Sym2.map_comp]
    have : ⇑f.φ.symm ∘ f.φ = id := funext fun x => f.φ.symm_apply_apply x
    rw [this, Sym2.map_id, image_id]

theorem D_symm_apply (f : Iso X Y) (x : X.S) (v : E2) : f.symm.D (f.φ x) (f.D x v) = v := by
  have h := DFunLike.congr_fun (symm_comp f (f.φ x)) v
  rw [f.φ.symm_apply_apply] at h
  exact h

theorem D_injective (f : Iso X Y) (x : X.S) : Injective (f.D x) :=
  LeftInverse.injective (g := f.symm.D (f.φ x)) (f.D_symm_apply x)

@[simp] theorem symm_φ_apply (f : Iso X Y) (x : X.S) : f.symm.φ (f.φ x) = x := f.φ.symm_apply_apply x
@[simp] theorem φ_symm_apply (f : Iso X Y) (y : Y.S) : f.φ (f.symm.φ y) = y := f.φ.apply_symm_apply y
@[simp] theorem trans_φ (f : Iso X Y) (g : Iso Y Z) (x : X.S) : (f.trans g).φ x = g.φ (f.φ x) := rfl
@[simp] theorem refl_φ (x : X.S) : (refl X).φ x = x := rfl

theorem mem_nodes_iff (f : Iso X Y) (x y : X.S) : s(f.φ x, f.φ y) ∈ Y.nodes ↔ s(x, y) ∈ X.nodes := by
  rw [← f.nodes]
  constructor
  · rintro ⟨p, hp, h⟩
    rwa [← Sym2.map.injective f.φ.injective (h.trans (show s(f.φ x, f.φ y) = Sym2.map f.φ s(x, y) from rfl))]
  · intro h; exact ⟨_, h, rfl⟩

end Iso

/-- A `NodalSurface` without its marked points. -/
def ofNodal {m : ℕ} (X : NodalSurface m) : NodedSurface where
  S := X.S
  j := X.j
  nodes := X.nodes
  finite_nodes := X.finite_nodes
  not_diag := X.not_diag
  disjoint := X.disjoint

/-- **The disjoint union of a finite family of connected noded surfaces.** -/
def sigma {I : Type} [Finite I] (Y : I → NodalSurface 0) : NodedSurface where
  S := Σ c, (Y c).S
  j := sigmaACS fun c => (Y c).j
  nodes := {p | ∃ c, ∃ q ∈ (Y c).nodes, p = q.map (Sigma.mk c)}
  finite_nodes := by
    have h : {p | ∃ c, ∃ q ∈ (Y c).nodes, p = q.map (Sigma.mk c)} =
        ⋃ c, Sym2.map (Sigma.mk (β := fun c => (Y c).S) c) '' (Y c).nodes := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion, mem_image, eq_comm]
    rw [h]
    exact finite_iUnion fun c => (Y c).finite_nodes.image _
  not_diag := by
    rintro _ ⟨c, q, hq, rfl⟩ h
    exact (Y c).not_diag q hq ((Sym2.isDiag_map (sigma_mk_injective (β := fun c => (Y c).S))).1 h)
  disjoint := by
    rintro _ ⟨c, q, hq, rfl⟩ _ ⟨c', q', hq', rfl⟩ x hx hx'
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
    obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 hx'
    obtain rfl : c' = c := congrArg Sigma.fst hab
    rw [sigma_mk_injective hab] at hb
    rw [(Y c').disjoint q hq q' hq' a ha hb]

/-! ## 4. Decomposition into connected noded surfaces -/

section Pieces

open TopologicalSpace

variable (X : NodedSurface)

/-- `S` with the nodal pairs identified. -/
abbrev Quo : Type := Quot fun x y : X.S => s(x, y) ∈ X.nodes

instance : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S

theorem isOpen_component_quo (z : X.Quo) : IsOpen (connectedComponent z) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  refine mem_of_superset (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))) fun y hy => ?_
  have h1 := (continuous_quot_mk (r := fun x y : X.S => s(x, y) ∈ X.nodes)).image_connectedComponent_subset x ⟨y, hy, rfl⟩
  rw [mem_preimage, connectedComponent_eq hx]
  exact h1

/-- The set of the connected pieces. -/
abbrev PieceIdx : Type := ConnectedComponents X.Quo

instance : DiscreteTopology X.PieceIdx :=
  ConnectedComponents.discreteTopology_iff.2 X.isOpen_component_quo

instance : Finite X.PieceIdx := finite_of_compact_of_discrete

/-- The piece of a point. -/
def pieceOf (x : X.S) : X.PieceIdx := ConnectedComponents.mk (Quot.mk _ x)

theorem continuous_pieceOf : Continuous X.pieceOf :=
  ConnectedComponents.continuous_coe.comp continuous_quot_mk

theorem pieceOf_eq {x y : X.S} (h : s(x, y) ∈ X.nodes) : X.pieceOf x = X.pieceOf y :=
  congrArg ConnectedComponents.mk (Quot.sound h)

theorem isClopen_piece (c : X.PieceIdx) : IsClopen (X.pieceOf ⁻¹' {c}) :=
  (isClopen_discrete {c}).preimage X.continuous_pieceOf

/-- The piece `c` as an open subset. -/
def pieceSet (c : X.PieceIdx) : Opens X.S := ⟨X.pieceOf ⁻¹' {c}, (X.isClopen_piece c).2⟩

theorem piece_connected (c : X.PieceIdx) :
    ConnectedSpace (Quot fun x y : X.pieceSet c => s(x.1, y.1) ∈ X.nodes) := by
  set R : X.pieceSet c → X.pieceSet c → Prop := fun x y => s(x.1, y.1) ∈ X.nodes with hR
  have hcl : IsClosedEmbedding (Subtype.val : X.pieceSet c → X.S) :=
    (X.isClopen_piece c).1.isClosedEmbedding_subtypeVal
  have hop : IsOpenEmbedding (Subtype.val : X.pieceSet c → X.S) := (X.pieceSet c).isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x₀, rfl⟩ := Quot.exists_rep z
  have hx₀ : x₀ ∈ X.pieceSet (ConnectedComponents.mk (Quot.mk _ x₀)) := rfl
  have key : ∀ V : Set (Quot R), IsClopen V → Quot.mk R ⟨x₀, hx₀⟩ ∈ V → V = univ := fun V hV hx => by
    set W : Set X.S := Subtype.val '' (Quot.mk R ⁻¹' V) with hW
    have hWc : IsClopen W := ⟨hcl.isClosedMap _ (hV.1.preimage continuous_quot_mk),
      hop.isOpenMap _ (hV.2.preimage continuous_quot_mk)⟩
    have hsat : ∀ a b, s(a, b) ∈ X.nodes → a ∈ W → b ∈ W := by
      rintro _ b hab ⟨a, ha, rfl⟩
      have hb : b ∈ X.pieceSet (ConnectedComponents.mk (Quot.mk _ x₀)) := (X.pieceOf_eq hab).symm.trans a.2
      refine ⟨⟨b, hb⟩, ?_, rfl⟩
      have : Quot.mk R a = Quot.mk R ⟨b, hb⟩ := Quot.sound hab
      rw [mem_preimage, ← this]; exact ha
    have hresp : ∀ a b, s(a, b) ∈ X.nodes → (a ∈ W) = (b ∈ W) := fun a b hab =>
      propext ⟨hsat a b hab, hsat b a (by rwa [Sym2.eq_swap])⟩
    set V' : Set X.Quo := {z | Quot.lift (fun a => a ∈ W) hresp z} with hV'
    have hVc : IsClopen V' :=
      ⟨isQuotientMap_quot_mk.isClosed_preimage.1 hWc.1, isQuotientMap_quot_mk.isOpen_preimage.1 hWc.2⟩
    have hsub : connectedComponent (Quot.mk _ x₀ : X.Quo) ⊆ V' :=
      hVc.connectedComponent_subset (show x₀ ∈ W from ⟨⟨x₀, hx₀⟩, hx, rfl⟩)
    refine eq_univ_of_forall fun w => ?_
    induction w using Quot.ind with
    | mk y =>
      have hy : (Quot.mk _ y.1 : X.Quo) ∈ connectedComponent (Quot.mk _ x₀ : X.Quo) := by
        rw [← ConnectedComponents.coe_eq_coe']; exact y.2
      obtain ⟨y', hy', hyy⟩ : y.1 ∈ W := hsub hy
      rwa [← Subtype.ext hyy]
  have hpre : PreconnectedSpace (Quot R) := preconnectedSpace_iff_clopen.2 fun V hV => by
    by_cases h : Quot.mk R ⟨x₀, hx₀⟩ ∈ V
    · exact Or.inr (key V hV h)
    · exact Or.inl (compl_univ_iff.1 (key Vᶜ hV.compl h))
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨Quot.mk R ⟨x₀, hx₀⟩⟩ }

theorem sym2_map_val_iff {c : X.PieceIdx} (x y : X.pieceSet c) :
    s(x, y) ∈ {p : Sym2 (X.pieceSet c) | p.map Subtype.val ∈ X.nodes} ↔ s(x.1, y.1) ∈ X.nodes := Iff.rfl

/-- **The piece `c` as a connected noded surface.** -/
def piece (c : X.PieceIdx) : NodalSurface 0 where
  S := X.pieceSet c
  cpt := isCompact_iff_compactSpace.1 (X.isClopen_piece c).1.isCompact
  j := opensACS X.j (X.pieceSet c)
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := {p | p.map Subtype.val ∈ X.nodes}
  finite_nodes := X.finite_nodes.preimage (Sym2.map.injective Subtype.val_injective).injOn
  not_diag _ hp h := X.not_diag _ hp ((Sym2.isDiag_map Subtype.val_injective).2 h)
  disjoint _ hp _ hq x hxp hxq := Sym2.map.injective Subtype.val_injective
    (X.disjoint _ hp _ hq x.1 (Sym2.mem_map.2 ⟨x, hxp, rfl⟩) (Sym2.mem_map.2 ⟨x, hxq, rfl⟩))
  marked_not_nodal i := i.elim0
  connected := X.piece_connected c

/-- The map `⊔ S_c → S`. -/
def pieceMap (x : Σ c, (X.piece c).S) : X.S := x.2.1

/-- The map `S → ⊔ S_c`. -/
def pieceInv (x : X.S) : Σ c, (X.piece c).S := ⟨X.pieceOf x, ⟨x, rfl⟩⟩

theorem pieceInv_eq {c : X.PieceIdx} (x : X.pieceSet c) : X.pieceInv x.1 = ⟨c, x⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain rfl : X.pieceOf x = c := hx
  rfl

/-- **`S` is the disjoint union of its connected pieces.** -/
def pieceIso : Iso (sigma X.piece) X where
  φ :=
    { toFun := X.pieceMap
      invFun := X.pieceInv
      left_inv := fun x => X.pieceInv_eq x.2
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_sigma_iff.2 fun c => contMDiff_subtype_val (U := X.pieceSet c)
      contMDiff_invFun := fun x => by
        have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : X.pieceSet (X.pieceOf x) => X.pieceInv y.1) ⟨x, rfl⟩ := by
          have : (fun y : X.pieceSet (X.pieceOf x) => X.pieceInv y.1) =
            Sigma.mk (β := fun c => (X.piece c).S) (X.pieceOf x) := funext fun y => X.pieceInv_eq y
          rw [this]
          exact contMDiff_sigmaMk (M := fun c => (X.piece c).S) (X.pieceOf x) _
        exact contMDiffAt_subtype_iff.1 h1 }
  holo x := by
    obtain ⟨c, x⟩ := x
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.pieceMap (⟨c, x⟩ : Σ c, (X.piece c).S) = ContinuousLinearMap.id ℝ E2 :=
      (mfderiv_sigma (M := fun c => (X.piece c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) X.pieceMap c x).trans
        (mfderiv_opens_val (U := X.pieceSet c) x)
    have h2 : (ContinuousLinearMap.id ℝ E2).comp (X.j.J x.1) = (X.j.J x.1).comp (ContinuousLinearMap.id ℝ E2) := by
      ext v; rfl
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L.comp (X.j.J x.1)) h).trans
      (h2.trans (congrArg (fun L : E2 →L[ℝ] E2 => (X.j.J x.1).comp L) h).symm)
  nodes := by
    ext p
    constructor
    · rintro ⟨_, ⟨c, q, hq, rfl⟩, rfl⟩
      have h : Sym2.map X.pieceMap (Sym2.map (Sigma.mk c) q) = Sym2.map Subtype.val q := Sym2.map_map ..
      exact (congrArg (· ∈ X.nodes) h).mpr hq
    · intro hp
      induction p using Sym2.inductionOn with
      | _ a b =>
        have hb : b ∈ X.pieceSet (X.pieceOf a) := (X.pieceOf_eq hp).symm
        exact ⟨_, ⟨X.pieceOf a, s(⟨a, rfl⟩, ⟨b, hb⟩), hp, rfl⟩, rfl⟩

/-- **Every noded surface is a finite disjoint union of connected noded surfaces.** -/
theorem exists_iso_sigma : ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0), Nonempty (Iso (sigma Y) X) :=
  ⟨X.PieceIdx, inferInstance, X.piece, ⟨X.pieceIso⟩⟩

end Pieces

/-! ## 5. Holomorphic charts, polar coordinates, classes of maps, integrals

The definitions of `GWMemoir/Skeleton.lean`, with the same formulas, for surfaces which need not be connected. -/

section Notions

variable (X : NodedSurface)

/-- The points of the nodal pairs. -/
def nodalPts : Set X.S := {x | ∃ p ∈ X.nodes, x ∈ p}

/-- A holomorphic chart `φ` with `φ(x) = 0`. -/
def IsHolChart (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) : Prop :=
  x ∈ φ.source ∧ φ x = 0 ∧ ∀ y ∈ φ.source, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y ∧
    ∀ v, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (X.j.J y v)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y v)

/-- Positive polar coordinates `σ(s, t) = φ⁻¹(e^{-2π(s+it)})`. -/
def polar (φ : OpenPartialHomeomorph X.S ℂ) (p : ℝ × ℝ) : X.S := φ.symm (expPolar p)

lemma polar_add_one (φ : OpenPartialHomeomorph X.S ℂ) (s t : ℝ) : X.polar φ (s, t + 1) = X.polar φ (s, t) := by
  rw [polar, polar, expPolar_add_one]

/-- `φ` is a holomorphic chart centred at `x`, and `σ(s, t)` is defined for `s ≥ s₀`. -/
def IsPolar (φ : OpenPartialHomeomorph X.S ℂ) (s₀ : ℝ) (x : X.S) : Prop :=
  X.IsHolChart φ x ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target

section Maps
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [TopologicalSpace R] [ChartedSpace F R]

/-- `u` is of class `(k, δ)` at `x`: `H^{k,δ}` in polar coordinates at `x` and in the chart of `R` at `u(x)`. -/
def IsClassNear (k : ℕ) (δ : ℝ) (u : X.S → R) (x : X.S) : Prop :=
  ∃ φ s₀, X.IsPolar φ s₀ x ∧
    (∀ p : ℝ × ℝ, s₀ ≤ p.1 → u (X.polar φ p) ∈ (extChartAt 𝓘(ℝ, F) (u x)).source) ∧
    ∀ ℓ : F →L[ℝ] ℝ, MemH k δ fun p => Real.smoothTransition (p.1 - s₀) *
      ℓ (extChartAt 𝓘(ℝ, F) (u x) (u (X.polar φ p)) - extChartAt 𝓘(ℝ, F) (u x) (u x))

/-- The point `κ(x) + ε(s, t - 1/2)` in the chart `κ` at `x`. -/
def place (x : X.S) (ε : ℝ) (p : ℝ × ℝ) : E2 :=
  extChartAt 𝓘(ℝ, E2) x x + ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2))

/-- `u` is of class `H^k_loc` near `x`. -/
def IsHlocNear (k : ℕ) (u : X.S → R) (x : X.S) : Prop :=
  ∃ ε > 0, (∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1/2) ^ 2 < 1/8 →
      X.place x ε p ∈ (extChartAt 𝓘(ℝ, E2) x).target ∧
      u ((extChartAt 𝓘(ℝ, E2) x).symm (X.place x ε p)) ∈ (extChartAt 𝓘(ℝ, F) (u x)).source) ∧
    ∀ ℓ : F →L[ℝ] ℝ, MemH k 0 fun p => Real.smoothTransition (2 - 16 * (p.1 ^ 2 + (p.2 - 1/2) ^ 2)) *
      ℓ (extChartAt 𝓘(ℝ, F) (u x) (u ((extChartAt 𝓘(ℝ, E2) x).symm (X.place x ε p))))

end Maps

/-- The integral of `σ` over the chart at `x₀`, with the orientation of `j`. -/
def chartIntegral (x₀ : X.S) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : ℝ :=
  ∫ y in (extChartAt 𝓘(ℝ, E2) x₀).target,
    let x := (extChartAt 𝓘(ℝ, E2) x₀).symm y
    let T := tangentCoordChange 𝓘(ℝ, E2) x₀ x x
    let Ti := tangentCoordChange 𝓘(ℝ, E2) x x₀ x
    (SignType.sign ((Ti (X.j.J x (T (EuclideanSpace.single 0 1)))) 1) : ℝ) *
      σ x (T (EuclideanSpace.single 0 1)) (T (EuclideanSpace.single 1 1))

/-- `∫_S σ`, with the orientation of `j`. -/
def surfaceIntegral (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : ℝ :=
  let ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose
  ∑ᶠ i : X.S, X.chartIntegral i fun y => ρ i y • σ y

end Notions

section OfNodal

variable {m : ℕ} (Y : NodalSurface m)

theorem ofNodal_isHolChart (φ : OpenPartialHomeomorph Y.S ℂ) (x : Y.S) :
    (ofNodal Y).IsHolChart φ x ↔ Y.IsHolChart φ x := Iff.rfl

theorem ofNodal_polar (φ : OpenPartialHomeomorph Y.S ℂ) : (ofNodal Y).polar φ = Y.polar φ := rfl

theorem ofNodal_surfaceIntegral (σ : Y.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    (ofNodal Y).surfaceIntegral σ = Y.surfaceIntegral σ := rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

theorem ofNodal_isClassNear (k : ℕ) (δ : ℝ) (u : Y.S → Q) (x : Y.S) :
    (ofNodal Y).IsClassNear (F := E) k δ u x ↔ Y.IsClassNear (E := E) k δ u x :=
  ⟨fun ⟨φ, s₀, h, h1, h2⟩ => ⟨φ, h.1, s₀, fun p hp => ⟨h.2 p hp, h1 p hp⟩, h2⟩,
    fun ⟨φ, h, s₀, h1, h2⟩ => ⟨φ, s₀, ⟨h, fun p hp => (h1 p hp).1⟩, fun p hp => (h1 p hp).2, h2⟩⟩

theorem ofNodal_isHlocNear (k : ℕ) (u : Y.S → Q) (x : Y.S) :
    (ofNodal Y).IsHlocNear (F := E) k u x ↔ Y.IsHlocNear (E := E) k u x := Iff.rfl

end OfNodal

/-! ## 6. Every surface is connected by suitable pairs of points

The holomorphic charts, the polar coordinates and the classes of maps do not depend on the nodal pairs. So for these
notions a surface `S` may be replaced by the same `S` with other nodal pairs, for which it is a `NodalSurface`. -/

section Connect

variable (X : NodedSurface)

theorem exists_two_points (x : X.S) : ∃ y ∈ connectedComponent x, y ≠ x := by
  by_contra! h
  have h1 : IsOpen ({x} : Set X.S) := by
    rw [show ({x} : Set X.S) = connectedComponent x from
      Subset.antisymm (singleton_subset_iff.2 mem_connectedComponent) fun y hy => h y hy]
    exact isOpen_connectedComponent
  have h2 := (chartAt E2 x).isOpen_image_of_subset_source h1 (singleton_subset_iff.2 (mem_chart_source E2 x))
  rw [image_singleton] at h2
  exact not_isOpen_singleton _ h2

theorem exists_connecting [Nonempty X.S] : ∃ D : Set (Sym2 X.S), D.Finite ∧ (∀ p ∈ D, ¬ p.IsDiag) ∧
    (∀ p ∈ D, ∀ q ∈ D, ∀ x, x ∈ p → x ∈ q → p = q) ∧ ConnectedSpace (Quot fun x y : X.S => s(x, y) ∈ D) := by
  have : DiscreteTopology (ConnectedComponents X.S) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents X.S) := finite_of_compact_of_discrete
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents X.S)
  have hP : ∀ i : Fin n, ∃ x y : X.S, x ≠ y ∧ e (ConnectedComponents.mk x) = i ∧ e (ConnectedComponents.mk y) = i := by
    intro i
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm i)
    obtain ⟨y, hy, hyx⟩ := X.exists_two_points x
    exact ⟨x, y, hyx.symm, by rw [hx, e.apply_symm_apply],
      by rw [ConnectedComponents.coe_eq_coe'.2 hy, hx, e.apply_symm_apply]⟩
  choose P R hPR hP hR using hP
  have iP : ∀ {i j}, P i = P j → i = j := fun {i j} h => by rw [← hP i, h, hP]
  have iR : ∀ {i j}, R i = R j → i = j := fun {i j} h => by rw [← hR i, h, hR]
  have iPR : ∀ {i j}, P i ≠ R j := fun {i j} h => by
    have hij : i = j := by rw [← hP i, h, hR]
    subst hij; exact hPR i h
  set D : Set (Sym2 X.S) := {p | ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ p = s(R i, P j)} with hD
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · refine (Set.finite_range fun z : Fin n × Fin n => s(R z.1, P z.2)).subset ?_
    rintro p ⟨i, j, -, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro p ⟨i, j, -, rfl⟩ h
    exact iPR (Sym2.mk_isDiag_iff.1 h).symm
  · rintro p ⟨i, j, hij, rfl⟩ q ⟨i', j', hij', rfl⟩ x hx hx'
    have key : i = i' ∧ j = j' := by
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hx' with h | h
      · obtain rfl := iR h
        exact ⟨rfl, Fin.ext (by omega)⟩
      · exact absurd h.symm iPR
      · exact absurd h iPR
      · obtain rfl := iP h
        exact ⟨Fin.ext (by omega), rfl⟩
    rw [key.1, key.2]
  · have hpre : PreconnectedSpace (Quot fun x y : X.S => s(x, y) ∈ D) := by
      refine preconnectedSpace_iff_clopen.2 fun V hV => ?_
      have hW : IsClopen (Quot.mk (fun x y : X.S => s(x, y) ∈ D) ⁻¹' V) := hV.preimage continuous_quot_mk
      set W := Quot.mk (fun x y : X.S => s(x, y) ∈ D) ⁻¹' V with hWdef
      have hcomp : ∀ {x y : X.S}, e (ConnectedComponents.mk x) = e (ConnectedComponents.mk y) → (x ∈ W ↔ y ∈ W) := by
        intro x y h
        have h' := ConnectedComponents.coe_eq_coe.1 (e.injective h)
        constructor
        · intro hx
          exact hW.connectedComponent_subset hx (h' ▸ mem_connectedComponent)
        · intro hy
          exact hW.connectedComponent_subset hy (h' ▸ mem_connectedComponent)
      have hstep : ∀ i j : Fin n, (j : ℕ) = i + 1 → (R i ∈ W ↔ R j ∈ W) := by
        intro i j hij
        have h1 : (Quot.mk (fun x y : X.S => s(x, y) ∈ D) (R i)) = Quot.mk _ (P j) := Quot.sound ⟨i, j, hij, rfl⟩
        have h2 : R i ∈ W ↔ P j ∈ W := by rw [hWdef, mem_preimage, mem_preimage, h1]
        exact h2.trans (hcomp (by rw [hP, hR]))
      have hall : ∀ m : ℕ, ∀ hm : m < n, ∀ h0 : 0 < n, (R ⟨0, h0⟩ ∈ W ↔ R ⟨m, hm⟩ ∈ W) := by
        intro m
        induction m with
        | zero => exact fun _ _ => Iff.rfl
        | succ m ih => exact fun hm h0 => (ih (by omega) h0).trans (hstep ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl)
      have hxy : ∀ x y : X.S, x ∈ W → y ∈ W := by
        intro x y hx
        have h0 : 0 < n := (Nat.zero_le _).trans_lt (e (ConnectedComponents.mk x)).2
        refine (hcomp (hR (e (ConnectedComponents.mk y)))).1 ?_
        refine (hall _ (e (ConnectedComponents.mk y)).2 h0).1 ?_
        refine (hall _ (e (ConnectedComponents.mk x)).2 h0).2 ?_
        exact (hcomp (hR (e (ConnectedComponents.mk x)))).2 hx
      by_cases h : ∃ x, x ∈ W
      · obtain ⟨x, hx⟩ := h
        refine Or.inr (eq_univ_of_forall fun z => ?_)
        induction z using Quot.ind with
        | mk y => exact hxy x y hx
      · refine Or.inl (eq_empty_of_forall_notMem fun z => ?_)
        induction z using Quot.ind with
        | mk y => exact fun hy => h ⟨y, hy⟩
    exact { toPreconnectedSpace := hpre, toNonempty := ⟨Quot.mk _ (Classical.arbitrary X.S)⟩ }

/-- **`S` with other nodal pairs, for which it is connected**: the same surface and the same `j`. -/
def conn [Nonempty X.S] : NodalSurface 0 where
  S := X.S
  j := X.j
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := X.exists_connecting.choose
  finite_nodes := X.exists_connecting.choose_spec.1
  not_diag := X.exists_connecting.choose_spec.2.1
  disjoint := X.exists_connecting.choose_spec.2.2.1
  marked_not_nodal i := i.elim0
  connected := X.exists_connecting.choose_spec.2.2.2

theorem conn_isHolChart [Nonempty X.S] (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) :
    X.conn.IsHolChart φ x ↔ X.IsHolChart φ x := Iff.rfl

theorem conn_surfaceIntegral [Nonempty X.S] (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    X.conn.surfaceIntegral σ = X.surfaceIntegral σ := rfl

end Connect

end NodedSurface

end SFT
