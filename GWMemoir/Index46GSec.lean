import GWMemoir.Index46GConst
import GWMemoir.NodeSecUnif
import GWMemoir.AreaSecUnif
import GWMemoir.AreaHSecUnif

/-!
# Orientations over the finite slices of non-constant sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, Theorem 4.6 (p. 101), on the slices of
the base built in `GWMemoir.NodeSecUnif`, `GWMemoir.AreaSecUnif` and `GWMemoir.AreaHSecUnif`: the
glued maps `⊕_a exp_u(η_{(c,θ)})` with `(a, c, θ) ∈ B_{1/2} × E × ℝ^N`.  These bases are
finite-dimensional manifolds (constant scale), so for every vector bundle GCT, every covering
family and every orientation `o` of `∂̄_J` on the representative built from the model functor
(the setting of `index_4_6_iff_fillerIndex`), the fibres `V(Γ_Ψ x)` are finite-dimensional
(`index46G_gw_fiber_finite`).  Here `∂̄_J` need not vanish; the sc⁺-sections of `o` are used.

## What is formalized (namespace `GWMemoir`)

* `index46GFinBase_nodeSecU`, `index46GFinBase_areaSecU`, `index46GFinBase_areaHSecU`: the
  uniformizers of the slices have finite-dimensional bases.
* **`index46G_nodeSec_fiber_finite`**, **`index46G_areaSec_fiber_finite`**,
  **`index46G_areaHSec_fiber_finite`**: an orientation forces finite-dimensional fibres.

## Reading

As for the constant maps (`GWMemoir.Index46GConst`), the fillings of `CRProps` on these slices
are not the models of `GWMemoir.Index46Models`, which live on the memoir's base of all sections
of class `(3, δ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory
  Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {J : AlmostComplexStructure E E} {k' : ℕ} {δ' : ℝ}

/-! ## The slice at the nodal constant map -/

section NodeSec

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {hδ : δ < 2 * Real.pi} {d : NodeSecData E}

theorem index46GFinBase_nodeSecU (α : (nodeSecCat om k hδ d).Obj)
    (Ψ : (nodeSecCat om k hδ d).Uniformizer) (hΨ : Ψ ∈ (nodeSecU om k hδ d).F α) :
    Index46GFinBase Ψ.P := by
  obtain rfl := mem_singleton_iff.1 hΨ
  exact index46GFinBase_manifold _

variable {V : (nodeSecGCT om k hδ d).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (nodeSecPC om k hδ d)} {h339 : Proposition_3_39 Fb}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}
  {L : StableMapLabel om m k δ (nodeSecCat om k hδ d)}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {h : CRProps Fb h339 ιV hd c}
  {o : OrientationRep (dbarSection nodeSecU_tangentFaithful nodeSecU_locallyFaithful Fb h339 ιV
    hd c h)}

/-- **An orientation over the slice `B_{1/2} × E × ℝ^N` forces finite-dimensional fibres.** -/
theorem index46G_nodeSec_fiber_finite
    (ho : o.a = sectionRepOfFunctor
      (gwStructure nodeSecU_tangentFaithful nodeSecU_locallyFaithful Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      FiniteDimensional ℝ (V.V (((nodeSecPC om k hδ d).modelFunctor
        ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) :=
  index46G_gw_fiber_finite (index46GFinBase_gw index46GFinBase_nodeSecU) ho

end NodeSec

/-! ## The slice of `GWMemoir.AreaSecUnif` -/

section AreaSec

variable {om : ConstSymp E} {k : ℕ} {δ : ℝ} {hδ : δ < 2 * Real.pi} {d : AreaSecData E}

theorem index46GFinBase_areaSecU (α : (areaSecCat om k hδ d).Obj)
    (Ψ : (areaSecCat om k hδ d).Uniformizer) (hΨ : Ψ ∈ (areaSecU om k hδ d).F α) :
    Index46GFinBase Ψ.P := by
  obtain rfl := mem_singleton_iff.1 hΨ
  exact index46GFinBase_manifold _

variable {V : (areaSecGCT om k hδ d).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (areaSecPC om k hδ d)} {h339 : Proposition_3_39 Fb}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}
  {L : StableMapLabel om.1 m k δ (areaSecCat om k hδ d)}
  {ιV : FibreRepresentation om.1 m k δ L V.toBanachFunctor J k' δ'}
  {hd : DbarInDom ιV} {h : CRProps Fb h339 ιV hd c}
  {o : OrientationRep (dbarSection areaSecU_tangentFaithful areaSecU_locallyFaithful Fb h339 ιV
    hd c h)}

/-- **An orientation over the slice of `AreaSecUnif` forces finite-dimensional fibres.** -/
theorem index46G_areaSec_fiber_finite
    (ho : o.a = sectionRepOfFunctor
      (gwStructure areaSecU_tangentFaithful areaSecU_locallyFaithful Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      FiniteDimensional ℝ (V.V (((areaSecPC om k hδ d).modelFunctor
        ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) :=
  index46G_gw_fiber_finite (index46GFinBase_gw index46GFinBase_areaSecU) ho

end AreaSec

/-! ## The slice of `GWMemoir.AreaHSecUnif` -/

section AreaHSec

variable {om : SymplecticForm E E} {k : ℕ} {δ : ℝ} {hk : 3 ≤ k} {d : AreaHSecData E k δ}

theorem index46GFinBase_areaHSecU (α : (areaHSecCat om k hk d).Obj)
    (Ψ : (areaHSecCat om k hk d).Uniformizer) (hΨ : Ψ ∈ (areaHSecU om k hk d).F α) :
    Index46GFinBase Ψ.P := by
  obtain rfl := mem_singleton_iff.1 hΨ
  exact index46GFinBase_manifold _

variable {V : (areaHSecGCT om k hk d).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (areaHSecPC om k hk d)} {h339 : Proposition_3_39 Fb}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}
  {L : StableMapLabel om m k δ (areaHSecCat om k hk d)}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {h : CRProps Fb h339 ιV hd c}
  {o : OrientationRep (dbarSection areaHSecU_tangentFaithful areaHSecU_locallyFaithful Fb h339
    ιV hd c h)}

/-- **An orientation over the slice of `AreaHSecUnif` forces finite-dimensional fibres.** -/
theorem index46G_areaHSec_fiber_finite
    (ho : o.a = sectionRepOfFunctor
      (gwStructure areaHSecU_tangentFaithful areaHSecU_locallyFaithful Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1) :
    ∀ x ∈ ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet,
      FiniteDimensional ℝ (V.V (((areaHSecPC om k hk d).modelFunctor
        ((ofProposition_3_39 Fb h339).modelBase c.Ψ)).obj x)) :=
  index46G_gw_fiber_finite (index46GFinBase_gw index46GFinBase_areaHSecU) ho

end AreaHSec

end GWMemoir
