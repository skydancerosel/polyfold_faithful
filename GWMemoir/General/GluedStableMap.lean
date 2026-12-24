import GWMemoir.General.GluedStability
import GWMemoir.General.ExponentialSection

/-!
# The glued stable map `(S_a, k_a, M_a, D_a, ⊕_a exp_u(η))`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, formula (3.2) and
Definition 3.9.

Let `α = (S, j, M, D, u)` be a stable map of class `(3, δ₀)`, `0 < δ₀ < 2π`, `k` a complex structure on `S` with
`k = j` on the discs `D_x`, inducing the orientation of `j`, `c` small plumbing parameters and `η` a
section along `u` of class `(3, δ₀)`, with equal values at the nodal pairs, small in the sense of
Definition 3.6 (2), (3), (5).

* **`gluedStableMap`**: `(S_c, k_c, M_c, D_c, ⊕_c exp_u(η))` is a stable map of class `(3, δ₀)`.
* `gluedStableMap_area`: its areas are sums of the areas of `u`.

The areas are nonnegative, since they are sums of areas of `u`; the stability condition holds, since a
component which is not stable has a constituent which is not stable, on which the area of `u` is
positive (`GluedStability`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q}

/-- **A map of class `(k, δ)` with the conditions on the areas is a stable map.** -/
def StableMap.ofMapClass (X : NodalSurface m) {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hδ : 0 ≤ δ)
    {u : X.S → Q} (hu : MapClass (E := E) k δ u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (h0 : ∀ x, 0 ≤ X.area om u x) (h1 : ∀ x, X.IsUnstableComponent x → 0 < X.area om u x) :
    StableMap om m k δ where
  dom := X
  u := u
  continuous := hu.continuous
  nodal := ((mapClass_iff hk hδ).1 hu).2.1
  regular := ((mapClass_iff hk hδ).1 hu).2.2
  matching := hm
  area_nonneg := h0
  stable := h1

section Glued

variable {δ₀ : ℝ} (α : StableMap om m 3 δ₀) (𝒟 : SmallDiskStructure α.dom) (L : LocalAddition E Q)
  (ψ : nodalPts α.dom → OpenPartialHomeomorph Q E) (β : ℝ → ℝ)

/-- **The conditions on `(c, k, η)`** under which `(S_c, k_c, M_c, D_c, ⊕_c exp_u(η))` is defined: long
necks, `k = j` on the discs and with the orientation of `j`, and `η` a section of class `(3, δ₀)`,
with equal values at the nodal pairs, with values in the domain of `exp` and small on the discs. -/
structure GlueAdmissible (c : PlumbingPar α.dom) (k : AlmostComplexStructure E2 α.dom.S)
    (η : Section E α.dom) : Prop where
  long : LongNecks c
  agrees : 𝒟.AgreesOn k
  orient : PreservesOrientation α.dom k
  sec : SecClass 3 δ₀ α.u η
  matching : IsMatchingSection α.dom η
  inDomain : InDomain L α.u η
  small : 𝒟.SmallOnDisks L ψ α.u η

variable {α 𝒟 L ψ β} {c : PlumbingPar α.dom} {k : AlmostComplexStructure E2 α.dom.S}
  {η : Section E α.dom} (h0 : 0 < δ₀) (h1 : δ₀ < 2 * Real.pi) (hβ : IsCutoff β)

include h0 h1 in
lemma GlueAdmissible.mapClass (h : GlueAdmissible α 𝒟 L ψ c k η) :
    MapClass (E := E) 3 δ₀ (expMap L α.u η) :=
  mapClass_expMap le_rfl (StableMap.mapClass le_rfl h0.le α) h.sec h.inDomain

include h0 h1 in
lemma GlueAdmissible.area (h : GlueAdmissible α 𝒟 L ψ c k η) (x : α.dom.S) :
    α.dom.area om (expMap L α.u η) x = α.dom.area om α.u x :=
  area_expMap le_rfl h0 h1.le (StableMap.mapClass le_rfl h0.le α) h.sec h.inDomain x

lemma GlueAdmissible.map_matching (h : GlueAdmissible α 𝒟 L ψ c k η) (x y : α.dom.S)
    (hxy : s(x, y) ∈ α.dom.nodes) : expMap L α.u η x = expMap L α.u η y :=
  expMap_matching α.matching h.matching x y hxy

/-- **Memoir (3.2), Definition 3.9: the stable map** `(S_c, k_c, M_c, D_c, ⊕_c exp_u(η))`.  For closed
surfaces without marked points the additivity of the genus for gluings to a torus is a hypothesis
(`TorusConstituents`, empty for `m ≥ 1`). -/
def gluedStableMap (hT : SmallDiskStructure.TorusConstituents α.dom)
    (h : GlueAdmissible α 𝒟 L ψ c k η) : StableMap om m 3 δ₀ :=
  StableMap.ofMapClass (𝒟.glueC c k h.agrees) le_rfl h0.le
    (SmallDiskStructure.mapClass_gluedMap h.agrees hβ (SmallDiskStructure.glueCharts_expMap h.small)
      h.long le_rfl (h.mapClass h0 h1))
    (SmallDiskStructure.gluedMap_matching h.agrees hβ
      (SmallDiskStructure.glueCharts_expMap h.small) h.map_matching)
    (SmallDiskStructure.area_gluedMap_nonneg h.agrees h.orient hβ
      (SmallDiskStructure.glueCharts_expMap h.small) h.long le_rfl h0 h1 (h.mapClass h0 h1)
      (fun x => h.map_matching _ _ (pair_mem x))
      fun x => by rw [h.area h0 h1]; exact α.area_nonneg x)
    fun ζ hζ => by
      obtain ⟨p, hp, hpu⟩ := SmallDiskStructure.exists_unstable_constituent hT hβ h.long ζ hζ
      exact SmallDiskStructure.area_gluedMap_pos h.agrees h.orient hβ
        (SmallDiskStructure.glueCharts_expMap h.small) h.long le_rfl h0 h1 (h.mapClass h0 h1)
        (fun x => h.map_matching _ _ (pair_mem x))
        (fun x => by rw [h.area h0 h1]; exact α.area_nonneg x) hp
        (by rw [h.area h0 h1]; exact α.stable p hpu)

variable {hT : SmallDiskStructure.TorusConstituents α.dom} (h : GlueAdmissible α 𝒟 L ψ c k η)

lemma gluedStableMap_dom : (gluedStableMap h0 h1 hβ hT h).dom = 𝒟.glueC c k h.agrees := rfl

lemma gluedStableMap_u :
    (gluedStableMap h0 h1 hβ hT h).u = 𝒟.gluedMap c β ψ (expMap L α.u η) := rfl

/-- **The area on a component is the sum of the areas of `u` on its constituents.** -/
theorem gluedStableMap_area (ζ : 𝒟.Glued c) :
    (𝒟.glueC c k h.agrees).area om (gluedStableMap h0 h1 hβ hT h).u ζ =
      areaOn α.dom om α.u (𝒟.part c ζ) := by
  refine (SmallDiskStructure.area_gluedMap h.agrees h.orient hβ
    (SmallDiskStructure.glueCharts_expMap h.small) h.long le_rfl h0 h1 (h.mapClass h0 h1)
      (fun x => h.map_matching _ _ (pair_mem x)) ζ).trans ?_
  exact areaOn_expMap le_rfl h0 h1.le (StableMap.mapClass le_rfl h0.le α) h.sec h.inDomain
    (SmallDiskStructure.isClopen_part ζ)

end Glued

end GWMemoir.General
