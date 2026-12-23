import GWMemoir.P1Hp4
import GWMemoir.P1Hf5
import GWMemoir.P1Hg4
import GWMemoir.P1Hh6
import GWMemoir.P1Ori17

/-!
# The points with a smooth domain in the charts at twisted nodal centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation) and Theorem 2.49 (the splicing cores), for stable maps of
genus `0` with three marked points and class `[ℙ¹]`.

The natural orientation (`GWMemoir.P1Hp3`) asks of a chart that the points with a nodal domain are
thin (`P1ohThin`).  Here this is shown for the charts at the twisted nodal centres: one ghost sphere
with two marked points (`p1hfUnif`), with three marked points (`p1hgUnif`), and the chain of three
spheres (`p1hhUnif`).

* `p1hxGl ob`: the points `x` for which the domain of `ob x` is `S²` with three marked points;
  `p1hxGl_iff_nodes`: for genus `0` these are the points with no node;
* `p1hx_thin_preimage`: thin complements pull back along open embeddings;
* **`p1hx_gl_hf`**, **`p1hx_gl_hg`**, **`p1hx_gl_hh`**: in the three charts these are the points
  with every gluing parameter `≠ 0`; `p1hx_hh_dom`: the number of nodes on the chain;
* **`p1hx_thin_hf`**, **`p1hx_thin_hg`**, **`p1hx_thin_hh`**: the points with a nodal domain are
  thin, with no condition besides those of the charts;
* **`p1hx_thin_of_emb`**, `p1hx_thin_bd`: the statement for a bundle chart with forms, over the
  chart itself or an open part of it; **`p1hx_thin_bd_hf`**, **`p1hx_thin_bd_hg`**,
  **`p1hx_thin_bd_hh`**: for all bundle data over the three charts in a family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Thin complements and open embeddings -/

/-- **Thin complements pull back along open embeddings.** -/
theorem p1hx_thin_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R : Set Y}
    (h : P1ohThin R) {e : X → Y} (he : Topology.IsOpenEmbedding e) : P1ohThin (e ⁻¹' R) where
  isOpen := h.isOpen.preimage he.continuous
  conn := by
    intro x W hW hxW
    obtain ⟨U, hU, hxU, hUW, hc⟩ := h.conn (e x) _ (he.isOpenMap W hW) ⟨x, hxW, rfl⟩
    refine ⟨e ⁻¹' U, hU.preimage he.continuous, hxU, fun y hy => ?_, ?_⟩
    · obtain ⟨z, hz, e1⟩ := hUW hy
      rwa [he.injective e1] at hz
    · rw [← preimage_inter]
      have hr : U ∩ R ⊆ range e := fun y hy => by
        obtain ⟨z, -, e1⟩ := hUW hy.1
        exact ⟨z, e1⟩
      exact ⟨hc.nonempty.preimage' hr,
        hc.isPreconnected.preimage_of_isOpenMap he.injective he.isOpenMap hr⟩

/-! ## 2. The points with a smooth domain -/

section Gl

variable {d : ℝ} {O : Type*} (ob : O → StableMap omS2 3 3 d)

/-- **The points with a smooth domain** of a family of stable maps. -/
def p1hxGl : Set O := {x | Nonempty ((ob x).dom.Iso sphere3)}

theorem p1hxGl_toB (A : P1zbB d) : p1hpGl A = p1hxGl A.ob := rfl

variable {ob}

/-- For genus `0` the domain is `S²` with three marked points iff it has no node. -/
theorem p1hxGl_iff_nodes {x : O} (hg : (ob x).dom.arithGenus = 0) :
    x ∈ p1hxGl ob ↔ (ob x).dom.nodes = ∅ :=
  ⟨fun ⟨φ⟩ => p1hp_nodes_of_iso φ, fun h => p1hs_dom_iso hg h⟩

variable [TopologicalSpace O]

/-- **Thinness for a bundle chart with forms over an open part of `O`**: if `e` is an open
embedding and `A.ob x ≅ ob (e x)`, the points of `A` with a nodal domain are thin. -/
theorem p1hx_thin_of_emb (h : P1ohThin (p1hxGl ob)) {A : P1zbB d} {e : A.O → O}
    (he : Topology.IsOpenEmbedding e) (hi : ∀ x, Nonempty ((A.ob x).Iso (ob (e x)))) :
    P1ohThin (p1hpGl A) := by
  have e1 : p1hpGl A = e ⁻¹' p1hxGl ob := by
    ext x
    obtain ⟨f⟩ := hi x
    exact ⟨fun ⟨φ⟩ => ⟨f.symm.φ.trans φ⟩, fun ⟨φ⟩ => ⟨f.φ.trans φ⟩⟩
  rw [e1]
  exact p1hx_thin_preimage h he

end Gl

/-- **Thinness for bundle data over a chart** is thinness for the objects of the chart. -/
theorem p1hx_thin_bd {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : (t4gCat Ob haut).Uniformizer} (h : P1ohThin (p1hxGl fun x => (Φ.obj x).1))
    (A : P1hmBd Φ) : P1ohThin (p1hpGl A.toB) := h

/-! ## 3. One ghost sphere with two marked points -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D)

/-- **The points with a smooth domain are the points with `a ≠ 0`.** -/
theorem p1hx_gl_hf : p1hxGl (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h) =
    {z | z.down.1.1 ≠ 0} := by
  ext z
  refine (p1hxGl_iff_nodes (p1hfObj_genus h z.down)).trans ⟨fun hn ha0 => ?_, (p1hf_dom h z.down).2⟩
  have h1 := (p1hf_dom h z.down).1 ha0
  change (p1hfObj h z.down).dom.nodes = ∅ at hn
  rw [hn, ncard_empty] at h1
  exact zero_ne_one h1

/-- **The points with a nodal domain are thin** in the chart at a ghost sphere with two marked
points. -/
theorem p1hx_thin_hf : P1ohThin (p1hxGl (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h)) := by
  rw [p1hx_gl_hf]
  exact p1hx_thin_preimage (p1ohThin_N hβ hA δ h0 hmono hD hG hσ hδ0 D.r)
    (Homeomorph.ulift.symm.isOpenEmbedding.comp
      ((p1hf_isOpen_old hA δ h0 hmono hD hG hσ hδ0 hβ D).comp Homeomorph.ulift.isOpenEmbedding))

/-- **Thinness for all bundle data over the chart in a family.** -/
theorem p1hx_thin_bd_hf (h1 : ∀ j, A.s0 j = 1) {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hs : p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h ⊆ ⋃ i, Ob i)
    {Φ : (t4gCat Ob haut).Uniformizer} (hΦ : Φ = t4gLiftU (hfin' := t4gOb_finite Ob haut) hs
      (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1)) (B : P1hmBd Φ) :
    P1ohThin (p1hpGl B.toB) := by
  subst hΦ
  exact p1hx_thin_bd (p1hx_thin_hf hA δ h0 hmono hD hG hσ hδ0 hβ h) B

end N

/-! ## 4. One ghost sphere with three marked points -/

section T

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

/-- **The points with a smooth domain are the points with `a ≠ 0`.** -/
theorem p1hx_gl_hg : p1hxGl (p1hgMap C hle hE hβ h) = {z | ∀ i, z.down.1.1.2 i ≠ 0} := by
  ext z
  refine (p1hxGl_iff_nodes (p1hgObj_genus h (p1hgParC hle hE z.down))).trans
    ⟨fun hn i hi => ?_, fun hi => (p1hg_dom C hle hE hβ h z.down).2 fun e => hi p1nbJ ?_⟩
  · have h1 := (p1hg_dom C hle hE hβ h z.down).1 (funext fun j => by
      rw [p1nb_fin_eq j, ← p1nb_fin_eq i]; exact hi)
    change (p1hgObj h (p1hgParC hle hE z.down)).dom.nodes = ∅ at hn
    rw [hn, ncard_empty] at h1
    exact zero_ne_one h1
  · rw [e]; rfl

/-- **The points with a nodal domain are thin** in the chart at a ghost sphere with three marked
points. -/
theorem p1hx_thin_hg : P1ohThin (p1hxGl (p1hgMap C hle hE hβ h)) := by
  rw [p1hx_gl_hg]
  exact p1ohThin_T hβ C isOpen_ball D.κ₀ D.r D.s

/-- **Thinness for all bundle data over the chart in a family.** -/
theorem p1hx_thin_bd_hg (h1 : ∀ j, (ntA2 C).s0 j = 1) {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hs : p1hgOb C hle hE hβ h ⊆ ⋃ i, Ob i)
    {Φ : (t4gCat Ob haut).Uniformizer} (hΦ : Φ = t4gLiftU (hfin' := t4gOb_finite Ob haut) hs
      (p1hgUnif C hle hE h1 hβ h)) (B : P1hmBd Φ) :
    P1ohThin (p1hpGl B.toB) := by
  subst hΦ
  exact p1hx_thin_bd (p1hx_thin_hg C hle hE hβ h) B

end T

/-! ## 5. The chain of three spheres -/

section C

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hhDat}
  (h : P1hhOK C D)

/-- **The nodes on the chain**: the domain has a node if `a₁ = 0` or `a₂ = 0`, and no node if both
are `≠ 0`. -/
theorem p1hx_hh_dom (q : p1hhO C hβ D) :
    (q.1.1.1 = 0 ∨ q.1.1.2 = 0 → (p1hhObj h q).dom.nodes.Nonempty) ∧
      (q.1.1.1 ≠ 0 → q.1.1.2 ≠ 0 → (p1hhObj h q).dom.nodes = ∅) := by
  refine ⟨fun h2 => ?_, fun h₁ h₂ => by rw [(p1hhObj_dom_u_11 h q h₁ h₂).1]; rfl⟩
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [(p1hhObj_dom_u_00 h q h₁ h₂).1]
      exact ⟨_, ⟨(0 : Fin 2), rfl⟩⟩
    · rw [(p1hhObj_dom_u_01 h q h₁ h₂).1]
      exact singleton_nonempty _
  · rw [(p1hhObj_dom_u_10 h q h₁ (h2.resolve_left h₁)).1]
    exact singleton_nonempty _

/-- **The points with a smooth domain are the points with `a₁, a₂ ≠ 0`.** -/
theorem p1hx_gl_hh : p1hxGl (p1hhMap C hβ h) = {z | z.down.1.1.1 ≠ 0 ∧ z.down.1.1.2 ≠ 0} := by
  ext z
  refine (p1hxGl_iff_nodes (p1hhObj_genus h z.down)).trans
    ⟨fun hn => ?_, fun hz => (p1hx_hh_dom C hβ h z.down).2 hz.1 hz.2⟩
  have key : ¬ (z.down.1.1.1 = 0 ∨ z.down.1.1.2 = 0) := fun h2 =>
    ((p1hx_hh_dom C hβ h z.down).1 h2).ne_empty hn
  exact not_or.1 key

/-- **The points with a nodal domain are thin** in the chart at the chain. -/
theorem p1hx_thin_hh : P1ohThin (p1hxGl (p1hhMap C hβ h)) := by
  rw [p1hx_gl_hh]
  exact p1hx_thin_preimage (p1ohThin_C hβ C D.r)
    (Homeomorph.ulift.symm.isOpenEmbedding.comp
      ((p1hh_isOpen_old C hβ D).comp Homeomorph.ulift.isOpenEmbedding))

/-- **Thinness for all bundle data over the chart in a family.** -/
theorem p1hx_thin_bd_hh (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hs : p1hhOb C hβ h ⊆ ⋃ i, Ob i)
    {Φ : (t4gCat Ob haut).Uniformizer} (hΦ : Φ = t4gLiftU (hfin' := t4gOb_finite Ob haut) hs
      (p1hhUnif C hβ h h1 hL)) (B : P1hmBd Φ) :
    P1ohThin (p1hpGl B.toB) := by
  subst hΦ
  exact p1hx_thin_bd (p1hx_thin_hh C hβ h) B

end C

end GWMemoir
