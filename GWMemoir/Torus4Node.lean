import GWMemoir.SaQUnif
import GWMemoir.TorusTarget

/-!
# The nodal chart of `Z_{0,4}(T^{2n})` in class `0`, partition `12 | 34`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing parameter
`a ∈ B_{1/2}` and the splicing core, Theorems 2.49, 2.50), Definition 3.9, Proposition 3.10,
Theorem 3.13 (p. 70), Theorems 3.22 and 1.6, read against the 2021 book, Definition 19.4.1 and
Theorems 19.2.2, 19.5.3; at the nodal constant map `u ≡ q` into the flat torus
`Q = T^{2n} = E / Λ` (`GWMemoir.TorusTarget`), with the family `saQUnif` of `GWMemoir.SaQUnif`.

## What is formalized

* `torus4NodeJ`: the constant almost complex structure `J₀` on the model space `E`.
* `torus4Node_exp`: on the torus the exponential map in the chart at `q` is the translation
  `v ↦ π(φ_q(q) + v)` for every `v ∈ E` (the chart inverse is `π` on all of `E`);
  `torus4Node_glued0`, `torus4Node_gluedSa`: the objects of the family are `π ∘ (glued maps into
  E)`, over `a = 0` and over `a ≠ 0`.
* `torus4Node_marked_inl`, `torus4Node_marked_inr`, **`torus4Node_marked_component`**: on the
  nodal domain `twoSpheres` (`a = 0`) the marked points `z₁, z₂` lie on the first sphere and
  `z₃, z₄` on the second; the node is `e₂` on each sphere.  So this is the chart of the boundary
  point `12 | 34` of `M̄_{0,4}`.
* **`memoir_polyfold_structure_torus4_node`**: for every lattice, every `J₀` with `J₀² = -1`
  skew-adjoint and every `q ∈ T^{2n}`, with `ω = ω₀` and the weights `δ_m = π - 1/(m+2)`: there
  are an atlas at `φ_q(q)` with the standard neck charts and shifts `s₀ⱼ = 1` and gluing data such
  that `O_q` has a point with `a ≠ 0`, every object represents `α_{(a,η)}` with area `0`,
  Proposition 3.12 holds, Theorem 3.13 with `CSClosed` and `PointFinite`, Theorems 3.22 and 1.6
  hold for every transition data, and `Z` has the polyfold structure; no named proposition.
* `memoir_polyfold_structure_torus4_node_std`: the same on the standard torus `ℝ^{2n} / ℤ^{2n}`.

## Readings

* `O_q` is the part of `O` whose sections stay in the chart at `q`.  On the torus that chart is
  the inverse of `π` on the ball `B(φ_q(q), 1/4)`, while `exp_q(v) = π(φ_q(q) + v)` is defined
  and smooth for every `v` (`torus4Node_exp`); the family is the memoir's at `u ≡ q`, cut to small
  `η` as in `GWMemoir.SaQFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The constant structure on `E` and the translations -/

section Transl

/-- **The constant almost complex structure `J₀` on the model space `E`.** -/
def torus4NodeJ (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    AlmostComplexStructure E E where
  J _ := J₀
  sq _ := hsq
  smooth x₀ := by
    rw [inTangentCoordinates_model_space]
    exact contMDiffAt_const

variable (L : TorusLattice E)

/-- **The translation local addition is global**: on `T^{2n}` the exponential map in the chart at
`q` is `v ↦ π(φ_q(q) + v)` for every `v ∈ E`. -/
theorem torus4Node_exp (q : TorusQ L) (v : E) :
    nodeQ_exp q v = torusPi L (nodeQ_c q + v) := by
  rw [nodeQ_exp, torus_extChart_symm, torus_chart_symm_apply]

/-- The objects over `a = 0` are `π ∘ (φ_q(q) + η)` on `S² ⊔ S²`. -/
theorem torus4Node_glued0 (q : TorusQ L) (η : twoSpheres.S → E) :
    nodeQ_glued0 q η = fun z => torusPi L (nodeQ_c q + η z) :=
  funext fun z => torus4Node_exp L q (η z)

/-- The objects over `a ≠ 0` are `π ∘ ⊕_a(φ_q(q) + η)` on `S_a`. -/
theorem torus4Node_gluedSa (q : TorusQ L) (β : ℝ → ℝ) (a : ℂ) (η : twoSpheres.S → E) :
    nodeQ_u q β a η = fun y => torusPi L (nodeSec_u β a (nodeQ_c q) η y) := by
  funext y
  rw [nodeQ_u, torus_extChart_symm, torus_chart_symm_apply]

end Transl

/-! ## 2. The marked points on the two components -/

section Marked

theorem torus4Node_marked_inl : twoSpheres.marked 0 = Sum.inl (pt 0) ∧
    twoSpheres.marked 1 = Sum.inl (pt 1) := ⟨rfl, rfl⟩

theorem torus4Node_marked_inr : twoSpheres.marked 2 = Sum.inr (pt 0) ∧
    twoSpheres.marked 3 = Sum.inr (pt 1) := ⟨rfl, rfl⟩

/-- **The splitting `12 | 34`**: on the nodal domain the marked point `z_{i+1}` lies on the first
sphere exactly when `i < 2`. -/
theorem torus4Node_marked_component (i : Fin 4) :
    twoSpheres.marked i ∈ range (Sum.inl : S2 → S22) ↔ (i : ℕ) < 2 := by
  fin_cases i
  · exact iff_of_true ⟨pt 0, rfl⟩ (by decide)
  · exact iff_of_true ⟨pt 1, rfl⟩ (by decide)
  · exact iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) (by decide)
  · exact iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) (by decide)

/-- The node joins `e₂` on the first sphere to `e₂` on the second. -/
theorem torus4Node_nodes :
    twoSpheres.nodes = {s(Sum.inl (pt 2), Sum.inr (pt 2))} := rfl

end Marked

/-! ## 3. The polyfold structure on the nodal chart -/

section Structure

variable (L : TorusLattice E) (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- **The polyfold structure on the nodal chart `12 | 34` of `Z_{0,4}(T^{2n})`** (memoir
Theorem 1.6 through `memoir_polyfold_structure`), with no named proposition: for every
`q ∈ T^{2n}`, with `ω = ω₀`, `J = J₀` and the weights `δ_m = π - 1/(m+2)`, there are an atlas at
`φ_q(q)` with the standard neck charts and shifts `s₀ⱼ = 1` and gluing data such that `O_q` has a
point with `a ≠ 0`, each object represents `α_{(a,η)}` with area `0`, Proposition 3.12 holds,
Theorem 3.13 holds with `CSClosed` and `PointFinite`, Theorems 3.22 and 1.6 hold for every
transition data, and `Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_torus4_node (q : TorusQ L) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      (∃ p : saQCore q (torus4NodeJ J₀ hsq) hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff, p.1.1 ≠ 0) ∧
      (∀ p : saQCore q (torus4NodeJ J₀ hsq) hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff,
        nodeQ_IsFam q Neck.stdCutoff (saQObj (torusOmega L J₀ hsq hskew) p) p.1.1
          (saQCore_half p) (saQEta p) ∧
        NodeQSmall q (saQEta p) ∧ SobInvSec 3 (nodeWeights 0) (saQEta p) ∧
        ∀ x, (saQObj (torusOmega L J₀ hsq hskew) p).dom.area (torusOmega L J₀ hsq hskew)
          (saQObj (torusOmega L J₀ hsq hskew) p).u x = 0) ∧
      (∀ p p' : saQCore q (torus4NodeJ J₀ hsq) hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff,
        Nonempty ((saQObj (torusOmega L J₀ hsq hskew) p).Iso
          (saQObj (torusOmega L J₀ hsq hskew) p')) → p = p') ∧
      Theorem_3_13 (saQU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1) (saQCS _) ∧
      CSClosed (saQU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1) (saQCS _) ∧
      PointFinite (saQU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1) ∧
      (∀ T, Theorem_3_22 (saQU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) T) ∧
      (∀ T, Theorem_1_6_sc (saQU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) T
        (saQU_hasClassUniformizers (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)) ∧
      SaSepPolyfold
        (saQU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1)
        (saQT (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1)
        (saQU_hasClassUniformizers (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) :=
  memoir_polyfold_structure_saQ_uncond (torusOmega L J₀ hsq hskew) (torus4NodeJ J₀ hsq) q

end Structure

/-- **The standard torus `ℝ^{2n} / ℤ^{2n}`**: the nodal chart `12 | 34` at every `q` has the
polyfold structure (the last clause of `memoir_polyfold_structure_torus4_node`). -/
theorem memoir_polyfold_structure_torus4_node_std (n : ℕ) (q : StdTorus n) :
    ∃ (A : SectionAtlas (E := StdE n) twoSpheres (fun _ => nodeQ_c (E := StdE n) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      SaSepPolyfold
        (saQU (stdTorusOmega n) q (torus4NodeJ (stdJ n) (stdJ_sq n)) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1)
        (saQT (stdTorusOmega n) q (torus4NodeJ (stdJ n) (stdJ_sq n)) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1)
        (saQU_hasClassUniformizers (stdTorusOmega n) q (torus4NodeJ (stdJ n) (stdJ_sq n)) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) := by
  obtain ⟨A, hsm, G, hA, hG, h1, -, -, -, -, -, -, -, -, h⟩ :=
    memoir_polyfold_structure_torus4_node (stdLattice n) (stdJ n) (stdJ_sq n) (stdJ_skew n) q
  exact ⟨A, hsm, G, hA, hG, h1, h⟩

end GWMemoir
