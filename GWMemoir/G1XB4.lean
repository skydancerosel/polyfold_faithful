import GWMemoir.G1XB3
import GWMemoir.TorusTarget

/-!
# The self-node: the cokernel of `D`, and the inputs with all choices made

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23, 4.25
(pp. 118–121), at a constant map `u ≡ q` from the sphere with one nodal pair `{e₂, -e₂}`
(`sphereNode`, arithmetic genus one).

* **`g1xb_node_finrank_coker`**: the cokernel of `D` on level `0` has dimension `dim E`;
  `g1xb_node_scIndex`: `D` has index `0`; **`g1xb_node_not_onto`**: `D` is not onto for `E ≠ 0`;
  **`g1xb_node_minimal`**: a finite-dimensional space of forms which together with the range of `D`
  spans the fibre has dimension at least `dim E`.
* **`G1xbSummary`**, **`g1xb_summary`**: for every manifold `Q` with an almost complex structure
  and every `q ∈ Q`, with the weights `nodeWeights`, an atlas, gluing data, the data at the node
  pair and `G1xGlobal` with `V = E` exist, and the statements above hold.
* The cases without hypotheses: **`g1xb_summary_plane`** (`Q = E = ℝ²`) and
  **`g1xb_summary_torus`** (`Q = ℝ²/ℤ²`), at every `q`; `g1xb_summary_stdTorus`
  (`Q = ℝ^{2n}/ℤ^{2n}`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cokernel at the self-node -/

section Coker

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}
  (J : AlmostComplexStructure E Q) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (G : GlueDataN A) (hS : g1xbStd A) (hF : g1xbFar A) (hδ0 : 0 < δ 0)
  (hδ : ∀ n, δ n < 2 * Real.pi)

/-- **The cokernel of `D` on level `0` has dimension `dim E`** at the self-node. -/
theorem g1xb_node_finrank_coker :
    Module.finrank ℝ ((fibreSc J A δ h0 hmono (g1xb_formsDense J hS hF δ h0 hmono)) 0 ⧸
      g1xbRg (g1xbNode J δ h0 hmono G hS hF hδ0 hδ)) = Module.finrank ℝ E :=
  g1xb_finrank_coker (g1xbGlobal δ h0 hmono hS hδ J G hF hδ0)

include hδ0 hδ in
/-- **The index of `D` is `0`** at the self-node: `dim E` for the kernel, `dim E` for the
cokernel. -/
theorem g1xb_node_scIndex :
    scIndex (ntCrSc J g1xb_chartsOnto (g1xb_neckSmooth hS) G δ h0 hmono
      (g1xb_sectionsDense hS hF δ h0 hmono) (g1xb_formsDense J hS hF δ h0 hmono)) = 0 :=
  (g1xb_scIndex (g1xbGlobal δ h0 hmono hS hδ J G hF hδ0) ⟨_, rfl⟩).trans (sub_self _)

/-- **`D` is not onto** at the self-node, for `E ≠ 0`. -/
theorem g1xb_node_not_onto [Nontrivial E] {P : NTSmNode J A δ h0 hmono}
    (hP : P = g1xbNode J δ h0 hmono G hS hF hδ0 hδ) :
    ¬ Surjective (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0) := by
  have Gl : G1xGlobal J δ h0 hmono P E := hP ▸ g1xbGlobal δ h0 hmono hS hδ J G hF hδ0
  exact g1xb_not_onto Gl

/-- **`dim V ≥ dim E` for every space of forms** `W' v`, `v ∈ V`, which together with the range of
`D` spans the fibre on level `0`. -/
theorem g1xb_node_minimal {P : NTSmNode J A δ h0 hmono}
    (hP : P = g1xbNode J δ h0 hmono G hS hF hδ0 hδ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W' : V →ₗ[ℝ] (fibreSc J A δ h0 hmono P.hdF) 0)
    (h : ∀ y, ∃ x v, ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 x + W' v = y) :
    Module.finrank ℝ E ≤ Module.finrank ℝ V := by
  have Gl : G1xGlobal J δ h0 hmono P E := hP ▸ g1xbGlobal δ h0 hmono hS hδ J G hF hδ0
  exact g1xb_finrank_le Gl W' h

end Coker

/-! ## 2. All choices made -/

section Summary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The data and the inputs on `D` at the self-node along `u ≡ q`**, with the weights
`nodeWeights`: an atlas with two necks in the stereographic charts at `±e₂`, the data `P` at the
node pair `{e₂, -e₂}`, the forms `W e`, `e ∈ E`, with `G1xGlobal`, the dimension of the cokernel of
`D`, the index, and the least dimension of a space of forms which completes the range of `D`. -/
structure G1xbSummary (J : AlmostComplexStructure E Q) (q : Q) where
  A : SectionAtlas (E := E) sphereNode (fun _ => q)
  two : A.nn = 2
  std : g1xbStd A
  far : g1xbFar A
  P : NTSmNode J A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  node_x : A.node P.jx = pt 2
  node_y : A.node P.jy = -pt 2
  glob : G1xGlobal J nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P E
  coker : Module.finrank ℝ ((fibreSc J A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    P.hdF) 0 ⧸ g1xbRg P) = Module.finrank ℝ E
  index : scIndex (ntCrSc J P.hX P.hsm P.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    P.hdS P.hdF) = 0
  not_onto : Nontrivial E → ¬ Surjective (ntCrSc J P.hX P.hsm P.G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 P.hdS P.hdF 0)
  minimal : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W' : V →ₗ[ℝ] (fibreSc J A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P.hdF) 0),
    (∀ y, ∃ x v, ntCrSc J P.hX P.hsm P.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      P.hdS P.hdF 0 x + W' v = y) → Module.finrank ℝ E ≤ Module.finrank ℝ V

/-- **The summary**: the data and the inputs on `D` exist at the self-node, for every manifold `Q`
with an almost complex structure `J` and every `q ∈ Q`. -/
theorem g1xb_summary (J : AlmostComplexStructure E Q) (q : Q) : Nonempty (G1xbSummary J q) := by
  obtain ⟨A, h2, hS, hF⟩ := g1xb_exists_atlas (E := E) q
  obtain ⟨G⟩ := g1xb_nonempty_glue hS hF
  obtain ⟨hδ0, hmono, hδ⟩ := nodeWeights_spec
  exact ⟨{
    A := A
    two := h2
    std := hS
    far := hF
    P := g1xbNode J nodeWeights hδ0.le hmono G hS hF hδ0 hδ
    node_x := g1xb_node_jx A
    node_y := g1xb_node_jy A
    glob := g1xbGlobal nodeWeights hδ0.le hmono hS hδ J G hF hδ0
    coker := g1xb_node_finrank_coker J hδ0.le hmono G hS hF hδ0 hδ
    index := g1xb_node_scIndex J hδ0.le hmono G hS hF hδ0 hδ
    not_onto := fun _ => g1xb_node_not_onto J hδ0.le hmono G hS hF hδ0 hδ rfl
    minimal := fun _ _ _ _ => g1xb_node_minimal J hδ0.le hmono G hS hF hδ0 hδ rfl }⟩

/-- **The plane as target**: `E = Q = ℝ²` with the standard complex structure, at every `q`. -/
theorem g1xb_summary_plane (q : E2) : Nonempty (G1xbSummary jE2 q) := g1xb_summary jE2 q

/-- **The integer lattice of `ℝ²`**, with `E2 = EuclideanSpace ℝ (Fin 2)`. -/
def g1xbLattice : TorusLattice E2 where
  Λ :=
    { carrier := {v | ∀ p, ∃ z : ℤ, v p = z}
      add_mem' := fun {a b} ha hb p => by
        obtain ⟨z, hz⟩ := ha p
        obtain ⟨z', hz'⟩ := hb p
        exact ⟨z + z', by simp [hz, hz']⟩
      zero_mem' := fun p => ⟨0, by simp⟩
      neg_mem' := fun {a} ha p => by
        obtain ⟨z, hz⟩ := ha p
        exact ⟨-z, by simp [hz]⟩ }
  sep v hv h0 := by
    obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (PiLp.ext fun p => by simp [h p])
    obtain ⟨z, hz⟩ := hv p
    have hz0 : z ≠ 0 := by rintro rfl; exact hp (by simp [hz])
    have h1 : (1 : ℝ) ≤ ‖v p‖ := by
      rw [hz, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz0
    exact h1.trans (PiLp.norm_apply_le v p)

/-- **The flat torus `ℝ²/ℤ²` as target**, with the standard complex structure, at every `q`. -/
theorem g1xb_summary_torus (q : TorusQ g1xbLattice) :
    Nonempty (G1xbSummary (torusJ g1xbLattice J0 (jE2.sq 0)) q) := g1xb_summary _ q

/-- The flat torus `ℝ^{2n}/ℤ^{2n}` as target, at every `q`. -/
theorem g1xb_summary_stdTorus (n : ℕ) (q : TorusQ (stdLattice n)) :
    Nonempty (G1xbSummary (torusJ (stdLattice n) (stdJ n) (stdJ_sq n)) q) := g1xb_summary _ q

/-- `D` is not onto in the summary for `ℝ²`: `dim E = 2`, so the cokernel of `D` has
dimension `2`. -/
theorem g1xb_summary_plane_coker (q : E2) : ∃ S : G1xbSummary jE2 q,
    Module.finrank ℝ ((fibreSc jE2 S.A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      S.P.hdF) 0 ⧸ g1xbRg S.P) = 2 := by
  obtain ⟨S⟩ := g1xb_summary_plane q
  exact ⟨S, S.coker.trans (by simp)⟩

end Summary

end GWMemoir
