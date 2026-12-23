import GWMemoir.G1XA5
import GWMemoir.G1XB4

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at the self-node of the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8
(p. 104), 4.23 (p. 118) and 4.25 (p. 121), at a constant map `u ≡ q` from the sphere with the
nodal pair `{e₂, -e₂}` and one marked point (`sphereNode`, arithmetic genus one), into any
manifold `Q` with an almost complex structure `J`.  Here `D` has index `0` and is not onto when
`Q` has positive dimension (`g1xb_node_not_onto`).

* **`g1xcNodeModel`**: the gluing family `T_a`, `|a| < ntSmA0 P`, at the self-node: `T_0 = D`,
  `T_a` is the filled section for `a ≠ 0`, sc-smooth in `(a, h)`, compact, each member sc-Fredholm
  of index `0`, and the kernel of `T_0` is the constants.
* **`g1xc_props_at`**: the four propositions for `(a, h) ↦ T_a h` in the coordinates at every
  `(a₀, h₀)`, `|a₀| < ntSmA0 P`, `h₀` smooth, and the index `2` of the linearizations.
* **`g1xc_exists`**: with all choices made, for every `J`, `q`; `g1xc_exists_torus`: the target
  `ℝ²/ℤ²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Any

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hS : g1xbStd A)
  (hδ : ∀ n, δ n < 2 * Real.pi) (J : AlmostComplexStructure E Q) (G : GlueDataN A)
  (hF : g1xbFar A) (hδ0 : 0 < δ 0)

local notation "PN" => g1xbNode J δ h0 hmono G hS hF hδ0 hδ

/-- **The node model at the self-node of the sphere**, of index `0`. -/
def g1xcNodeModel : G1xaNodeModel J (NTSmNode.hX PN) (NTSmNode.hsm PN) (NTSmNode.G PN) δ h0 hmono
    (NTSmNode.toNTSmPair PN).jx (NTSmNode.toNTSmPair PN).jy 0 :=
  (sub_self (finrank ℝ E : ℤ)) ▸
    g1xaNodeModel J δ h0 hmono PN (g1xbGlobal δ h0 hmono hS hδ J G hF hδ0)

/-- **Every member of the gluing family at the self-node is sc-Fredholm of index `0`.** -/
theorem g1xc_isScFredholm (a : ℂ) :
    IsScFredholm (ntSmGlueFam J δ h0 hmono PN a) ∧ scIndex (ntSmGlueFam J δ h0 hmono PN a) = 0 := by
  have h := g1xaGlueFam_isScFredholm J δ h0 hmono PN (g1xbGlobal δ h0 hmono hS hδ J G hF hδ0) a
  exact ⟨h.1, h.2.trans (sub_self _)⟩

/-- **The gluing family at the self-node is compact** at every `|a₀| < ntSmA0 P`, `a₀ = 0`
included (Memoir Proposition 4.23, bullet (3), and Proposition 5.5). -/
theorem g1xc_compact : LinFamCompact (ntSmGlueFam J δ h0 hmono PN) (ntSmA0 PN) :=
  g1xaGlueCompact J δ h0 hmono PN (g1xbGlobal δ h0 hmono hS hδ J G hF hδ0)

/-- **Memoir Propositions 4.7, 4.8, 4.23 and 4.25 at the self-node of the sphere**, for
`(a, h) ↦ T_a h` in the coordinates at `(a₀, h₀)`, with the index `2` of the linearizations. -/
theorem g1xc_props_at {a₀ : ℂ} (ha₀ : ‖a₀‖ < ntSmA0 PN)
    {h₀ : (sectionSc A δ h0 hmono (NTSmNode.hdS PN)) 0}
    (hh₀ : h₀ ∈ (sectionSc A δ h0 hmono (NTSmNode.hdS PN)).smooth) :
    P1NCProps (linFamU (sectionSc A δ h0 hmono (NTSmNode.hdS PN)) (ntSmA0 PN - ‖a₀‖))
      (fun p => ntSmGlueFam J δ h0 hmono PN (a₀ + p.1) 0 (h₀ + p.2))
      (linFamA (sectionSc A δ h0 hmono (NTSmNode.hdS PN)))
      (linFamH (sectionSc A δ h0 hmono (NTSmNode.hdS PN))) 2 := by
  have h := g1xa_props_at J δ h0 hmono PN (g1xbGlobal δ h0 hmono hS hδ J G hF hδ0) ha₀ hh₀
  rwa [sub_self, zero_add] at h

end Any

section Exists

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The statement at the self-node for `J` and `q`**: there are an atlas and data `P` at the
nodal pair `{e₂, -e₂}` such that every `T_a` is sc-Fredholm of index `0`, the family is compact,
and Propositions 4.7, 4.8, 4.23, 4.25 hold at every `(a₀, h₀)` with index `2`. -/
def G1xcNodeProps (J : AlmostComplexStructure E Q) (q : Q) : Prop :=
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => q))
      (P : NTSmNode J A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1),
      A.node P.jx = pt 2 ∧ A.node P.jy = -pt 2 ∧
      (∀ a, IsScFredholm (ntSmGlueFam J nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P a) ∧
        scIndex (ntSmGlueFam J nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P a) = 0) ∧
      LinFamCompact (ntSmGlueFam J nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P)
        (ntSmA0 P) ∧
      ∀ a₀ : ℂ, ‖a₀‖ < ntSmA0 P →
        ∀ h₀ ∈ (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P.hdS).smooth,
          P1NCProps
            (linFamU (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P.hdS)
              (ntSmA0 P - ‖a₀‖))
            (fun p => ntSmGlueFam J nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P
              (a₀ + p.1) 0 (h₀ + p.2))
            (linFamA (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P.hdS))
            (linFamH (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 P.hdS))
            2

/-- **The four propositions at the self-node, with all choices made**, for every `J` and `q`. -/
theorem g1xc_exists (J : AlmostComplexStructure E Q) (q : Q) : G1xcNodeProps J q := by
  obtain ⟨S⟩ := g1xb_summary J q
  refine ⟨S.A, S.P, S.node_x, S.node_y, fun a => ?_, g1xaGlueCompact J _ _ _ S.P S.glob,
    fun a₀ ha₀ h₀ hh₀ => ?_⟩
  · have h := g1xaGlueFam_isScFredholm J _ _ _ S.P S.glob a
    exact ⟨h.1, h.2.trans (sub_self _)⟩
  · have h := g1xa_props_at J _ _ _ S.P S.glob ha₀ hh₀
    rwa [sub_self, zero_add] at h

/-- **The target `T² = ℝ²/ℤ²`**: the data of `g1xc_exists` at every `q`. -/
theorem g1xc_exists_torus (q : TorusQ g1xbLattice) :
    G1xcNodeProps (torusJ g1xbLattice J0 (jE2.sq 0)) q :=
  g1xc_exists _ q

end Exists

end GWMemoir
