import GWMemoir.P1Ku1
import GWMemoir.P1Kv1
import GWMemoir.P1Kv19
import GWMemoir.P1Kv20

/-!
# The memoir's charts alone, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.10, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.  Let `δ` be
strictly increasing with `0 < δ₀` and all `δ_m < 2π`; `p1wtT.c δ hδ` is the constant `c` with the
weights `δ` (`GWMemoir.P1Wt3`).

* **`p1kvZ_memoir_weights`**: the memoir's charts at the centres which are `C^∞` on the components
  cover the space `Z` of all stable maps, and define the topology of Theorem 1.12 on it;
* **`p1kvZ_structure_weights`**: the polyfold structure on `Z` from these charts alone;
* **`p1kvC_weights`**: these charts exist at every smooth centre with two nodes, with no condition
  on the nodal values;
* `p1kvRound_weights`: at the smooth maps on `S²` the charts exist for the exponential map of the
  round metric.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kvFamA_structure

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kvFamA_id_chart

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kvC_exists

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **The memoir's charts of Definition 3.9 alone define the space `Z` of all stable maps, for every
sequence of weights** and every choice `B` of the tree charts.  The family `p1kjFamA` consists of
the charts `(a, η) ↦ ⊕_a exp_u(Θη)` at the centres `u` which are smooth on the components, for all
local additions `exp`, all charts at the nodal values in which `exp` is affine, all frames `Θ`, and
all radii for which the chart is the composition of an sc-diffeomorphism onto an open set with one
chart of `p1hiFam`; this is described at `p1kjZ_memoir_weights`.

1. the regularity of the objects is `(3, δ₀)`;
2. every stable map is isomorphic to a stable map in one of these charts;
3. countably many of these charts cover `Z`;
4. they are sc-smoothly compatible with each other;
5. the graphs of the isomorphisms are closed;
6. their topology is the topology of `Z` in Theorem 1.12.

The local addition is not fixed in advance: the one used near a stable map depends on it, since
`exp` has to be affine in charts at the nodal values; also in Definition 3.6 (3) the metric belongs
to the data at the centre. -/
theorem p1kvZ_memoir_weights (B : p1wtT.P1hiBase δ hδ) : p1wtT.p1zfd δ hδ = δ 0 ∧
    P1hmCov (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)) ∧
    P1hmCount (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)) ∧
    P1hmLoc (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)) ∧
    P1hmClosed (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)) ∧
    p1hmTop (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)) =
      p1wtT.p1kcTop δ hδ B (p1wtT.p1kdAll δ hδ B) := by
  obtain ⟨h1, -, -, h2, h3, h4⟩ :=
    p1wtT.p1kvFamA_all δ hδ (p1wtT.P1kdEx.nk δ hδ (p1wtT.p1kdEx_all δ hδ B))
  exact ⟨p1kh_zfd δ hδ, h2.cov, h2, h3, h4, h1⟩

/-- **The polyfold structure on `Z` from the memoir's charts alone, for every sequence of weights.**
The topology is metrizable, second countable and paracompact, each chart is an open embedding, there
are transition data, and for all transition data the conclusions of Theorem 3.22 hold and there is a
polyfold class. -/
theorem p1kvZ_structure_weights (B : p1wtT.P1hiBase δ hδ) :
    letI Φ := p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)
    Theorem_3_13 (p1hmUC Φ) (p1hmCS _) ∧
    (∀ j, @Topology.IsOpenEmbedding _ _ _ (p1hmTop Φ) (p1hmπ Φ j)) ∧
    @T3Space _ (p1hmTop Φ) ∧ @SecondCountableTopology _ (p1hmTop Φ) ∧
    @TopologicalSpace.MetrizableSpace _ (p1hmTop Φ) ∧ @ParacompactSpace _ (p1hmTop Φ) ∧
    Nonempty (p1hmUC Φ).TransitionData ∧
    ∀ T : (p1hmUC Φ).TransitionData, Theorem_3_22 (p1hmUC Φ) T ∧
      (basicOf _ T).natTop (p1hmHB (p1wtT.p1kv_cov δ hδ B _)) = p1hmTop Φ ∧
      ∃ hm : @TopologicalSpace.MetrizableSpace (p1wtT.p1hmZCat δ hδ).OrbitSpace
          ((basicOf _ T).natTop (p1hmHB (p1wtT.p1kv_cov δ hδ B _))),
        Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable
          (p1hmHB (p1wtT.p1kv_cov δ hδ B _)) hm).toGroupoidStr.OrbitSpace) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    p1wtT.p1kvFamA_structure δ hδ (p1wtT.P1kdEx.nk δ hδ (p1wtT.p1kdEx_all δ hδ B))
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun T => ?_⟩
  obtain ⟨a1, a2, hm, -, -, -, a3⟩ := h8 T
  exact ⟨a2, a1, hm, a3⟩

/-- **The memoir's charts at every smooth centre with two nodes**, for every sequence of weights:
after an automorphism `f` of the domain there are a local addition `L`, charts `ψ₁`, `ψ₂` at the
nodal values and a frame `Θ` such that the chart exists for all small radii.  The two nodal values
may be different. -/
theorem p1kvC_weights (B : p1wtT.P1hiBase δ hδ) (Q : p1wtT.P1hiExt δ hδ B) (m : Fin 3)
    (u : chain3.X.S → S2) (hreg : P1jcReg (chain3Dom (p1cdTau m)) 3 (δ 0) u)
    (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1cgCmp u i)) :
    ∃ (u' : chain3.X.S → S2) (f : (chain3Dom (p1cdTau m)).Iso (chain3Dom (p1cdTau m))),
      (∀ z : chain3.X.S, u' z = u (f.φ z)) ∧
      ∃ (L : LocalAddition E2 S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
        (Θ : chain3.X.S → E2 →L[ℝ] E2), P1kjCenC L u' Θ ψ₁ ψ₂ ∧
          ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
            ∃ Ψ, p1wtT.P1kjChartC δ hδ Q L u' Θ ψ₁ ψ₂ (p1cdTau m) r s Ψ := by
  have h : (p1wtT.P1hiBase.CC δ hδ B).δ 0 = δ 0 := p1kh_zfd δ hδ
  exact p1wtT.p1kvC_exists δ hδ B Q m u (by rw [h]; exact hreg) hm hA0 hA1 hA2 hs

/-- **The memoir's charts at the smooth maps on `S²` for the exponential map of the round
metric.** -/
theorem p1kvRound_weights {B : p1wtT.P1hiBase δ hδ} {Q : p1wtT.P1hiExt δ hδ B} (u : P1hsSm) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ Ψ, p1wtT.P1kjChartS δ hδ Q p1kvRound u r Ψ :=
  p1kjS_weights δ hδ p1kvRound u

end GWMemoir
