import GWMemoir.P1Kv12
import GWMemoir.P1Kv13
import GWMemoir.P1Kv18

/-!
# The memoir's charts alone cover the space of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Propositions 3.10, 3.12, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.

* **`p1kv_cov`**: every stable map is isomorphic to a stable map of a chart of the family
  `p1kjFamA`; all these charts have centres which are `C^∞` on the components.  By type of the
  domain: `p1kvS_cover`, `p1kvN_cover`, `p1kvT_cover`, `p1kvC_cover`.  The local addition of the
  chart depends on the stable map;
* **`p1kvFamA_all`**: the topology defined by the charts of `p1kjFamA` alone is the topology
  `p1kcTop B Q` of `Z`; countably many of these charts cover `Z`; they are sc-smoothly compatible,
  and the graphs of the isomorphisms are closed;
* **`p1kvFamA_structure`**: the polyfold structure on `Z` from the charts of `p1kjFamA` alone;
* **`p1kvFamA_id_chart`**: the identity of `Z` is a local sc-diffeomorphism between the two
  structures.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction

section Fam

variable (B : P1hiBase) (Q : P1hiExt B)

/-- **The memoir's charts cover the space of all stable maps** (Proposition 3.10): every stable map
is isomorphic to one of a chart of `p1kjFamA`. -/
theorem p1kv_cov : P1hmCov (p1kjFamA (B := B) (Q := Q)) := fun α => by
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  cases t with
  | sm =>
    obtain ⟨L, u, r, h, H⟩ := p1kvS_cover (B := B) (Q := Q) α ht
    exact ⟨.S L u r h, H _ h.choose_spec⟩
  | nod l =>
    obtain ⟨L, u, Θ, ψ, hC, r, s, h, H⟩ := p1kvN_cover (B := B) (Q := Q) α ht
    exact ⟨.NT (.N L u Θ ψ hC l r s h), H _ h.choose_spec⟩
  | trip =>
    obtain ⟨L, u, Θ, ψ, hC, l, κ₀, t, r, s, h, H⟩ := p1kvT_cover (B := B) (Q := Q) α ht
    exact ⟨.NT (.T L u Θ ψ hC l κ₀ t r s h), H _ h.choose_spec⟩
  | chain m =>
    obtain ⟨L, u, Θ, ψ₁, ψ₂, hC, r, s, h, H⟩ := p1kvC_cover (B := B) (Q := Q) α ht
    exact ⟨.C L u Θ ψ₁ ψ₂ hC _ r s h, H _ h.choose_spec⟩

variable {B Q}

/-- **The memoir's charts alone define the space of all stable maps**: for the family `p1kjFamA`,

1. the topology is the topology `p1kcTop B Q` of `Z`;
2. the groups are trivial and the domains second countable;
3. countably many charts cover `Z`;
4. all pairs of charts are sc-smoothly compatible;
5. the graphs of the isomorphisms are closed. -/
theorem p1kvFamA_all (hQ : P1kcNk Q) :
    p1hmTop (p1kjFamA (B := B) (Q := Q)) = p1kcTop B Q ∧
    (∀ j, Subsingleton (p1kjFamA (B := B) (Q := Q) j).G) ∧
    (∀ j, SecondCountableTopology (p1kjFamA (B := B) (Q := Q) j).O) ∧
    P1hmCount (p1kjFamA (B := B) (Q := Q)) ∧ P1hmLoc (p1kjFamA (B := B) (Q := Q)) ∧
    P1hmClosed (p1kjFamA (B := B) (Q := Q)) := by
  have hL := p1kc_loc hQ
  have hS := p1kjFamA_sub (B := B) (Q := Q)
  have hcov := p1kv_cov B Q
  have hL' : P1hmLoc (p1kjFamA (B := B) (Q := Q)) := fun i j =>
    p1hm_localTrans_iff.2 (p1kj_loc_newnew hL hS i j)
  have hG : ∀ j, Subsingleton (p1kjFamA (B := B) (Q := Q) j).G := fun j => (hS j).1
  have hSC : ∀ j, SecondCountableTopology (p1kjFamA (B := B) (Q := Q) j).O := fun j => by
    obtain ⟨-, i₀, -, τ, hτ, -⟩ := hS j
    have := p1hi_hSC B Q i₀
    exact hτ.isEmbedding.secondCountableTopology
  have hT : p1hmTop (p1kjFamA (B := B) (Q := Q)) = p1kcTop B Q :=
    p1hmTop_eq hcov (p1hi_cov B Q) (fun i j => p1hm_localTrans_iff.2 (p1kj_loc_new hL hS i j))
      fun i j => p1hm_localTrans_iff.2 (p1kj_loc_new hL hS j i).symm
  obtain ⟨-, -, hT3, hT2, -⟩ := p1kc_structure hQ
  have hct : P1hmCount (p1kjFamA (B := B) (Q := Q)) := by
    let _ := p1hmTop (p1kjFamA (B := B) (Q := Q))
    have : SecondCountableTopology p1hmZCat.OrbitSpace := by
      change @SecondCountableTopology _ (p1hmTop _)
      rw [hT]; exact hT2
    obtain ⟨T, hTc, hTu⟩ := isOpen_iUnion_countable
      (fun j => range (p1hmπ (p1kjFamA (B := B) (Q := Q)) j))
      fun j => (p1hm_isOpenEmbedding hG hL' j).isOpen_range
    refine ⟨T, hTc, fun α => ?_⟩
    obtain ⟨j₀, x₀, ⟨f₀⟩⟩ := hcov α
    have h1 : p1hmπ (p1kjFamA (B := B) (Q := Q)) j₀ x₀ ∈
        ⋃ j ∈ T, range (p1hmπ (p1kjFamA (B := B) (Q := Q)) j) := by
      rw [hTu]; exact mem_iUnion.2 ⟨j₀, x₀, rfl⟩
    obtain ⟨j, hj, x, hx⟩ := mem_iUnion₂.1 h1
    obtain ⟨g⟩ := p1hmπ_eq.1 hx
    exact ⟨j, hj, x, ⟨f₀.trans g.symm⟩⟩
  refine ⟨hT, hG, hSC, hct, hL', (p1hm_closed_iff_regular hG hL' hcov).2 ?_⟩
  rw [hT]
  exact @T3Space.toRegularSpace _ (p1hmTop _) hT3

/-- **The polyfold structure on the space of all stable maps from the memoir's charts alone.** -/
theorem p1kvFamA_structure (hQ : P1kcNk Q) :
    Theorem_3_13 (p1hmUC (p1kjFamA (B := B) (Q := Q))) (p1hmCS _) ∧
    (∀ i : P1kjIdxA B Q, @Topology.IsOpenEmbedding _ _ _ (p1hmTop (p1kjFamA (B := B) (Q := Q)))
      (p1hmπ p1kjFamA i)) ∧
    @T3Space _ (p1hmTop (p1kjFamA (B := B) (Q := Q))) ∧
    @SecondCountableTopology _ (p1hmTop (p1kjFamA (B := B) (Q := Q))) ∧
    @MetrizableSpace _ (p1hmTop (p1kjFamA (B := B) (Q := Q))) ∧
    @ParacompactSpace _ (p1hmTop (p1kjFamA (B := B) (Q := Q))) ∧
    Nonempty (p1hmUC (p1kjFamA (B := B) (Q := Q))).TransitionData ∧
    (∀ T : (p1hmUC (p1kjFamA (B := B) (Q := Q))).TransitionData,
      (basicOf _ T).natTop (p1hmHB (p1kv_cov B Q)) = p1hmTop (p1kjFamA (B := B) (Q := Q)) ∧
      Theorem_3_22 (p1hmUC (p1kjFamA (B := B) (Q := Q))) T ∧
      ∃ hm : @MetrizableSpace p1hmZCat.OrbitSpace ((basicOf _ T).natTop (p1hmHB (p1kv_cov B Q))),
      (basicOf _ T).IsZhou ∧ (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable (p1hmHB (p1kv_cov B Q))
        hm).toGroupoidStr.OrbitSpace)) ∧
    Nonempty (P1hmShr (p1kjFamA (B := B) (Q := Q))) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := p1kvFamA_all (B := B) (Q := Q) hQ
  exact p1hmZ_structure h1 h2 h3 h4 h5

/-- **The identity of `Z` in the memoir's charts and in the charts of `p1hiFam`** is given by
sc-diffeomorphisms between open sets: the two families define the same sc-structure. -/
theorem p1kvFamA_id_chart (hQ : P1kcNk Q) (j : P1kjIdxA B Q) (i : P1hiIdx B Q)
    (q : (p1kjFamA j).O) (q' : (p1hiFam i).O) (h : p1hmπ p1kjFamA j q = p1hmπ p1hiFam i q') :
    ∃ (V : Set (p1kjFamA j).O) (τ : (p1kjFamA j).O → (p1hiFam i).O)
      (g : (p1hiFam i).O → (p1kjFamA j).O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
      (p1kjFamA j).P.IsScDiffeoOn (p1hiFam i).P τ g V (τ '' V) ∧
      ∀ x ∈ V, p1hmπ p1kjFamA j x = p1hmπ p1hiFam i (τ x) := by
  obtain ⟨V, τ, g, hV, hq, h1, h2, h3⟩ :=
    p1kj_loc_new (p1kc_loc hQ) (p1kjFamA_sub (B := B) (Q := Q)) j i q q' (p1hm_π_iff.1 h)
  exact ⟨V, τ, g, hV, hq, h1, h3, fun x hx => p1hm_π_iff.2 (h2 x hx)⟩

end Fam

end GWMemoir
