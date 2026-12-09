import GWMemoir.Torus4GlobUnion
import GWMemoir.Torus4Poly
import GWMemoir.Torus4NodeRelPoly

/-!
# One uniformizer construction on `Z_{0,4}(T^{2n})` in class `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9,
Proposition 3.10, Theorem 3.13 (p. 70), Theorems 3.22 and 1.6, read against the 2021 book,
Definition 19.1.3 and Theorems 19.2.2, 19.5.3, for the flat torus `Q = T^{2n} = E / Λ`
(`GWMemoir.TorusTarget`), genus `0`, four marked points and area `0`.

The family consists of

* the smooth chart `Ψ_sm` of `GWMemoir.Torus4Base` over the whole smooth stratum `ℂ \ {0, 1}`
  (`(κ, [ξ]) ↦ (S(κ), π ∘ ξ)`), and
* for finitely many points `q_j ∈ T^{2n}` and each of the splittings `12 | 34`, `13 | 24`,
  `14 | 23` (`t4gSigma`), the nodal chart `Ψ_{σ, q_j}` of `GWMemoir.Torus4NodeRel` (the glued maps
  `⊕_a exp_{q_j}(η)` over `O_{q_j}`, marked points relabelled by `σ`).

They are placed on the full subcategory of stable maps on the union of their images
(`GWMemoir.Torus4GlobUnion`).  Every object has only the identity as automorphism (Proposition 3.12
on each chart), every group is trivial, each `O` is second countable and the family is finite.  So
Proposition 3.10, the uniqueness in Theorem 3.13, `CSClosed`, `PointFinite`, second countability
(Theorem 1.6) and the faithfulness of the actions hold, and Theorem 3.13 is equivalent to the
local transition property of the pairs of distinct charts (`T4gLocalTrans`).

## What is formalized

* `T4gNode` (the data of one nodal chart), `t4gSigma`, `t4gOb`, `t4gUnif`; `t4g_haut` (only the
  identity as automorphism), `t4g_hsurj`, `t4g_hG`, `t4g_hSC`.
* `t4gZCat`, `t4gZUC`; **`t4gZ_theorem_3_13_iff`**, `t4gZ_csClosed`, `t4gZ_pointFinite`,
  **`t4gZ_theorem_1_6_sc`**, **`t4gZ_theorem_3_22_iff`**.
* **`memoir_polyfold_structure_torus4_glob`**: the local transition property of the pairs of
  distinct charts and Theorem 3.22 give the polyfold structure on `Z`.
* **`t4g_exists_nodes`**: for every finite family of points `q_j` there are nodal chart data at
  them.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The data -/

section Data

variable (L : TorusLattice E)

/-- **The data of one nodal chart** at `q ∈ T^{2n}`: an atlas at `φ_q(q)` with smooth neck charts,
gluing data, the standard neck charts and shifts `s₀ⱼ = 1` (`memoir_polyfold_structure_torus4_node`
provides them at every `q`). -/
structure T4gNode where
  /-- The base point. -/
  q : TorusQ L
  /-- The atlas at `φ_q(q)`. -/
  A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)
  hsm : NeckSmooth A
  /-- The gluing data. -/
  G : GlueDataN A
  hA : IsStdNeck A
  hG : GlueCharts A
  h1 : ∀ j, A.s0 j = 1

/-- **The three splittings**: `12 | 34` (`σ = 1`), `13 | 24` (`σ = (2 3)`), `14 | 23`
(`σ = (2 4)`); see `torus4Node_marked_component`, `torus4Node13_marked_component`,
`torus4Node14_marked_component`. -/
def t4gSigma : Fin 3 → Equiv.Perm (Fin 4) := ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 1 3]

/-- **Nodal chart data exist at every finite family of points.** -/
theorem t4g_exists_nodes (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) {N : ℕ} (qs : Fin N → TorusQ L) :
    ∃ c : Fin N → T4gNode L, ∀ j, (c j).q = qs j := by
  have h : ∀ j, ∃ c : T4gNode L, c.q = qs j := fun j => by
    obtain ⟨A, hsm, G, hA, hG, h1, -⟩ := memoir_polyfold_structure_torus4_node L J₀ hsq hskew (qs j)
    exact ⟨⟨qs j, A, hsm, G, hA, hG, h1⟩, rfl⟩
  choose c hc using h
  exact ⟨c, hc⟩

end Data

/-! ## 2. The family -/

section Family

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

/-- The stable maps in class `0` into `(T^{2n}, ω₀)` with four marked points, of class
`(3, δ₀)`, `δ₀ = π - 1/2`. -/
local notation "SM" => StableMap (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0)

/-- **The images of the charts**: `none` is the smooth chart, `some (s, j)` the nodal chart at
`q_j` with the splitting `t4gSigma s`. -/
def t4gOb : Option (Fin 3 × Fin N) → Set SM
  | none => torus4Ob torus4ΛStd torus4ΛStd_spec L hsq hskew As δs h0s hmonos (nodeWeights 0)
  | some (s, j) => t4nOb (torusOmega L J₀ hsq hskew) (c j).q (torus4NodeJ J₀ hsq) (c j).hsm
      (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff (t4gSigma s)

theorem t4gOb_fin : ∀ i, ∀ α ∈ t4gOb L hsq hskew As δs h0s hmonos c i,
    ∀ β ∈ t4gOb L hsq hskew As δs h0s hmonos c i, Finite (StableMap.Iso α β)
  | none => torus4Ob_finite
  | some (_, j) => t4nOb_finite (c j).h1

/-- **The charts**: the smooth chart and the nodal charts. -/
def t4gUnif : ∀ i, (gwSub (t4gOb L hsq hskew As δs h0s hmonos c i)
    (t4gOb_fin L hsq hskew As δs h0s hmonos c i)).Uniformizer
  | none => torus4Unif torus4ΛStd torus4ΛStd_spec L hsq hskew As δs h0s hmonos (nodeWeights 0)
  | some (s, j) => t4nUnif (torusOmega L J₀ hsq hskew) (c j).q (torus4NodeJ J₀ hsq) (c j).hsm
      (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff (c j).h1 (t4gSigma s)

/-- **Every object has only the identity as automorphism** (Proposition 3.12 on each chart). -/
theorem t4g_haut : ∀ α ∈ ⋃ i, t4gOb L hsq hskew As δs h0s hmonos c i,
    ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  rcases i with _ | ⟨s, j⟩
  · obtain ⟨⟨κ, x⟩, rfl⟩ := hi
    exact torus4StableMap_iso_eq _ _
  · obtain ⟨p, rfl⟩ := hi
    exact (t4n_proposition_3_12 _ _ (c j).h1 (p' := p)).2 g

theorem t4g_hsurj : ∀ i, ∀ α : (gwSub (t4gOb L hsq hskew As δs h0s hmonos c i)
    (t4gOb_fin L hsq hskew As δs h0s hmonos c i)).Obj,
    ∃ x, (t4gUnif L hsq hskew As δs h0s hmonos c i).obj x = α
  | none, α => torus4Unif_surjective α
  | some (_, j), α => t4nUnif_surjective (c j).h1 α

theorem t4g_hG : ∀ i, Subsingleton (t4gUnif L hsq hskew As δs h0s hmonos c i).G
  | none => inferInstanceAs (Subsingleton PUnit)
  | some _ => inferInstanceAs (Subsingleton PUnit)

theorem t4g_hSC : ∀ i, SecondCountableTopology (t4gUnif L hsq hskew As δs h0s hmonos c i).O
  | none => by
    let P := (torus4Unif torus4ΛStd torus4ΛStd_spec L hsq hskew As δs h0s hmonos
      (nodeWeights 0)).P
    have := P.metrizableSpace
    have : SeparableSpace (Torus4O torus4ΛStd L As δs h0s hmonos) :=
      torus4O_separable (Λ₀ := torus4ΛStd) (hΛ := torus4ΛStd_spec) (L := L) (hsq := hsq)
        (hskew := hskew) (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (d := nodeWeights 0)
    let _ := pseudoMetrizableSpaceUniformity (Torus4O torus4ΛStd L As δs h0s hmonos)
    have := pseudoMetrizableSpaceUniformity_countably_generated
      (Torus4O torus4ΛStd L As δs h0s hmonos)
    exact UniformSpace.secondCountable_of_separable (Torus4O torus4ΛStd L As δs h0s hmonos)
  | some (_, j) => by
    have := saQ_core (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (c j).hG Neck.isCutoff_stdCutoff
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

end Family

/-! ## 3. The category, the construction and the polyfold structure -/

section Glob

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

/-- **The full subcategory of stable maps on the images of the smooth and the nodal charts**
(the space `Z_{0,4}(T^{2n})` in class `0` covered by the family). -/
abbrev t4gZCat : GroupoidalCategory.{1} :=
  t4gCat (t4gOb L hsq hskew As δs h0s hmonos c) (t4g_haut L hsq hskew As δs h0s hmonos c)

/-- The charts on `t4gZCat`. -/
abbrev t4gZPsi (i : Option (Fin 3 × Fin N)) :
    (t4gZCat L hsq hskew As δs h0s hmonos c).Uniformizer :=
  t4gPsi _ _ (t4gOb_fin L hsq hskew As δs h0s hmonos c) (t4gUnif L hsq hskew As δs h0s hmonos c) i

/-- **The uniformizer construction on `Z_{0,4}(T^{2n})`**, `F(α) = {Ψ_i : Ψ_i is at α}`. -/
abbrev t4gZUC : (t4gZCat L hsq hskew As δs h0s hmonos c).UniformizerConstruction :=
  t4gUC _ _ (t4gOb_fin L hsq hskew As δs h0s hmonos c) (t4gUnif L hsq hskew As δs h0s hmonos c)

/-- **Core-smoothness on `Z_{0,4}(T^{2n})`**: openness of the domain of a germ. -/
abbrev t4gZCS : CSPred (t4gZUC L hsq hskew As δs h0s hmonos c) :=
  t4gCS _ _ (t4gOb_fin L hsq hskew As δs h0s hmonos c) (t4gUnif L hsq hskew As δs h0s hmonos c)

/-- **Memoir Proposition 3.10 on `Z_{0,4}(T^{2n})`.** -/
theorem t4gZ_hasClassUniformizers :
    (t4gZUC L hsq hskew As δs h0s hmonos c).HasClassUniformizers :=
  t4gHB (t4g_hsurj L hsq hskew As δs h0s hmonos c)

/-- **Memoir Theorem 3.13 on `Z_{0,4}(T^{2n})` is the local transition property of every pair of
charts**: near each of its points, `M(Ψ_i, Ψ_j)` is the graph of an sc-diffeomorphism between
open sets. -/
theorem t4gZ_theorem_3_13_iff :
    Theorem_3_13 (t4gZUC L hsq hskew As δs h0s hmonos c) (t4gZCS L hsq hskew As δs h0s hmonos c) ↔
      ∀ i j, T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
        (t4gZPsi L hsq hskew As δs h0s hmonos c j) :=
  t4g_theorem_3_13_iff (t4g_hG L hsq hskew As δs h0s hmonos c)

/-- **`CSClosed`** on `Z_{0,4}(T^{2n})`. -/
theorem t4gZ_csClosed :
    CSClosed (t4gZUC L hsq hskew As δs h0s hmonos c) (t4gZCS L hsq hskew As δs h0s hmonos c) :=
  t4g_csClosed

/-- **The family on `Z_{0,4}(T^{2n})` is point-finite.** -/
theorem t4gZ_pointFinite : PointFinite (t4gZUC L hsq hskew As δs h0s hmonos c) :=
  t4g_pointFinite

/-- **Memoir Theorem 1.6, second countability, on `Z_{0,4}(T^{2n})`**, for every transition
data. -/
theorem t4gZ_theorem_1_6_sc (T : (t4gZUC L hsq hskew As δs h0s hmonos c).TransitionData) :
    Theorem_1_6_sc _ T (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c) :=
  t4g_theorem_1_6_sc (t4g_hsurj L hsq hskew As δs h0s hmonos c)
    (t4g_hSC L hsq hskew As δs h0s hmonos c) T

/-- **Theorem 3.22 on `Z_{0,4}(T^{2n})` is the metrizability of `Z`, and its being `T₃`**, for
every transition data. -/
theorem t4gZ_theorem_3_22_iff (T : (t4gZUC L hsq hskew As δs h0s hmonos c).TransitionData) :
    (Theorem_3_22 _ T ↔ @MetrizableSpace _ ((basicOf _ T).natTop
      (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))) ∧
    (Theorem_3_22 _ T ↔ @T3Space _ ((basicOf _ T).natTop
      (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))) :=
  t4g_theorem_3_22_iff (t4g_hsurj L hsq hskew As δs h0s hmonos c)
    (t4g_hSC L hsq hskew As δs h0s hmonos c) T

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), for the smooth chart over `ℂ \ {0, 1}` and the nodal charts of the
three splittings at the points `q_j`: given the local transition property of every pair of
distinct charts (Theorem 3.13 for the mixed pairs, `T4gLocalTrans`) and Theorem 3.22 for the
resulting transition data, `Z` is metrizable, with (ZHOU), effective, with its polyfold class.
Proposition 3.10, the uniqueness in Theorem 3.13, `CSClosed`, `PointFinite`, second
countability and faithfulness are proved. -/
theorem memoir_polyfold_structure_torus4_glob
    (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
      (t4gZPsi L hsq hskew As δs h0s hmonos c j))
    (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c)
      (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL)
        t4g_csClosed t4g_pointFinite)) :
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          hL) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL)
        t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed
          t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) :=
  t4g_polyfold_structure (t4g_hsurj L hsq hskew As δs h0s hmonos c)
    (t4g_hSC L hsq hskew As δs h0s hmonos c) (t4g_hG L hsq hskew As δs h0s hmonos c) hL h322

end Glob

end GWMemoir
