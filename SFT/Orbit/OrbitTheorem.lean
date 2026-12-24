import SFT.Orbit.OrbitCutoff
import SFT.Orbit.OrbitExample

/-!
# The M-polyfold of maps near a broken periodic orbit: the statements

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.1.3: Theorems 3.20 and 3.22, Propositions 3.23 and 3.25, with the
actions of Proposition 3.65.  This file collects the statements; the proofs are in the other files of this folder.

* **`theorem_3_20`** (= 3.57), **`theorem_3_22`** (= 3.64), **`proposition_3_23`**, **`proposition_3_25`**, **`proposition_3_65`**.
* **`theorem_3_20_choices`**: the structure does not depend on the choices in the proof: the parametrization `γ₀`, the averaging
  coordinate `Φ`, `U`, and the decorations `x̂₀`, `ŷ₀`; any other local coretractions for `⊕̄` give the same structure.
* `example`s: the hypotheses hold for `ℝᴺ`, `N ≥ 2`, all `T > 0`, `k ≥ 1`, all weights, and for a doubly covered circle in `ℝ²`.

## What to compare with the text

| here | text |
|---|---|
| `D : DiskPair` | the ordered disk pair `𝒟 = (D_x ⊔ D_y, (x, y))` |
| `o : WOrbitRN N` | the weighted periodic orbit `γ̄` in `ℝᴺ`: the class `[γ]`, `T > 0`, `k ≥ 1`, weights `0 < δ₀ < δ₁ < …` |
| `IsCutoff β` | `β(s) + β(-s) = 1`, `β(s) = 1` for `s ≤ -1`, `β' < 0` on `(-1, 1)` |
| `ZD D o`, `zdPolyfold D o` | the ssc-manifold `Z_D³(ℝ × ℝᴺ, γ̄)` of the pairs `(ũ^x, [x̂, ŷ], ũ^y)`; `m`-th level `(3 + m, δ_m)` |
| `XD D o hβ`, `xPolyfold D o hβ` | `X = (0,1) × Ẋ`, pairs `(r, (a, w))` with `w ∈ H³(Z_a)`, and its sc-manifold structure |
| `YD D o hβ`, `YD.node`, `YD.glued` | `Y = ({0} × Z_D) ⊔ X`, and the inclusions of the two parts |
| `vSet D o` | `V ⊂ [0,1) × Z_D`: `r = 0`, or `φ(r) + c^y - c^x > T φ(1/4)`, `φ(r) = e^{1/r} - e` |
| `aBar` | `a(r, u) = \|a\| · [x̂, ŷ]` with `T φ(\|a\|) = φ(r) + c^y - c^x` |
| `glueBar hβ` | `⊕̄ : V → Y` of Definition 3.19 |
| `yPolyfold D o hβ` | `Y_{D,φ}(ℝ × ℝᴺ, γ̄)` of Definitions 3.21, 3.63 |

The topology of `Y` is by definition the quotient topology of `⊕̄`.  The type `YD D o hβ` carries `β` in its name, because its topology and
structure are defined with `β`; the underlying set does not depend on `β`, and `cutoffChange hβ hβ'` is its identity map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} (D : DiskPair) (o : WOrbitRN N) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Theorem 3.20.**  The map `⊕̄ : V → Y` is an M-polyfold construction by the `⊕`-method:
1. the quotient topology of `⊕̄` on `Y` is metrizable;
2. every point of `Y` has an open neighbourhood `O` with a map `L : O → V` such that `⊕̄ ∘ L = id` and `L ∘ ⊕̄` is sc-smooth;
3. for the structure `yPolyfold` the map `⊕̄` is sc-smooth, and all such maps `L` are sc-smooth;
4. `yPolyfold` is the only structure for which `⊕̄` is sc-smooth and has local sc-smooth sections;
5. `r̄ ∘ ⊕̄ = pr₁`;
6. (Theorem 3.20 (1)) the degeneracy index is `1` if `r = 0` and `0` otherwise;
7. (Theorem 3.20 (2)) the structure is tame. -/
theorem theorem_3_20 :
    (IsQuotientMap (fun p : vSet D o => glueBar hβ p.1) ∧ TopologicalSpace.MetrizableSpace (YD D o hβ)) ∧
    (∀ y : YD D o hβ, ∃ (O : Set (YD D o hβ)) (L : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o), IsOpen O ∧ y ∈ O ∧
      (∀ y ∈ O, L y ∈ vSet D o ∧ glueBar hβ (L y) = y) ∧
      (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (L ∘ glueBar hβ) (vSet D o ∩ glueBar hβ ⁻¹' O)) ∧
    ((izPolyfold D o).IsScSmoothOn (yPolyfold D o hβ) (glueBar hβ) (vSet D o) ∧
      ∀ (O : Set (YD D o hβ)) (L : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o), IsOpen O →
        (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (L ∘ glueBar hβ) (vSet D o ∩ glueBar hβ ⁻¹' O) →
        (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) L O) ∧
    (∀ Q : MPolyfold (YD D o hβ), (izPolyfold D o).IsScSmoothOn Q (glueBar hβ) (vSet D o) →
      (∀ y, ∃ (O : Set (YD D o hβ)) (L : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o), y ∈ O ∧ Q.IsScSmoothOn (izPolyfold D o) L O ∧
        ∀ y ∈ O, L y ∈ vSet D o ∧ glueBar hβ (L y) = y) → (yPolyfold D o hβ).atlas.Equiv Q.atlas) ∧
    (∀ q, rBarY hβ (glueBar (D := D) (o := o) hβ q) = q.1) ∧
    (∀ y, (yPolyfold D o hβ).degIndex y = if (rBarY hβ y : ℝ) = 0 then 1 else 0) ∧
    (yPolyfold D o hβ).IsTame := by
  refine ⟨⟨isQuotientMap_glueBar hβ, inferInstance⟩, fun y => ?_,
    ⟨isScSmoothOn_glueBar hβ, fun O L hO hL => isScSmoothOn_of_coretraction hβ hO hL⟩,
    fun Q h1 h2 => yPolyfold_unique hβ h1 h2, rBarY_glueBar hβ, yPolyfold_degIndex hβ, yPolyfold_isTame hβ⟩
  obtain ⟨O, L, h1, h2, h3⟩ := exists_coretraction hβ y
  exact ⟨O, L, h2.isOpen, h1, h3, (isScSmoothOn_yd_iff hβ h2.isOpen).1 h2⟩

/-- **The choices in the proof of Theorem 3.20.**  For every parametrization `γ₀` of the orbit, every averaging coordinate `A = (Φ, U)` and
all decorations `x̂₀`, `ŷ₀`, the coretractions `K` on `W` and `H` on `X` are sc-smooth for `yPolyfold`, and every structure for which
`⊕̄`, `K` and `H` are sc-smooth is `yPolyfold`. -/
theorem theorem_3_20_choices {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec)
    (y₀ : D.Y.Dec) :
    ((yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) (corK hβ hγ₀ A) (wSet hβ hγ₀ A) ∧
      (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) (corHY hβ hγ₀ x₀ y₀) (range (YD.glued hβ))) ∧
    ∀ Q : MPolyfold (YD D o hβ), (izPolyfold D o).IsScSmoothOn Q (glueBar hβ) (vSet D o) →
      Q.IsScSmoothOn (izPolyfold D o) (corK hβ hγ₀ A) (wSet hβ hγ₀ A) →
      Q.IsScSmoothOn (izPolyfold D o) (corHY hβ hγ₀ x₀ y₀) (range (YD.glued hβ)) →
      (yPolyfold D o hβ).atlas.Equiv Q.atlas := by
  refine ⟨⟨isScSmoothOn_corK hβ hγ₀ A, isScSmoothOn_corHY hβ hγ₀ x₀ y₀⟩, fun Q h1 h2 h3 => yPolyfold_unique hβ h1 fun y => ?_⟩
  rcases (wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y) with h | h
  · exact ⟨_, _, h, h2, fun y _ => ⟨corK_mem_vSet hβ hγ₀ A y, glueBar_corK hβ hγ₀ A y⟩⟩
  · exact ⟨_, _, h, h3, fun y _ => corHY_mem hβ hγ₀ x₀ y₀ y⟩

/-- **Theorem 3.22.**
1. The topology of `Y` induces on `X` and on `∂Z` the original topologies.
2. The structure does not depend on the cut-off function: for two cut-off functions the identity of the set `Y` is an sc-diffeomorphism. -/
theorem theorem_3_22 :
    (IsEmbedding (YD.glued (D := D) (o := o) hβ) ∧ IsEmbedding (YD.node (D := D) (o := o) hβ)) ∧
    ∀ {β' : ℝ → ℝ} (hβ' : IsCutoff β'), (∀ u, cutoffChange hβ hβ' (YD.node hβ u) = YD.node (D := D) (o := o) hβ' u) ∧
      (∀ z : XD D o hβ, ∃ z' : XD D o hβ', cutoffChange hβ hβ' (YD.glued hβ z) = YD.glued hβ' z' ∧ z'.1 = z.1 ∧
        XDot.par hβ' z'.2 = XDot.par hβ z.2 ∧ XDot.map hβ' z'.2 = XDot.map hβ z.2) ∧
      (yPolyfold D o hβ).IsScDiffeoOn (yPolyfold D o hβ') (cutoffChange hβ hβ') (cutoffChange hβ' hβ) univ univ :=
  ⟨⟨(isOpenEmbedding_glued hβ).isEmbedding, (isClosedEmbedding_node hβ).isEmbedding⟩, fun hβ' => ⟨fun _ => rfl,
    fun z => ⟨cutoffChangeX hβ hβ' z, rfl, rfl, rfl, rfl⟩, isScDiffeoOn_cutoffChange hβ hβ'⟩⟩

/-- **Proposition 3.23.**
1. `X = {r̄ > 0}` is open and dense, and the inclusion is an sc-diffeomorphism of `X`, with its original structure, onto this subset.
2. `∂Z = {r̄ = 0}` is closed and a sub-M-polyfold, and `Z_D`, with its original structure, is sc-diffeomorphic to it by `u ↦ (0, u)`. -/
theorem proposition_3_23 :
    (range (YD.glued hβ) = {y : YD D o hβ | 0 < (rBarY hβ y : ℝ)} ∧ IsOpen (range (YD.glued (D := D) (o := o) hβ)) ∧
      Dense (range (YD.glued (D := D) (o := o) hβ)) ∧
      (xPolyfold D o hβ).IsScDiffeoOn (yPolyfold D o hβ) (YD.glued hβ) (toX hβ) univ (range (YD.glued hβ))) ∧
    (range (YD.node hβ) = {y : YD D o hβ | (rBarY hβ y : ℝ) = 0} ∧ IsClosed (range (YD.node (D := D) (o := o) hβ)) ∧
      ∃ h : (yPolyfold D o hβ).IsSubMPolyfold (range (YD.node hβ)),
        (zdPolyfold D o).IsScDiffeoOn (subPolyfold h) (fun u => ⟨YD.node hβ u, u, rfl⟩) (fun y => toZ hβ y.1) univ univ) :=
  ⟨⟨range_glued hβ, isOpen_range_glued hβ, denseRange_glued hβ, isScDiffeoOn_glued hβ⟩,
    range_node hβ, (isClosedEmbedding_node hβ).isClosed_range, isSubMPolyfold_node hβ, isScDiffeoOn_node hβ⟩

/-- **Proposition 3.25.**  The maps `r̄ : Y → [0,1)`, `ā_d : Y → [0,1/4) × 𝕊_{x,y}` and `ā = m ∘ ā_d : Y → 𝔹` are sc-smooth, and `r̄` is submersive.
On `𝔹` the statement is for the coordinates `|a| [x̂, ŷ] ↦ |a| e^{2πiϑ} ∈ ℂ` given by the decorations `x̂₀`, `ŷ₀`. -/
theorem proposition_3_25 :
    (yPolyfold D o hβ).IsScSmoothMap icoPolyfold (rBarY hβ) ∧
    (yPolyfold D o hβ).IsScSmoothMap (decPolyfold D) (aDecY hβ) ∧
    ((∀ y : YD D o hβ, GluePar.mk (aDecY hβ y).1 (aDecY hβ y).2 = aBarY hβ y) ∧ ∀ (x₀ : D.X.Dec) (y₀ : D.Y.Dec),
      (yPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) fun y => GluePar.coord x₀ y₀ (aBarY hβ y)) ∧
    IsSubmersive (yPolyfold D o hβ) icoPolyfold (rBarY hβ) :=
  ⟨isScSmoothMap_rBarY hβ, isScSmoothMap_aDecY hβ, ⟨mk_aDecY hβ, isScSmoothMap_coord_aBarY hβ⟩, isSubmersive_rBarY hβ⟩

/-- **Proposition 3.65 (1), (3).**  The action of `ℝ` by addition in the first component and the action of the automorphism group of the
disk pair are sc-smooth maps `ℝ × Y → Y`, `G × Y → Y`, and `⊕̄` is equivariant. -/
theorem proposition_3_65 :
    ((realPolyfold.prod (yPolyfold D o hβ)).IsScSmoothMap (yPolyfold D o hβ) (fun x : ℝ × YD D o hβ => x.1 +ᵥ x.2) ∧
      ∀ (c : ℝ), ∀ q ∈ vSet D o, glueBar hβ (q.1, c +ᵥ q.2) = c +ᵥ glueBar hβ q) ∧
    (((autPolyfold D).prod (yPolyfold D o hβ)).IsScSmoothMap (yPolyfold D o hβ) (fun x : D.Aut × YD D o hβ => x.1 • x.2) ∧
      ∀ (g : D.Aut), ∀ q ∈ vSet D o, glueBar hβ (q.1, g • q.2) = g • glueBar hβ q) :=
  ⟨⟨isScSmoothMap_vadd_yd hβ, fun c _ h => glueBar_vadd hβ c h⟩, isScSmoothMap_smul_yd hβ, fun g _ h => glueBar_smul hβ g h⟩

/-! ## Witnesses -/

/-- For all `N ≥ 2`, `T > 0`, `k ≥ 1` and all weights there are orbits, disk pairs and cut-off functions; `Y` is tame, and both parts of `Y` are
nonempty. -/
example {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) :
    (yPolyfold stdPair (exampleOrbitRN hN hT hk h0 hδ) isCutoff_stdCutoff).IsTame ∧
      (∃ y, (yPolyfold stdPair (exampleOrbitRN hN hT hk h0 hδ) isCutoff_stdCutoff).degIndex y = 1) ∧
      ∃ y, (yPolyfold stdPair (exampleOrbitRN hN hT hk h0 hδ) isCutoff_stdCutoff).degIndex y = 0 :=
  ⟨yPolyfold_isTame _, ⟨_, yPolyfold_degIndex_node _ zd_nonempty.some⟩, _,
    yPolyfold_degIndex_glued _ (⟨1 / 2, by norm_num, by norm_num⟩, Classical.arbitrary _)⟩

/-- The choices of the proof exist for the doubly covered circle, `k = 2`. -/
example : doubleCircle.k = 2 ∧ ∃ (γ₀ : S1 → RN 2) (hγ₀ : γ₀ ∈ doubleCircle.cls) (A : AveragingCoordinate (orbitLoop hγ₀)),
    (yPolyfold stdPair doubleCircle isCutoff_stdCutoff).IsScSmoothOn (izPolyfold stdPair doubleCircle)
      (corK isCutoff_stdCutoff hγ₀ A) (wSet isCutoff_stdCutoff hγ₀ A) ∧
    ∀ u, YD.node isCutoff_stdCutoff u ∈ wSet (D := stdPair) isCutoff_stdCutoff hγ₀ A := by
  obtain ⟨γ₀, hγ₀⟩ := doubleCircle.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) :=
    doubleCircle.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  exact ⟨rfl, γ₀, hγ₀, A, isScSmoothOn_corK _ hγ₀ A, node_mem_wSet _ hγ₀ A⟩

/-- Theorem 3.22 (2) for two different cut-off functions. -/
example : ∃ (β β' : ℝ → ℝ) (hβ : IsCutoff β) (hβ' : IsCutoff β'), β ≠ β' ∧
    (yPolyfold stdPair doubleCircle hβ).IsScDiffeoOn (yPolyfold stdPair doubleCircle hβ') (cutoffChange hβ hβ')
      (cutoffChange hβ' hβ) univ univ :=
  ⟨_, _, Trans257.cc257_isCutoff_alt, isCutoff_stdCutoff, Trans257.cc257_altCutoff_ne, isScDiffeoOn_cutoffChange _ _⟩

end SFT
