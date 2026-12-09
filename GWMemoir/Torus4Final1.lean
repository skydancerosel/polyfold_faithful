import GWMemoir.Torus4GlobR4e
import GWMemoir.Torus4GlobZ3
import GWMemoir.Torus4Gamma5

/-!
# `Z_{0,4}(T^{2n})`: the global construction from the per-chart statements

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6 (p. 7) and
§3.3 (Theorems 3.13 and 3.22, pp. 70–74), for the common-atlas family `t4zFam c₀ qs` of nodal
charts (`GWMemoir.Torus4GlobZ1`).

The relabellings of the smooth chart are proved (`t4gSmRel_one`, `t4gSmRel_two'`), the
transitions between nodal charts of one splitting and properness among them are proved for a
common-atlas family (`t4z_sameZero`, `t4z_properZeroSame`).  What remains of the global
construction are the two per-chart statements

* `T4gNodeSmSc` (the chart map of `12 | 34` into the smooth chart over `a ≠ 0`), and
* `T4gNodeProperZeroSm` (properness near `a = 0` against the smooth chart).

## What is formalized

* `t4f_smRel`: `T4gSmRel s` for `s ≠ 0`; `t4f_chartE`: `T4gNodeChartE` for every nodal chart.
* **`t4fHL`**: the local transition property of every pair of distinct charts (the input `hL`
  of Theorem 3.13); **`t4fH322`**: Theorem 3.22 for its transition data (the input `h322`).
* `t4fTF`, `t4fLF`: tangent and local faithfulness (trivial isotropy).
* `t4fGCT`, `t4fSZ`: the GCT and the polyfold construction of `Z_{0,4}(T^{2n})`.
* **`memoir_polyfold_structure_torus4_final`**: the polyfold structure from `T4gNodeSmSc` and
  `T4gNodeProperZeroSm` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Rung

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

local notation "CC" => t4zFam L c₀ qs

variable (L As δs h0s hmonos) in
/-- **The relabellings of the smooth chart**: `T4gSmRel s` for `s = 1` (`z ↦ 1/z`) and `s = 2`
(the Möbius family of `14 | 23`). -/
theorem t4f_smRel : ∀ s : Fin 3, s ≠ 0 → T4gSmRel L As δs h0s hmonos s := by
  intro s hs
  fin_cases s
  · exact absurd rfl hs
  · exact t4gSmRel_one L As δs h0s hmonos
  · exact t4gSmRel_two' As δs h0s hmonos L

variable (hskew) in
/-- **The chart maps of all nodal charts into the smooth chart, with their ends**, from the chart
map of `12 | 34`. -/
theorem t4f_chartE (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j) :
    ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j :=
  t4g_nodeChartE_all_r' H0

variable (hskew) in
/-- **The input `hL` of Theorem 3.13 on `Z_{0,4}(T^{2n})`**: the local transition property of
every pair of distinct charts, from `T4gNodeSmSc`. -/
theorem t4fHL (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j) :
    ∀ i i', i ≠ i' → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos CC i)
      (t4gZPsi L hsq hskew As δs h0s hmonos CC i') :=
  t4z_hL_of_charts fun s j => (t4f_chartE hskew H0 s j).chart

/-- **The input `h322` on `Z_{0,4}(T^{2n})`**: Theorem 3.22 for the transition data of
Theorem 3.13, from `T4gNodeSmSc` and `T4gNodeProperZeroSm`. -/
theorem t4fH322 (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j) :
    Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos CC)
      (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite) :=
  t4z_theorem_3_22_of_charts (t4f_chartE hskew H0) P _

variable (L hsq hskew As δs h0s hmonos) in
/-- Tangent faithfulness on `Z_{0,4}(T^{2n})` (every isotropy group is trivial). -/
theorem t4fTF (c : Fin N → T4gNode L) :
    ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj),
      ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α, ∀ y : Ψ.P.SmoothLevel,
        IsTangentFaithfulAt Ψ y :=
  t4g_tangentFaithful (t4g_hG L hsq hskew As δs h0s hmonos c)

variable (L hsq hskew As δs h0s hmonos) in
/-- Local faithfulness on `Z_{0,4}(T^{2n})`. -/
theorem t4fLF (c : Fin N → T4gNode L) :
    ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj),
      ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F α, IsLocallyFaithful Ψ :=
  t4g_locallyFaithful (t4g_hG L hsq hskew As δs h0s hmonos c)

/-- **The GCT `Z_{0,4}(T^{2n})`** (memoir Theorem 1.6 through `gwGCT`), for a common-atlas
family, from `T4gNodeSmSc` and `T4gNodeProperZeroSm`. -/
abbrev t4fGCT (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j) : GCT.{1} :=
  gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC) (t4fHL hskew H0)) t4g_csClosed
    t4g_pointFinite (t4fH322 H0 P) (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos CC _)

/-- **The polyfold construction of `Z_{0,4}(T^{2n})`.** -/
abbrev t4fSZ (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j) :
    (t4fGCT H0 P).PolyfoldConstruction :=
  gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC) (t4fHL hskew H0)) t4g_csClosed
    t4g_pointFinite (t4fH322 H0 P) (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos CC _)

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), for a common-atlas family of nodal charts, from the two per-chart
statements `T4gNodeSmSc` (the chart map of `12 | 34` over `a ≠ 0`) and `T4gNodeProperZeroSm`
(properness near `a = 0` against the smooth chart): `Z` is metrizable, with (ZHOU), effective,
with its polyfold class. -/
theorem memoir_polyfold_structure_torus4_final
    (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j)
    (P : ∀ s j, T4gNodeProperZeroSm L hsq hskew As δs h0s hmonos CC s j) :
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos CC).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4fHL hskew H0)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC) (t4fHL hskew H0))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob L hsq hskew As δs h0s hmonos CC (t4fHL hskew H0)
    (t4fH322 H0 P)

end Rung

end GWMemoir
