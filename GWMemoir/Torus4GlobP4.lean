import GWMemoir.Torus4GlobP2

/-!
# The polyfold structure on `Z_{0,4}(T^{2n})` from the chart map of `12 | 34` alone

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 3.13 and 3.22,
for a common-atlas family of nodal charts `t4zFam c₀ qs` (`GWMemoir.Torus4GlobZ1`–`Z3`).

`memoir_polyfold_structure_torus4_glob_fam` assembles `Z_{0,4}(T^{2n})` from the chart map of
`12 | 34` (`T4gNodeSmSc`), the relabellings `T4gSmRel` of the smooth chart for `s = 1, 2`, and
properness near `a = 0` against the smooth chart (`T4gNodeProperZeroSm`).  The relabellings are
`t4gSmRel_one`, `t4gSmRel_two'`, and properness is `t4p_nodeProperZeroSm_all`
(`GWMemoir.Torus4GlobP2`), itself a consequence of `T4gNodeSmSc`.  So `T4gNodeSmSc` (or its
local form `T4gNodeSmScLoc`) is the only remaining input.

* **`memoir_polyfold_structure_torus4_glob_fam_sm`**, **`_fam_sm_loc`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Asm

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

local notation "CC" => t4zFam L c₀ qs

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0` for a common-atlas family, from
the chart map of `12 | 34` alone** (memoir Theorem 1.6 through `memoir_polyfold_structure`):
`memoir_polyfold_structure_torus4_glob_fam` with the relabellings `s = 1, 2` and properness near
`a = 0` against the smooth chart proved. -/
theorem memoir_polyfold_structure_torus4_glob_fam_sm
    (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos CC j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos CC).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart)))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_fam H0 (fun s _ => t4p_smRel_all s)
    (t4p_nodeProperZeroSm_all H0)

/-- **The same, from the local form `T4gNodeSmScLoc` of the chart map of `12 | 34`.** -/
theorem memoir_polyfold_structure_torus4_glob_fam_sm_loc
    (H0 : ∀ j, T4gNodeSmScLoc L hsq As δs h0s hmonos CC j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos CC).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart)))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_fam_sm fun j => t4g_nodeSmSc_of_loc hskew (H0 j)

end Asm

end GWMemoir
