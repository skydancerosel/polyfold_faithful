import GWMemoir.Torus4GlobF4
import GWMemoir.Torus4GlobP4

/-!
# The family form of Theorem 2.55 near the nodes, V: the chart map and the polyfold structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55,
p. 56), §3.3, Theorems 1.6, 3.13 and 3.22.

* **`t4k_fwdFam`**, **`t4k_invFam`**: `T4nFwdFam` and `T4nInvFam` at the node `j` from the two
  constant transfers `T4kTransOut`, `T4kTransIn` between the blocks of the nodal atlas
  `(c j).A` and those of the sphere atlas `As` (`GWMemoir.Torus4GlobF2`, `F4`).
* **`t4k_nodeSmSc`**: `T4gNodeSmSc` at the node `j` (`t4n_nodeSmSc`).
* **`memoir_polyfold_structure_torus4_glob_k`**: `memoir_polyfold_structure_torus4_glob_n` with
  `T4nFwdFam`, `T4nInvFam` replaced by the constant transfers.
* **`memoir_polyfold_structure_torus4_glob_fam_k`**: for a common-atlas family `t4zFam c₀ qs`,
  the polyfold structure from the constant transfers alone
  (`memoir_polyfold_structure_torus4_glob_fam_sm`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Node

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L} {j : Fin N}

/-- The transfer `T4kTransIn` at the node `j`. -/
abbrev T4kIn (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
    (hmonos : StrictMono δs) (c : Fin N → T4gNode L) (j : Fin N) : Prop :=
  T4kTransIn As δs h0s hmonos (c j).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1

/-- The transfer `T4kTransOut` at the node `j`. -/
abbrev T4kOut (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
    (hmonos : StrictMono δs) (c : Fin N → T4gNode L) (j : Fin N) : Prop :=
  T4kTransOut As δs h0s hmonos (c j).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1

/-- **`T4nFwdFam` from the constant transfer to the sphere atlas.** -/
theorem t4k_fwdFam (hT2 : T4kOut As δs h0s hmonos c j) : T4nFwdFam L As δs h0s hmonos c j :=
  fun _ ha₀ ha => t4k_fwdFam_core As δs h0s hmonos (c j).A nodeWeights _ _ hT2 ha₀ ha
    (saA1_le_half (c j).hG)

/-- **`T4nInvFam` from the constant transfer to the nodal atlas.** -/
theorem t4k_invFam (hT1 : T4kIn As δs h0s hmonos c j) : T4nInvFam L As δs h0s hmonos c j :=
  fun _ ha₀ ha => t4k_invFam_core As δs h0s hmonos (c j).A nodeWeights _ _ hT1 ha₀ ha
    (saA1_le_half (c j).hG)

/-- **The chart map `T4gNodeSmSc` at the node `j` from the two constant transfers.** -/
theorem t4k_nodeSmSc (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
    (hT1 : T4kIn As δs h0s hmonos c j) (hT2 : T4kOut As δs h0s hmonos c j) :
    T4gNodeSmSc L hsq As δs h0s hmonos c j :=
  t4n_nodeSmSc (hskew := hskew) (t4k_fwdFam hT2) (t4k_invFam hT1)

end Node

section Chart

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

variable {L hsq As δs h0s hmonos c}

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`**:
`memoir_polyfold_structure_torus4_glob_n` with `T4nFwdFam`, `T4nInvFam` replaced by the constant
transfers `T4kTransOut`, `T4kTransIn` at every node. -/
theorem memoir_polyfold_structure_torus4_glob_k
    (HT1 : ∀ j, T4kIn As δs h0s hmonos c j) (HT2 : ∀ j, T4kOut As δs h0s hmonos c j)
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j')
    (P : ∀ s j, T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_n hskew (fun j => t4k_fwdFam (HT2 j))
    (fun j => t4k_invFam (HT1 j)) HS P

end Chart

section Fam

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

local notation "CC" => t4zFam L c₀ qs

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0` for a common-atlas family, from
the two constant transfers alone** (`memoir_polyfold_structure_torus4_glob_fam_sm` with
`T4gNodeSmSc` from `t4k_nodeSmSc`). -/
theorem memoir_polyfold_structure_torus4_glob_fam_k
    (HT1 : ∀ j, T4kIn As δs h0s hmonos CC j) (HT2 : ∀ j, T4kOut As δs h0s hmonos CC j) :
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
  memoir_polyfold_structure_torus4_glob_fam_sm (hskew := hskew)
    (fun j => t4k_nodeSmSc hskew (HT1 j) (HT2 j))

end Fam

end GWMemoir
