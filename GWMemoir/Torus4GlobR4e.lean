import GWMemoir.Torus4GlobR4d

/-!
# The relabelling `14 | 23` of the smooth chart: `T4gSmRel 2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 30),
§2.6 (Theorem 2.55, p. 56) and §3.3, for the relabellings of `GWMemoir.Torus4GlobS2`.

* `t4r4_famSc`: `T4rFamSc N` for a family `N_κ` of diffeomorphisms of `S²` which is jointly
  smooth in `(κ, y) ∈ Λ₀ × S²` (`t4r4_exists_secFam`, `IsScFam.isSck`; the family operator is
  `t4rI (N κ)` by the uniqueness of representatives).
* **`t4r4_mob2Sc`**: `T4rMob2Sc` (the families `κ ↦ M_{2, κ}⁻¹` and `κ' ↦ M_{2, 1 - κ'}` are
  Möbius maps with smooth coefficients, `GWMemoir.Torus4GlobR4a`).
* **`t4gSmRel_two'`**: `T4gSmRel 2`; **`t4g_nodeChartE_all_r'`** and
  **`memoir_polyfold_structure_torus4_glob_r'`**: the statements of `GWMemoir.Torus4GlobR3`
  without the hypothesis `T4rMob2Sc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. `T4rFamSc` for jointly smooth families -/

section Fam

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "E₀" => secSc As δs h0s hmonos

/-- **`T4rFamSc` for a family of diffeomorphisms of `S²` which is jointly smooth in `(κ, y)`**
on `Λ₀ × S²`. -/
theorem t4r4_famSc {N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {Nf : ℂ × S2 → S2}
    (hNf : ∀ κ ∈ (torus4ΛStd : Set ℂ), ∀ y,
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    (hN : ∀ (κ : torus4ΛStd) y, N κ y = Nf ((κ : ℂ), y)) :
    T4rFamSc As δs h0s hmonos N := by
  classical
  intro κ₀
  let N' : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := fun κ =>
    if h : κ ∈ torus4ΛStd then N ⟨κ, h⟩ else Diffeomorph.refl _ _ _
  have hN'eq : ∀ κ (h : κ ∈ torus4ΛStd), N' κ = N ⟨κ, h⟩ := fun κ h => dif_pos h
  have hN' : ∀ κ ∈ (torus4ΛStd : Set ℂ), ∀ y, N' κ y = Nf (κ, y) := fun κ h y => by
    rw [hN'eq κ h]; exact hN _ y
  obtain ⟨B, hBo, hκB, hBΛ, F, hF, hrep⟩ := t4r4_exists_secFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) torus4ΛStd.isOpen hNf hN' As δs h0s hmonos
    (sphere3_sectionsDense q' As δs h0s hmonos) κ₀.2
  refine ⟨B, hBo, hκB, hBΛ, ?_⟩
  have hsm : IsScSmooth (famDom (E₀) B) (famMap F) := fun n => (hF n).isSck hBo
  refine IsScSmooth.congr (isScDomain_famDom hBo) (fun p hp => ?_) hsm
  have hpΛ : p.1 ∈ torus4ΛStd := hBΛ hp
  change F p.1 0 p.2 = t4rFam As δs h0s hmonos N p
  rw [t4rFam, dif_pos hpΛ]
  refine Subtype.ext ?_
  have h1 := hrep p.1 hp (torusEta p.2) p.2 (torusEta_spec p.2).2.1
  rw [hN'eq p.1 hpΛ] at h1
  exact secRep_unique h1 (t4rI_rep _ p.2)

/-- **The family form of Theorem 2.55 for `14 | 23`**: `(κ, ξ) ↦ ξ ∘ M_{2, κ}⁻¹` and
`(κ', ξ) ↦ ξ ∘ M_{2, 1 - κ'}` are sc-smooth near every point of `Λ₀`. -/
theorem t4r4_mob2Sc : T4rMob2Sc As δs h0s hmonos :=
  ⟨t4r4_famSc As δs h0s hmonos (N := t4r4_N1) (fun _ hκ y => t4r4_F1_contMDiffAt hκ y)
      t4r4_N1_eq,
    t4r4_famSc As δs h0s hmonos (N := t4r4_N2) (fun _ hκ y => t4r4_F2_contMDiffAt hκ y)
      t4r4_N2_eq⟩

variable (L : TorusLattice E)

/-- **`T4gSmRel 2`**: the relabelling `14 | 23`, `(κ, [ξ]) ↦ (1 - κ, [ξ ∘ M_{2, κ}⁻¹])`, is an
sc-diffeomorphism of `Λ₀ × E₀ / Λ'`. -/
theorem t4gSmRel_two' : T4gSmRel L As δs h0s hmonos 2 :=
  t4gSmRel_two As δs h0s hmonos L (t4r4_mob2Sc As δs h0s hmonos)

end Fam

/-! ## 2. The polyfold structure -/

section Chart

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

variable {L hsq hskew As δs h0s hmonos c}

/-- `t4g_nodeChartE_all_r` with the relabellings `s = 1, 2` proved. -/
theorem t4g_nodeChartE_all_r' (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos c j) :
    ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j :=
  t4g_nodeChartE_all_r H0 (t4r4_mob2Sc As δs h0s hmonos)

variable (hskew) in
/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), as `memoir_polyfold_structure_torus4_glob_r` with the relabellings
`s = 1` (`t4gSmRel_one`) and `s = 2` (`t4gSmRel_two'`) proved. -/
theorem memoir_polyfold_structure_torus4_glob_r'
    (H0 : ∀ j, T4gNodeSmScLoc L hsq As δs h0s hmonos c j)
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
  memoir_polyfold_structure_torus4_glob_r hskew H0 (t4r4_mob2Sc As δs h0s hmonos) HS P

end Chart

end GWMemoir
