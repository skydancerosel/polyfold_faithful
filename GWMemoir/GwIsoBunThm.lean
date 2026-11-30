import GWMemoir.GwIsoBunTriv
import GWMemoir.GwIsoLenRedStruct

/-!
# Memoir Theorem 1.10 for the self-node family, with the bundle as a hypothesis

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9) and
§3.6 (pp. 91–98), read through the 2021 book, Definitions 17.7.1–17.7.4, for the self-node
family at `sphereNode` with isotropy `ℤ/2`: the category of the maps `Ψ(a, v)` with `F(α) = {Ψ}`
and its polyfold structure (`GWMemoir.GwIsoLenRedStruct`, `GWMemoir.GwIsoRedStruct`).

For bundle data `D` over `Ψ` (a strong bundle `K → O` with an action of `ℤ/2` by strong bundle
maps and fibres `K_q ≃L L(q) ⊂ F`, `GWMemoir.GwIsoBunData`), the construction of
`GWMemoir.GwIsoBunGen` gives the vector bundle GCT `W` with fibre `L(q)` over `Ψ(q)`, the strong
bundle uniformizer `Ψ̄` lifting `Ψ` and `F̄(α) = {Ψ̄}`; Proposition 3.39 holds on the
transition sets and every object carries `Ψ̄`.  With the propositions of
`memoir_polyfold_structure` for this family, `memoir_theorem_1_10` then gives the strong
polyfold bundle structure on `|P| : |W| → Z`.

* Over the core at the length of `Ψ` (`gwIsoLF_unif`): `gwIsoBunL_proposition_3_39`,
  `gwIsoBunL_hasBundleUniformizersOnClasses`, **`memoir_theorem_1_10_gwIsoLen_partial`**,
  `memoir_theorem_1_10_gwIsoLen_partial_triv` (with the trivial line bundle of
  `GWMemoir.GwIsoBunTriv`, so the hypothesis on `D` can be met).
* Over the full core (`gwIsoF_unif`): the same statements, `gwIsoBunF_*`,
  `memoir_theorem_1_10_gwIso_partial`, `memoir_theorem_1_10_gwIso_partial_triv`.

## Scope

* The bundle `D` is a hypothesis.  The fibre the memoir asks for over `Ψ(a, v)` is the space of
  `H^{2,δ₀}` `(0,1)`-forms along the map, on the nodal sphere for `a = 0` and on `S_a` for
  `a ≠ 0`, carried by the hat gluing, with `ℤ/2` acting by pull-back along `R`; that bundle is not
  built here.  The trivial line bundle only shows that the hypothesis on `D` can be met.
* As for the base, the category has as objects the maps `Ψ(a, v)` only.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction

/-! ## Over the core at the length of `Ψ` -/

section Len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "PSI" => gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ
local notation "UC" => gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoLF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "CEN" => gwIsoLF_center om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoLTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoLRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoLRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoLRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoLRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoLRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "HM" => gwMetrizable (HB) (H313) (HCS) (HPF) (H322) (H16)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

/-- `Ψ` as a local uniformizer of the GCT `Z` (Theorem 19.2.2 (3)). -/
abbrev gwIsoBunL_Ψ : (gwGCT (HB) (H313) (HCS) (HPF) (H322) (H16)).LocalUniformizer :=
  toLocalUniformizer (HM) (α := CEN) (show PSI ∈ (UC).F CEN from mem_singleton _)

/-- Every object of `Z` is `Ψ(q)`. -/
theorem gwIsoBunL_surj : ∀ α, ∃ q, (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).obj q = α :=
  gwIsoLF_unif_surjective om S j hD hS hF hδ0 hδ hβ

/-- `Ψ ∈ F(α)` for every object `α`. -/
theorem gwIsoBunL_mem : ∀ α, gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ ∈ (SZ).F α :=
  fun _ => mem_singleton _

variable {F : Type 1} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (D : GwIsoBunData (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer F)

local notation "FB" => gwIsoBun_Fb (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ) D (SZ)
  (gwIsoBunL_mem om S j hD hS hF hδ0 hδ hβ)

/-- **Proposition 3.39 (1) for the self-node family**, on its only transition set `M(Ψ̄, Ψ̄)`. -/
theorem gwIsoBunL_proposition_3_39 : Proposition_3_39 (FB) :=
  gwIsoBun_proposition_3_39 fun Ψu _ => continuous_hat (HM) Ψu

/-- Every object carries the strong bundle uniformizer `Ψ̄`. -/
theorem gwIsoBunL_hasBundleUniformizersOnClasses : HasBundleUniformizersOnClasses (FB) :=
  gwIsoBun_hasBundleUniformizersOnClasses _ _ _ _

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family (core at the length of `Ψ`)**, for `E ≠ 0` and
bundle data `D` over `Ψ`: the bundle `|P| : |W| → Z` of `GWMemoir.GwIsoBunGen` carries a
strong polyfold bundle structure over the polyfold structure of `Z`, independent of the
covering family. -/
theorem memoir_theorem_1_10_gwIsoLen_partial [Nontrivial E] :
    ∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle
        (gwIsoBun_V (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ) D).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (FB)
          (gwIsoBunL_proposition_3_39 om S j hD hS hF hδ0 hδ hβ D)).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _
          (gwIsoLRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ)) _ c :=
  memoir_theorem_1_10 (gwIsoLRed_tangentFaithful om S j hD hS hF hδ0 hδ hβ)
    (gwIsoLRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ) (FB)
    (gwIsoBunL_proposition_3_39 om S j hD hS hF hδ0 hδ hβ D)
    (gwIsoBunL_hasBundleUniformizersOnClasses om S j hD hS hF hδ0 hδ hβ D)

include hS hδ in
/-- The hypothesis on `D` can be met: the conclusion of
`memoir_theorem_1_10_gwIsoLen_partial` for the trivial line bundle of `GWMemoir.GwIsoBunTriv`
(not the bundle of the memoir). -/
theorem memoir_theorem_1_10_gwIsoLen_partial_triv [Nontrivial E] :
    ∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle (gwIsoBun_V (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
        (gwIsoBunTriv_data (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer)).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ := by
  obtain ⟨hZ, W, hW, -⟩ := memoir_theorem_1_10_gwIsoLen_partial om S j hD hS hF hδ0 hδ hβ
    (gwIsoBunTriv_data (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer)
  exact ⟨hZ, W, hW⟩

end Len

/-! ## Over the full core -/

section Full

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "PSI" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ
local notation "UC" => gwIsoF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "CEN" => gwIsoF_center om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "HM" => gwMetrizable (HB) (H313) (HCS) (HPF) (H322) (H16)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

/-- `Ψ` as a local uniformizer of the GCT `Z` (Theorem 19.2.2 (3)). -/
abbrev gwIsoBunF_Ψ : (gwGCT (HB) (H313) (HCS) (HPF) (H322) (H16)).LocalUniformizer :=
  toLocalUniformizer (HM) (α := CEN) (show PSI ∈ (UC).F CEN from mem_singleton _)

/-- Every object of `Z` is `Ψ(q)`. -/
theorem gwIsoBunF_surj : ∀ α, ∃ q, (gwIsoBunF_Ψ om S j hD hS hF hδ0 hδ hβ).obj q = α :=
  gwIsoF_unif_surjective om S j hD hS hF hδ0 hδ hβ

/-- `Ψ ∈ F(α)` for every object `α`. -/
theorem gwIsoBunF_mem : ∀ α, gwIsoBunF_Ψ om S j hD hS hF hδ0 hδ hβ ∈ (SZ).F α :=
  fun _ => mem_singleton _

variable {F : Type 1} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (D : GwIsoBunData (gwIsoBunF_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer F)

local notation "FB" => gwIsoBun_Fb (gwIsoBunF_surj om S j hD hS hF hδ0 hδ hβ) D (SZ)
  (gwIsoBunF_mem om S j hD hS hF hδ0 hδ hβ)

/-- **Proposition 3.39 (1) for the self-node family**, on its only transition set `M(Ψ̄, Ψ̄)`. -/
theorem gwIsoBunF_proposition_3_39 : Proposition_3_39 (FB) :=
  gwIsoBun_proposition_3_39 fun Ψu _ => continuous_hat (HM) Ψu

/-- Every object carries the strong bundle uniformizer `Ψ̄`. -/
theorem gwIsoBunF_hasBundleUniformizersOnClasses : HasBundleUniformizersOnClasses (FB) :=
  gwIsoBun_hasBundleUniformizersOnClasses _ _ _ _

include hS hδ in
/-- **Memoir Theorem 1.10 for the self-node family (full core)**, for `E ≠ 0` and bundle data `D`
over `Ψ`: the bundle `|P| : |W| → Z` of `GWMemoir.GwIsoBunGen` carries a strong polyfold bundle
structure over the polyfold structure of `Z`, independent of the covering family. -/
theorem memoir_theorem_1_10_gwIso_partial [Nontrivial E] :
    ∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle
        (gwIsoBun_V (gwIsoBunF_surj om S j hD hS hF hδ0 hδ hβ) D).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (FB)
          (gwIsoBunF_proposition_3_39 om S j hD hS hF hδ0 hδ hβ D)).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _
          (gwIsoRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ)) _ c :=
  memoir_theorem_1_10 (gwIsoRed_tangentFaithful om S j hD hS hF hδ0 hδ hβ)
    (gwIsoRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ) (FB)
    (gwIsoBunF_proposition_3_39 om S j hD hS hF hδ0 hδ hβ D)
    (gwIsoBunF_hasBundleUniformizersOnClasses om S j hD hS hF hδ0 hδ hβ D)

include hS hδ in
/-- The hypothesis on `D` can be met: the conclusion of `memoir_theorem_1_10_gwIso_partial` for the
trivial line bundle of `GWMemoir.GwIsoBunTriv` (not the bundle of the memoir). -/
theorem memoir_theorem_1_10_gwIso_partial_triv [Nontrivial E] :
    ∃ (hZ : (SZ).IsZhou)
      (W : StrongPolyfoldBundle (gwIsoBun_V (gwIsoBunF_surj om S j hD hS hF hδ0 hδ hβ)
        (gwIsoBunTriv_data (gwIsoBunF_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer)).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ := by
  obtain ⟨hZ, W, hW, -⟩ := memoir_theorem_1_10_gwIso_partial om S j hD hS hF hδ0 hδ hβ
    (gwIsoBunTriv_data (gwIsoBunF_Ψ om S j hD hS hF hδ0 hδ hβ).toUniformizer)
  exact ⟨hZ, W, hW⟩

end Full

end GWMemoir
