import SFT.Perturbation.ExtensionOpen
import SFT.Perturbation.TameFredholm
import Polyfold.Chapter15.RestrictedClassCollarWitness

/-!
# Extension of perturbations over unions of components of the space of stable buildings

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 2.3.7 (local connectedness), Theorem 15.3.9 (Transversal Extension Theorem, pp. 694, 697–699), Definitions 16.6.1 and 16.6.2; Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3.

The section `∂̄_J̃` lives on the space `Z` of all stable buildings, and its solution set is not compact. The perturbations are constructed over open sets `𝒰 ⊆ Z` with compact `S ∩ 𝒰`, such as unions of connected components on which
the genus, the punctures and the energy are bounded.

* `isCompact_image_π_solutionSet_inter`: for a representative `(F, W → X)` of a section and `𝒰 ⊆ Z`, the orbit set of `S_F ∩ M`, `M` the preimage of `𝒰`, is compact if `S ∩ 𝒰` is.
* **`exists_extension_generalPosition_of_isTameFredholm`**: Theorem 15.3.9 over an open set `𝒰` with compact `S ∩ 𝒰`, for a tame sc-Fredholm section of a tame strong polyfold bundle with sc-smooth bump functions, in every
  representative and for every class of multisections with cut-off functions and families.
* **`exists_extension_generalPosition_dbarJ`**: the case of `∂̄_J̃` for a closed manifold of dimension `2 n - 1`, `n ≥ 2`. No hypothesis on the general theory remains: besides `S ∩ 𝒰` compact, only the data of the perturbation near
  the boundary are assumed.
* **`exists_generalPosition_dbarJ`**: for `𝒰` as above there is an sc⁺-multisection `Λ` for which `(∂̄_J̃, Λ)` is in general position on a neighbourhood of the solutions in `𝒰`, with compact solution set there.
* `exists_nhds_isCompact_closure_dbarJ`: local compactness of `∂̄_J̃` at the smooth points.
* `isClopen_biUnion_connectedComponent`, `isClopen_components_buildings`: a union of connected components of a polyfold is open and closed, so that it may be used as `𝒰`.
* `exists_extension_halfSEP`: the general theorem applied to the half-disc.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-! ## 1. Components of a polyfold -/

namespace Polyfold

universe u

namespace StrongPolyfoldBundle

open SBLocalization

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}

/-- The base of a strong polyfold bundle is locally connected. -/
theorem locallyConnectedSpace (c : StrongPolyfoldBundle p) : LocallyConnectedSpace Z := by
  obtain ⟨S, -⟩ := Quotient.exists_rep c
  have := S.A.X.PObj.locallyConnectedSpace
  have h : IsQuotientMap fun x : S.A.Obj => S.γ (S.A.X.π x) := S.γ.isQuotientMap.comp isQuotientMap_quot_mk
  exact h.isCoinducing.locallyConnectedSpace

/-- **A union of connected components of a polyfold is open and closed.** -/
theorem isClopen_biUnion_connectedComponent (c : StrongPolyfoldBundle p) (T : Set Z) : IsClopen (⋃ z ∈ T, connectedComponent z) := by
  have := c.locallyConnectedSpace
  have ho : ∀ T : Set Z, IsOpen (⋃ z ∈ T, connectedComponent z) := fun T => isOpen_biUnion fun z _ => isOpen_connectedComponent
  refine ⟨⟨?_⟩, ho T⟩
  have e : (⋃ z ∈ T, connectedComponent z)ᶜ = ⋃ z ∈ (⋃ z ∈ T, connectedComponent z)ᶜ, connectedComponent z := by
    refine Subset.antisymm (fun z hz => mem_iUnion₂.2 ⟨z, hz, mem_connectedComponent⟩) (iUnion₂_subset fun z hz w hw hw' => hz ?_)
    obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hw'
    refine mem_iUnion₂.2 ⟨t, ht, ?_⟩
    rw [connectedComponent_eq hwt, ← connectedComponent_eq hw]
    exact mem_connectedComponent
  rw [e]
  exact ho _

/-! ## 2. The extension theorem over an open set of the polyfold -/

variable {c : StrongPolyfoldBundle p}

/-- The preimage of `𝒰 ⊆ Z` in the objects of a representative. -/
def SectionRep.over (a : SectionRep c) (𝒰 : Set Z) : Set a.S.A.Obj := a.g ⁻¹' 𝒰

theorem SectionRep.isOpen_over (a : SectionRep c) {𝒰 : Set Z} (h : IsOpen 𝒰) : IsOpen (a.over 𝒰) := h.preimage (a.S.γ.continuous.comp a.S.A.X.continuous_π)

theorem SectionRep.isSaturated_over (a : SectionRep c) (𝒰 : Set Z) : a.S.A.X.IsSaturated (a.over 𝒰) := a.S.isSaturated_preimage_γπ 𝒰

/-- **The solution set over `𝒰` in a representative**: `|S_F ∩ M|` is compact if `S ∩ 𝒰` is, `M` the preimage of `𝒰`. -/
theorem isCompact_image_π_solutionSet_inter {s : ScSection c} {𝒰 : Set Z} (h : IsCompact (s.solutionSet ∩ 𝒰)) (a : SectionRep c) (ha : ⟦a⟧ = s) :
    IsCompact (a.S.A.X.π '' (solutionSet a.S.A.P a.F ∩ a.over 𝒰)) := by
  subst ha
  have e : a.S.γ '' (a.S.A.X.π '' (solutionSet a.S.A.P a.F ∩ a.over 𝒰)) = ScSection.solutionSet (c := c) ⟦a⟧ ∩ 𝒰 := by
    rw [a.solutionSet_eq, image_image, SectionRep.over, image_inter_preimage]
  rw [← a.S.γ.isCompact_image, e]
  exact h

/-- **Theorem 15.3.9 over an open set of a polyfold.** Let `c` be a tame strong polyfold bundle over `Z` with sc-smooth bump functions, `s` an sc-Fredholm section with tame germ data and `𝒰 ⊆ Z` open with `S ∩ 𝒰` compact. Let
`(F, W → X)` be a representative of `s`, `M ⊆ X` the preimage of `𝒰`, and `𝒞` a class of multisections with cut-off functions and with families off `∂X`. Let `Λ` be of the class over the open saturated `V₀ ⊇ S_F ∩ M ∩ ∂X`, let
`B = {x ∈ V₀ ∩ ∂X | F(x) ∈ θ Λ, θ ∈ [0, 1]}` lie in `M` and have compact orbit set, and let `(F, Λ)` be in general position at the points of `V₀ ∩ ∂X`. Then there are an open saturated `U`, `(S_F ∩ M) ∪ B ⊆ U ⊆ M`, an open saturated
`V`, `U ∩ ∂X ⊆ V ⊆ V₀`, and an sc⁺-multisection `Λ'`, of the class over `U`, with `Λ' = Λ` over `U ∩ V`, with compact orbit set of the solutions `x ∈ U` of `F(x) ∈ θ Λ'`, `θ ∈ [0, 1]`, those in `∂X` being the points of `B`, and with
`(F, Λ')` in general position at every `x ∈ U` with `Λ'(F(x)) > 0`. -/
theorem exists_extension_generalPosition_of_isTameFredholm (hc : c.IsTame) (hbump : c.polyfold.AdmitsBumpFunctions) {s : ScSection c} (hs : s.IsTameFredholm) {𝒰 : Set Z} (h𝒰 : IsOpen 𝒰)
    (hS : IsCompact (s.solutionSet ∩ 𝒰)) (a : SectionRep c) (ha : ⟦a⟧ = s) (𝒞 : MultisectionGermClass a.S.A) (hcut : 𝒞.HasCutoffs) (hfam : 𝒞.HasFamilies a.F a.S.A.X.PObj.boundary) {V₀ : Set a.S.A.Obj} (hV₀ : IsOpen V₀)
    (hV₀s : a.S.A.X.IsSaturated V₀) {Λ : a.S.A.W → ℚ≥0} (hΛ : 𝒞.IsOver V₀ Λ) (hSV : solutionSet a.S.A.P a.F ∩ a.over 𝒰 ∩ a.S.A.X.PObj.boundary ⊆ V₀)
    (hB : IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary)))
    (hgp : ∀ x : a.S.A.X.PObj.Level 1, a.S.A.X.PObj.levelVal 1 x ∈ V₀ ∩ a.S.A.X.PObj.boundary → 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt a.F Λ x)
    (hBM : scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ⊆ a.over 𝒰) :
    ∃ (U V : Set a.S.A.Obj) (Λ' : a.S.A.W → ℚ≥0), IsOpen U ∧ a.S.A.X.IsSaturated U ∧ U ⊆ a.over 𝒰 ∧ solutionSet a.S.A.P a.F ∩ a.over 𝒰 ⊆ U ∧ scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ⊆ U ∧
      IsOpen V ∧ a.S.A.X.IsSaturated V ∧ V ⊆ V₀ ∧ U ∩ a.S.A.X.PObj.boundary ⊆ V ∧ IsScPlusMultisection a.S.A Λ' ∧ 𝒞.IsOver U Λ' ∧ (∀ w, a.S.A.P w ∈ U ∩ V → Λ' w = Λ w) ∧
      IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ' ∩ U)) ∧ scaledSol a.F (Icc 0 1) Λ' ∩ U ∩ a.S.A.X.PObj.boundary = scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ∧
      ∀ x ∈ U, 0 < Λ' (a.F x) → IsInGeneralPositionAt a.F Λ' x :=
  exists_extension_generalPosition_inter 𝒞 ((c.isTame_iff).1 hc a.S a.hS) ((c.polyfold.definition_16_1_5_one).1 hbump _ (congrArg StrongPolyfoldBundle.polyfold a.hS)) (hs a ha).1 (hs a ha).2 (a.isOpen_over h𝒰) (a.isSaturated_over 𝒰)
    (isCompact_image_π_solutionSet_inter hS a ha) a.S.A.X.PObj.isClosed_boundary isSaturated_boundary hcut hfam hV₀ hV₀s hΛ hSV hB hgp hBM

/-- **Perturbation over an open set with compact solution set**: for `c`, `s`, `𝒰` as in `exists_extension_generalPosition_of_isTameFredholm` and a representative `(F, W → X)` there are an open saturated `U`, `S_F ∩ M ⊆ U ⊆ M`, and
an sc⁺-multisection `Λ` with compact orbit set of the solutions `x ∈ U` of `F(x) ∈ θ Λ`, `θ ∈ [0, 1]`, and with `(F, Λ)` in general position at every `x ∈ U` with `Λ(F(x)) > 0`, also at the points of `∂X`. -/
theorem exists_generalPosition_of_isTameFredholm (hc : c.IsTame) (hbump : c.polyfold.AdmitsBumpFunctions) {s : ScSection c} (hs : s.IsTameFredholm) {𝒰 : Set Z} (h𝒰 : IsOpen 𝒰)
    (hS : IsCompact (s.solutionSet ∩ 𝒰)) (a : SectionRep c) (ha : ⟦a⟧ = s) :
    ∃ (U : Set a.S.A.Obj) (Λ : a.S.A.W → ℚ≥0), IsOpen U ∧ a.S.A.X.IsSaturated U ∧ U ⊆ a.over 𝒰 ∧ solutionSet a.S.A.P a.F ∩ a.over 𝒰 ⊆ U ∧ IsScPlusMultisection a.S.A Λ ∧
      IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ ∩ U)) ∧ ∀ x ∈ U, 0 < Λ (a.F x) → IsInGeneralPositionAt a.F Λ x := by
  have hX := (c.isTame_iff).1 hc a.S a.hS
  have hb := (c.polyfold.definition_16_1_5_one).1 hbump _ (congrArg StrongPolyfoldBundle.polyfold a.hS)
  obtain ⟨N, hN⟩ := proposition_5_1_3_exists (B := a.S.A.B)
  obtain ⟨U, V, Λ, h1, h2, h3, h4, -, -, -, -, -, h5, -, -, h6, -, h7⟩ := exists_extension_generalPosition_inter (scPlusGermClass a.S.A) hX hb (hs a ha).1 (hs a ha).2 (a.isOpen_over h𝒰) (a.isSaturated_over 𝒰)
    (isCompact_image_π_solutionSet_inter hS a ha) isClosed_empty (a.S.A.X.isSaturated_iff.2 fun _ h => h.elim) (hasCutoffs_scPlusGermClass hb)
    (hasFamilies_scPlusGermClass hX hb (hs a ha).1 (hs a ha).2 hN isClosed_empty (a.S.A.X.isSaturated_iff.2 fun _ h => h.elim))
    (V₀ := univ) isOpen_univ a.S.A.X.isSaturated_univ ((isScPlusMultisection_zeroMultisection a.S.A).isOver _) (subset_univ _) (by simp) (fun x hx => absurd hx.2 (notMem_empty _)) (by simp)
  exact ⟨U, Λ, h1, h2, h3, h4, h5, h6, h7⟩

end StrongPolyfoldBundle

end Polyfold

/-! ## 3. The space of stable buildings -/

namespace SFT

open Polyfold SBLocalization StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The extension theorem for the Cauchy–Riemann section.** Let `Q` be a closed manifold of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, and `𝒰` an open set of classes of stable buildings, such as a union of
components, for which the set of the classes of holomorphic buildings in `𝒰` is compact. Then Theorem 15.3.9 holds over `𝒰`, in every representative of `∂̄_J̃` and for every class of multisections with cut-off functions and with families
off the boundary; see `exists_extension_generalPosition_of_isTameFredholm`. -/
theorem exists_extension_generalPosition_dbarJ [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) {𝒰 : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace}
    (h𝒰 : IsOpen 𝒰) (hS : IsCompact ((dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∩ 𝒰)) (a : SectionRep (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions))
    (ha : ⟦a⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒞 : MultisectionGermClass a.S.A) (hcut : 𝒞.HasCutoffs) (hfam : 𝒞.HasFamilies a.F a.S.A.X.PObj.boundary) {V₀ : Set a.S.A.Obj} (hV₀ : IsOpen V₀)
    (hV₀s : a.S.A.X.IsSaturated V₀) {Λ : a.S.A.W → ℚ≥0} (hΛ : 𝒞.IsOver V₀ Λ) (hSV : solutionSet a.S.A.P a.F ∩ a.over 𝒰 ∩ a.S.A.X.PObj.boundary ⊆ V₀)
    (hB : IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary)))
    (hgp : ∀ x : a.S.A.X.PObj.Level 1, a.S.A.X.PObj.levelVal 1 x ∈ V₀ ∩ a.S.A.X.PObj.boundary → 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt a.F Λ x)
    (hBM : scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ⊆ a.over 𝒰) :
    ∃ (U V : Set a.S.A.Obj) (Λ' : a.S.A.W → ℚ≥0), IsOpen U ∧ a.S.A.X.IsSaturated U ∧ U ⊆ a.over 𝒰 ∧ solutionSet a.S.A.P a.F ∩ a.over 𝒰 ⊆ U ∧ scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ⊆ U ∧
      IsOpen V ∧ a.S.A.X.IsSaturated V ∧ V ⊆ V₀ ∧ U ∩ a.S.A.X.PObj.boundary ⊆ V ∧ IsScPlusMultisection a.S.A Λ' ∧ 𝒞.IsOver U Λ' ∧ (∀ w, a.S.A.P w ∈ U ∩ V → Λ' w = Λ w) ∧
      IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ' ∩ U)) ∧ scaledSol a.F (Icc 0 1) Λ' ∩ U ∩ a.S.A.X.PObj.boundary = scaledSol a.F (Icc 0 1) Λ ∩ V₀ ∩ a.S.A.X.PObj.boundary ∧
      ∀ x ∈ U, 0 < Λ' (a.F x) → IsInGeneralPositionAt a.F Λ' x :=
  exists_extension_generalPosition_of_isTameFredholm (isTame_crBundle _ _ _) (admitsBumpFunctions_crBundle _ _ _) (isTameFredholm_dbarJ hn δ) h𝒰 hS a ha 𝒞 hcut hfam hV₀ hV₀s hΛ hSV hB hgp hBM

/-- **A perturbation in general position over an open set of buildings with compact solution set.** For `𝒰` as in `exists_extension_generalPosition_dbarJ` and every representative `(F, W → X)` of `∂̄_J̃` there are an open saturated `U`
which contains the solutions over `𝒰` and lies over `𝒰`, and an sc⁺-multisection `Λ`, such that the solutions `x ∈ U` of `F(x) ∈ θ Λ`, `θ ∈ [0, 1]`, have compact orbit set and `(F, Λ)` is in general position at the solutions in `U`, also
on the boundary. The perturbation on the boundary is not prescribed. -/
theorem exists_generalPosition_dbarJ [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) {𝒰 : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace}
    (h𝒰 : IsOpen 𝒰) (hS : IsCompact ((dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∩ 𝒰)) (a : SectionRep (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions))
    (ha : ⟦a⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (U : Set a.S.A.Obj) (Λ : a.S.A.W → ℚ≥0), IsOpen U ∧ a.S.A.X.IsSaturated U ∧ U ⊆ a.over 𝒰 ∧ solutionSet a.S.A.P a.F ∩ a.over 𝒰 ⊆ U ∧ IsScPlusMultisection a.S.A Λ ∧
      IsCompact (a.S.A.X.π '' (scaledSol a.F (Icc 0 1) Λ ∩ U)) ∧ ∀ x ∈ U, 0 < Λ (a.F x) → IsInGeneralPositionAt a.F Λ x :=
  exists_generalPosition_of_isTameFredholm (isTame_crBundle _ _ _) (admitsBumpFunctions_crBundle _ _ _) (isTameFredholm_dbarJ hn δ) h𝒰 hS a ha

/-- **Local compactness of the Cauchy–Riemann section at the smooth points**: for a representative `(F, W → X)`, an auxiliary norm `N` (Definition 5.1.1) and `x ∈ X_∞` there is an open `V ∋ x` such that the closure of
`{y ∈ V | N(F(y)) ≤ C}` is compact for every `C > 0`. Definition 12.4.3 asks for such a neighbourhood at every `x ∈ X`; for the points outside `X_∞` this is not proved here, and it is not used in the statements above. -/
theorem exists_nhds_isCompact_closure_dbarJ [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) (a : SectionRep (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions))
    (ha : ⟦a⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {N : a.S.A.B.One → ℝ} (hN : a.S.A.B.IsAuxNorm N) {x : a.S.A.Obj} (hx : x ∈ a.S.A.X.PObj.smoothSet) :
    ∃ V : Set a.S.A.Obj, IsOpen V ∧ x ∈ V ∧ ∀ C : ℝ, 0 < C → IsCompact (closure {y ∈ V | a.S.A.B.AuxLe N (a.F y) C}) :=
  StrongBundle.exists_nhds_isCompact_closure_auxLe (isTameFredholm_dbarJ hn δ a ha).2.toIsScFredholmSection hN hx

/-- A union of connected components of the space of stable buildings is open and closed. -/
theorem isClopen_components_buildings [CompactSpace Q] (δ : WeightSequence J) (T : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace) : IsClopen (⋃ z ∈ T, connectedComponent z) :=
  (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions).isClopen_biUnion_connectedComponent T

end SFT

/-! ## 4. An example with boundary -/

namespace Polyfold.HalfSpaceBundle

open SBLocalization

/-- **The hypotheses of `exists_extension_generalPosition_inter` can be met with a non-empty boundary**: on the half-disc, with `Z = ∂H`, `M = H` and the zero multisection near the boundary, there is an extension. -/
theorem exists_extension_halfSEP :
    ∃ (U W : Set (halfSEP 1 1).Obj) (Λ' : (halfSEP 1 1).W → ℚ≥0), solutionSet (halfSEP 1 1).P halfDiscSection ⊆ U ∧ IsOpen W ∧ U ∩ (halfSEP 1 1).X.PObj.boundary ⊆ W ∧ IsScPlusMultisection (halfSEP 1 1) Λ' ∧
      (∀ w, (halfSEP 1 1).P w ∈ U ∩ W → Λ' w = zeroMultisection (halfSEP 1 1) w) ∧ ∀ x ∈ U, 0 < Λ' (halfDiscSection x) → IsInGeneralPositionAt halfDiscSection Λ' x := by
  obtain ⟨-, -, hX, hbump, hf, hft, hS, -, -, hZ, hZs, hcut, hfam, hΛ, hB, hgp⟩ := exists_extension_hypotheses_halfSEP
  have hS' : IsCompact ((halfSEP 1 1).X.π '' (solutionSet (halfSEP 1 1).P halfDiscSection ∩ univ)) := by rw [inter_univ]; exact hS
  obtain ⟨U, W, Λ', -, -, -, h1, -, h2, -, -, h3, h4, -, h5, -, -, h6⟩ :=
    exists_extension_generalPosition_inter _ hX hbump hf hft isOpen_univ (halfSEP 1 1).X.isSaturated_univ hS' hZ hZs hcut hfam isOpen_univ (halfSEP 1 1).X.isSaturated_univ hΛ (subset_univ _) hB hgp (subset_univ _)
  exact ⟨U, W, Λ', fun x hx => h1 ⟨hx, mem_univ _⟩, h2, h3, h4, h5, h6⟩

end Polyfold.HalfSpaceBundle
