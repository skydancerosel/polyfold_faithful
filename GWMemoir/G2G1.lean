import GWMemoir.G2E6
import GWMemoir.G2D11

/-!
# The Cauchy–Riemann section on the space of null-homotopic stable maps of genus `1` into `E/Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10, 1.11 and 1.12
(pp. 7–9), Theorem 4.6, for `g = 1`, `m = 1`, `A = 0` and the target `E / Λ` with the flat `ω₀` and
a constant compatible `J₀`; read through the 2021 book, Theorem 16.6.6.

The charts are those of `g1yfCharts` (`GWMemoir.G1YF2`); the bundle data `g2dFam`, the maps `T_h`
(`g2dFamCoc`) and the section `g2dFamCR` over the charts are those of `GWMemoir.G2D10` and
`GWMemoir.G2D11`.

* **`g2gVal_eq_zero_iff`**: `g2dFamCR` vanishes exactly at the `J₀`-holomorphic objects.
* `g2g_data`: the input `G2cData`; **`g2g_crProps`**, **`g2g_index`**,
  `g2g_compact`, **`g2g_theorem_1_12`**: the conclusions for given auxiliary data.
* `G2gAux`: the auxiliary data (atlas, neck, gluing data, slices, radii) as one structure;
  **`g2gAux_nonempty`**: they exist for all weights `0 ≤ δ₀ < δ₁ < …`; `G2gAux.bundle`,
  `G2gAux.dbar`, `G2gAux.ev`: the bundle `W → Z`, the section `∂̄_{J₀}`, the evaluation map;
  **`G2gAux.solutionSet_eq`**: the solutions are the classes of the constant maps.
* `G2gMain`, **`g2g_main`**: the theorems for `Z`; **`g2g_main_std`**: the case `ℝ² / ℤ²`.

The orientation of `∂̄_{J₀}` is an argument in Theorem 1.12.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The zeros of the section over the charts -/

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  (hJ : ∀ x, J.J x = J₀)

local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
local notation "CH" =>
  g1yfCharts L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "IC" => g1yfInv L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CF" =>
  g2dFam L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
local notation "CC" =>
  g2dFamCoc L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl

local notation "VV" => g2dFamCR L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl

include hJ in
/-- **The zeros are the `J₀`-holomorphic objects.** -/
theorem g2gVal_eq_zero_iff : ∀ (i : Option ι) (q : ((CH) i).O),
    (VV) i q = 0 ↔ (((CH) i).obj q).1.IsHolomorphic (torusJ L J₀ hsq)
  | none, q => by
    refine Iff.trans ?_ (g2aNVal_eq_zero_iff J S j δ h0 hmono hD hS hF hδ0 hδ G L hsq hskew hJ q)
    exact ⟨fun h => congrArg (fun v : ((CF) none).data.rep.L q => v.1.down) h,
      fun h => Subtype.ext (ULift.ext _ _ h)⟩
  | some i, q => by
    have := g1ye_torFam_nonempty L S j hD hS hF hδ0 isCutoff_stdCutoff hc0 hc1
      ⟨τ₀ i, (hsl i).mem⟩
    exact g2bTor_eq_zero_iff_isHolomorphic J hsq hskew S j F hS hF isCutoff_stdCutoff hc0 hc1 (TF)
      g1yfOb_finite (hsl i) _ q

/-! ## 2. The section on `Z` -/

variable [Nontrivial E] [Finite ι] {r' : ℝ} {D' : ι → Set G1ybSh} (hr' : 0 < r')
  (hrr : r' < gwIsoKP_a1 A hF) (hD'c : ∀ i, IsCompact (closure (D' i)))
  (hD'D : ∀ i, closure (D' i) ⊆ D i) (hcov : G2eCover r' D')

include hrr hD'D hcov in
/-- **The input of the construction of the strong bundle.** -/
theorem g2g_data : G2cData (IC) (CC) :=
  g2dFam_data L J hsq hskew S j hD F hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl
    (g2eCover_mono hcov hrr.le fun i => subset_closure.trans (hD'D i))

local notation "HH" => g2g_data L J hsq hskew S j hD F hS hF hδ0 hδ hc0 hc1 hsl hrr hD'D hcov
local notation "SS" => g2dFamCR_sec L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ

variable (k' : ℕ) (δ' : ℝ)

/-- **`∂̄_{J₀}` has the properties of Theorem 4.6** (memoir Theorem 1.11): it is sc-smooth,
regularizing, and has the chart data at every smooth point of the model. -/
theorem g2g_crProps : G2cCRProps (g2cBdlF (HH)) (g2c_339 (HH)) (g2cRepOf (HH) (SS) k' δ')
    (g2cRepOf_dbarInDom (HH) (SS) k' δ') (g2cBdlC (HH)) :=
  g2cCR_family (HH) (SS) k' δ'
    (fun i => (g2dFamCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).prop47)
    fun i => (g2dFamCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).chart

local notation "CR" =>
  g2g_crProps L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ hrr hD'D hcov k' δ'

/-- **The index of `∂̄_{J₀}` is `2`** (memoir Theorem 4.6: `2n(1 - g) + 2c₁(A) + 6g - 6 + 2m = 2`
for `g = 1`, `m = 1`, `A = 0`). -/
theorem g2g_index (o : OrientationRep (g2cSecOf (HH) (SS) k' δ' (CR)))
    (ho : o.a = g2cRep (g2cS_isZhou (HH).base) (g2cS_isEffective (HH).base) _ _ _ _ _ (CR)) :
    G2cIndex o 2 :=
  g2c_index_4_6 (HH) (SS) k' δ' (CR)
    (fun i => (g2dFamCR_stmt L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i).index) o ho

variable [Fact L.Cocompact]

include hr' hD'c in
/-- **Compactness of the solution set.** -/
theorem g2g_compact : G2cCompact (g2cS_isZhou (HH).base) (g2cS_isEffective (HH).base)
    (g2cBdlF (HH)) (g2c_339 (HH)) (g2cRepOf (HH) (SS) k' δ')
    (g2cRepOf_dbarInDom (HH) (SS) k' δ') (g2cBdlC (HH)) (CR) :=
  g2e_compact_full L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl (HH) (SS)
    (fun i q => (g2gVal_eq_zero_iff L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ i q).1)
    k' δ' hr' hrr hD'c hD'D hcov (CR)

include hr' hD'c in
/-- **Memoir Theorem 1.12** for given auxiliary data: the integral of `ev^* τ`, `τ` a closed
sc-differential form of degree `2` on `E/Λ`, over the solution set of an admissible perturbation. -/
theorem g2g_theorem_1_12 (o : OrientationRep (g2cSecOf (HH) (SS) k' δ' (CR)))
    (ho : o.a = g2cRep (g2cS_isZhou (HH).base) (g2cS_isEffective (HH).base) _ _ _ _ _ (CR)) :
    G2eInvariant (HH) (SS) k' δ' (CR) 1 o
      (g2eEvFull L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl (HH)) :=
  g2eFam_theorem_1_12 (HH) (SS) k' δ' (CR)
    (g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 (hδ 0) isCutoff_stdCutoff hc0 hc1 hsl)
    (g2g_compact L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ hr' hrr hD'c hD'D hcov k' δ')
    o ho (g2g_index L J hsq hskew S j hD F hS hF hδ0 hδ G hc0 hc1 hsl hJ hrr hD'D hcov k' δ' o ho) _

end Family

/-! ## 3. The auxiliary data as one structure -/

/-- **The auxiliary data** of the construction of `Z` and `∂̄_{J₀}` for the weights `δ`: an atlas
along the constant map of the nodal sphere with its symmetry, a neck, the density of the smooth
sections, gluing data for maps and forms, a reference value `c`, a radius `r' < a₁`, and finitely
many slices `D'_i ⋐ D_i` of shapes of tori with the covering condition. -/
structure G2gAux (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) where
  A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))
  S : gwIso_Sym A
  j : Fin A.nn
  hD : SectionsDense A δ h0 hmono
  F : FormGlueN A
  G : GlueDataN A
  hS : gwIso2_IsStd A
  hF : gwIsoKI_Far A
  c : ℂ
  hc0 : c ≠ 0
  hc1 : ‖c‖ < gwIsoKP_a1 A hF
  ι : Type
  fin : Finite ι
  τ₀ : ι → G1ybSh
  D : ι → Set G1ybSh
  D' : ι → Set G1ybSh
  hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i)
  r' : ℝ
  hr' : 0 < r'
  hrr : r' < gwIsoKP_a1 A hF
  hD'c : ∀ i, IsCompact (closure (D' i))
  hD'D : ∀ i, closure (D' i) ⊆ D i
  hcov : G2eCover r' D'

/-- **The auxiliary data exist** for every `E` and all weights `0 ≤ δ₀ < δ₁ < …`. -/
theorem g2gAux_nonempty (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    Nonempty (G2gAux E h0 hmono) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨G⟩ := g1xb_nonempty_glue ((g1xbStd_iff A).2 hS) ((g1xbFar_iff A).2 hF)
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue (gwIsoKD_charts_of_std hF hS) S2_target
  have ha := gwIsoKP_a1_pos hF
  obtain ⟨ι, hι, τ₀, D, D', hsl, h1, h2, h3⟩ := g2e_exists_slices (half_pos ha)
  exact ⟨⟨A, S, j, gwIsoKD_sectionsDense A δ h0 hmono hF hS, F, G, hS, hF, _, g1ya_ast_ne hF,
    g1ya_ast_lt hF, ι, hι, τ₀, D, D', hsl, _, half_pos ha, half_lt_self ha, h1, h2, h3⟩⟩

instance g2gAux_finite {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (X : G2gAux E h0 hmono) : Finite X.ι := X.fin

namespace G2gAux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono)

/-- The input `G2cData` for the auxiliary data. -/
theorem data : G2cData
    (g1yfInv L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1 X.hsl)
    (g2dFamCoc L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
      isCutoff_stdCutoff X.hc0 X.hc1 X.hsl) :=
  g2g_data L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl X.hrr X.hD'D X.hcov

/-- The values of `∂̄_{J₀}` over the charts form a Cauchy–Riemann section. -/
theorem sec : G2cSec (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) (torusJ L J₀ hsq)
    (g2dFamCoc L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
      isCutoff_stdCutoff X.hc0 X.hc1 X.hsl)
    (g2dFamCR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1
      X.hsl) :=
  g2dFamCR_sec L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl fun _ => rfl

/-- **The strong polyfold bundle `W → Z`**, `Z` the space of the null-homotopic stable maps of genus
`1` with one marked point into `E/Λ`. -/
abbrev bundle :=
  g2eBun (X.data L hsq hskew hδ0 hδ)

variable (k' : ℕ) (δ' : ℝ)

/-- `∂̄_{J₀}` has the properties of Theorem 4.6. -/
theorem crProps : G2cCRProps (g2cBdlF (X.data L hsq hskew hδ0 hδ))
    (g2c_339 (X.data L hsq hskew hδ0 hδ))
    (g2cRepOf (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ')
    (g2cRepOf_dbarInDom (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ')
    (g2cBdlC (X.data L hsq hskew hδ0 hδ)) :=
  g2g_crProps L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl (fun _ => rfl)
    X.hrr X.hD'D X.hcov k' δ'

/-- **The Cauchy–Riemann section `∂̄_{J₀}` of `W → Z`**, an sc-Fredholm section. -/
abbrev dbar := g2cSecOf (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ'
  (X.crProps L hsq hskew hδ0 hδ k' δ')

/-- **The representative of `∂̄_{J₀}`** on the model given by the charts. -/
abbrev rep := g2cRep (g2cS_isZhou (X.data L hsq hskew hδ0 hδ).base)
  (g2cS_isEffective (X.data L hsq hskew hδ0 hδ).base) (g2cBdlF (X.data L hsq hskew hδ0 hδ))
  (g2c_339 (X.data L hsq hskew hδ0 hδ))
  (g2cRepOf (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ')
  (g2cRepOf_dbarInDom (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ')
  (g2cBdlC (X.data L hsq hskew hδ0 hδ)) (X.crProps L hsq hskew hδ0 hδ k' δ')

/-- **The evaluation map `ev : Z → E/Λ`**, `[α] ↦ u(m)`. -/
abbrev ev [Fact L.Cocompact] :=
  g2eEvFull L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
    (X.data L hsq hskew hδ0 hδ)

/-- **The solution set of `∂̄_{J₀}` is the set of the classes of the constant stable maps.** -/
theorem solutionSet_eq : (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet =
    (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.π ''
      {α | ∃ x, α.1.u = fun _ => x} := by
  refine (g2e_solutionSet (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ)
    (fun i q => (g2gVal_eq_zero_iff L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0
      X.hc1 X.hsl (fun _ => rfl) i q).1) k' δ' (X.crProps L hsq hskew hδ0 hδ k' δ')).trans ?_
  exact congrArg _ (Set.ext fun α => g2e_hol_iff hδ0.le α.2)

end G2gAux

/-! ## 4. The theorems for `Z` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ) [Fact L.Cocompact]

/-- **The conclusions** for the auxiliary data `X`; `k'`, `δ'` are the numbers in the name of the
fibre functor.  In `index` and `invariant` the orientation `o` is an argument. -/
structure G2gMain : Prop where
  /-- Theorem 1.10: the polyfold structure on `Z`, with the isotropy groups. -/
  polyfold : G1yfPolyfold (X.data L hsq hskew hδ0 hδ).base
  /-- `Z` has sc-smooth bump functions. -/
  bump : (X.bundle L hsq hskew hδ0 hδ).polyfold.AdmitsBumpFunctions
  /-- `∂Z = ∅`. -/
  boundary : (X.bundle L hsq hskew hδ0 hδ).polyfold.boundary = ∅
  /-- Theorem 1.11: `∂̄_{J₀}` is an sc-Fredholm section with tame germs on the model. -/
  fredholm : (X.rep L hsq hskew hδ0 hδ k' δ').S.A.B.IsScFredholmSectionTame
    (X.rep L hsq hskew hδ0 hδ k' δ').F
  /-- Theorem 4.6: the index is `2`. -/
  index : ∀ o : OrientationRep (X.dbar L hsq hskew hδ0 hδ k' δ'),
    o.a = X.rep L hsq hskew hδ0 hδ k' δ' → G2cIndex o 2
  /-- The solution set consists of the classes of the constant stable maps. -/
  solutionSet : (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet =
    (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.π ''
      {α | ∃ x, α.1.u = fun _ => x}
  /-- The solution set is compact. -/
  compact : (X.dbar L hsq hskew hδ0 hδ k' δ').1.HasCompactSolutionSet
  /-- Theorem 1.12, for every orientation given on the model of the charts. -/
  invariant : ∀ o : OrientationRep (X.dbar L hsq hskew hδ0 hδ k' δ'),
    o.a = X.rep L hsq hskew hδ0 hδ k' δ' →
      G2eInvariant (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ'
        (X.crProps L hsq hskew hδ0 hδ k' δ') 1 o (X.ev L hsq hskew hδ0 hδ)

/-- **The conclusions hold for all auxiliary data.** -/
theorem g2gMain : G2gMain L hsq hskew hδ0 hδ X k' δ' where
  polyfold := g1yf_polyfold_of _
  bump := g2eFull_bump L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0
    X.hc1 X.hsl (X.data L hsq hskew hδ0 hδ)
  boundary := g2eFull_boundary L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
    X.hc0 X.hc1 X.hsl (X.data L hsq hskew hδ0 hδ)
  fredholm := (g2cCR_theorem_1_11 (g2cS_isZhou (X.data L hsq hskew hδ0 hδ).base)
    (g2cS_isEffective (X.data L hsq hskew hδ0 hδ).base) _ _ _ _ _
      (X.crProps L hsq hskew hδ0 hδ k' δ')).1
  index := g2g_index L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
    (fun _ => rfl) X.hrr X.hD'D X.hcov k' δ'
  solutionSet := X.solutionSet_eq L hsq hskew hδ0 hδ k' δ'
  compact := g2g_compact L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
    (fun _ => rfl) X.hr' X.hrr X.hD'c X.hD'D X.hcov k' δ'
  invariant := g2g_theorem_1_12 L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1
    X.hsl (fun _ => rfl) X.hr' X.hrr X.hD'c X.hD'D X.hcov k' δ'

end Main

/-- **Memoir Theorems 1.10, 1.11 and 1.12 for the null-homotopic stable maps of genus `1` with one
marked point into `E/Λ`**, `E ≠ 0`, `Λ` cocompact, with a constant complex structure `J₀`
compatible with the flat `ω₀`, and all weights `0 < δ₀ < δ₁ < … < 2π`: the auxiliary data exist,
and for every choice of them the conclusions `G2gMain` hold. -/
theorem g2g_main {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : TorusLattice E) (hL : L.Cocompact)
    {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
    {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) :
    haveI : Fact L.Cocompact := ⟨hL⟩
    IsCompatible (torusOmega L J₀ hsq hskew) (torusJ L J₀ hsq) ∧
      Nonempty (G2gAux E hδ0.le hmono) ∧
      ∀ (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ), G2gMain L hsq hskew hδ0 hδ X k' δ' :=
  haveI : Fact L.Cocompact := ⟨hL⟩
  ⟨torus_isCompatible L hsq hskew, g2gAux_nonempty E hδ0.le hmono,
    fun X k' δ' => g2gMain L hsq hskew hδ0 hδ X k' δ'⟩

/-- **The case `ℝ² / ℤ²`** with `J₀(x, y) = (-y, x)` and the weights `nodeWeights`. -/
theorem g2g_main_std :
    haveI : Fact (stdLattice 1).Cocompact := ⟨stdLattice_cocompact 1⟩
    IsCompatible (torusOmega (stdLattice 1) (stdJ 1) (stdJ_sq 1) (stdJ_skew 1))
        (torusJ (stdLattice 1) (stdJ 1) (stdJ_sq 1)) ∧
      Nonempty (G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) ∧
      ∀ (X : G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) (k' : ℕ) (δ' : ℝ),
        G2gMain (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.2
          X k' δ' :=
  g2g_main (stdLattice 1) (stdLattice_cocompact 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1
    nodeWeights_spec.2.1 nodeWeights_spec.2.2

end GWMemoir
