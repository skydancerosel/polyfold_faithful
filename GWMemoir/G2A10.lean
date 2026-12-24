import GWMemoir.G2A9
import GWMemoir.G2C7
import GWMemoir.G2D2

/-!
# The Cauchy–Riemann section of the node chart for the target `E/Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 6–8),
Theorem 4.6, Propositions 4.7, 4.23, 4.25; read through the 2021 book, Definitions 2.6.1, 8.10 and
16.1.2.

The node chart for `E/Λ` is `g1ydNPoly`, the points `(a, [v])`.  The bundle of the forms over it is
the pull-back of `K_D → D` along `(a, [v]) ↦ a`, with fibre `L(a) = Π_a(X₀)`.

* `g2aNa`, `g2aNa_smooth`: the parameter `(a, [v]) ↦ a ∈ D`.
* **`g2aNB`**: the strong bundle; `g2aNπ`: the bundle map from the bundle over the core;
  **`g2aN_locBd`**: it is locally a strong bundle isomorphism over `(a, v) ↦ (a, [v])`.
* `g2aNCR`: the section `(a, [v]) ↦ ((a, [v]), T_a v)`.
* **`g2aNCR_stmt`**: Proposition 4.7, the chart data at every smooth point, and the index `2`
  (`G2cChartStmt`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff famDom isScDomain_famDom)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)
  (hJc : ∀ x, J.J x = J.J 0) (L : TorusLattice E)

local notation "FM" => gwIsoFT_fam J S j δ h0 hmono hS hF isCutoff_stdCutoff
local notation "OO" => gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff
local notation "PO" => gwIsoLF_poly S j hD hF hδ0 isCutoff_stdCutoff
local notation "PAR" => gwIsoFB_par S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl
local notation "NP" => g1ydNP L S j hD hF hδ0 isCutoff_stdCutoff
local notation "NO" => G1ydNO L S j hD hF hδ0 isCutoff_stdCutoff
local notation "PN" => g1ydNPoly L S j hD hF hδ0 isCutoff_stdCutoff

/-! ## 1. The parameter and the bundle -/

/-- **The gluing parameter** `(a, [v]) ↦ a`, in the disc `D`. -/
def g2aNa (z : NO) : ULift.{1} (gwIsoFB_D (FM)) :=
  (PAR) (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z).choose

local notation "NA" => g2aNa J S j δ h0 hmono hD hS hF hδ0 L

theorem g2aNa_mk (x : OO) : (NA) ((NP) x) = (PAR) x :=
  ULift.ext _ _ (Subtype.ext ((g1ydNP_eq_iff L S j hD hF hδ0 isCutoff_stdCutoff _ _).1
    (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff ((NP) x)).choose_spec).1)

/-- `(a, [v]) ↦ a` is sc-smooth. -/
theorem g2aNa_smooth : (PN).IsScSmoothMap (gwIsoFB_PD (FM)) (NA) := by
  refine g1yd_isScSmoothMap_of_lift (g1ydNP_isLocalScDiffeo L S j hD hF hδ0 isCutoff_stdCutoff)
    (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff) ?_
  have e : (NA) ∘ (NP) = (PAR) := funext (g2aNa_mk J S j δ h0 hmono hD hS hF hδ0 L)
  rw [e]
  exact gwIsoFB_par_isScSmoothMap S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl

instance g2aN_paracompact : ParacompactSpace (g2dK (FM) (NA)) := g2dK_paracompact (FM) (PN) (NA)

/-- **The strong bundle of the forms over the node chart for `E/Λ`**, with fibre `Π_a(X₀)` over
`(a, [v])`. -/
abbrev g2aNB : StrongBundle (PN) (g2dp (FM) (NA)) :=
  g2dB (FM) (g2aNa_smooth J S j δ h0 hmono hD hS hF hδ0 L)

local notation "BN" => g2aNB J S j δ h0 hmono hD hS hF hδ0 L
local notation "BB" => g2aBun J S j δ h0 hmono hD hS hF hδ0

/-! ## 2. The bundle map -/

/-- **The bundle map** `((a, v), ξ) ↦ ((a, [v]), ξ)`. -/
def g2aNπ (k : g2dK (FM) (PAR)) : g2dK (FM) (NA) :=
  ⟨((NP) k.1.1, k.1.2), k.2.trans (g2aNa_mk J S j δ h0 hmono hD hS hF hδ0 L k.1.1).symm⟩

local notation "Nπ" => g2aNπ J S j δ h0 hmono hD hS hF hδ0 L

theorem g2aNπ_map : (BB).IsStrongBundleMap (BN) (NP) (Nπ) := by
  have hf := gwIsoFB_par_isScSmoothMap S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl
  have h1 := (gwIsoFB_bundleD (FM)).isStrongBundleMap_pullbackProj' hf
  have h3 : (BB).IsStrongBundleMap (gwIsoFB_bundleD (FM)) ((NA) ∘ (NP))
      (pullbackProj' (gwIsoFB_pD (FM)) (PAR)) :=
    h1.congr_base (funext fun x => (g2aNa_mk J S j δ h0 hmono hD hS hF hδ0 L x).symm)
  exact isStrongBundleMap_pullbackPair (gwIsoFB_bundleD (FM))
    (g2aNa_smooth J S j δ h0 hmono hD hS hF hδ0 L)
    (g1ydNP_isLocalScDiffeo L S j hD hF hδ0 isCutoff_stdCutoff).isScSmoothMap h3

/-- **The bundle over the node chart is locally the bundle over the core**: near every point the
bundle map is a strong bundle isomorphism. -/
theorem g2aN_locBd : G2cLocBd (BB) (BN) (NP) (Nπ) := fun x => by
  obtain ⟨U, U', g, hxU, hd⟩ :=
    g1ydNP_isLocalScDiffeo L S j hD hF hδ0 isCutoff_stdCutoff x
  refine ⟨U, U', hxU, ?_, g2c_fibLin_of_map (g2aNπ_map J S j δ h0 hmono hD hS hF hδ0 L)⟩
  have hid : IsScSmooth (E := (ScBanach.const ℂ).prod (FM).X) (F := (FM).X) (famDom (FM).X univ)
      fun p => (ScOperator.id (FM).X) 0 p.2 :=
    ((ScBanach.const ℂ).prodSndOp (FM).X).isScSmooth (isScDomain_famDom isOpen_univ)
  have hL : ∀ q : OO, gwIsoFB_L (FM) ((NA) ((NP) q)).down.1 = gwIsoFB_L (FM) ((PAR) q).down.1 :=
    fun q => by rw [g2aNa_mk]
  have h := g2d_locIso (Φ := FM)
    (gwIsoFB_par_isScSmoothMap S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl)
    (g2aNa_smooth J S j δ h0 hmono hD hS hF hδ0 L) hd
    (b := fun _ => 0) ((g2d_smooth_const (PO) 0).mono hd.isOpen_source (subset_univ _))
    isOpen_univ (mapsTo_univ _ _) (S := fun _ => ScOperator.id (FM).X) hid
    (b' := fun _ => 0) ((g2d_smooth_const (PN) 0).mono hd.isOpen_target (subset_univ _))
    isOpen_univ (mapsTo_univ _ _) (S' := fun _ => ScOperator.id (FM).X) hid
    (fun q _ ξ hξ => ⟨(hL q).symm ▸ hξ, rfl⟩) (fun q _ ξ hξ => ⟨hL q ▸ hξ, rfl⟩)
  have e : g2dMap (PAR) (NA) (NP) (fun _ => ScOperator.id (FM).X) = (Nπ) := by
    funext k
    refine g2dK_ext (FM) (g2dMap_p k) (g2dMap_x ?_)
    exact (hL _).symm ▸ g2dx_mem (FM) k
  rw [e] at h
  exact h

/-! ## 3. The section -/

/-- The value `T_a v` lies in the fibre over `(a, [v])`. -/
theorem g2aNVal_mem (z : NO) :
    g2aNVal J S j δ h0 hmono hD hS hF hδ0 hδ G L z ∈ gwIsoFB_L (FM) ((NA) z).down.1 :=
  (gwIsoFB_mem_L (FM)).2 (g2a_mem_L J S j δ h0 hmono hD hS hF hδ0 hδ G
    (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z).choose.down.2.1
    (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff z).choose.down.2.2)

/-- **The Cauchy–Riemann section over the node chart for `E/Λ`**: `(a, [v]) ↦ T_a v`. -/
def g2aNCR (z : NO) : g2dK (FM) (NA) :=
  g2dMk (FM) z _ (g2aNVal_mem J S j δ h0 hmono hD hS hF hδ0 hδ G L z)

local notation "NCR" => g2aNCR J S j δ h0 hmono hD hS hF hδ0 hδ G L
local notation "CR" => g2aCR J S j δ h0 hmono hD hS hF hδ0 hδ G

lemma g2aNCR_isSection : IsSection (g2dp (FM) (NA)) (NCR) := fun _ => rfl

include hJc in
/-- The bundle map carries the section over the core to the section over the node chart. -/
theorem g2aNπ_CR (x : OO) : (Nπ) ((CR) x) = (NCR) ((NP) x) :=
  g2dK_ext (FM) rfl (g2aNVal_mk J S j δ h0 hmono hD hS hF hδ0 hδ G hJc L x).symm

include hJc in
/-- **Propositions 4.7, 4.23, 4.25 and the index `2` over the node chart for `E/Λ`**: the section
`(a, [v]) ↦ T_a v` is sc-smooth and regularizing, and at every smooth point it has the chart data
and the filling index `2`. -/
theorem g2aNCR_stmt : G2cChartStmt (BN) (NCR) 2 :=
  G2cChartStmt.descend (B := BB) (f := CR)
    ⟨g2aCR_prop_4_7_section J S j δ h0 hmono hD hS hF hδ0 hδ G,
      g2aCR_chartProps J S j δ h0 hmono hD hS hF hδ0 hδ G,
      g2aCR_fillerIndex J S j δ h0 hmono hD hS hF hδ0 hδ G⟩
    (g2aN_locBd J S j δ h0 hmono hD hS hF hδ0 L)
    (g1ydNP_surjective L S j hD hF hδ0 isCutoff_stdCutoff)
    (g2aNCR_isSection J S j δ h0 hmono hD hS hF hδ0 hδ G L)
    (g2aNπ_CR J S j δ h0 hmono hD hS hF hδ0 hδ G hJc L)

end GWMemoir
