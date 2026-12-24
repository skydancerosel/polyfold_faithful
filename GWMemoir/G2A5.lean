import GWMemoir.G2A2
import GWMemoir.G2A4

/-!
# The Cauchy–Riemann section over the core of the family at the self-node, genus 1, class 0

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6, Propositions 4.7,
4.23, 4.25 (pp. 101–121), read through the 2021 book, Definitions 3.1.4 (filled version), 3.1.16
(sc-Fredholm section).

Let `O = {(a, v) : |a| < a₁, π_a v = v}` be the core of the family at the self-node
(`GWMemoir.GwIsoLenUnif`), `K → O` the strong bundle with fibre `Π_a(X₀)` over `(a, v)`
(`GWMemoir.GwIsoFormThm`), for the cut-off `stdCutoff`, and `T_a` the gluing family `g2aFam` of
`GWMemoir.G2A2`, `T_0 = ∂̄`.

* `g2aSp`, `g2aFm`, `g2aBs`: the splicing, the family of the fibres and the base retraction
  `(a, v) ↦ (a, π_a v)` on `{|a| < a₁} × X`.
* **`g2a_filler`**: `w ↦ (1 - Π_a) T_a w` is a topological isomorphism `ker π_a → ker Π_a`.
* **`g2a_point`**: the hypotheses `P1BgPoint` at every smooth point of the core.
* **`g2aCR`**: the section `(a, v) ↦ T_a v` of `K → O`.
* **`g2aCR_prop_4_7_section`**, **`g2aCR_chartProps`**, **`g2aCR_fillerIndex`**: sc-smooth and
  regularizing, the chart data at every smooth point, and the index `2` there.  There is no
  restriction of the radius `a₁` of the core.
* **`g2aCR_isScFredholmSection`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (stdCutoff isCutoff_stdCutoff)
open StrongBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "SF" => fibreSc J A δ h0 hmono (gwIsoFD_formsDense J hF hS δ h0 hmono)
local notation "a1" => gwIsoKP_a1 A hF
local notation "TT" => g2aFam J S j δ h0 hmono hD hS hF hδ0 hδ G

/-! ## 1. The splicing, the fibres and the base retraction -/

/-- The splicing of the node chart, with the cut-off `stdCutoff`. -/
abbrev g2aSp : ScSplicing (ScBanach.const ℂ) (SE) univ :=
  gwIsoLS_splicing S j isCutoff_stdCutoff hF hD hδ0

/-- The family of the fibres `Π_a(X₀)`. -/
abbrev g2aFm : GwIsoFormFam := gwIsoFT_fam J S j δ h0 hmono hS hF isCutoff_stdCutoff

lemma g2a_isOpen_V : IsOpen ((g2aSp S j δ h0 hmono hD hF hδ0).V : Set ℂ) :=
  isOpen_lt continuous_norm continuous_const

lemma g2a_V_lt (a : ℂ) (ha : a ∈ (g2aSp S j δ h0 hmono hD hF hδ0).V) :
    ‖a‖ < (g2aFib (g2aFm J S j δ h0 hmono hS hF)).r := ha

/-- **The base retraction** `(a, v) ↦ (a, π_a v)` on `{|a| < a₁} × X`. -/
abbrev g2aBs : P1BgBase (V := ℂ) (W := SE) (g2aSp S j δ h0 hmono hD hF hδ0).core
    (g2aFib (g2aFm J S j δ h0 hmono hS hF)) :=
  g2aBase (g2aSp S j δ h0 hmono hD hF hδ0) (g2a_isOpen_V S j δ h0 hmono hD hF hδ0)
    (g2a_V_lt J S j δ h0 hmono hD hS hF hδ0)

local notation "SP" => g2aSp S j δ h0 hmono hD hF hδ0
local notation "FM" => g2aFm J S j δ h0 hmono hS hF
local notation "BS" => g2aBs J S j δ h0 hmono hD hS hF hδ0
local notation "MM" => g2aPFam J S j δ h0 hmono hD hS hF hδ0 hδ G
local notation "HO" => gwIsoLS_isScRetract_core S j isCutoff_stdCutoff hF hD hδ0
local notation "O0" => gwIsoLF_o0 S j hD hF hδ0 isCutoff_stdCutoff

/-- The domain of the base retraction is `{|a| < a₁} × X`. -/
lemma g2aBs_U : (BS).r.U = linFamU (SE) a1 := by
  ext p
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- `(a, v) ↦ T_a v` is sc-smooth on the domain. -/
theorem g2a_glue_smooth : IsScSmooth (E := linFamDom (SE)) (F := SF) (BS).r.U
    (linFamMap (TT)) := by
  rw [g2aBs_U]
  exact g2aFam_isScSmooth J S j δ h0 hmono hD hS hF hδ0 hδ G

/-- `(a, v) ↦ T_a v` has Memoir Proposition 4.7 on the domain. -/
theorem g2a_glue_prop_4_7 : Prop_4_7 (E := linFamDom (SE)) (F := SF) (BS).r.U
    (linFamMap (TT)) := by
  rw [g2aBs_U]
  exact prop_4_7_linFam (g2aFam_isScSmooth J S j δ h0 hmono hD hS hF hδ0 hδ G) (MM).hT

/-! ## 2. The filler and `P1BgPoint` -/

variable {e : (linFamDom (sectionSc A δ h0 hmono hD)) 0}

lemma g2a_isOpen_sub : IsOpen ((fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U) :=
  (BS).isOpen.preimage (continuous_id.add continuous_const)

lemma g2a_maps_sub : MapsTo (fun v : (linFamDom (SE)) 0 => v + e)
    ((fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U) (linFamU (SE) a1) := fun _ hv => hv.1

/-- **The filler**: at a smooth `e = (a, v₀)`, `|a| < a₁`, the map `w ↦ (1 - Π_a) T_a w` is a
topological isomorphism `ker π_a → ker Π_a`; `T_a w` is the linearization of the filled section at
`e` in the direction `(0, w)`. -/
theorem g2a_filler (he : e ∈ (linFamDom (SE)).smooth) (h : ‖e.1‖ < a1) :
    P1B3Filler (SP) (g2aFib (FM)) (BS).r.U (linFamMap (TT)) e := by
  set KS := LinearMap.ker (((SP).proj e.1 : (SE) 0 →L[ℝ] (SE) 0) : (SE) 0 →ₗ[ℝ] (SE) 0)
  set KP := LinearMap.ker (((g2aFib (FM)).P e.1 0 :
    (g2aFib (FM)).X 0 →L[ℝ] (g2aFib (FM)).X 0) : (g2aFib (FM)).X 0 →ₗ[ℝ] (g2aFib (FM)).X 0)
  have hmem : ∀ w : KS, p1b3Co (g2aFib (FM)) e.1 0 ((TT) e.1 0 (w : (SE) 0)) ∈ KP := fun w => by
    refine LinearMap.mem_ker.2 ?_
    change (g2aFib (FM)).P e.1 0 (_ - (g2aFib (FM)).P e.1 0 _) = 0
    rw [map_sub]
    exact sub_eq_zero.2 ((g2aFib (FM)).idem e.1 h _).symm
  let f : KS →L[ℝ] KP := (((p1b3Co (g2aFib (FM)) e.1 0).comp ((TT) e.1 0)).comp
    KS.subtypeL).codRestrict KP hmem
  have hinj : Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun w hw => Subtype.ext ?_
    exact g2a_inj J S j δ h0 hmono hD hS hF hδ0 hδ G h w (LinearMap.mem_ker.1 w.2)
      (congrArg Subtype.val hw)
  have hsurj : Surjective f := fun ζ => by
    obtain ⟨w, hw, hw2⟩ := g2a_onto J S j δ h0 hmono hD hS hF hδ0 hδ G h (ζ : (g2aFib (FM)).X 0)
      (LinearMap.mem_ker.1 ζ.2)
    exact ⟨⟨w, LinearMap.mem_ker.2 hw⟩, Subtype.ext hw2⟩
  have : CompleteSpace KS := (((SP).proj e.1).isClosed_ker).completeSpace_coe
  have : CompleteSpace KP := (((g2aFib (FM)).P e.1 0).isClosed_ker).completeSpace_coe
  refine ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), fun w => ?_⟩
  change p1b3Co (g2aFib (FM)) e.1 0 ((TT) e.1 0 (w : (SE) 0)) = _
  congr 1
  obtain ⟨e', he'⟩ := (linFamDom (SE)).mem_smooth_iff.1 he 1
  have h0U : (0 : (linFamDom (SE)) 1) ∈ (linFamDom (SE)).lvlSet
      ((fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + e ∈ (BS).r.U
    rw [zero_add]
    exact ⟨h, mem_univ _⟩
  have h1 := g2a_levelDeriv (MM) he (g2a_isOpen_sub J S j δ h0 hmono hD hS hF hδ0)
    (g2a_maps_sub J S j δ h0 hmono hD hS hF hδ0) (m := 0) h0U he' (w : (SE) 0)
  have h2 : ((0 : (linFamDom (SE)) 1).1 + e.1 : ℂ) = e.1 := zero_add _
  rw [h2, levelDeriv_zero] at h1
  exact h1.symm

/-- **The coordinates**: Memoir Propositions 4.7, 4.23, 4.25 for `v ↦ T(v + e)`, with
`A = ℂ ⊕ 0`, `H = 0 ⊕ X`. -/
theorem g2a_coord (he : e ∈ (linFamDom (SE)).smooth) (h : ‖e.1‖ < a1) :
    P1B3Coord (g2aFib (FM)) (BS).r.U (linFamMap (TT)) e := by
  have hUo := g2a_isOpen_sub J S j δ h0 hmono hD hS hF hδ0 (e := e)
  have hm := g2a_maps_sub J S j δ h0 hmono hD hS hF hδ0 (e := e)
  have hd := fun a (_ : ‖a‖ < a1) => (g2aFam_isScFredholm J S j δ h0 hmono hD hS hF hδ0 hδ G a).2
  have h0U : (0 : (linFamDom (SE)) 0) ∈ (fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U := by
    change 0 + e ∈ (BS).r.U
    rw [zero_add]
    exact ⟨h, mem_univ _⟩
  exact ⟨linFamA (SE), linFamH (SE), g2a_prop_4_7 (MM) he hUo hm, g2a_prop_4_23 (MM) hd he hUo hm,
    g2a_prop_4_25 (MM) he hUo hm,
    IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm
      (SE).isScSplitting_bot_top, inferInstance, g2a_split (MM) hd he hUo hm h0U⟩

/-- **The linearization of `v ↦ T(v + e)` at `0` has index `2`.** -/
theorem g2a_index_two (he : e ∈ (linFamDom (SE)).smooth) (h : ‖e.1‖ < a1) :
    (scDeriv ((fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U)
        (fun v => linFamMap (TT) (v + e)) 0).IsFredholm ∧
      fredholmIndex (scDeriv ((fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U)
        (fun v => linFamMap (TT) (v + e)) 0) = 2 := by
  have h0U : (0 : (linFamDom (SE)) 0) ∈ (fun v : (linFamDom (SE)) 0 => v + e) ⁻¹' (BS).r.U := by
    change 0 + e ∈ (BS).r.U
    rw [zero_add]
    exact ⟨h, mem_univ _⟩
  exact g2a_index (MM) (d := 0)
    (fun a _ => (g2aFam_isScFredholm J S j δ h0 hmono hD hS hF hδ0 hδ G a).2) he
    (g2a_isOpen_sub J S j δ h0 hmono hD hS hF hδ0) (g2a_maps_sub J S j δ h0 hmono hD hS hF hδ0) h0U

/-- **`P1BgPoint` at every smooth point of the core.** -/
theorem g2a_point (he : e ∈ (linFamDom (SE)).smooth) (heO : e ∈ (SP).core) :
    P1BgPoint (BS) (linFamMap (TT)) e :=
  g2aB_point _ _ heO he (g2a_glue_smooth J S j δ h0 hmono hD hS hF hδ0 hδ G)
    (fun _ hy hP => g2a_core_of_mem_L J S j δ h0 hmono hD hS hF hδ0 hδ G hy hP)
    (g2a_filler J S j δ h0 hmono hD hS hF hδ0 hδ G he heO.1)
    (g2a_coord J S j δ h0 hmono hD hS hF hδ0 hδ G he heO.1)

/-- `Π_a T_a v = T_a v` on the core. -/
lemma g2a_glue_mem (x : (linFamDom (SE)) 0) (hx : x ∈ (SP).core) :
    (g2aFib (FM)).P x.1 0 (linFamMap (TT) x) = linFamMap (TT) x :=
  g2a_mem_L J S j δ h0 hmono hD hS hF hδ0 hδ G hx.1 hx.2

/-! ## 3. The section -/

/-- **The strong bundle of the forms over the core**, for the cut-off `stdCutoff`. -/
abbrev g2aBun : StrongBundle (gwIsoLF_poly S j hD hF hδ0 isCutoff_stdCutoff)
    (pullbackProj (gwIsoFB_pD (FM))
      (gwIsoFB_par S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl)) :=
  gwIsoFB_B S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl

/-- **The Cauchy–Riemann section over the core**, `(a, v) ↦ ((a, v), (a, T_a v))`. -/
def g2aCR : gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff →
    gwIsoFB_K S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl :=
  g2aSec (Φ := FM) (BS) (g2a_glue_mem J S j δ h0 hmono hD hS hF hδ0 hδ G)

local notation "CR" => g2aCR J S j δ h0 hmono hD hS hF hδ0 hδ G
local notation "BB" => g2aBun J S j δ h0 hmono hD hS hF hδ0

/-- The value of the section at `(a, v)` is `T_a v`. -/
lemma g2aCR_val (x : gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff) :
    ((CR) x).1.2.1.2 = (TT) x.down.1.1 0 x.down.1.2 := rfl

lemma g2aCR_isSection : IsSection (pullbackProj (gwIsoFB_pD (FM))
    (gwIsoFB_par S j hD hF hδ0 isCutoff_stdCutoff (FM) le_rfl)) (CR) := fun _ => rfl

/-- **Memoir Proposition 4.7, first part**: the section is sc-smooth and regularizing. -/
theorem g2aCR_prop_4_7_section : Prop_4_7_section (BB) (CR) := by
  have := g2a_paracompact (FM) (HO) (O0) (BS)
  exact g2aSec_prop_4_7 (HO) (O0) (BS) (g2a_glue_mem J S j δ h0 hmono hD hS hF hδ0 hδ G)
    (g2a_glue_prop_4_7 J S j δ h0 hmono hD hS hF hδ0 hδ G)

/-- **Memoir Propositions 4.7, 4.23, 4.25 for the section** at every smooth point of the core
(any `a` with `|a| < a₁`): the chart data `ChartProps`, with the filling `v ↦ T(v + e)`. -/
theorem g2aCR_chartProps (x₀ : gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff)
    (hx₀ : x₀ ∈ (gwIsoLF_poly S j hD hF hδ0 isCutoff_stdCutoff).smoothSet) :
    ChartProps (B := BB) (CR) x₀ := by
  have := g2a_paracompact (FM) (HO) (O0) (BS)
  have hc : (saUPolyR (HO) (O0)).IsChart (saURetractChart (HO) (O0)) :=
    (saUPolyR (HO) (O0)).isChart_of_mem (mem_singleton _)
  have he := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  exact g2a_chartProps (HO) (O0) (BS) (g2a_glue_mem J S j δ h0 hmono hD hS hF hδ0 hδ G)
    (g2a_glue_smooth J S j δ h0 hmono hD hS hF hδ0 hδ G) x₀ hx₀
    (g2a_point J S j δ h0 hmono hD hS hF hδ0 hδ G he x₀.down.2)

/-- **The index is `2`** at every smooth point of the core: the filling `v ↦ T(v + e)` has at `0` a
Fredholm linearization of index `2`. -/
theorem g2aCR_fillerIndex (x₀ : gwIsoLF_O S j hD hF hδ0 isCutoff_stdCutoff)
    (hx₀ : x₀ ∈ (gwIsoLF_poly S j hD hF hδ0 isCutoff_stdCutoff).smoothSet) :
    Index46FFillerIndex (BB) (CR) x₀ 2 := by
  have := g2a_paracompact (FM) (HO) (O0) (BS)
  have hc : (saUPolyR (HO) (O0)).IsChart (saURetractChart (HO) (O0)) :=
    (saUPolyR (HO) (O0)).isChart_of_mem (mem_singleton _)
  have he := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  exact g2a_fillerIndex (HO) (O0) (BS) (g2a_glue_mem J S j δ h0 hmono hD hS hF hδ0 hδ G)
    (g2a_glue_smooth J S j δ h0 hmono hD hS hF hδ0 hδ G) x₀ hx₀
    (g2a_point J S j δ h0 hmono hD hS hF hδ0 hδ G he x₀.down.2)
    (g2a_index_two J S j δ h0 hmono hD hS hF hδ0 hδ G he x₀.down.2.1)

/-- **The section is sc-Fredholm** over the core of the family at the self-node. -/
theorem g2aCR_isScFredholmSection : (BB).IsScFredholmSection (CR) :=
  (isScFredholmSection_of_chartProps
    (g2aCR_prop_4_7_section J S j δ h0 hmono hD hS hF hδ0 hδ G) fun x hx =>
      g2aCR_chartProps J S j δ h0 hmono hD hS hF hδ0 hδ G x hx).1

end GWMemoir
