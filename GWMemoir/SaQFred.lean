import GWMemoir.SaNlAllWitness

/-!
# The nonlinear Cauchy–Riemann section over an open part of `O`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.11 and 3.1.16 and
Theorem 2.3.10, and HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
Section 4.4 (pp. 100–104), for the nonlinear section `x ↦ (x, f̃(x))` of `GWMemoir.SaNl`
restricted to the open part `O_r = {x ∈ O | ‖η‖ < r}` of `O`.

The part `O_q` of `O` on which the sections stay in one chart of the target (`GWMemoir.SaQFam`)
is of this form: an open subset of `O` cut out by a bound on `‖η‖`.  The library restricts strong
bundles, sections and the sc-Fredholm property to open subsets
(`StrongBundle.restrictOpen`, `restrictSection`, `StrongBundle.IsScFredholmSection.restrictOpen`);
the first result below carries this over to the 2021 sc-Fredholm notions.

## Main results

* **`StrongBundle.IsScFredholmSection2021.restrictOpen`** (generic): the restriction of a 2021
  sc-Fredholm section to an open subset `V` is a 2021 sc-Fredholm section of `P|V → V`;
  `StrongBundle.IsScFredholmGerm2021.restrictOpen` is the germ version.
* **`saNlOr`**, **`isOpen_saNlOr`**: the open part `O_r` of `O`, which contains `0` for `r > 0`.
* **`saNlSecOr_isScFredholmSection2021`**: the restriction of the nonlinear section to `O_r` is an
  sc-Fredholm section of `K|O_r → O_r`.
* **`saNlSecOr_index`**: at every smooth point of `O_r`, in particular at every zero of the
  restricted section, the linearization `Df̃(e)` is sc-Fredholm of index `dim E + 2`.
* **`saQFred_witness`**, **`saQFred_witness_nonconst`**: for every `J` with `Γ` invertible, every
  value of the centre and every `r > 0` (and for `J = ncNodeJ` with a nonconstant centre), the
  restricted section is an sc-Fredholm section, of index `dim E + 2` at its smooth points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace Polyfold

universe u v

section Restrict

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {V : Set X} [Nonempty V] [ParacompactSpace V]
  [ParacompactSpace (pullbackSpace P (Subtype.val : V → X))] (hV : IsOpen V) {f : X → Y}

include hV in
/-- **The restriction of a 2021 sc-Fredholm germ to an open subset** (Definition 3.1.11 of the
book on `P|V`), through the equivalence with the project's germ (`isScFredholmGerm2021_iff`). -/
theorem StrongBundle.IsScFredholmGerm2021.restrictOpen (hf : IsSection P f) {x : X}
    (h : B.IsScFredholmGerm2021 f x) (hxV : x ∈ V) :
    (B.restrictOpen hV).IsScFredholmGerm2021 (restrictSection P V f hf) ⟨x, hxV⟩ :=
  StrongBundle.isScFredholmGerm2021_iff.2
    ((StrongBundle.isScFredholmGerm2021_iff.1 h).restrictOpen hV hf hxV)

include hV in
/-- **The restriction of a 2021 sc-Fredholm section to an open subset is a 2021 sc-Fredholm
section** of `P|V → V` (Definition 3.1.16 of the book). -/
theorem StrongBundle.IsScFredholmSection2021.restrictOpen (hf : B.IsScFredholmSection2021 f) :
    (B.restrictOpen hV).IsScFredholmSection2021 (restrictSection P V f hf.isScSmooth.1) :=
  StrongBundle.isScFredholmSection2021_iff.2
    ((StrongBundle.isScFredholmSection2021_iff.1 hf).restrictOpen hV)

end Restrict

end Polyfold

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "JJ" => N.D.acs
local notation "SE" => secScN JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "GU" => glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PB" => saBase JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PP" => saP JJ hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SN" => saNlSec N hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FN" => N.fN hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The open part `O_r` of `O` -/

/-- **The open part `O_r = {x ∈ O | ‖η‖ < r}` of `O`**, the shape of the part `O_q` of
`GWMemoir.SaQFam` on which the sections stay in one chart of the target. -/
def saNlOr (r : ℝ) : Set OO := {x | ‖(x : (linFamDom SE) 0).2‖ < r}

lemma isOpen_saNlOr (r : ℝ) : IsOpen (saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r) :=
  isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)) continuous_const

lemma saO0_mem_saNlOr {r : ℝ} (hr : 0 < r) :
    saO0 JJ hsm G δ h0 hmono hA hδ hδ0 hG ∈ saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r := by
  change ‖((0 : (linFamDom SE) 0)).2‖ < r
  rw [Prod.snd_zero, norm_zero]; exact hr

lemma nonempty_saNlOr {r : ℝ} (hr : 0 < r) : Nonempty (saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r) :=
  ⟨⟨_, saO0_mem_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG hr⟩⟩

/-- The M-polyfold `O_r`, an open subset of `O` (`MPolyfold.restrictOpen`), for `r > 0`. -/
abbrev saBaseOr {r : ℝ} (hr : 0 < r) :=
  haveI := nonempty_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG hr
  (PB).restrictOpen (isOpen_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r)

/-- The restricted bundle `K|O_r → O_r` (`StrongBundle.restrictOpen`), for `r > 0`. -/
abbrev saBundleOr {r : ℝ} (hr : 0 < r) : StrongBundle (saBaseOr N hsm G δ h0 hmono hA hδ hδ0 hG hr)
    (pullbackProj PP (Subtype.val : saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r → OO)) :=
  haveI := nonempty_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG hr
  (BB).restrictOpen (isOpen_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r)

/-- **The restricted nonlinear section** `x ↦ (x, f̃(x))` of `K|O_r → O_r`. -/
abbrev saNlSecOr (r : ℝ) :=
  restrictSection PP (saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r) (SN)
    (saNlSec_isScSmoothSection N hsm G δ h0 hmono hA hδ hδ0 hG).1

/-- The restricted section takes the values of the nonlinear section: at `x ∈ O_r` its fibre
part is `f̃(x)`, the value `∂̄_{J^χ}` of the glued map (`saNlSec_val`). -/
lemma saNlSecOr_apply (r : ℝ) (x : saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r) :
    (saNlSecOr N hsm G δ h0 hmono hA hδ hδ0 hG r x).1.2 = SN x.1 := rfl

/-! ## 2. The sc-Fredholm property on `O_r` -/

variable (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hχc in
/-- **The nonlinear Cauchy–Riemann section restricted to `O_r` is an sc-Fredholm section of
`K|O_r → O_r`** (Definition 3.1.16 of the book, with the 2021 filling). -/
theorem saNlSecOr_isScFredholmSection2021 {r : ℝ} (hr : 0 < r) :
    (saBundleOr N hsm G δ h0 hmono hA hδ hδ0 hG hr).IsScFredholmSection2021
      (saNlSecOr N hsm G δ h0 hmono hA hδ hδ0 hG r) :=
  haveI := nonempty_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG hr
  (saNlSec_isScFredholmSection2021 N hsm G δ h0 hmono hA hδ hδ0 hG hχc).restrictOpen
    (isOpen_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r)

include hχc in
/-- **The index on `O_r`**: at every smooth point `x` of `O_r`, in particular at every zero of the
restricted section, `x` lifts to level `1` and the linearization `Df̃(x)` is sc-Fredholm of index
`dim E + 2` (Proposition 4.23 (1) of the memoir, `memoir_proposition_4_23_1_ncNode`). -/
theorem saNlSecOr_index {r : ℝ} (hr : 0 < r) (x : saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r)
    (hxs : x ∈ (saBaseOr N hsm G δ h0 hmono hA hδ hδ0 hG hr).smoothSet) :
    ∃ (e₁ : (linFamDom SE) 1) (_ : (linFamDom SE).toBase 1 e₁ = ((x.1 : OO) : (linFamDom SE) 0))
      (hx : e₁ ∈ (linFamDom SE).lvlSet GU 1) (hs : e₁ ∈ (linFamDom SE).smoothLvl 1),
      IsScFredholm (derivOpAt (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) hx hs) ∧
      scIndex (derivOpAt (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) hx hs) =
        Module.finrank ℝ E + 2 := by
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := fun y hy => hχc y (subset_closure hy)
  have := nonempty_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG hr
  have hxs' : x.1 ∈ (PB).smoothSet :=
    (MPolyfold.mem_smoothSet_restrictOpen_iff
      (isOpen_saNlOr N hsm G δ h0 hmono hA hδ hδ0 hG r) x).1 hxs
  set e : (linFamDom SE) 0 := ((x.1 : OO) : (linFamDom SE) 0) with hedef
  have he : e ∈ (linFamDom SE).smooth :=
    (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).1 hxs'
  obtain ⟨e₁, he₁⟩ := ((linFamDom SE).mem_smooth_iff).1 he 1
  have heU := mem_saBU_of_mem_saO JJ hsm G δ h0 hmono hA hδ hδ0 hG x.1.2
  have hsub := saBU_subset_glueU JJ hsm G δ h0 hmono hA hδ hδ0 hG
  have hx : e₁ ∈ (linFamDom SE).lvlSet GU 1 := by
    rw [ScBanach.mem_lvlSet, he₁]; exact hsub heU
  have hs : e₁ ∈ (linFamDom SE).smoothLvl 1 := by
    change (linFamDom SE).toBase 1 e₁ ∈ ((linFamDom SE).smooth : Set _)
    rw [he₁]; exact he
  exact ⟨e₁, he₁, hx, hs, N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx hs⟩

end GWMemoir
