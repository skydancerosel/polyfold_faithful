import GWMemoir.Torus4Node
import GWMemoir.SaFredBundle
import GWMemoir.GwIsoBunGen

/-!
# The strong bundle over the nodal chart of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 46–51, the hat
gluing `⊕̂_a`, `⊖̂_a` and the projection `ρ_a` onto its kernel part), §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), §1.2 (p. 7, Theorem 1.10); read through the 2021 book, Proposition
2.6.8 (pull-backs of strong bundles) and Definitions 17.7.1–17.7.4.  The base is the family
`saQUnif` on `O_q` of `GWMemoir.SaQUnif`, at the nodal constant map `u ≡ q` (`GWMemoir.Torus4Node`
for the torus).

`GWMemoir.SaFredBundle` builds the strong bundle `K → O` over the splicing core `O` (`|a| < a₂`),
the fibre over `(a, η)` being `{ξ ∈ F | ρ_a ξ = ξ}`, `F = H^{2,δ₀}` the `(0,1)`-forms on the two
spheres.  Here it is pulled back to `O_q`.

* `t4nb_saA2_eq`: `a₂ = a₁`, so `O_q ⊆ O` (`t4nb_subset_saO`); `t4nbι`, **`t4nbι_isScSmoothMap`**:
  the inclusion `O_q → O` is sc-smooth.
* **`t4nbData`**: for every uniformizer `Ψ` with an sc-smooth map `ι : O_Ψ → O` and a trivial
  action, the bundle data `ι*K` of `GWMemoir.GwIsoBunGen`, fibre `{ξ | ρ_a ξ = ξ}` over `p` with
  `ι(p) = (a, η)` (`t4nbData_mem_L`).
* For the splitting `12 | 34` (`saQUnif`): `t4nbV`, `t4nbFb`, **`t4nbFb_proposition_3_39`**: the
  vector bundle GCT, the strong bundle uniformizer construction `F̄(α) = {Ψ̄}` and Proposition 3.39
  (1); **`t4nbV_fibre`**: the fibre of `W` over `Ψ(a, η)` is `{ξ | ρ_a ξ = ξ}`; `t4nbCover`;
  **`t4nb_theorem_1_10`**: Theorem 1.10, the strong polyfold bundle `W → Z`.

## Readings

* The fibre over `Ψ(a, η)` is taken as the subspace `ρ_a(F)` of the space `F` of pairs of
  forms on the two spheres, as in the memoir's construction of the strong bundle by splicing
  (§2.4).  Identifying it with the `(0,1)`-forms along `Ψ(a, η)` on the glued surface `S_a`
  through `⊕̂_a` is the fibre representation, not built here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory StrongBundle
open Neck (isCutoff_stdCutoff)

/-! ### 1. The two parameter disks agree -/

section Disk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hG : GlueCharts A)

lemma t4nb_glSmall_anti {ρ ρ' : ℝ} (h : |ρ| ≤ |ρ'|) : glSmall ρ' ≤ glSmall ρ := by
  unfold glSmall
  refine min_le_min_left _ (inv_anti₀ (Real.log_pos ?_) (Real.log_le_log ?_ ?_))
  · linarith [abs_nonneg ρ, Real.exp_pos 1]
  · linarith [abs_nonneg ρ, Real.exp_pos 1]
  · linarith

/-- **`a₂ = a₁`**: the disk of the fibre splicing contains the disk of the base splicing. -/
lemma t4nb_saA2_eq : saA2 hG = saA1 hG := by
  refine min_eq_left (t4nb_glSmall_anti ?_)
  have hS : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold saSig
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * (|glSigma hG| + ∑ j, |A.s0 j| + 1) + 6 by
    linarith [abs_nonneg (glSigma hG)])]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [abs_nonneg (glSigma hG), le_abs_self (glSigma hG), neg_abs_le (glSigma hG)]

end Disk

/-! ### 2. `O_q` inside the base `O` of the strong bundle `K → O` -/

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

lemma t4nb_mem_saO (p : OQ) : (p.1 : (linFamDom SE) 0) ∈ OO :=
  (mem_saO_iff J hsm G δ h0 hmono hA hδ hδ0 hG _).2
    ⟨(t4nb_saA2_eq hG).symm ▸ p.2.1.1, p.2.1.2⟩

lemma t4nb_subset_saO :
    saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff ⊆ OO :=
  fun x hx => t4nb_mem_saO q J hsm G δ h0 hmono hA hδ hδ0 hG ⟨x, hx⟩

/-- The inclusion `O_q → O`. -/
def t4nbι (x : ULift.{1} OQ) : OO :=
  ⟨x.down.1, t4nb_mem_saO q J hsm G δ h0 hmono hA hδ hδ0 hG x.down⟩

lemma continuous_t4nbι : Continuous (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  ((continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _

/-- **The inclusion `O_q → O` is sc-smooth**: in the charts it is the identity of
`ℂ ⊕ H^{3,δ₀}_c` on the sub-retract `O_q ⊆ O`. -/
theorem t4nbι_isScSmoothMap :
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff).IsScSmoothMap
      (saBase J hsm G δ h0 hmono hA hδ hδ0 hG) (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  classical
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (continuous_t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG).continuousOn fun y _ =>
    ⟨saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
      (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff),
     saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG, univ, ?_, isChart_retractChart _ _, isOpen_univ,
     mem_univ _, fun z _ => ⟨mem_univ _, mem_univ _⟩, fun z _ => mem_univ _, ?_⟩
  · exact MPolyfold.isChart_of_mem _ (mem_singleton _)
  · have himg : ⇑(saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG
        isCutoff_stdCutoff) (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG
        isCutoff_stdCutoff)).toPartialEquiv '' univ =
        saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff := by
      ext x
      refine ⟨fun ⟨y, _, hy⟩ => hy ▸ y.down.2, fun hx => ⟨ULift.up ⟨x, hx⟩, mem_univ _, rfl⟩⟩
    have heq : EqOn _root_.id (⇑(saBaseChart J hsm G δ h0 hmono hA hδ hδ0 hG).toPartialEquiv ∘
        t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG ∘
        (saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
          (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)).symm)
        (saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff) := by
      intro x hx
      change x = ((t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG (if h : x ∈ saQCoreSet q J hsm G δ h0
        hmono hA hδ hδ0 hG isCutoff_stdCutoff then ULift.up ⟨x, h⟩ else ULift.up
        (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)) : OO) :
          (linFamDom SE) 0)
      split_ifs with h
      · rfl
      · exact absurd hx h
    rw [himg]
    refine ⟨fun x _ => (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG
        ((saURetractChart (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)
          (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)).symm x)).2,
      fun R hR => R.isScSmooth.congr R.isScDomain fun y hy => heq (by
        have h := R.apply_mem_retract hy; rw [hR] at h; exact h)⟩

end Incl

/-! ### 3. The bundle data `ι*K → O_q` over a uniformizer on `O_q` -/

section Data

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PP" => saP J hsm G δ h0 hmono hA hδ hδ0 hG

/-- The fibre `P⁻¹(x) ≃L {ξ | ρ_a ξ = ξ}` of `K → O`. -/
def t4nbFibCLE (x : OO) : (PP ⁻¹' {x}) ≃L[ℝ] saFib J hsm G δ h0 hmono hA hδ hδ0 hG x :=
  { toLinearEquiv := (saFibEquiv J hsm G δ h0 hmono hA hδ hδ0 hG x).linearEquiv ℝ
    continuous_toFun := ((continuous_snd.comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun := ((continuous_const.prodMk continuous_subtype_val).subtype_mk
      _).subtype_mk _ }

/-- The fibre `L(x) = {ξ | ρ_a ξ = ξ}`, in `ULift F₀`. -/
abbrev t4nbL (x : OO) : Submodule ℝ (ULift.{1} (SF 0)) :=
  (saFib J hsm G δ h0 hmono hA hδ hδ0 hG x).comap
    ((ContinuousLinearEquiv.ulift : ULift.{1} (SF 0) ≃L[ℝ] SF 0) : ULift.{1} (SF 0) →ₗ[ℝ] SF 0)

/-- `{ξ | ρ_a ξ = ξ} ≃L L(x)`. -/
def t4nbUpCLE (x : OO) : saFib J hsm G δ h0 hmono hA hδ hδ0 hG x ≃L[ℝ]
    t4nbL q J hsm G δ h0 hmono hA hδ hδ0 hG x :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearEquiv.ulift : ULift.{1} (SF 0) ≃L[ℝ] SF 0).symm.toContinuousLinearMap.comp
      (saFib J hsm G δ h0 hmono hA hδ hδ0 hG x).subtypeL).codRestrict _ fun v => v.2)
    (((ContinuousLinearEquiv.ulift : ULift.{1} (SF 0) ≃L[ℝ] SF 0).toContinuousLinearMap.comp
      (t4nbL q J hsm G δ h0 hmono hA hδ hδ0 hG x).subtypeL).codRestrict _ fun w => w.2)
    (fun _ => rfl) fun _ => rfl

variable {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer)
  (ιO : Ψ.O → saO J hsm G δ h0 hmono hA hδ hδ0 hG)
  (hι : Ψ.P.IsScSmoothMap (saBase J hsm G δ h0 hmono hA hδ hδ0 hG) ιO)
  (hact : ∀ (g : Ψ.G) (x : Ψ.O), g • x = x)

/-- The total space `ι*K = {(p, k) ∈ O_q × K : P(k) = ι(p)}`. -/
abbrev t4nbK : Type 1 := pullbackSpace PP ιO

instance t4nbK_paracompact :
    ParacompactSpace (t4nbK q J hsm G δ h0 hmono hA hδ hδ0 hG Ψ ιO) :=
  (BB).paracompactSpace_pullback Ψ.P ιO

/-- The action of `G` on `ι*K`, trivial. -/
instance t4nbK_mulAction : MulAction Ψ.G (t4nbK q J hsm G δ h0 hmono hA hδ hδ0 hG Ψ ιO) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

include hact in
/-- `L(p) = {ξ | ρ_a ξ = ξ}`, `ι(p) = (a, η)`, with `G` acting trivially. -/
def t4nbRep : GwIsoBunRep Ψ (ULift.{1} (SF 0)) where
  L p := t4nbL q J hsm G δ h0 hmono hA hδ hδ0 hG (ιO p)
  isClosed_L _ := (isClosed_saFib J hsm G δ h0 hmono hA hδ hδ0 hG _).preimage
    (ContinuousLinearEquiv.ulift : ULift.{1} (SF 0) ≃L[ℝ] SF 0).continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem g p _ h := by rw [hact g p]; exact h

/-- **The bundle data over `O_q`**: `ι*K` (Proposition 2.6.8 of the book), the fibre over `p` with
`ι(p) = (a, η)` being `{ξ ∈ F | ρ_a ξ = ξ}`, `F` the `(0,1)`-forms of class `(2, δ₀)` on the
two spheres (memoir p. 7 and §2.4, pp. 46–51). -/
def t4nbData : GwIsoBunData Ψ (ULift.{1} (SF 0)) where
  rep := t4nbRep q J hsm G δ h0 hmono hA hδ hδ0 hG Ψ ιO hact
  K := t4nbK q J hsm G δ h0 hmono hA hδ hδ0 hG Ψ ιO
  p := pullbackProj PP ιO
  B := (BB).pullback hι
  p_smul g k := (hact g _).symm
  isStrongBundleMap_smul g := by
    have e : (fun x : Ψ.O => g • x) = _root_.id := funext (hact g)
    rw [e]
    exact isStrongBundleMap_pullbackPair (BB) hι Ψ.P.isScSmoothMap_id
      ((BB).isStrongBundleMap_pullbackProj' hι)
  fiber p := (pullbackFiberCLE p).trans ((t4nbFibCLE q J hsm G δ h0 hmono hA hδ hδ0 hG _).trans
    (t4nbUpCLE q J hsm G δ h0 hmono hA hδ hδ0 hG _))
  fiber_smul _ _ := rfl

theorem t4nbData_mem_L (p : Ψ.O) (ξ : ULift.{1} (SF 0)) :
    ξ ∈ (t4nbData q J hsm G δ h0 hmono hA hδ hδ0 hG Ψ ιO hι hact).rep.L p ↔
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 (ιO p : (linFamDom (secScN J hsm G δ h0 hmono hA hδ
        hδ0 hG)) 0).1 ξ.down = ξ.down :=
  mem_saFib J hsm G δ h0 hmono hA hδ hδ0 hG

end Data

/-! ### 4. The splitting `12 | 34`: the family `saQUnif` -/

section SaQ

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  (h1 : ∀ j, A.s0 j = 1)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "ΨQ" => saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1
local notation "HB" => saQU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG
  isCutoff_stdCutoff h1
local notation "HM" => gwMetrizable (HB) saQ_theorem_3_13 (saQ_csClosed _) saQ_pointFinite
  (saQ_theorem_3_22 _) (saQ_theorem_1_6_sc _)
local notation "SZ" => saQPC om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1

/-- `Ψ` as a local uniformizer of the GCT `Z` on `O_q` (Theorem 19.2.2 (3)). -/
abbrev t4nbΨ :
    (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).LocalUniformizer :=
  toLocalUniformizer (HM) (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG
    isCutoff_stdCutoff)) (show ΨQ ∈ (saQU om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
      h1).F _ from mem_singleton _)

/-- Every object of `Z` is `Ψ(a, η)`. -/
theorem t4nbΨ_surj : ∀ α, ∃ z, (t4nbΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).obj z = α :=
  fun α => let ⟨p, hp⟩ := exists_saQObjC h1 α; ⟨ULift.up p, hp⟩

/-- `Ψ ∈ F(α)` for every object `α`. -/
theorem t4nbΨ_mem : ∀ α, t4nbΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 ∈ (SZ).F α :=
  fun _ => mem_singleton _

/-- The bundle data `ι*K` over `Ψ`. -/
abbrev t4nbD : GwIsoBunData (t4nbΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).toUniformizer
    (ULift.{1} (SF 0)) :=
  t4nbData q J hsm G δ h0 hmono hA hδ hδ0 hG _ (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG)
    (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG) fun _ _ => rfl

/-- **The vector bundle GCT `W → Z` over the nodal chart** (2021 Definition 17.7.1): the fibre
over the object `Ψ(a, η)` is `{ξ ∈ F | ρ_a ξ = ξ}` (`t4nbV_fibre`). -/
abbrev t4nbV : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff h1).VectorBundle :=
  gwIsoBun_V (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (t4nbD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)

/-- **The strong bundle uniformizer construction `F̄(α) = {Ψ̄}`** (2021 Definition 17.7.3). -/
abbrev t4nbFb : (t4nbV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).StrongBundleUniformizerConstruction
    (SZ) :=
  gwIsoBun_Fb (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (t4nbD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) (SZ)
    (t4nbΨ_mem om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)

/-- **Memoir Proposition 3.39 (1) on the nodal chart** (p. 98), on the only transition set
`M(Ψ̄, Ψ̄)`. -/
theorem t4nbFb_proposition_3_39 :
    Proposition_3_39 (t4nbFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) :=
  gwIsoBun_proposition_3_39 fun Ψu _ => continuous_hat (HM) Ψu

/-- **The fibre of `W` over `Ψ(a, η)` is `{ξ ∈ F | ρ_a ξ = ξ}`** (memoir §2.4, pp. 46–51: the
image of the projection `ρ_a = 1 − θ̂_a` of the hat gluing). -/
theorem t4nbV_fibre (p : OQ) (ξ : ULift.{1} (SF 0)) :
    ξ ∈ (t4nbD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).rep.L
        (gwIsoBun_q (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) (saQObjC h1 p)) ↔
      saFLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 p.1.1 ξ.down = ξ.down := by
  have e := gwIsoBun_q_eq (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (q := ULift.up p) (α := saQObjC h1 p) rfl
  change ξ.down ∈ saFib J hsm G δ h0 hmono hA hδ hδ0 hG (t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG
    (gwIsoBun_q (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) (saQObjC h1 p))) ↔ _
  rw [e]
  exact mem_saFib J hsm G δ h0 hmono hA hδ hδ0 hG

/-- `Ψ̄`, the member of `F̄(Ψ(0, 0))`. -/
abbrev t4nbΨb : (t4nbFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).Unif :=
  gwIsoBun_Ψb (t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (t4nbD om q J hsm G δ h0 hmono hA hδ hδ0 hG h1) (SZ)
    (t4nbΨ_mem om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff))

/-- **The covering family `{Ψ̄}`** (its base covers `|C|`, `Ψ` being onto on objects). -/
def t4nbCover : (ofProposition_3_39 (t4nbFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (t4nbFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)).BundleCoveringFamily where
  ι := PUnit
  Ψ _ := t4nbΨb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1
  cover := eq_univ_of_forall fun z => mem_iUnion.2 ⟨PUnit.unit, by
    induction z using Quotient.inductionOn with | h α => ?_
    obtain ⟨y, hy⟩ := t4nbΨ_surj om q J hsm G δ h0 hmono hA hδ hδ0 hG h1 α
    exact (t4nbΨ om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).mem_footprint_iff.2
      ⟨y, by rw [hy]; rfl⟩⟩

/-- **Memoir Theorem 1.10 on the nodal chart** (p. 7): the strong polyfold bundle `W → Z` with
fibres `{ξ | ρ_a ξ = ξ}`, the same for every covering family. -/
theorem t4nb_theorem_1_10 :
    ∃ (hZ : (SZ).IsZhou) (W : StrongPolyfoldBundle
        (t4nbV om q J hsm G δ h0 hmono hA hδ hδ0 hG h1).proj.orbitMap),
      W.polyfold = (SZ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (t4nbFb om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
          (t4nbFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ saQ_locallyFaithful) _ c :=
  memoir_theorem_1_10_saQ _ (t4nbFb_proposition_3_39 om q J hsm G δ h0 hmono hA hδ hδ0 hG h1)
    (gwIsoBun_hasBundleUniformizers _ _ _ _)

end SaQ

end GWMemoir
