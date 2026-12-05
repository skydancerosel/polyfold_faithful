import GWMemoir.TorusBase
import GWMemoir.GwIsoBunGen
import GWMemoir.IndexAtLocal
import Polyfold.Chapter6.IntervalEndInclusion

/-!
# The strong bundle over `Z_{0,3}(T^{2n})` of class `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39) and §1.2 (p. 7, the fibre over a stable map), for the target
`T^{2n}` of `GWMemoir.TorusBase`; read through the 2021 book, Definitions 17.7.1–17.7.4.

Over the uniformizer `Ψ : {1} ⋉ (E₀ / Λ') → C` of `GWMemoir.TorusBase` the bundle is trivial:
`K = O × F₀` with `F = H^{2,δ₀}((0,1)`-forms`)` (`fibSc`), read as the pull-back of the local
strong bundle `E₀ ◁ F → E₀` along the constant map `O → E₀` at `0` (Proposition 2.6.8 of the
book).  The fibre of `W` over `Ψ([ξ])` is `F₀` (`GWMemoir.GwIsoBunGen`).

* `cpData Ψ E F`: for every uniformizer `Ψ` and sc-Banach spaces `E`, `F`, the bundle data
  `GwIsoBunData Ψ (ULift F₀)` of the trivial bundle `O × F₀`.
* `torusΨ`, `torusV`, `torusFb`, **`torusFb_proposition_3_39`**: the vector bundle GCT `W` with
  fibre `F₀` over every object, the strong bundle uniformizer construction `F̄(α) = {Ψ̄}` and
  Proposition 3.39 (1); `torusCover`: the covering family `{Ψ̄}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory StrongBundle

/-! ### 1. The trivial bundle `O × F₀` over a uniformizer -/

section ConstPull

variable {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer) (E F : ScBanach)

/-- The constant map `O → E₀` at `0`. -/
def cpF : Ψ.O → (univ : Set (E 0)) := fun _ => lmPt

/-- The total space `f*(E₀ ◁ F) = {(q, (x, v)) : x = 0}`. -/
abbrev cpK : Type 1 :=
  pullbackSpace (LocalBundle.proj (U := (univ : Set (E 0))) (F := F)) (cpF Ψ E)

instance cpK_paracompact : ParacompactSpace (cpK Ψ E F) :=
  (iaBundle E F).paracompactSpace_pullback Ψ.P (cpF Ψ E)

theorem cp_isScSmoothMap_f :
    Ψ.P.IsScSmoothMap (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))) (cpF Ψ E) :=
  MPolyfold.isScSmoothMap_const ((LocalBundle.mem_smoothSet_iff _ _).2
    ((ScScale.mem_smooth_iff _).2 fun _ => ⟨0, map_zero _⟩))

/-- **The strong bundle `f*(E₀ ◁ F) → O`** (Proposition 2.6.8 of the book). -/
def cpB : StrongBundle Ψ.P (pullbackProj (LocalBundle.proj (U := (univ : Set (E 0))) (F := F))
    (cpF Ψ E)) :=
  (iaBundle E F).pullback (cp_isScSmoothMap_f Ψ E)

/-- `g ∗ (q, y) = (g ∗ q, y)`. -/
instance cpK_mulAction : MulAction Ψ.G (cpK Ψ E F) where
  smul g x := ⟨(g • x.1.1, x.1.2), x.2⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) rfl)
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_smul _ _ _) rfl)

theorem cp_isStrongBundleMap_smul (g : Ψ.G) :
    (cpB Ψ E F).IsStrongBundleMap (cpB Ψ E F) (fun q => g • q)
      fun x : cpK Ψ E F => g • x :=
  isStrongBundleMap_pullbackPair (iaBundle E F) (cp_isScSmoothMap_f Ψ E)
    (Ψ.smooth_smul g)
    ((iaBundle E F).isStrongBundleMap_pullbackProj' (cp_isScSmoothMap_f Ψ E))

/-- The fibre space `F₀`, in `Type 1`. -/
abbrev cpFF : Type 1 := ULift.{1} (F 0)

/-- `L(q) = F₀` for every `q`, with `G` acting trivially. -/
def cpRep : GwIsoBunRep Ψ (cpFF F) where
  L _ := ⊤
  isClosed_L _ := by rw [Submodule.top_coe]; exact isClosed_univ
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ _ := Submodule.mem_top

/-- `F₀ ≃L ⊤`. -/
def cpTopCLE : cpFF F ≃L[ℝ] (⊤ : Submodule ℝ (cpFF F)) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.id ℝ _).codRestrict ⊤ fun _ => Submodule.mem_top)
    (⊤ : Submodule ℝ (cpFF F)).subtypeL (fun _ => rfl) fun _ => rfl

/-- The fibre of `E₀ ◁ F` over `x`, `≃L F₀`. -/
def cpFibCLE (x : (univ : Set (E 0))) :
    (LocalBundle.proj (U := (univ : Set (E 0))) (F := F)) ⁻¹' {x} ≃L[ℝ] F 0 :=
  { toLinearEquiv := (LocalBundle.fibEquiv x).linearEquiv ℝ
    continuous_toFun := continuous_snd.comp continuous_subtype_val
    continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk fun _ => rfl }

/-- The fibre maps `(q, (0, v)) ↦ v`. -/
def cpFiber (q : Ψ.O) :
    pullbackProj (LocalBundle.proj (U := (univ : Set (E 0))) (F := F)) (cpF Ψ E) ⁻¹' {q} ≃L[ℝ]
      (cpRep Ψ F).L q :=
  (pullbackFiberCLE q).trans ((cpFibCLE E F _).trans
    (ContinuousLinearEquiv.ulift.symm.trans (cpTopCLE F)))

/-- **The bundle data of the trivial bundle `O × F₀`** over a uniformizer, with `G` acting on the
base only. -/
def cpData : GwIsoBunData Ψ (cpFF F) where
  rep := cpRep Ψ F
  K := cpK Ψ E F
  p := pullbackProj (LocalBundle.proj (U := (univ : Set (E 0))) (F := F)) (cpF Ψ E)
  B := cpB Ψ E F
  p_smul _ _ := rfl
  isStrongBundleMap_smul := cp_isStrongBundleMap_smul Ψ E F
  fiber := cpFiber Ψ E F
  fiber_smul _ _ := rfl

theorem cpData_ι (k : (cpData Ψ E F).K) : (cpData Ψ E F).ι k = ULift.up k.1.2.2 := rfl

end ConstPull

/-! ### 2. The bundle over `Z_{0,3}(T^{2n})` -/

section Torus

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

local notation "HB" => torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d
local notation "H313" => torusU_theorem_3_13 (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "HCS" => torusU_csClosed (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "HPF" => torusU_pointFinite (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "TT" => torusT L hsq hskew A δ h0 hmono d
local notation "H322" => torusU_theorem_3_22 (TT)
local notation "H16" => torusU_theorem_1_6_sc (TT)
local notation "HM" => gwMetrizable (HB) (H313) (HCS) (HPF) (H322) (H16)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

/-- `Ψ` as a local uniformizer of the GCT `Z` (Theorem 19.2.2 (3)). -/
abbrev torusΨ : (gwGCT (HB) (H313) (HCS) (HPF) (H322) (H16)).LocalUniformizer :=
  toLocalUniformizer (HM) (α := torusObj 0)
    (show torusUnif L hsq hskew A δ h0 hmono d ∈ (torusU L hsq hskew A δ h0 hmono d).F
      (torusObj 0) from mem_singleton _)

/-- Every object of `Z` is `Ψ(q)`. -/
theorem torusΨ_surj : ∀ α, ∃ z, (torusΨ L hsq hskew A δ h0 hmono d).obj z = α :=
  torusUnif_surjective

/-- `Ψ ∈ F(α)` for every object `α`. -/
theorem torusΨ_mem : ∀ α, torusΨ L hsq hskew A δ h0 hmono d ∈ (SZ).F α :=
  fun _ => mem_singleton _

/-- **The bundle data over `Ψ`**: `K = O × F₀`, `F₀ = fibSc₀` the `(0,1)`-forms of class
`(2, δ₀)` (memoir p. 7). -/
abbrev torusD : GwIsoBunData (torusΨ L hsq hskew A δ h0 hmono d).toUniformizer
    (cpFF (fibSc J A δ h0 hmono)) :=
  cpData _ (secSc A δ h0 hmono) (fibSc J A δ h0 hmono)

/-- **The vector bundle GCT `W → Z`** (2021 Definition 17.7.1), fibre `F₀` over every object. -/
abbrev torusV : (gwGCT (HB) (H313) (HCS) (HPF) (H322) (H16)).VectorBundle :=
  gwIsoBun_V (torusΨ_surj L hsq hskew A δ h0 hmono d) (torusD L hsq hskew J A δ h0 hmono d)

/-- **The strong bundle uniformizer construction `F̄(α) = {Ψ̄}`** (2021 Definition 17.7.3). -/
abbrev torusFb : (torusV L hsq hskew J A δ h0 hmono d).StrongBundleUniformizerConstruction (SZ) :=
  gwIsoBun_Fb (torusΨ_surj L hsq hskew A δ h0 hmono d) (torusD L hsq hskew J A δ h0 hmono d) (SZ)
    (torusΨ_mem L hsq hskew A δ h0 hmono d)

/-- **Memoir Proposition 3.39 (1) on `Z_{0,3}(T^{2n})`**, on the only transition set
`M(Ψ̄, Ψ̄)`. -/
theorem torusFb_proposition_3_39 : Proposition_3_39 (torusFb L hsq hskew J A δ h0 hmono d) :=
  gwIsoBun_proposition_3_39 fun Ψu _ => continuous_hat (HM) Ψu

/-- `Ψ̄`, the member of `F̄(π ∘ 0)`. -/
abbrev torusΨb : (torusFb L hsq hskew J A δ h0 hmono d).Unif :=
  gwIsoBun_Ψb (torusΨ_surj L hsq hskew A δ h0 hmono d) (torusD L hsq hskew J A δ h0 hmono d) (SZ)
    (torusΨ_mem L hsq hskew A δ h0 hmono d) (torusObj 0)

/-- **The covering family `{Ψ̄}`** (its base covers `|C|`, since `Ψ` is onto on objects). -/
def torusCover : (ofProposition_3_39 (torusFb L hsq hskew J A δ h0 hmono d)
    (torusFb_proposition_3_39 L hsq hskew J A δ h0 hmono d)).BundleCoveringFamily where
  ι := PUnit
  Ψ _ := torusΨb L hsq hskew J A δ h0 hmono d
  cover := eq_univ_of_forall fun z => mem_iUnion.2 ⟨PUnit.unit, by
    induction z using Quotient.inductionOn with | h α => ?_
    obtain ⟨y, hy⟩ := torusΨ_surj L hsq hskew A δ h0 hmono d α
    exact (torusΨ L hsq hskew A δ h0 hmono d).mem_footprint_iff.2 ⟨y, by rw [hy]; rfl⟩⟩

end Torus

end GWMemoir
