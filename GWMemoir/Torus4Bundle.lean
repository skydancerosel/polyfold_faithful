import GWMemoir.Torus4Poly
import GWMemoir.TorusFibre

/-!
# The strong bundle and the fibre representation over the smooth part of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), §1.2 (p. 7, the fibre over a stable map) and §4.1 (p. 101,
`F(α) = (α, ∂̄_J(α))`), for the four-point family `(κ, [ξ]) ↦ (S(κ), π ∘ ξ)` of
`GWMemoir.Torus4Base` over `O = Λ₀ × E₀ / Λ'`; read through the 2021 book, Definitions
17.7.1–17.7.4.

The domains `S(κ)` are the sphere `S²` with its standard complex structure, so a form along
`π ∘ ξ` on `S(κ)` is a form on `S²` and `∂̄_{J₀}(π ∘ ξ)` does not depend on `κ`: the fibre
representation is the one of `GWMemoir.TorusFibre`, read on the domain of each object.

* `torus4Ψ`, `torus4V`, `torus4Fb`, **`torus4Fb_proposition_3_39`**, `torus4Cover`: the bundle
  `O × F₀` (`cpData`), the vector bundle GCT `W`, `F̄(α) = {Ψ̄}`, Proposition 3.39 (1) and the
  covering family; `Λ₀` is assumed nonempty (`Ψ` is taken at an object over a point of `Λ₀`).
* `t4CastInv`, **`torus4FibRep`**: the fibre representation; **`torus4FibRep_dbarInDom`**
  (`DbarInDom`) and **`torus4FibRep_dbar`**: `ι(∂̄_J(π ∘ ξ_x)) = crSc x` on every `S(κ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory StrongBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. The bundle -/

section Bundle

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1) [Nonempty Λ₀]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

local notation "HB" => torus4U_hasClassUniformizers Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "H313" => torus4U_theorem_3_13 (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq)
  (hskew := hskew) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "HCS" => torus4U_csClosed (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq)
  (hskew := hskew) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "HPF" => torus4U_pointFinite (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq)
  (hskew := hskew) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "TT" => torus4T Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "H322" => torus4U_theorem_3_22 (TT)
local notation "H16" => torus4U_theorem_1_6_sc (TT)
local notation "HM" => gwMetrizable (HB) (H313) (HCS) (HPF) (H322) (H16)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

/-- `Ψ` as a local uniformizer of the GCT `Z` (Theorem 19.2.2 (3)). -/
abbrev torus4Ψ : (gwGCT (HB) (H313) (HCS) (HPF) (H322) (H16)).LocalUniformizer :=
  toLocalUniformizer (HM)
    (α := torus4Obj (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew) (A := A) (δ := δ)
      (h0 := h0) (hmono := hmono) (d := d) (Classical.arbitrary Λ₀) 0)
    (show torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d ∈ (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d).F
      _ from mem_singleton _)

/-- Every object of `Z` is `Ψ(κ, [ξ])`. -/
theorem torus4Ψ_surj : ∀ α, ∃ z, (torus4Ψ Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj z = α :=
  torus4Unif_surjective

/-- `Ψ ∈ F(α)` for every object `α`. -/
theorem torus4Ψ_mem : ∀ α, torus4Ψ Λ₀ hΛ L hsq hskew A δ h0 hmono d ∈ (SZ).F α :=
  fun _ => mem_singleton _

/-- **The bundle data over `Ψ`**: `K = O × F₀`, `F₀ = fibSc₀` the `(0,1)`-forms of class
`(2, δ₀)` on `S²` (memoir p. 7). -/
abbrev torus4D : GwIsoBunData (torus4Ψ Λ₀ hΛ L hsq hskew A δ h0 hmono d).toUniformizer
    (cpFF (fibSc J A δ h0 hmono)) :=
  cpData _ (secSc A δ h0 hmono) (fibSc J A δ h0 hmono)

/-- **The vector bundle GCT `W → Z`** (2021 Definition 17.7.1), fibre `F₀` over every object. -/
abbrev torus4V : (gwGCT (HB) (H313) (HCS) (HPF) (H322) (H16)).VectorBundle :=
  gwIsoBun_V (torus4Ψ_surj Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (torus4D Λ₀ hΛ L hsq hskew J A δ h0 hmono d)

/-- **The strong bundle uniformizer construction `F̄(α) = {Ψ̄}`** (2021 Definition 17.7.3). -/
abbrev torus4Fb : (torus4V Λ₀ hΛ L hsq hskew J A δ h0 hmono d).StrongBundleUniformizerConstruction
    (SZ) :=
  gwIsoBun_Fb (torus4Ψ_surj Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (torus4D Λ₀ hΛ L hsq hskew J A δ h0 hmono d) (SZ) (torus4Ψ_mem Λ₀ hΛ L hsq hskew A δ h0 hmono d)

/-- **Memoir Proposition 3.39 (1) on the four-point family**, on the only transition set
`M(Ψ̄, Ψ̄)`. -/
theorem torus4Fb_proposition_3_39 :
    Proposition_3_39 (torus4Fb Λ₀ hΛ L hsq hskew J A δ h0 hmono d) :=
  gwIsoBun_proposition_3_39 fun Ψu _ => continuous_hat (HM) Ψu

/-- `Ψ̄`, the member of `F̄(α₀)`. -/
abbrev torus4Ψb : (torus4Fb Λ₀ hΛ L hsq hskew J A δ h0 hmono d).Unif :=
  gwIsoBun_Ψb (torus4Ψ_surj Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (torus4D Λ₀ hΛ L hsq hskew J A δ h0 hmono d) (SZ) (torus4Ψ_mem Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (torus4Obj (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew) (A := A) (δ := δ)
      (h0 := h0) (hmono := hmono) (d := d) (Classical.arbitrary Λ₀) 0)

/-- **The covering family `{Ψ̄}`** (its base covers `|C|`, since `Ψ` is onto on objects). -/
def torus4Cover : (ofProposition_3_39 (torus4Fb Λ₀ hΛ L hsq hskew J A δ h0 hmono d)
    (torus4Fb_proposition_3_39 Λ₀ hΛ L hsq hskew J A δ h0 hmono d)).BundleCoveringFamily where
  ι := PUnit
  Ψ _ := torus4Ψb Λ₀ hΛ L hsq hskew J A δ h0 hmono d
  cover := eq_univ_of_forall fun z => mem_iUnion.2 ⟨PUnit.unit, by
    induction z using Quotient.inductionOn with | h α => ?_
    obtain ⟨y, hy⟩ := torus4Ψ_surj Λ₀ hΛ L hsq hskew A δ h0 hmono d α
    exact (torus4Ψ Λ₀ hΛ L hsq hskew A δ h0 hmono d).mem_footprint_iff.2 ⟨y, by rw [hy]; rfl⟩⟩

end Bundle

/-! ### 2. The fibre representation -/

section Rep

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1) [Nonempty Λ₀]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (d : ℝ)

local notation "𝒞" => torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "J'" => torusJ L J₀ hsq

/-- The label `L(α) = α` of the four-point family. -/
abbrev torus4Label : StableMapLabel (torusOmega L J₀ hsq hskew) 4 3 d 𝒞 :=
  subLabel (torus4Ob Λ₀ hΛ L hsq hskew A δ h0 hmono d) torus4Ob_finite

variable {Λ₀ hΛ L hsq hskew A δ h0 hmono d}

/-- The forms on the domain `S(κ)` of an object read on `S²`. -/
def t4CastInv (a : (𝒞).Obj) : Form E a.1.dom →ₗ[ℝ] Form E sphere3 where
  toFun ξ y := ξ (cast (torus4_domEq a.2).symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma t4CastInv_mk (κ : Λ₀) (x : (secSc A δ h0 hmono) 0)
    (h : torus4StableMap Λ₀ hΛ L hsq hskew κ x d ∈ torus4Ob Λ₀ hΛ L hsq hskew A δ h0 hmono d)
    (ξ : Form E sphere3) :
    t4CastInv (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew) (d := d)
      ⟨torus4StableMap Λ₀ hΛ L hsq hskew κ x d, h⟩ ξ = ξ :=
  funext fun y => congrArg ξ (cast_eq _ y)

lemma t4CastInv_injective (a : (𝒞).Obj) : Injective (t4CastInv a) := by
  intro ξ η h
  funext y
  have := congrFun h (cast (torus4_domEq a.2) y)
  change ξ (cast _ (cast _ y)) = η (cast _ (cast _ y)) at this
  rwa [cast_cast, cast_eq] at this

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- The domain of `ι_a`: the anti-linear forms with representatives in the atlas `A`. -/
abbrev torus4FDom (a : (𝒞).Obj) : Submodule ℝ (Form E a.1.dom) :=
  (formsDom J' A δ h0 hmono).comap (t4CastInv a)

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- `ι_a`: the representative of the form read on `S²`. -/
def torus4Iota (a : (𝒞).Obj) :
    torus4FDom Λ₀ hΛ L hsq hskew A δ h0 hmono d a →ₗ[ℝ]
      ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) :=
  (torusTopL L hsq A δ h0 hmono).comp ((formRepL J' A δ h0 hmono).comp
    (((t4CastInv a).comp (torus4FDom Λ₀ hΛ L hsq hskew A δ h0 hmono d a).subtype).codRestrict _
      fun ξ => ξ.2))

/-- The pull-back along a morphism, read on `S²`, is the identity (`S(κ) ≅ S(κ')` forces
`κ = κ'`, and the isomorphism is the identity). -/
lemma t4CastInv_pullback (φ : (𝒞).Mor)
    (ξ' : Form E ((torus4Label Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj
      ((𝒞).toGroupoidStr.tgt φ)).dom) :
    t4CastInv ((𝒞).toGroupoidStr.src φ)
      (((torus4Label Λ₀ hΛ L hsq hskew A δ h0 hmono d).iso φ).φ.pullbackForm ξ') =
      t4CastInv ((𝒞).toGroupoidStr.tgt φ) ξ' := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨⟨κ, x⟩, hx⟩ := id hα
  obtain ⟨⟨κ', x'⟩, hx'⟩ := id hβ
  change torus4StableMap Λ₀ hΛ L hsq hskew κ x d = α at hx
  change torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d = β at hx'
  subst hx hx'
  obtain ⟨hκ, -⟩ := torus4StableMap_of_iso f
  subst hκ
  funext y
  exact (congrArg (f.φ.pullbackForm ξ') (cast_eq _ y)).trans
    ((congrFun (NodalSurface.Iso.pullbackForm_of_eq_id _
      (fun z => torus4Dom_iso_apply (hΛ := hΛ) (κ := κ) (κ' := κ) f.φ z) ξ') y).trans
      (congrArg ξ' (cast_eq _ y)).symm)

/-- A continuous form along `π ∘ ξ_x`, read on `S²`, is continuous along the constant map. -/
lemma t4CastInv_isContForm (a : (𝒞).Obj) (ξ : Form E a.1.dom) (h : IsContForm a.1.u ξ) :
    IsContForm (fun _ => q) (t4CastInv a ξ) := by
  obtain ⟨α, hα⟩ := a
  obtain ⟨⟨κ, x⟩, hx⟩ := id hα
  change torus4StableMap Λ₀ hΛ L hsq hskew κ x d = α at hx
  subst hx
  rw [t4CastInv_mk κ x hα ξ]
  exact isContForm_const_of_torus L ((torus_continuous_pi L).comp (torusEta_continuous x)) h q

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- **The fibre representation of the four-point family** (memoir p. 7): `dom a` the anti-linear
forms on the domain `S(κ) = S²` of `a` with representatives in the atlas `A` of the constant map
at `q`, `ι_a(ξ)` the representative in `F₀ = fibSc`, the fibre of `W` over `a`. -/
def torus4FibRep (k' : ℕ) (δ' : ℝ) :
    FibreRepresentation (torusOmega L J₀ hsq hskew) 4 3 d
      (torus4Label Λ₀ hΛ L hsq hskew A δ h0 hmono d)
      (torus4V Λ₀ hΛ L hsq hskew J' A δ h0 hmono d).toBanachFunctor J' k' δ' where
  dom := torus4FDom Λ₀ hΛ L hsq hskew A δ h0 hmono d
  ι := torus4Iota Λ₀ hΛ L hsq hskew A δ h0 hmono d
  pullback_mem φ ξ' h := by
    change t4CastInv _ _ ∈ formsDom J' A δ h0 hmono
    rw [t4CastInv_pullback]
    exact h
  natural φ ξ' := by
    have key : ∀ v w : ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))),
        (((v : cpFF (fibSc J' A δ h0 hmono)).down : (fibSc J' A δ h0 hmono) 0).1 :
          (fibreBlocks A δ h0 hmono) 0) = (w : cpFF (fibSc J' A δ h0 hmono)).down.1 → v = w :=
      fun v w h => Subtype.ext (ULift.ext _ _ (Subtype.ext h))
    exact key _ _ (congrArg Subtype.val (formRep_congr (t4CastInv_pullback φ ξ'.1)))
  injOn a := by
    intro ξ hξ η hη h
    have h1 := congrArg (fun w : ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) =>
      ((w : cpFF (fibSc J' A δ h0 hmono)).down.1 : (fibreBlocks A δ h0 hmono) 0)) h
    have hr := isFormRep_formRep (⟨t4CastInv a ξ.1, ξ.2⟩ : formsDom J' A δ h0 hmono)
    rw [show ((formRep (⟨t4CastInv a ξ.1, ξ.2⟩ : formsDom J' A δ h0 hmono) :
      fibreSpace J' A δ h0 hmono) : (fibreBlocks A δ h0 hmono) 0) = _ from h1] at hr
    have e := IsFormRep.inj (X := sphere3) rfl (t4CastInv_isContForm a ξ.1 hξ.2)
      (t4CastInv_isContForm a η.1 hη.2) hr
      (isFormRep_formRep (⟨t4CastInv a η.1, η.2⟩ : formsDom J' A δ h0 hmono))
    exact Subtype.ext (t4CastInv_injective _ e)

/-- **`∂̄_J` lies in the domain of `ι`** (memoir Theorem 4.6, regularity): on `S(κ) = S²` it is
`∂̄_{J₀}(π ∘ ξ_x)` on `S²`, whose representative is `D x` (`torus_isFormRep_dbar`). -/
theorem torus4FibRep_dbarInDom (G : GlueData A) (k' : ℕ) (δ' : ℝ) :
    DbarInDom (torus4FibRep Λ₀ hΛ L hsq hskew A δ h0 hmono d k' δ') := by
  intro a
  obtain ⟨α, hα⟩ := a
  obtain ⟨⟨κ, x⟩, hx⟩ := id hα
  change torus4StableMap Λ₀ hΛ L hsq hskew κ x d = α at hx
  subst hx
  change t4CastInv ⟨_, hα⟩ (sphere3.dbar J' (torusPi L ∘ torusEta x)) ∈ formsDom J' A δ h0 hmono
  rw [t4CastInv_mk κ x hα]
  exact ⟨torus_isAntiOff_dbar L hsq x, _, torus_isFormRep_dbar L hsq G x⟩

/-- **`ι(∂̄_J(π ∘ ξ_x)) = D x` on `S(κ)`** (memoir p. 101): the fibre part of
`F(α) = (α, ∂̄_J α)` at the object `π ∘ ξ_x` on `S(κ)` is `crSc x`, for every `κ`. -/
theorem torus4FibRep_dbar (G : GlueData A) (k' : ℕ) (δ' : ℝ) (κ : Λ₀)
    (x : (secSc A δ h0 hmono) 0) :
    (((show ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) from
      (torus4FibRep Λ₀ hΛ L hsq hskew A δ h0 hmono d k' δ').dbar (torus4FibRep_dbarInDom G k' δ')
      (torus4Obj κ x)) : cpFF (fibSc J' A δ h0 hmono)).down) = crSc J' G δ h0 hmono 0 x := by
  apply Subtype.ext
  change ((formRep ⟨t4CastInv (torus4Obj κ x) (sphere3.dbar J' (torusPi L ∘ torusEta x)), _⟩ :
    fibreSpace J' A δ h0 hmono) : (fibreBlocks A δ h0 hmono) 0) = _
  refine formRep_eq ?_
  have e : t4CastInv (torus4Obj κ x) (sphere3.dbar J' (torusPi L ∘ torusEta x)) =
      sphere3.dbar J' (torusPi L ∘ torusEta x) :=
    t4CastInv_mk (hΛ := hΛ) (hsq := hsq) (hskew := hskew) (d := d) κ x ⟨(κ, x), rfl⟩ _
  change IsFormRep (t4CastInv (torus4Obj κ x) (sphere3.dbar J' (torusPi L ∘ torusEta x))) _
  rw [e]
  exact torus_isFormRep_dbar L hsq G x

end Rep

end GWMemoir
