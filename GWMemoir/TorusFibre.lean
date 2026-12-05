import GWMemoir.TorusBundle
import GWMemoir.FibreInstance
import GWMemoir.LinearModelFredholm

/-!
# The fibre representation over `Z_{0,3}(T^{2n})` and `∂̄_J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`W` over a stable map) and §4.1 (p. 101, `F(α) = (α, ∂̄_J(α))`), for the target `T^{2n}` of
`GWMemoir.TorusBase` with the constant `J₀` (`torusJ`).

The forms along `π ∘ ξ_x` take values in `E` (the charts of `T^{2n}` are translations, so the
tangent coordinate changes are the identity, `torus_tcc`), and they are read in the atlas `A` of
the constant map at `q` which defines the fibre `F₀ = fibSc` of `GWMemoir.TorusBundle`.

* `isContForm_const_of_torus`: a continuous form along a map to `T^{2n}` is continuous along the
  constant map.
* `torus_dbar_eq`: **`∂̄_{J₀}(π ∘ ξ_x) = ½ (dξ_x + J₀ dξ_x j)`**; `torus_isFormRep_dbar`: its
  representative is `D x = crSc x` (`isFormRep_linOp`).
* **`torusFibRep`**: the fibre representation, `dom a` the anti-linear forms with representatives
  in `A`, `ι_a(ξ)` the representative; `torusFibRep_dbarInDom` (**`DbarInDom`**) and
  **`torusFibRep_dbar`**: `ι(∂̄_J(π ∘ ξ_x)) = crSc x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. Forms along maps to `T^{2n}` -/

section Forms

variable (L : TorusLattice E) {m : ℕ} {X : NodalSurface m}

lemma torus_formAt_eq (u : X.S → TorusQ L) (q : TorusQ L) {z y : X.S}
    (hy : u y ∈ (extChartAt 𝓘(ℝ, E) (u z)).source) (ξ : Form E X) :
    formAt u z ξ y = formAt (fun _ => q) z ξ y := by
  rw [extChartAt_source] at hy
  unfold formAt
  rw [torus_tcc L (mem_chart_source E (u y)) hy,
    torus_tcc L (mem_chart_source E q) (mem_chart_source E q)]

/-- **A continuous form along a map to `T^{2n}` is continuous along a constant map** (the forms
take values in `E`, and the tangent coordinate changes of `T^{2n}` are the identity). -/
theorem isContForm_const_of_torus {u : X.S → TorusQ L} (hu : Continuous u) {ξ : Form E X}
    (h : IsContForm u ξ) (q : TorusQ L) : IsContForm (fun _ => q) ξ := by
  intro z
  have hset : (extChartAt 𝓘(ℝ, E2) z).source ∩
      (fun _ : X.S => q) ⁻¹' (extChartAt 𝓘(ℝ, E) q).source = (extChartAt 𝓘(ℝ, E2) z).source := by
    ext y; simp
  rw [hset]
  intro y hy
  have hDy : (extChartAt 𝓘(ℝ, E2) y).source ∩ u ⁻¹' (extChartAt 𝓘(ℝ, E) (u y)).source ∈ 𝓝 y :=
    Filter.inter_mem ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y))
      (hu.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (u y)).mem_nhds (mem_extChartAt_source (u y))))
  have hz : (extChartAt 𝓘(ℝ, E2) z).source ∈ 𝓝 y := (isOpen_extChartAt_source z).mem_nhds hy
  have h1 : ContinuousAt (formAt u y ξ) y := (h y).continuousAt hDy
  have h2 : ContinuousAt (tangentCoordChange 𝓘(ℝ, E2) z y) y :=
    (continuousOn_tangentCoordChange z y).continuousAt
      (Filter.inter_mem hz ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y)))
  have h3 : ContinuousAt (fun y' => (formAt u y ξ y').comp (tangentCoordChange 𝓘(ℝ, E2) z y y'))
      y := h1.clm_comp h2
  refine (h3.congr ?_).continuousWithinAt
  filter_upwards [hDy, hz] with y' hy' hz'
  rw [torus_formAt_eq L u q hy'.2]
  ext v
  simp only [formAt, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (w := z) (x := y) (y := y') (z := y')
    ⟨⟨hz', hy'.1⟩, mem_extChartAt_source y'⟩]

end Forms

/-! ### 2. `∂̄_{J₀}` of `π ∘ ξ_x` -/

section Dbar

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- **`∂̄_{J₀}(π ∘ ξ_x) = ½ (dξ_x + J₀ ∘ dξ_x ∘ j)`** (`T(π ∘ ξ) = Tξ`). -/
theorem torus_dbar_eq (x : (secSc A δ h0 hmono) 0) :
    sphere3.dbar (torusJ L J₀ hsq) (torusPi L ∘ torusEta x) = projF J₀ (dForm (torusEta x)) := by
  funext y
  simp only [NodalSurface.dbar, NodalSurface.Tu, projF, twist, dForm, Pi.smul_apply,
    Pi.add_apply]
  rw [torus_mfderiv_comp L ((torusEta_spec x).2.2 y)]
  rfl

end Dbar

section DbarRep

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q : TorusQ L} {A : SectionAtlas (E := E) sphere3 (fun _ => q)} (G : GlueData A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The representative of `∂̄_{J₀}(π ∘ ξ_x)` is `D x`**, `D = crSc` the linearized operator at
the constant map (memoir p. 101). -/
theorem torus_isFormRep_dbar (x : (secSc A δ h0 hmono) 0) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (sphere3.dbar (torusJ L J₀ hsq) (torusPi L ∘ torusEta x))
      ((crSc (torusJ L J₀ hsq) G δ h0 hmono 0 x : (fibSc (torusJ L J₀ hsq) A δ h0 hmono) 0).1) := by
  rw [torus_dbar_eq L hsq x, crSc_zero, crBase_apply]
  exact isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G (torusEta_spec x).1
    (torusEta_spec x).2.1 J₀

/-- `∂̄_{J₀}(π ∘ ξ_x)` is anti-linear (for the constant `J₀`, along any map). -/
theorem torus_isAntiOff_dbar (x : (secSc A δ h0 hmono) 0) :
    IsAntiOff (torusJ L J₀ hsq) sphere3 (fun _ => q)
      (sphere3.dbar (torusJ L J₀ hsq) (torusPi L ∘ torusEta x)) := fun y _ =>
  sphere3.dbar_mem_antiLinearForms (torusJ L J₀ hsq) (torusPi L ∘ torusEta x) y

end DbarRep

/-! ### 3. The fibre representation -/

section Rep

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (d : ℝ)

local notation "𝒞" => torusCat L hsq hskew A δ h0 hmono d
local notation "J'" => torusJ L J₀ hsq

/-- The label `L(α) = α` of `Z_{0,3}(T^{2n})`. -/
abbrev torusLabel : StableMapLabel (torusOmega L J₀ hsq hskew) 3 3 d 𝒞 :=
  subLabel (torusOb L hsq hskew A δ h0 hmono d) torusOb_finite

variable {L hsq hskew A δ h0 hmono d}

/-- The forms on the domain of an object read on `S²` (the domain is `sphere3`). -/
def tCastInv (a : (𝒞).Obj) : Form E a.1.dom →ₗ[ℝ] Form E sphere3 where
  toFun ξ y := ξ (cast (torus_domEq a.2).symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tCastInv_mk (x : (secSc A δ h0 hmono) 0)
    (h : torusStableMap L hsq hskew x d ∈ torusOb L hsq hskew A δ h0 hmono d) (ξ : Form E sphere3) :
    tCastInv (L := L) (hsq := hsq) (hskew := hskew) (d := d) ⟨torusStableMap L hsq hskew x d, h⟩ ξ
      = ξ :=
  funext fun y => congrArg ξ (cast_eq _ y)

lemma tCastInv_injective (a : (𝒞).Obj) : Injective (tCastInv a) := by
  intro ξ η h
  funext y
  have := congrFun h (cast (torus_domEq a.2) y)
  change ξ (cast _ (cast _ y)) = η (cast _ (cast _ y)) at this
  rwa [cast_cast, cast_eq] at this

variable (L hsq hskew A δ h0 hmono d) in
/-- The domain of `ι_a`: the anti-linear forms with representatives in the atlas `A`. -/
abbrev torusDom (a : (𝒞).Obj) : Submodule ℝ (Form E a.1.dom) :=
  (formsDom J' A δ h0 hmono).comap (tCastInv a)

variable (L hsq A δ h0 hmono) in
/-- The fibre `fibreSpace` as `⊤ ⊆ ULift F₀`. -/
def torusTopL : fibreSpace J' A δ h0 hmono →ₗ[ℝ]
    ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) where
  toFun v := ⟨ULift.up ⟨v.1, v.2⟩, Submodule.mem_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L hsq hskew A δ h0 hmono d) in
/-- `ι_a`: the representative of the form read on `S²`. -/
def torusIota (a : (𝒞).Obj) :
    torusDom L hsq hskew A δ h0 hmono d a →ₗ[ℝ] ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) :=
  (torusTopL L hsq A δ h0 hmono).comp ((formRepL J' A δ h0 hmono).comp
    (((tCastInv a).comp (torusDom L hsq hskew A δ h0 hmono d a).subtype).codRestrict _
      fun ξ => ξ.2))

lemma torusIota_apply (a : (𝒞).Obj) (ξ : torusDom L hsq hskew A δ h0 hmono d a) :
    ((torusIota L hsq hskew A δ h0 hmono d a ξ : cpFF (fibSc J' A δ h0 hmono)).down.1 :
      (fibreBlocks A δ h0 hmono) 0) = (formRep ⟨tCastInv a ξ.1, ξ.2⟩ : fibreSpace J' A δ h0 hmono)
    := rfl

/-- The pull-back along a morphism, read on `S²`, is the identity. -/
lemma tCastInv_pullback (φ : (𝒞).Mor)
    (ξ' : Form E ((torusLabel L hsq hskew A δ h0 hmono d).obj ((𝒞).toGroupoidStr.tgt φ)).dom) :
    tCastInv ((𝒞).toGroupoidStr.src φ)
      (((torusLabel L hsq hskew A δ h0 hmono d).iso φ).φ.pullbackForm ξ') =
      tCastInv ((𝒞).toGroupoidStr.tgt φ) ξ' := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := id hα
  obtain ⟨x', hx'⟩ := id hβ
  change torusStableMap L hsq hskew x d = α at hx
  change torusStableMap L hsq hskew x' d = β at hx'
  subst hx hx'
  funext y
  exact (congrArg (f.φ.pullbackForm ξ') (cast_eq _ y)).trans
    ((congrFun (NodalSurface.Iso.pullbackForm_of_eq_id _ (fun z => sphere3_iso_apply f.φ z) ξ')
      y).trans (congrArg ξ' (cast_eq _ y)).symm)

/-- A continuous form along `π ∘ ξ_x`, read on `S²`, is continuous along the constant map. -/
lemma tCastInv_isContForm (a : (𝒞).Obj) (ξ : Form E a.1.dom) (h : IsContForm a.1.u ξ) :
    IsContForm (fun _ => q) (tCastInv a ξ) := by
  obtain ⟨α, hα⟩ := a
  obtain ⟨x, hx⟩ := id hα
  change torusStableMap L hsq hskew x d = α at hx
  subst hx
  rw [tCastInv_mk x hα ξ]
  exact isContForm_const_of_torus L ((torus_continuous_pi L).comp (torusEta_continuous x)) h q

variable (L hsq hskew A δ h0 hmono d) in
lemma torusV_V (a : (𝒞).Obj) : (torusV L hsq hskew J' A δ h0 hmono d).toBanachFunctor.V a =
    ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) := rfl

variable (L hsq hskew A δ h0 hmono d) in
/-- **The fibre representation of `Z_{0,3}(T^{2n})`** (memoir p. 7): `dom a` the anti-linear
forms on the domain `S²` of `a` with representatives in the atlas `A` of the constant map at `q`
(the tangent coordinate changes of `T^{2n}` are the identity), `ι_a(ξ)` the representative in
`F₀ = fibSc`, the fibre of `W` over `a`. -/
def torusFibRep (k' : ℕ) (δ' : ℝ) :
    FibreRepresentation (torusOmega L J₀ hsq hskew) 3 3 d (torusLabel L hsq hskew A δ h0 hmono d)
      (torusV L hsq hskew J' A δ h0 hmono d).toBanachFunctor J' k' δ' where
  dom := torusDom L hsq hskew A δ h0 hmono d
  ι := torusIota L hsq hskew A δ h0 hmono d
  pullback_mem φ ξ' h := by
    change tCastInv _ _ ∈ formsDom J' A δ h0 hmono
    rw [tCastInv_pullback]
    exact h
  natural φ ξ' := by
    have key : ∀ v w : ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))),
        (((v : cpFF (fibSc J' A δ h0 hmono)).down : (fibSc J' A δ h0 hmono) 0).1 :
          (fibreBlocks A δ h0 hmono) 0) = (w : cpFF (fibSc J' A δ h0 hmono)).down.1 → v = w :=
      fun v w h => Subtype.ext (ULift.ext _ _ (Subtype.ext h))
    exact key _ _ (congrArg Subtype.val (formRep_congr (tCastInv_pullback φ ξ'.1)))
  injOn a := by
    intro ξ hξ η hη h
    have h1 := congrArg (fun w : ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) =>
      ((w : cpFF (fibSc J' A δ h0 hmono)).down.1 : (fibreBlocks A δ h0 hmono) 0)) h
    have hr := isFormRep_formRep (⟨tCastInv a ξ.1, ξ.2⟩ : formsDom J' A δ h0 hmono)
    rw [show ((formRep (⟨tCastInv a ξ.1, ξ.2⟩ : formsDom J' A δ h0 hmono) :
      fibreSpace J' A δ h0 hmono) : (fibreBlocks A δ h0 hmono) 0) = _ from h1] at hr
    have e := IsFormRep.inj (X := sphere3) rfl (tCastInv_isContForm a ξ.1 hξ.2)
      (tCastInv_isContForm a η.1 hη.2) hr
      (isFormRep_formRep (⟨tCastInv a η.1, η.2⟩ : formsDom J' A δ h0 hmono))
    exact Subtype.ext (tCastInv_injective _ e)

/-- **`∂̄_J` lies in the domain of `ι`** (memoir Theorem 4.6, regularity): its representative is
`D x` (`torus_isFormRep_dbar`). -/
theorem torusFibRep_dbarInDom (G : GlueData A) (k' : ℕ) (δ' : ℝ) :
    DbarInDom (torusFibRep L hsq hskew A δ h0 hmono d k' δ') := by
  intro a
  obtain ⟨α, hα⟩ := a
  obtain ⟨x, hx⟩ := id hα
  change torusStableMap L hsq hskew x d = α at hx
  subst hx
  change tCastInv ⟨_, hα⟩ (sphere3.dbar J' (torusPi L ∘ torusEta x)) ∈ formsDom J' A δ h0 hmono
  rw [tCastInv_mk x hα]
  exact ⟨torus_isAntiOff_dbar L hsq x, _, torus_isFormRep_dbar L hsq G x⟩

/-- **`ι(∂̄_J(π ∘ ξ_x)) = D x`** (memoir p. 101): the fibre part of `F(α) = (α, ∂̄_J α)` at the
object `π ∘ ξ_x` is `crSc x`. -/
theorem torusFibRep_dbar (G : GlueData A) (k' : ℕ) (δ' : ℝ) (x : (secSc A δ h0 hmono) 0) :
    (((show ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) from
      (torusFibRep L hsq hskew A δ h0 hmono d k' δ').dbar (torusFibRep_dbarInDom G k' δ')
      (torusObj x)) : cpFF (fibSc J' A δ h0 hmono)).down) = crSc J' G δ h0 hmono 0 x := by
  apply Subtype.ext
  change ((formRep ⟨tCastInv (torusObj x) (sphere3.dbar J' (torusPi L ∘ torusEta x)), _⟩ :
    fibreSpace J' A δ h0 hmono) : (fibreBlocks A δ h0 hmono) 0) = _
  refine formRep_eq ?_
  have e : tCastInv (torusObj x) (sphere3.dbar J' (torusPi L ∘ torusEta x)) =
      sphere3.dbar J' (torusPi L ∘ torusEta x) :=
    tCastInv_mk (hsq := hsq) (hskew := hskew) (d := d) x ⟨x, rfl⟩ _
  change IsFormRep (tCastInv (torusObj x) (sphere3.dbar J' (torusPi L ∘ torusEta x))) _
  rw [e]
  exact torus_isFormRep_dbar L hsq G x

end Rep

end GWMemoir
