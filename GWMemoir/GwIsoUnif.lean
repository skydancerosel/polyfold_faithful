import GWMemoir.GwIsoUnifReg
import GWMemoir.SaCoreShrink

/-!
# The uniformizer at the self-node on the slice `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (p. 67),
Definition 3.11 and Proposition 3.12 (pp. 68–69), for the sphere with one nodal pair
`{e₂, -e₂}` (`sphereNode`), the constant map `u ≡ 0` into `Q = E`, and its isotropy group
`ℤ/2 = {1, R}`, `R(z) = 1/z` (`GWMemoir.GwIsoAut`).

The memoir's uniformizer is parametrized by the core `{(a, η)}` over `|a| < a₁`.  For `a ≠ 0` the
glued surface `S_a` is a torus with one marked point, which is not formalized; this file takes
the slice `a = 0`, where the core is the whole space `SE = H^{3,δ₀}_c(S², u*TQ)`
(`gwIsoKS_proj_zero`), an sc-Banach space given the density of the smooth sections.

* `gwIsoU_eta`, `gwIsoU_obj`: a point `v ∈ SE₀` is read through the section `η_v` it represents
  (`gwIsoU_exists_rep`); `gwIsoU_obj v` is the stable map `η_v : sphereNode → E` of class
  `(3, δ₀)` (`gwIsoU_stableMap`); **`gwIsoU_eta_act`**: `η_{g v} = η_v ∘ g` for the action
  `gwIso_actG` of `ℤ/2` (Definition 3.11).
* `gwIsoU_iso`: the isomorphism `g : gwIsoU_obj v → gwIsoU_obj (g v)`;
  `gwIsoU_cat`: the full subcategory of the stable maps `gwIsoU_obj v`.
* **`gwIsoU_unif_partial`**: the uniformizer `Ψ : ℤ/2 ⋉ SE₀ → gwIsoU_cat`, `Ψ(v) = η_v`,
  `Ψ(g, v) = g` (Definition 3.9 on the slice `a = 0`): functorial, injective on objects, full
  and faithful (Proposition 3.12 on the slice); `ℤ/2` acts by the sc-operators `gwIso_actG`.
* `gwIsoU_UC_partial`: the uniformizer construction `F(α) = {Ψ}`, with class uniformizers.
* **`gwIsoU_unif_partial_isCentredAt`**: `Ψ` is centred at the constant map `nodalStableMap`
  (`Ψ(0)`, with `0` invariant under `ℤ/2`), whose automorphism group is `ℤ/2`
  (`gwIso_const_autEquiv`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The domain action -/

section Dom

lemma gwIsoU_dom_dom (g : Multiplicative (ZMod 2)) (y : S2) : gwIso_dom g (gwIso_dom g y) = y := by
  rcases gwIso_dom_cases g with ⟨-, hd⟩ | ⟨-, hd⟩
  · rw [hd, hd]
  · rw [hd, hd, gwIso_R_R]

lemma gwIsoU_dom_mul (g h : Multiplicative (ZMod 2)) (y : S2) :
    gwIso_dom (g * h) y = gwIso_dom g (gwIso_dom h y) :=
  gwIso_domAction.mul_smul g h y

lemma gwIsoU_dom_one (y : S2) : gwIso_dom 1 y = y := if_pos rfl

lemma gwIsoU_toAdd (g : Multiplicative (ZMod 2)) :
    Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := gwIso_zmod2 _

lemma gwIsoU_dom_pt2_inj {g g' : Multiplicative (ZMod 2)}
    (h : gwIso_dom g (pt 2) = gwIso_dom g' (pt 2)) : g = g' := by
  rcases gwIsoU_toAdd g with hg | hg <;> rcases gwIsoU_toAdd g' with hg' | hg'
  · exact Multiplicative.toAdd.injective (hg.trans hg'.symm)
  · simp only [gwIso_dom, hg, hg', if_true, gwIso_one_ne_zero, if_false] at h
    exact absurd h.symm gwIso_R_ne_id
  · simp only [gwIso_dom, hg, hg', if_true, gwIso_one_ne_zero, if_false] at h
    exact absurd h gwIso_R_ne_id
  · exact Multiplicative.toAdd.injective (hg.trans hg'.symm)

/-- `g ∈ ℤ/2` as an automorphism of `sphereNode`: the identity or `R`. -/
def gwIsoU_dIso (g : Multiplicative (ZMod 2)) : sphereNode.Iso sphereNode :=
  if Multiplicative.toAdd g = 0 then NodalSurface.Iso.refl _ else gwIso_Rn

lemma gwIsoU_dIso_apply (g : Multiplicative (ZMod 2)) (y : S2) :
    (gwIsoU_dIso g).φ y = gwIso_dom g y := by
  unfold gwIsoU_dIso gwIso_dom
  split_ifs <;> rfl

/-- `sphereNode` has finitely many automorphisms. -/
lemma gwIsoU_finite_dIso : Finite (sphereNode.Iso sphereNode) := by
  refine Finite.of_surjective
    (fun b : Bool => if b then NodalSurface.Iso.refl sphereNode else gwIso_Rn) fun φ => ?_
  rcases gwIso_iso_cases φ with h | h
  · exact ⟨true, by rw [h]; rfl⟩
  · exact ⟨false, by rw [h]; rfl⟩

end Dom

/-! ## 2. The objects and the isomorphisms -/

section Sub

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {om : SymplecticForm E E} {m k : ℕ} {d : ℝ}

/-- The composition of a full subcategory of stable maps on composable morphisms. -/
lemma gwIsoU_fullSub_comp {Ob : Set (StableMap om m k d)}
    (φ ψ : (gwGroupoid om m k d).morOn Ob) (h : φ.1.1 = ψ.1.2.1) :
    (((gwGroupoid om m k d).fullSub Ob).comp φ ψ).1 = GWMor.comp φ.1 ψ.1 := by
  simp only [GroupoidStr.fullSub]
  rw [dif_pos (show (gwGroupoid om m k d).src φ.1 = (gwGroupoid om m k d).tgt ψ.1 from h)]
  rfl

end Sub

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)

local notation "SE" => sectionSc A δ h0 hmono hD

lemma gwIsoU_mem (x : SE 0) : x.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 x.2

/-- **The section `η_v` represented by `v ∈ SE₀`** (`gwIsoU_exists_rep`). -/
def gwIsoU_eta (x : SE 0) : Section E sphereNode := (gwIsoU_exists_rep (gwIsoU_mem hD x)).choose

lemma gwIsoU_eta_spec (x : SE 0) :
    IsContSection (fun _ => (0 : E)) (gwIsoU_eta hD x) ∧
      IsMatchingSection sphereNode (gwIsoU_eta hD x) ∧ IsRep (gwIsoU_eta hD x) x.1 :=
  (gwIsoU_exists_rep (gwIsoU_mem hD x)).choose_spec

lemma gwIsoU_eta_inj {x x' : SE 0} (h : gwIsoU_eta hD x = gwIsoU_eta hD x') : x = x' :=
  Subtype.ext (gwIso_isRep_unique (h ▸ (gwIsoU_eta_spec hD x).2.2) (gwIsoU_eta_spec hD x').2.2)

lemma gwIsoU_eta_zero : gwIsoU_eta hD 0 = 0 :=
  gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD 0).1 isContSection_zero (gwIsoU_eta_spec hD 0).2.2
    isRep_zero

/-- The action of `g ≠ 1` is the block operator on the underlying tuples. -/
lemma gwIsoU_actG_val {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g = 1)
    (x : SE 0) : (gwIso_actG A S δ h0 hmono g 0 x).1 = gwIso_Tlvl A S δ h0 hmono 0 x.1 := by
  rcases gwIso_actG_cases A S δ h0 hmono g 0 with ⟨h1, -⟩ | ⟨-, eg⟩
  · exact absurd (h1.symm.trans hg) zero_ne_one
  · rw [eg]
    change gwIso_TSc A S δ h0 hmono 0 x.1 = _
    exact DFunLike.congr_fun (gwIso_TSc_zero A S δ h0 hmono) x.1

/-- **`η_{g v} = η_v ∘ g`** (Definition 3.11). -/
theorem gwIsoU_eta_act (g : Multiplicative (ZMod 2)) (x : SE 0) :
    gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 x) = fun y => gwIsoU_eta hD x (gwIso_dom g y) := by
  rcases gwIsoU_toAdd g with hg | hg
  · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
    subst hg1
    have e1 : gwIso_actG A S δ h0 hmono 1 0 x = x := gwIso_actG_one A S δ h0 hmono 0 x
    rw [e1]
    funext y
    exact congrArg (gwIsoU_eta hD x) (gwIsoU_dom_one y).symm
  · have hr : IsRep (gwIso_pull (gwIsoU_eta hD x)) (gwIso_actG A S δ h0 hmono g 0 x).1 := by
      rw [gwIsoU_actG_val S hD hg]
      exact gwIso_isRep_pull (gwIsoU_eta_spec hD x).2.2
    have e := gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1
      (gwIso_isContSection_pull (gwIsoU_eta_spec hD x).1) (gwIsoU_eta_spec hD _).2.2 hr
    rw [e]
    funext y
    change gwIsoU_eta hD x (gwIso_R y) = gwIsoU_eta hD x (gwIso_dom g y)
    have hd : gwIso_dom g y = gwIso_R y := if_neg (by rw [hg]; exact gwIso_one_ne_zero)
    rw [hd]

/-- **The stable map `η_v : sphereNode → E`** of class `(3, δ₀)` of `v ∈ SE₀`. -/
def gwIsoU_obj (x : SE 0) : StableMap om 1 3 (δ 0) :=
  gwIsoU_stableMap A om hS hF hδ0 hδ.le (gwIsoU_eta_spec hD x).1 (gwIsoU_eta_spec hD x).2.1
    (gwIsoU_eta_spec hD x).2.2

lemma gwIsoU_obj_u (x : SE 0) : (gwIsoU_obj om hD hS hF hδ0 hδ x).u = gwIsoU_eta hD x := rfl

lemma gwIsoU_obj_injective : Injective (gwIsoU_obj om hD hS hF hδ0 hδ) := fun _ _ h => by
  exact gwIsoU_eta_inj hD (eq_of_heq (congr_arg_heq StableMap.u h))

lemma gwIsoU_stableMap_ext {α β : StableMap om 1 3 (δ 0)} (hd : α.dom = β.dom)
    (hu : HEq α.u β.u) : α = β := by
  cases α; cases β; cases hd; cases hu; rfl

/-- **`Ψ(0)` is the constant map** `nodalStableMap` of `GWMemoir.Witnesses`. -/
theorem gwIsoU_obj_zero : gwIsoU_obj om hD hS hF hδ0 hδ 0 = nodalStableMap om (0 : E) 3 (δ 0) :=
  gwIsoU_stableMap_ext om rfl (heq_of_eq (gwIsoU_eta_zero hD))

/-- **The isomorphism `g : η_v → η_{g v}`** of stable maps. -/
def gwIsoU_iso (g : Multiplicative (ZMod 2)) (x : SE 0) :
    StableMap.Iso (gwIsoU_obj om hD hS hF hδ0 hδ x)
      (gwIsoU_obj om hD hS hF hδ0 hδ (gwIso_actG A S δ h0 hmono g 0 x)) :=
  ⟨gwIsoU_dIso g, fun y => by
    change gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 x) ((gwIsoU_dIso g).φ y) =
      gwIsoU_eta hD x y
    refine (congrArg (gwIsoU_eta hD _) (gwIsoU_dIso_apply g y)).trans ?_
    rw [gwIsoU_eta_act S hD]
    exact congrArg (gwIsoU_eta hD x) (gwIsoU_dom_dom g y)⟩

/-- Two morphisms out of `gwIsoU_obj v` are equal when their targets and their domain maps
agree. -/
lemma gwIsoU_mor_eq {x x' x'' : SE 0}
    (f : StableMap.Iso (gwIsoU_obj om hD hS hF hδ0 hδ x) (gwIsoU_obj om hD hS hF hδ0 hδ x'))
    (f' : StableMap.Iso (gwIsoU_obj om hD hS hF hδ0 hδ x) (gwIsoU_obj om hD hS hF hδ0 hδ x''))
    (h : x' = x'') (hφ : ∀ y : S2, (f.φ.φ y : S2) = f'.φ.φ y) :
    (⟨_, _, f⟩ : GWMor om 1 3 (δ 0)) = ⟨_, _, f'⟩ := by
  subst h
  obtain rfl : f = f' := StableMap.Iso.ext hφ
  rfl

/-- Equal morphisms out of `gwIsoU_obj v` have equal domain maps. -/
lemma gwIsoU_mor_eq_iff {x x' x'' : SE 0}
    {f : StableMap.Iso (gwIsoU_obj om hD hS hF hδ0 hδ x) (gwIsoU_obj om hD hS hF hδ0 hδ x')}
    {f' : StableMap.Iso (gwIsoU_obj om hD hS hF hδ0 hδ x) (gwIsoU_obj om hD hS hF hδ0 hδ x'')}
    (h : (⟨_, _, f⟩ : GWMor om 1 3 (δ 0)) = ⟨_, _, f'⟩) (y : S2) :
    (f.φ.φ y : S2) = f'.φ.φ y := by
  have hx : x' = x'' :=
    gwIsoU_obj_injective om hD hS hF hδ0 hδ (congrArg (fun φ : GWMor om 1 3 (δ 0) => φ.2.1) h)
  subst hx
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  rw [h2]

/-- The objects: the stable maps `η_v`, `v ∈ SE₀`. -/
def gwIsoU_Ob : Set (StableMap om 1 3 (δ 0)) := range (gwIsoU_obj om hD hS hF hδ0 hδ)

lemma gwIsoU_Ob_finite : ∀ α ∈ gwIsoU_Ob om hD hS hF hδ0 hδ,
    ∀ β ∈ gwIsoU_Ob om hD hS hF hδ0 hδ, Finite (StableMap.Iso α β) := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
  have := gwIsoU_finite_dIso
  exact Finite.of_injective (β := sphereNode.Iso sphereNode)
    (fun f : StableMap.Iso (gwIsoU_obj om hD hS hF hδ0 hδ x) (gwIsoU_obj om hD hS hF hδ0 hδ x') =>
      (f.φ : sphereNode.Iso sphereNode))
    fun f f' h => StableMap.Iso.ext fun y =>
      congrArg (fun φ : sphereNode.Iso sphereNode => φ.φ y) h

/-- **The full subcategory of the stable maps `η_v`**, `v ∈ SE₀`. -/
abbrev gwIsoU_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoU_Ob om hD hS hF hδ0 hδ) (gwIsoU_Ob_finite om hD hS hF hδ0 hδ)

/-- The object `η_v` of `gwIsoU_cat`. -/
def gwIsoU_objC (x : SE 0) : (gwIsoU_cat om hD hS hF hδ0 hδ).Obj :=
  ⟨gwIsoU_obj om hD hS hF hδ0 hδ x, x, rfl⟩

/-- The morphism `g : η_v → η_{g v}` of `gwIsoU_cat`. -/
def gwIsoU_morC (g : Multiplicative (ZMod 2)) (x : SE 0) : (gwIsoU_cat om hD hS hF hδ0 hδ).Mor :=
  ⟨⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g x⟩, ⟨x, rfl⟩, ⟨_, rfl⟩⟩

end Obj

/-! ## 3. The uniformizer -/

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- The group `ℤ/2` in universe `1`. -/
abbrev GwIsoUG : Type 1 := ULift.{1} (Multiplicative (ZMod 2))

/-- The space `SE₀` on `ULift`, as the retract `univ` of `SE`. -/
abbrev gwIsoU_O : Type 1 := ULift.{1} (univ : Set (SE 0))

/-- **`SE₀` as an M-polyfold**: the retract `univ` of `SE` with its single chart. -/
abbrev gwIsoU_poly : MPolyfold (gwIsoU_O hD) :=
  saUPolyR (isScRetract_univ SE) ⟨0, trivial⟩

/-- `g ∈ ℤ/2` acting on `SE` as an sc-operator. -/
def gwIsoU_op (g : Multiplicative (ZMod 2)) : ScOperator SE SE where
  lvl n := gwIso_actG A S δ h0 hmono g n
  incl_comm n x := gwIso_actG_incl A S δ h0 hmono g n x

/-- **The action of `ℤ/2` on `SE₀`** (Definition 3.11). -/
@[reducible] def gwIsoU_mulAction : MulAction GwIsoUG (gwIsoU_O hD) where
  smul g x := ULift.up ⟨gwIso_actG A S δ h0 hmono g.down 0 x.down.1, trivial⟩
  one_smul x := ULift.ext _ _ (Subtype.ext (gwIso_actG_one A S δ h0 hmono 0 x.down.1))
  mul_smul g h x :=
    ULift.ext _ _ (Subtype.ext (gwIso_actG_mul A S δ h0 hmono g.down h.down 0 x.down.1))

lemma gwIsoU_smul_down (g : GwIsoUG) (x : gwIsoU_O hD) :
    letI := gwIsoU_mulAction S hD
    (g • x).down.1 = gwIso_actG A S δ h0 hmono g.down 0 x.down.1 := rfl

/-- Every `g ∈ ℤ/2` acts by an sc-smooth map of the M-polyfold `SE₀`. -/
theorem gwIsoU_smooth_smul (g : GwIsoUG) :
    letI := gwIsoU_mulAction S hD
    (gwIsoU_poly hD).IsScSmoothMap (gwIsoU_poly hD) fun y => g • y :=
  saC_isScSmoothOn_retract (isScRetract_univ SE) ⟨0, trivial⟩ (isScRetract_univ SE) ⟨0, trivial⟩
    isOpen_univ (isScDomain_univ SE) ((gwIsoU_op S hD g.down).isScSmooth (isScDomain_univ SE))
    (fun _ _ => trivial) fun _ _ => rfl

/-- **The functor `Ψ : ℤ/2 ⋉ SE₀ → gwIsoU_cat`**, `Ψ(v) = η_v`, `Ψ(g, v) = g`. -/
def gwIsoU_functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation GwIsoUG (gwIsoU_O hD) _ (gwIsoU_mulAction S hD))
    (gwIsoU_cat om hD hS hF hδ0 hδ).toGroupoidStr :=
  letI := gwIsoU_mulAction S hD
  { obj x := gwIsoU_objC om hD hS hF hδ0 hδ x.down.1
    mor p := gwIsoU_morC om S hD hS hF hδ0 hδ p.1.down p.2.down.1
    src_mor _ := rfl
    tgt_mor _ := rfl
    mor_comp := by
      rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = h • y)
      subst e
      change gwIsoU_morC om S hD hS hF hδ0 hδ (g * h).down y.down.1 =
        (gwIsoU_cat om hD hS hF hδ0 hδ).toGroupoidStr.comp
          (gwIsoU_morC om S hD hS hF hδ0 hδ g.down
            (gwIso_actG A S δ h0 hmono h.down 0 y.down.1))
          (gwIsoU_morC om S hD hS hF hδ0 hδ h.down y.down.1)
      refine Subtype.ext ((gwIsoU_fullSub_comp (Ob := gwIsoU_Ob om hD hS hF hδ0 hδ) _ _
        rfl).trans ?_).symm
      change GWMor.comp ⟨_, _, _⟩ ⟨_, _, _⟩ = _
      rw [GWMor.comp_mk]
      symm
      refine gwIsoU_mor_eq om hD hS hF hδ0 hδ _ _
        (gwIso_actG_mul A S δ h0 hmono g.down h.down 0 y.down.1) fun z => ?_
      change (gwIsoU_dIso (g.down * h.down)).φ z =
        (gwIsoU_dIso g.down).φ ((gwIsoU_dIso h.down).φ z)
      rw [gwIsoU_dIso_apply, gwIsoU_dIso_apply, gwIsoU_dIso_apply, gwIsoU_dom_mul]
    mor_unit x := by
      refine Subtype.ext ?_
      refine gwIsoU_mor_eq om hD hS hF hδ0 hδ _ (StableMap.Iso.refl _)
        (gwIso_actG_one A S δ h0 hmono 0 x.down.1) fun z => ?_
      change (gwIsoU_dIso 1).φ z = z
      rw [gwIsoU_dIso_apply, gwIsoU_dom_one] }

/-- **The uniformizer at the self-node on the slice `a = 0`** (Definition 3.9, Proposition
3.12): `O = SE₀ = H^{3,δ₀}_c(S², u*TQ)` (an M-polyfold), `G = ℤ/2` acting by the sc-operators
`gwIso_actG`, `Ψ(v) = η_v`, `Ψ(g, v) = g`; injective on objects, full and faithful.  The slice
`a = 0` of the memoir's core over `|a| < a₁`; the points with `a ≠ 0` are not included. -/
def gwIsoU_unif_partial : (gwIsoU_cat om hD hS hF hδ0 hδ).Uniformizer where
  O := gwIsoU_O hD
  P := gwIsoU_poly hD
  G := GwIsoUG
  act := gwIsoU_mulAction S hD
  smooth_smul := gwIsoU_smooth_smul S hD
  functor := gwIsoU_functor om S hD hS hF hδ0 hδ
  injective_obj x x' h := ULift.ext _ _ (Subtype.ext (gwIsoU_obj_injective om hD hS hF hδ0 hδ
    (congrArg Subtype.val h)))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    obtain ⟨⟨α, β, f⟩, hm⟩ := φ
    have hα : α = gwIsoU_obj om hD hS hF hδ0 hδ x.down.1 := congrArg Subtype.val hs
    have hβ : β = gwIsoU_obj om hD hS hF hδ0 hδ x'.down.1 := congrArg Subtype.val ht
    subst hα hβ
    have hcomm : ∀ y : S2, gwIsoU_eta hD x'.down.1 (f.φ.φ y) = gwIsoU_eta hD x.down.1 y :=
      f.comm
    obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ZMod 2), ∀ y : S2, (f.φ.φ y : S2) = gwIso_dom g y := by
      rcases gwIso_iso_cases f.φ with h | h
      · exact ⟨1, fun y => by rw [h, gwIsoU_dom_one]; rfl⟩
      · refine ⟨Multiplicative.ofAdd 1, fun y => ?_⟩
        rw [h]
        exact (if_neg gwIso_one_ne_zero).symm
    have hx : gwIso_actG A S δ h0 hmono g 0 x.down.1 = x'.down.1 := by
      refine gwIsoU_eta_inj hD ?_
      rw [gwIsoU_eta_act S hD]
      funext y
      rw [← hcomm, hg, gwIsoU_dom_dom]
    refine ⟨(ULift.up g, x), rfl, ULift.ext _ _ (Subtype.ext hx), Subtype.ext ?_⟩
    refine gwIsoU_mor_eq om hD hS hF hδ0 hδ _ f hx fun z => ?_
    change (gwIsoU_dIso g).φ z = f.φ.φ z
    rw [gwIsoU_dIso_apply, hg]
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ he => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨g', x'⟩ := p'
    change x = x' at hs
    subst hs
    have h := gwIsoU_mor_eq_iff om hD hS hF hδ0 hδ (congrArg Subtype.val he) (pt 2)
    change (gwIsoU_dIso g.down).φ (pt 2) = (gwIsoU_dIso g'.down).φ (pt 2) at h
    rw [gwIsoU_dIso_apply, gwIsoU_dIso_apply] at h
    exact Prod.ext (ULift.ext _ _ (gwIsoU_dom_pt2_inj h)) rfl

theorem gwIsoU_unif_partial_obj (x : (gwIsoU_unif_partial om S hD hS hF hδ0 hδ).O) :
    ((gwIsoU_unif_partial om S hD hS hF hδ0 hδ).obj x).1 =
      gwIsoU_obj om hD hS hF hδ0 hδ x.down.1 := rfl

/-- The point `0 ∈ SE₀`. -/
def gwIsoU_zero : gwIsoU_O hD := ULift.up ⟨0, trivial⟩

/-- The constant map `nodalStableMap` as an object of `gwIsoU_cat`. -/
def gwIsoU_center : (gwIsoU_cat om hD hS hF hδ0 hδ).Obj := gwIsoU_objC om hD hS hF hδ0 hδ 0

theorem gwIsoU_center_val :
    (gwIsoU_center om hD hS hF hδ0 hδ).1 = nodalStableMap om (0 : E) 3 (δ 0) :=
  gwIsoU_obj_zero om hD hS hF hδ0 hδ

/-- **`Ψ` is centred at the constant map** (Definition 19.1.2): `Ψ(0) = nodalStableMap`, and `0`
is invariant under `ℤ/2`.  So `ℤ/2 ≅ Aut(Ψ(0))` (`isotropyEquiv`). -/
theorem gwIsoU_unif_partial_isCentredAt :
    (gwIsoU_unif_partial om S hD hS hF hδ0 hδ).IsCentredAt (gwIsoU_center om hD hS hF hδ0 hδ) :=
  ⟨gwIsoU_zero hD, rfl, fun _ => ULift.ext _ _ (Subtype.ext (map_zero _))⟩

theorem gwIsoU_unif_partial_surjective (α : (gwIsoU_cat om hD hS hF hδ0 hδ).Obj) :
    ∃ x : (gwIsoU_unif_partial om S hD hS hF hδ0 hδ).O,
      (gwIsoU_unif_partial om S hD hS hF hδ0 hδ).obj x = α := by
  obtain ⟨_, x, rfl⟩ := α
  exact ⟨ULift.up ⟨x, trivial⟩, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ}` on `gwIsoU_cat` (2021 Definition 19.1.3). -/
def gwIsoU_UC_partial : (gwIsoU_cat om hD hS hF hδ0 hδ).UniformizerConstruction where
  F _ := {gwIsoU_unif_partial om S hD hS hF hδ0 hδ}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    exact gwIsoU_unif_partial_surjective om S hD hS hF hδ0 hδ α

/-- **Memoir Proposition 3.10 on the slice**: every class of `gwIsoU_cat` meets the
uniformizer. -/
theorem gwIsoU_UC_partial_hasClassUniformizers :
    (gwIsoU_UC_partial om S hD hS hF hδ0 hδ).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

end Unif

end GWMemoir
