import GWMemoir.GwIsoFullInj
import GWMemoir.GwIsoFullTorus

/-!
# The uniformizer at the self-node over the full core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (p. 67),
Definition 3.11 and Proposition 3.12 (pp. 68–69), for the sphere with one nodal pair
`{e₂, -e₂}` (`sphereNode`), the constant map `u ≡ 0` into `Q = E`, and its isotropy group
`ℤ/2 = {1, R}`.

The parameter space is the core `O = {(a, v) : |a| < a₁, π_a v = v}` of the sc-smooth splicing
`gwIsoKS_splicing`, an sc-smooth retract of `ℂ ⊕ H^{3,δ₀}_c(S², u*TQ)` and so an M-polyfold
(`saUPolyR`).  `ℤ/2` acts by `g ∗ (a, v) = (a, g v)`.  The functor is `Ψ(0, v) = η_v` on
`sphereNode` and `Ψ(a, v) = ⊕_a η_v` on the torus `S_a` for `a ≠ 0` (`gwIsoG_Psi`), with
`Ψ(g, (a, v))` the automorphism `g` of `sphereNode`, resp. `g_a` of `S_a`.

* `gwIsoF_no_iso_ST`, `gwIsoF_no_iso_TS`: `sphereNode` (one nodal pair) and `S_a` (no nodal
  pair) are not isomorphic.
* `gwIsoF_cat`: the full subcategory of the stable maps `Ψ(a, v)`; finitely many isomorphisms
  between any two (`gwIsoF_card_aut`, `gwIsoU_finite_dIso`).
* `gwIsoF_morG_mul`, `gwIsoF_morG_one`: the morphisms compose as in `ℤ/2 ⋉ O`.
* **`gwIsoF_Psi_injective`**: `Ψ` is injective on objects: `S_a` determines `a`
  (`gwIsoF_surf_eq`) and `⊕_a η_v` determines `v` on the core (`gwIsoF_eta_inj`).
* **`gwIsoF_full_aux`**: every isomorphism `Ψ(a, v) → Ψ(a', v')` is `Ψ(g, (a, v))` for some
  `g`, with `(a', v') = (a, g v)`: the automorphisms of `S_a` are `1` and `R_a`
  (`gwIsoF_aut_cases`).
* **`gwIsoF_unif`**: the uniformizer `Ψ : ℤ/2 ⋉ O → gwIsoF_cat` over the full core (Definition
  3.9, Proposition 3.12), functorial, injective on objects, full and faithful; **centred** at
  the constant map `nodalStableMap = Ψ(0, 0)` (`gwIsoF_unif_isCentredAt`).
* `gwIsoF_UC`, `gwIsoF_UC_hasClassUniformizers`: the uniformizer construction `F(α) = {Ψ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The domains -/

section Surf

/-- `sphereNode` has a nodal pair and `S_a` has none: there is no isomorphism between them. -/
lemma gwIsoF_no_iso_ST {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (f : sphereNode.Iso (gwIsoT_surf ha0 ha)) : False := by
  have hne : sphereNode.nodes.Nonempty := ⟨s(pt 2, -pt 2), rfl⟩
  have hi := hne.image (Sym2.map f.φ)
  rw [f.nodes] at hi
  exact hi.ne_empty rfl

lemma gwIsoF_no_iso_TS {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (f : (gwIsoT_surf ha0 ha).Iso sphereNode) : False := by
  have hne : sphereNode.nodes.Nonempty := ⟨s(pt 2, -pt 2), rfl⟩
  rw [← f.nodes] at hne
  exact hne.ne_empty (image_empty _)

lemma gwIsoF_iso_of_eq {X Y : NodalSurface 1} (h : X = Y) : Nonempty (X.Iso Y) := by
  subst h
  exact ⟨NodalSurface.Iso.refl X⟩

/-- Finitely many isomorphisms `S_a → S_{a'}`: none for `a ≠ a'`, two for `a = a'`. -/
lemma gwIsoF_finite_T {a a' : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0)
    (ha' : ‖a'‖ < 1 / 2) : Finite ((gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) := by
  by_cases h : a = a'
  · subst h
    have h2 := gwIsoF_card_aut ha0 ha
    exact Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
  · have : IsEmpty ((gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0' ha')) :=
      ⟨fun f => h (gwIsoF_surf_eq ha0 ha ha0' ha' f)⟩
    infer_instance

end Surf

/-! ## 2. Morphisms of stable maps with a common source -/

section Sub

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {om : SymplecticForm E E} {m k : ℕ} {d : ℝ}

/-- Two morphisms out of `α` are equal when their targets agree and their domain maps agree. -/
lemma gwIsoF_sigma_eq {α β β' : StableMap om m k d} (f : StableMap.Iso α β)
    (f' : StableMap.Iso α β') (h : β = β') (hφ : ∀ y, HEq (f.φ.φ y) (f'.φ.φ y)) :
    (⟨α, β, f⟩ : GWMor om m k d) = ⟨α, β', f'⟩ := by
  subst h
  obtain rfl : f = f' := StableMap.Iso.ext fun y => eq_of_heq (hφ y)
  rfl

/-- Equal morphisms out of `α` have equal domain maps. -/
lemma gwIsoF_sigma_heq {α β β' : StableMap om m k d} {f : StableMap.Iso α β}
    {f' : StableMap.Iso α β'} (h : (⟨α, β, f⟩ : GWMor om m k d) = ⟨α, β', f'⟩) (y : α.dom.S) :
    HEq (f.φ.φ y) (f'.φ.φ y) := by
  have hb : β = β' := congrArg (fun φ : GWMor om m k d => φ.2.1) h
  subst hb
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  rw [h2]

end Sub

/-- `g ↦ g_a` is injective. -/
lemma gwIsoF_dIso_inj {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {g g' : Multiplicative (ZMod 2)}
    (e : ∀ y, (gwIsoT_dIso ha0 ha g).φ y = (gwIsoT_dIso ha0 ha g').φ y) : g = g' := by
  have hne1 : ∀ {g : Multiplicative (ZMod 2)}, Multiplicative.toAdd g = 1 → g ≠ 1 :=
    fun hg h1 => gwIso_one_ne_zero (hg.symm.trans (congrArg Multiplicative.toAdd h1))
  rcases gwIsoU_toAdd g with hg | hg <;> rcases gwIsoU_toAdd g' with hg' | hg'
  · exact Multiplicative.toAdd.injective (hg.trans hg'.symm)
  · exact absurd (NodalSurface.Iso.ext fun y => (e y).symm.trans (gwIsoG_dIso_of_zero ha0 ha hg y))
      (gwIsoG_dIso_ne ha0 ha (hne1 hg'))
  · exact absurd (NodalSurface.Iso.ext fun y => (e y).trans (gwIsoG_dIso_of_zero ha0 ha hg' y))
      (gwIsoG_dIso_ne ha0 ha (hne1 hg))
  · exact Multiplicative.toAdd.injective (hg.trans hg'.symm)

lemma gwIsoF_dIsoU_mul (g h : Multiplicative (ZMod 2)) (z : S2) :
    (gwIsoU_dIso (g * h)).φ z = (gwIsoU_dIso g).φ ((gwIsoU_dIso h).φ z) := by
  rw [gwIsoU_dIso_apply, gwIsoU_dIso_apply, gwIsoU_dIso_apply, gwIsoU_dom_mul]

lemma gwIsoF_dIsoU_one (z : S2) : (gwIsoU_dIso 1).φ z = z := by
  rw [gwIsoU_dIso_apply, gwIsoU_dom_one]

/-! ## 3. The objects and the morphisms over the core -/

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)

/-- **`Ψ(q)`** for a point `q = (a, v)` of the core: `η_v` on `sphereNode` for `a = 0`, and
`⊕_a η_v` on `S_a` for `a ≠ 0`. -/
def gwIsoF_Psi (q : KK) : StableMap om 1 3 (δ 0) :=
  gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ q.1 q.2

local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ

/-- `g ∗ (a, v) = (a, g v)` on the core. -/
def gwIsoF_act (g : Multiplicative (ZMod 2)) (q : KK) : KK :=
  ⟨(q.1.1, gwIso_actG A S δ h0 hmono g 0 q.1.2), gwIsoG_core_act S j hD hF hδ0 hβ g q.2⟩

local notation "ACT" => gwIsoF_act S j hD hF hδ0 hβ

lemma gwIsoF_Psi_zero {q : KK} (h : q.1.1 = 0) :
    PF q = gwIsoU_obj om hD hS hF hδ0 hδ q.1.2 :=
  gwIsoG_Psi_zero om S j hD hS hF hδ0 hδ hβ q.2 h

lemma gwIsoF_Psi_ne {q : KK} (h : q.1.1 ≠ 0) :
    PF q = gwIsoG_obj om hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) q.1.2 :=
  gwIsoG_Psi_ne om S j hD hS hF hδ0 hδ hβ q.2 h

/-- **The morphism `Ψ(g, q) : Ψ(q) → Ψ(g ∗ q)`**: `g` on `sphereNode` for `a = 0` and `g_a` on
`S_a` for `a ≠ 0`. -/
def gwIsoF_morG (g : Multiplicative (ZMod 2)) (q : KK) : GWMor om 1 3 (δ 0) :=
  if h : q.1.1 = 0 then ⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2⟩
  else ⟨_, _, gwIsoG_iso om S hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2⟩

local notation "MG" => gwIsoF_morG om S j hD hS hF hδ0 hδ hβ

lemma gwIsoF_morG_zero (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 = 0) :
    MG g q = ⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2⟩ := dif_pos h

lemma gwIsoF_morG_ne (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 ≠ 0) :
    MG g q = ⟨_, _, gwIsoG_iso om S hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2⟩ :=
  dif_neg h

lemma gwIsoF_morG_src (g : Multiplicative (ZMod 2)) (q : KK) : (MG g q).1 = PF q := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ h]
  · rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h]

lemma gwIsoF_morG_tgt (g : Multiplicative (ZMod 2)) (q : KK) : (MG g q).2.1 = PF (ACT g q) := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ACT g q) h]
    rfl
  · rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ACT g q) h]
    rfl

/-- **`Ψ(g h, q) = Ψ(g, h ∗ q) ∘ Ψ(h, q)`.** -/
theorem gwIsoF_morG_mul (g h : Multiplicative (ZMod 2)) (q : KK) :
    MG (g * h) q = GWMor.comp (MG g (ACT h q)) (MG h q) := by
  by_cases hz : q.1.1 = 0
  · rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ (g * h) hz,
      gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g (q := ACT h q) hz,
      gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ h hz]
    refine Eq.trans ?_ (GWMor.comp_mk (gwIsoU_iso om S hD hS hF hδ0 hδ g
      (gwIso_actG A S δ h0 hmono h 0 q.1.2)) (gwIsoU_iso om S hD hS hF hδ0 hδ h q.1.2)).symm
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoU_obj om hD hS hF hδ0 hδ)
      (gwIso_actG_mul A S δ h0 hmono g h 0 q.1.2)) fun z => heq_of_eq ?_
    exact gwIsoF_dIsoU_mul g h z
  · rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ (g * h) hz,
      gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g (q := ACT h q) hz,
      gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ h hz]
    refine Eq.trans ?_ (GWMor.comp_mk (gwIsoG_iso om S hD hS hβ hz
      (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) g (gwIso_actG A S δ h0 hmono h 0 q.1.2))
      (gwIsoG_iso om S hD hS hβ hz (gwIsoG_core_lt S j hD hF hδ0 hβ q.2) h q.1.2)).symm
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoG_obj om hD hS hβ hz
      (gwIsoG_core_lt S j hD hF hδ0 hβ q.2)) (gwIso_actG_mul A S δ h0 hmono g h 0 q.1.2))
      fun z => heq_of_eq ?_
    exact gwIsoG_dIso_mul hz _ g h z

/-- **`Ψ(1, q)` is the identity of `Ψ(q)`.** -/
theorem gwIsoF_morG_one (q : KK) :
    MG 1 q = ⟨PF q, PF q, StableMap.Iso.refl (PF q)⟩ := by
  by_cases hz : q.1.1 = 0
  · rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ 1 hz,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ hz]
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoU_obj om hD hS hF hδ0 hδ)
      (gwIso_actG_one A S δ h0 hmono 0 q.1.2)) fun z => heq_of_eq ?_
    exact gwIsoF_dIsoU_one z
  · rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ 1 hz,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ hz]
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoG_obj om hD hS hβ hz
      (gwIsoG_core_lt S j hD hF hδ0 hβ q.2)) (gwIso_actG_one A S δ h0 hmono 0 q.1.2))
      fun z => heq_of_eq ?_
    exact gwIsoG_dIso_one hz _ z

/-- Equal morphisms `Ψ(g, q) = Ψ(g', q)` have `g = g'`. -/
theorem gwIsoF_morG_inj {g g' : Multiplicative (ZMod 2)} {q : KK} (h : MG g q = MG g' q) :
    g = g' := by
  by_cases hz : q.1.1 = 0
  · rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g hz,
      gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g' hz] at h
    have e : (gwIsoU_dIso g).φ (pt 2) = (gwIsoU_dIso g').φ (pt 2) :=
      eq_of_heq (gwIsoF_sigma_heq h (pt 2))
    rw [gwIsoU_dIso_apply, gwIsoU_dIso_apply] at e
    exact gwIsoU_dom_pt2_inj e
  · rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g hz,
      gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g' hz] at h
    exact gwIsoF_dIso_inj hz _ fun y => eq_of_heq (gwIsoF_sigma_heq h y)

/-- The isomorphisms between two objects `Ψ(q)`, `Ψ(q')` on the level of the domains are
finite in number. -/
lemma gwIsoF_finite_dom (q q' : KK) : Finite ((PF q).dom.Iso (PF q').dom) := by
  by_cases h : q.1.1 = 0 <;> by_cases h' : q'.1.1 = 0
  · rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ h,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ h']
    exact gwIsoU_finite_dIso
  · rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ h,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h']
    exact Finite.of_injective (β := Empty) (fun f => (gwIsoF_no_iso_ST (ha0 := h') f).elim)
      fun f => (gwIsoF_no_iso_ST (ha0 := h') f).elim
  · rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ h']
    exact Finite.of_injective (β := Empty) (fun f => (gwIsoF_no_iso_TS (ha0 := h) f).elim)
      fun f => (gwIsoF_no_iso_TS (ha0 := h) f).elim
  · rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h']
    exact gwIsoF_finite_T _ _ _ _

/-- The objects: the stable maps `Ψ(q)`, `q` in the core. -/
def gwIsoF_Ob : Set (StableMap om 1 3 (δ 0)) := range PF

lemma gwIsoF_Ob_finite : ∀ α ∈ gwIsoF_Ob om S j hD hS hF hδ0 hδ hβ,
    ∀ β ∈ gwIsoF_Ob om S j hD hS hF hδ0 hδ hβ, Finite (StableMap.Iso α β) := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
  have := gwIsoF_finite_dom om S j hD hS hF hδ0 hδ hβ q q'
  exact Finite.of_injective (β := (PF q).dom.Iso (PF q').dom)
    (fun f : StableMap.Iso (PF q) (PF q') => f.φ)
    fun f f' h => StableMap.Iso.ext fun y =>
      congrArg (fun φ : (PF q).dom.Iso (PF q').dom => φ.φ y) h

/-- **The full subcategory of the stable maps `Ψ(a, v)`**, `(a, v)` in the core. -/
abbrev gwIsoF_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoF_Ob om S j hD hS hF hδ0 hδ hβ) (gwIsoF_Ob_finite om S j hD hS hF hδ0 hδ hβ)

/-- The object `Ψ(q)` of `gwIsoF_cat`. -/
def gwIsoF_objC (q : KK) : (gwIsoF_cat om S j hD hS hF hδ0 hδ hβ).Obj := ⟨PF q, q, rfl⟩

/-- The morphism `Ψ(g, q)` of `gwIsoF_cat`. -/
def gwIsoF_morC (g : Multiplicative (ZMod 2)) (q : KK) :
    (gwIsoF_cat om S j hD hS hF hδ0 hδ hβ).Mor :=
  ⟨MG g q, ⟨q, (gwIsoF_morG_src om S j hD hS hF hδ0 hδ hβ g q).symm⟩,
    ⟨ACT g q, (gwIsoF_morG_tgt om S j hD hS hF hδ0 hδ hβ g q).symm⟩⟩

include hS in
/-- **`Ψ` is injective on the core** (Proposition 3.12): `sphereNode` and `S_a` are not
isomorphic, `S_a` determines `a`, `η_v` determines `v`, and `⊕_a η_v` determines `v` on the
core over `a ≠ 0`. -/
theorem gwIsoF_Psi_injective : Injective PF := by
  rintro ⟨⟨a, v⟩, hq⟩ ⟨⟨a', v'⟩, hq'⟩ h
  by_cases hz : a = 0 <;> by_cases hz' : a' = 0
  · rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    exact Subtype.ext (Prod.ext (hz.trans hz'.symm) (gwIsoU_obj_injective om hD hS hF hδ0 hδ h))
  · rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    exact (gwIsoF_no_iso_ST (ha0 := hz') (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some).elim
  · rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    exact (gwIsoF_no_iso_TS (ha0 := hz) (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some).elim
  · rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    have ha : a = a' := gwIsoF_surf_eq hz (gwIsoG_core_lt S j hD hF hδ0 hβ hq) hz'
      (gwIsoG_core_lt S j hD hF hδ0 hβ hq') (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some
    subst ha
    have hu : gwIsoG_u β a (gwIsoU_eta hD v) = gwIsoG_u β a (gwIsoU_eta hD v') :=
      eq_of_heq (congr_arg_heq StableMap.u h)
    exact Subtype.ext (Prod.ext rfl (gwIsoF_eta_inj S hβ hD hS hF hδ0 hz hq hq' hu))

include hS in
/-- **Every isomorphism `Ψ(q) → Ψ(q')` is `Ψ(g, q)` for some `g ∈ ℤ/2`, with `q' = g ∗ q`**
(Proposition 3.12, `Ψ` full). -/
theorem gwIsoF_full_aux (q q' : KK) {α α' : StableMap om 1 3 (δ 0)} (f : StableMap.Iso α α')
    (hα : α = PF q) (hα' : α' = PF q') :
    ∃ g : Multiplicative (ZMod 2), ACT g q = q' ∧ MG g q = ⟨α, α', f⟩ := by
  obtain ⟨⟨a, v⟩, hq⟩ := q
  obtain ⟨⟨a', v'⟩, hq'⟩ := q'
  by_cases hz : a = 0 <;> by_cases hz' : a' = 0
  · rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    have hcomm : ∀ y : S2, gwIsoU_eta hD v' (f.φ.φ y) = gwIsoU_eta hD v y := f.comm
    obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ZMod 2), ∀ y : S2, (f.φ.φ y : S2) = gwIso_dom g y := by
      rcases gwIso_iso_cases f.φ with h | h
      · exact ⟨1, fun y => by rw [h, gwIsoU_dom_one]; rfl⟩
      · refine ⟨Multiplicative.ofAdd 1, fun y => ?_⟩
        rw [h]
        exact (if_neg gwIso_one_ne_zero).symm
    have hx : gwIso_actG A S δ h0 hmono g 0 v = v' := by
      refine gwIsoU_eta_inj hD ?_
      rw [gwIsoU_eta_act S hD]
      funext y
      rw [← hcomm, hg, gwIsoU_dom_dom]
    refine ⟨g, Subtype.ext (Prod.ext (hz.trans hz'.symm) hx), ?_⟩
    rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g (q := ⟨(a, v), hq⟩) hz]
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoU_obj om hD hS hF hδ0 hδ) hx) fun z =>
      heq_of_eq ?_
    exact (gwIsoU_dIso_apply g z).trans (hg z).symm
  · rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    exact (gwIsoF_no_iso_ST (ha0 := hz') f.φ).elim
  · rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    exact (gwIsoF_no_iso_TS (ha0 := hz) f.φ).elim
  · rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    have ha : a = a' := gwIsoF_surf_eq hz (gwIsoG_core_lt S j hD hF hδ0 hβ hq) hz'
      (gwIsoG_core_lt S j hD hF hδ0 hβ hq') f.φ
    subst ha
    have hlt : ‖a‖ < 1 / 2 := gwIsoG_core_lt S j hD hF hδ0 hβ hq
    have hcomm : ∀ y, gwIsoG_u β a (gwIsoU_eta hD v') (f.φ.φ y) =
        gwIsoG_u β a (gwIsoU_eta hD v) y := f.comm
    obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ZMod 2),
        ∀ y, f.φ.φ y = (gwIsoT_dIso hz hlt g).φ y := by
      rcases gwIsoF_aut_cases hz hlt f.φ with h | h
      · exact ⟨1, fun y => (congrArg (fun φ => NodalSurface.Iso.φ φ y) h).trans
          (gwIsoG_dIso_one hz hlt y).symm⟩
      · exact ⟨Multiplicative.ofAdd 1, fun y => (congrArg (fun φ => NodalSurface.Iso.φ φ y) h).trans
          ((gwIsoT_Rn_apply hz hlt y).trans (gwIsoG_dIso_of_one hz hlt rfl y).symm)⟩
    have hx : gwIso_actG A S δ h0 hmono g 0 v = v' := by
      refine gwIsoF_eta_inj S hβ hD hS hF hδ0 hz (gwIsoG_core_act S j hD hF hδ0 hβ g hq) hq'
        (funext fun y => ?_)
      exact (gwIsoG_obj_act S hD hβ hz hlt g v y).trans ((hcomm _).symm.trans
        (congrArg (gwIsoG_u β a (gwIsoU_eta hD v')) ((hg _).trans (gwIsoG_dIso_invol hz hlt g y))))
    refine ⟨g, Subtype.ext (Prod.ext rfl hx), ?_⟩
    rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g (q := ⟨(a, v), hq⟩) hz]
    exact gwIsoF_sigma_eq _ _ (congrArg (gwIsoG_obj om hD hS hβ hz hlt) hx) fun z =>
      heq_of_eq (hg z).symm

end Obj

/-! ## 4. The uniformizer -/

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)
local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "ACT" => gwIsoF_act S j hD hF hδ0 hβ
local notation "MG" => gwIsoF_morG om S j hD hS hF hδ0 hδ hβ
local notation "CC" => gwIsoF_cat om S j hD hS hF hδ0 hδ hβ

/-- The core on `ULift`. -/
abbrev gwIsoF_O : Type 1 := ULift.{1} KK

/-- The point `(0, 0)` of the core. -/
def gwIsoF_o0 : KK :=
  ⟨(0, 0), by
    change ‖(0 : ℂ)‖ < gwIsoKP_a1 A hF ∧ gwIsoKS_proj S j hβ hF hD 0 0 = 0
    exact ⟨by rw [norm_zero]; exact gwIsoKP_a1_pos hF, map_zero _⟩⟩

/-- **The core as an M-polyfold**: the sc-smooth retract `gwIsoKS_isScRetract_core` of
`ℂ ⊕ H^{3,δ₀}_c` with its single chart. -/
abbrev gwIsoF_poly : MPolyfold (gwIsoF_O S j hD hF hδ0 hβ) :=
  saUPolyR (gwIsoKS_isScRetract_core S j hβ hF hD hδ0) (gwIsoF_o0 S j hD hF hδ0 hβ)

/-- **The action of `ℤ/2` on the core**, `g ∗ (a, v) = (a, g v)` (Definition 3.11). -/
@[reducible] def gwIsoF_mulAction : MulAction GwIsoUG (gwIsoF_O S j hD hF hδ0 hβ) where
  smul g x := ULift.up (ACT g.down x.down)
  one_smul x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_one A S δ h0 hmono 0 x.down.1.2)))
  mul_smul g h x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_mul A S δ h0 hmono g.down h.down 0 x.down.1.2)))

/-- `(a, v) ↦ (a, g v)` on `ℂ ⊕ H^{3,δ₀}_c`. -/
def gwIsoF_actA (g : Multiplicative (ZMod 2)) (p : ((ScBanach.const ℂ).prod SE) 0) :
    ((ScBanach.const ℂ).prod SE) 0 :=
  (p.1, gwIso_actG A S δ h0 hmono g 0 p.2)

/-- `(a, v) ↦ (a, g v)` is sc-smooth on `ℂ ⊕ H^{3,δ₀}_c`. -/
lemma gwIsoF_act_isScSmooth (g : Multiplicative (ZMod 2)) :
    IsScSmooth (univ : Set (((ScBanach.const ℂ).prod SE) 0)) (gwIsoF_actA S hD g) := by
  have hU := isScDomain_univ ((ScBanach.const ℂ).prod SE)
  exact IsScSmooth.scPair hU (((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU)
    (((gwIsoU_op S hD g).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU)

/-- Every `g ∈ ℤ/2` acts by an sc-smooth map of the M-polyfold `O`. -/
theorem gwIsoF_smooth_smul (g : GwIsoUG) :
    letI := gwIsoF_mulAction S j hD hF hδ0 hβ
    (gwIsoF_poly S j hD hF hδ0 hβ).IsScSmoothMap (gwIsoF_poly S j hD hF hδ0 hβ)
      fun y => g • y :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (gwIsoF_act_isScSmooth S hD g.down) (fun _ _ => trivial) fun _ _ => rfl

/-- **The functor `Ψ : ℤ/2 ⋉ O → gwIsoF_cat`**, `Ψ(a, v)` and `Ψ(g, (a, v))`. -/
def gwIsoF_functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation GwIsoUG (gwIsoF_O S j hD hF hδ0 hβ) _
      (gwIsoF_mulAction S j hD hF hδ0 hβ)) (CC).toGroupoidStr :=
  letI := gwIsoF_mulAction S j hD hF hδ0 hβ
  { obj x := gwIsoF_objC om S j hD hS hF hδ0 hδ hβ x.down
    mor p := gwIsoF_morC om S j hD hS hF hδ0 hδ hβ p.1.down p.2.down
    src_mor p := Subtype.ext (gwIsoF_morG_src om S j hD hS hF hδ0 hδ hβ p.1.down p.2.down)
    tgt_mor p := Subtype.ext (gwIsoF_morG_tgt om S j hD hS hF hδ0 hδ hβ p.1.down p.2.down)
    mor_comp := by
      rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = h • y)
      subst e
      change gwIsoF_morC om S j hD hS hF hδ0 hδ hβ (g * h).down y.down =
        (CC).toGroupoidStr.comp (gwIsoF_morC om S j hD hS hF hδ0 hδ hβ g.down (ACT h.down y.down))
          (gwIsoF_morC om S j hD hS hF hδ0 hδ hβ h.down y.down)
      refine Subtype.ext ((gwIsoU_fullSub_comp (Ob := gwIsoF_Ob om S j hD hS hF hδ0 hδ hβ) _ _
        ((gwIsoF_morG_src om S j hD hS hF hδ0 hδ hβ _ _).trans
          (gwIsoF_morG_tgt om S j hD hS hF hδ0 hδ hβ _ _).symm)).trans ?_).symm
      exact (gwIsoF_morG_mul om S j hD hS hF hδ0 hδ hβ g.down h.down y.down).symm
    mor_unit x := Subtype.ext (gwIsoF_morG_one om S j hD hS hF hδ0 hδ hβ x.down) }

/-- **The uniformizer at the self-node over the full core** (Definition 3.9, Proposition
3.12): `O = {(a, v) : |a| < a₁, π_a v = v}` (an M-polyfold, the core of the sc-smooth splicing),
`G = ℤ/2` acting by `g ∗ (a, v) = (a, g v)` through sc-smooth maps, `Ψ(0, v) = η_v` on
`sphereNode`, `Ψ(a, v) = ⊕_a η_v` on the torus `S_a` for `a ≠ 0`; injective on objects, full and
faithful. -/
def gwIsoF_unif : (CC).Uniformizer where
  O := gwIsoF_O S j hD hF hδ0 hβ
  P := gwIsoF_poly S j hD hF hδ0 hβ
  G := GwIsoUG
  act := gwIsoF_mulAction S j hD hF hδ0 hβ
  smooth_smul := gwIsoF_smooth_smul S j hD hF hδ0 hβ
  functor := gwIsoF_functor om S j hD hS hF hδ0 hδ hβ
  injective_obj x x' h := ULift.ext _ _
    (gwIsoF_Psi_injective om S j hD hS hF hδ0 hδ hβ (congrArg Subtype.val h))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    obtain ⟨⟨α, α', f⟩, hm⟩ := φ
    obtain ⟨g, hx, hf⟩ := gwIsoF_full_aux om S j hD hS hF hδ0 hδ hβ x.down x'.down f
      (congrArg Subtype.val hs) (congrArg Subtype.val ht)
    exact ⟨(ULift.up g, x), rfl, ULift.ext _ _ hx, Subtype.ext hf⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ he => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨g', x'⟩ := p'
    change x = x' at hs
    subst hs
    exact Prod.ext (ULift.ext _ _ (gwIsoF_morG_inj om S j hD hS hF hδ0 hδ hβ
      (congrArg Subtype.val he))) rfl

theorem gwIsoF_unif_obj (x : (gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).O) :
    ((gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).obj x).1 = PF x.down := rfl

/-- **Over `a ≠ 0` the uniformizer is the glued map `⊕_a η_v` on the torus `S_a`.** -/
theorem gwIsoF_unif_obj_ne (x : (gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).O)
    (h : x.down.1.1 ≠ 0) :
    ((gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).obj x).1 =
      gwIsoG_obj om hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ x.down.2) x.down.1.2 :=
  gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ h

/-- The point `(0, 0)` of `O`. -/
def gwIsoF_zero : gwIsoF_O S j hD hF hδ0 hβ := ULift.up (gwIsoF_o0 S j hD hF hδ0 hβ)

/-- The constant map `nodalStableMap` as an object of `gwIsoF_cat`. -/
def gwIsoF_center : (CC).Obj := gwIsoF_objC om S j hD hS hF hδ0 hδ hβ (gwIsoF_o0 S j hD hF hδ0 hβ)

theorem gwIsoF_center_val :
    (gwIsoF_center om S j hD hS hF hδ0 hδ hβ).1 = nodalStableMap om (0 : E) 3 (δ 0) :=
  (gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := gwIsoF_o0 S j hD hF hδ0 hβ) rfl).trans
    (gwIsoU_obj_zero om hD hS hF hδ0 hδ)

/-- **`Ψ` is centred at the constant map** (Definition 19.1.2): `Ψ(0, 0) = nodalStableMap`, and
`(0, 0)` is invariant under `ℤ/2`. -/
theorem gwIsoF_unif_isCentredAt :
    (gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).IsCentredAt
      (gwIsoF_center om S j hD hS hF hδ0 hδ hβ) :=
  ⟨gwIsoF_zero S j hD hF hδ0 hβ, rfl, fun _ => ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (map_zero _)))⟩

theorem gwIsoF_unif_surjective (α : (CC).Obj) :
    ∃ x : (gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).O,
      (gwIsoF_unif om S j hD hS hF hδ0 hδ hβ).obj x = α := by
  obtain ⟨_, q, rfl⟩ := α
  exact ⟨ULift.up q, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ}` on `gwIsoF_cat` (2021 Definition 19.1.3). -/
def gwIsoF_UC : (CC).UniformizerConstruction where
  F _ := {gwIsoF_unif om S j hD hS hF hδ0 hδ hβ}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    exact gwIsoF_unif_surjective om S j hD hS hF hδ0 hδ hβ α

/-- **Memoir Proposition 3.10 on `gwIsoF_cat`**: every class meets the uniformizer. -/
theorem gwIsoF_UC_hasClassUniformizers :
    (gwIsoF_UC om S j hD hS hF hδ0 hδ hβ).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

end Unif

end GWMemoir
