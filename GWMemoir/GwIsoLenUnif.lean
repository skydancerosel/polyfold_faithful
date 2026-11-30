import GWMemoir.GwIsoLenInj
import GWMemoir.GwIsoFullUnif

/-!
# The uniformizer at the self-node over the core at the length of `Ψ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (p. 67),
Definition 3.11 and Proposition 3.12 (pp. 68–69), for the sphere with one nodal pair
`{e₂, -e₂}` (`sphereNode`), the constant map `u ≡ 0` into `Q = E`, and its isotropy group
`ℤ/2 = {1, R}`.

The construction of `GWMemoir.GwIsoFullUnif`, over the core of the sc-smooth splicing
`gwIsoLS_splicing`, whose anti-gluing has the length `φ(|a|) + 2` of the gluing of `Ψ`; so the
core is `ker ⊖_a` for the `⊕_a` that defines `Ψ`.  The lemmas of `GWMemoir.GwIsoFullUnif` that do
not involve the core (the domains `S_a`, morphisms with a common source) are used as they are.

* `gwIsoLG_Psi`: `Ψ(0, v) = η_v` on `sphereNode`, `Ψ(a, v) = ⊕_a η_v` on `S_a` for `a ≠ 0`.
* `gwIsoLF_cat`: the full subcategory of the stable maps `Ψ(a, v)`, `(a, v)` in the core.
* `gwIsoLF_morG_mul`, `gwIsoLF_morG_one`: the morphisms compose as in `ℤ/2 ⋉ O`.
* **`gwIsoLF_Psi_injective`**: `Ψ` is injective on objects (`gwIsoLI_eta_inj`).
* **`gwIsoLF_full_aux`**: every isomorphism `Ψ(a, v) → Ψ(a', v')` is `Ψ(g, (a, v))` for some
  `g`, with `(a', v') = (a, g v)`.
* **`gwIsoLF_unif`**: the uniformizer `Ψ : ℤ/2 ⋉ O → gwIsoLF_cat` (Definition 3.9, Proposition
  3.12), functorial, injective on objects, full and faithful; centred at the constant map
  (`gwIsoLF_unif_isCentredAt`).
* `gwIsoLF_UC`, `gwIsoLF_UC_hasClassUniformizers`: the uniformizer construction `F(α) = {Ψ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The objects over the core -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD

lemma gwIsoLG_core_lt {p : ℂ × SE 0} (hp : p ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core) :
    ‖p.1‖ < 1 / 2 :=
  gwIsoLS_core_lt S j hβ hF hD hδ0 hp

/-- **`Ψ` on the core at the length `φ(|a|) + 2`**: `Ψ(0, v) = η_v` on `sphereNode`
(`gwIsoU_obj`), and `Ψ(a, v) = ⊕_a η_v` on the torus `S_a` for `a ≠ 0` (`gwIsoG_obj`). -/
def gwIsoLG_Psi (p : ℂ × SE 0) (hp : p ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core) :
    StableMap om 1 3 (δ 0) :=
  if h : p.1 = 0 then gwIsoU_obj om hD hS hF hδ0 hδ p.2
  else gwIsoG_obj om hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ hp) p.2

lemma gwIsoLG_Psi_zero {p : ℂ × SE 0} (hp : p ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core)
    (h : p.1 = 0) :
    gwIsoLG_Psi om S j hD hS hF hδ0 hδ hβ p hp = gwIsoU_obj om hD hS hF hδ0 hδ p.2 := dif_pos h

lemma gwIsoLG_Psi_ne {p : ℂ × SE 0} (hp : p ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core)
    (h : p.1 ≠ 0) :
    gwIsoLG_Psi om S j hD hS hF hδ0 hδ hβ p hp =
      gwIsoG_obj om hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ hp) p.2 := dif_neg h

/-- The point `g ∗ (a, v) = (a, g v)` of the core. -/
lemma gwIsoLG_core_act (g : Multiplicative (ZMod 2)) {p : ℂ × SE 0}
    (hp : p ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core) :
    (p.1, gwIso_actG A S δ h0 hmono g 0 p.2) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core :=
  gwIsoLS_core_actG S j hβ hF hD hδ0 g hp

end Core

/-! ## 2. The morphisms over the core -/

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)

/-- **`Ψ(q)`** for a point `q = (a, v)` of the core: `η_v` on `sphereNode` for `a = 0`, and
`⊕_a η_v` on `S_a` for `a ≠ 0`. -/
def gwIsoLF_Psi (q : KK) : StableMap om 1 3 (δ 0) :=
  gwIsoLG_Psi om S j hD hS hF hδ0 hδ hβ q.1 q.2

local notation "PF" => gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ

/-- `g ∗ (a, v) = (a, g v)` on the core. -/
def gwIsoLF_act (g : Multiplicative (ZMod 2)) (q : KK) : KK :=
  ⟨(q.1.1, gwIso_actG A S δ h0 hmono g 0 q.1.2), gwIsoLG_core_act S j hD hF hδ0 hβ g q.2⟩

local notation "ACT" => gwIsoLF_act S j hD hF hδ0 hβ

lemma gwIsoLF_Psi_zero {q : KK} (h : q.1.1 = 0) :
    PF q = gwIsoU_obj om hD hS hF hδ0 hδ q.1.2 :=
  gwIsoLG_Psi_zero om S j hD hS hF hδ0 hδ hβ q.2 h

lemma gwIsoLF_Psi_ne {q : KK} (h : q.1.1 ≠ 0) :
    PF q = gwIsoG_obj om hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) q.1.2 :=
  gwIsoLG_Psi_ne om S j hD hS hF hδ0 hδ hβ q.2 h

/-- **The morphism `Ψ(g, q) : Ψ(q) → Ψ(g ∗ q)`**: `g` on `sphereNode` for `a = 0` and `g_a` on
`S_a` for `a ≠ 0`. -/
def gwIsoLF_morG (g : Multiplicative (ZMod 2)) (q : KK) : GWMor om 1 3 (δ 0) :=
  if h : q.1.1 = 0 then ⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2⟩
  else ⟨_, _, gwIsoG_iso om S hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2⟩

local notation "MG" => gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ

lemma gwIsoLF_morG_zero (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 = 0) :
    MG g q = ⟨_, _, gwIsoU_iso om S hD hS hF hδ0 hδ g q.1.2⟩ := dif_pos h

lemma gwIsoLF_morG_ne (g : Multiplicative (ZMod 2)) {q : KK} (h : q.1.1 ≠ 0) :
    MG g q = ⟨_, _, gwIsoG_iso om S hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) g q.1.2⟩ :=
  dif_neg h

lemma gwIsoLF_morG_src (g : Multiplicative (ZMod 2)) (q : KK) : (MG g q).1 = PF q := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ h]
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ h]

lemma gwIsoLF_morG_tgt (g : Multiplicative (ZMod 2)) (q : KK) : (MG g q).2.1 = PF (ACT g q) := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ACT g q) h]
    rfl
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g h,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ACT g q) h]
    rfl

/-- **`Ψ(g h, q) = Ψ(g, h ∗ q) ∘ Ψ(h, q)`.** -/
theorem gwIsoLF_morG_mul (g h : Multiplicative (ZMod 2)) (q : KK) :
    MG (g * h) q = GWMor.comp (MG g (ACT h q)) (MG h q) := by
  by_cases hz : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ (g * h) hz,
      gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g (q := ACT h q) hz,
      gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ h hz]
    refine Eq.trans ?_ (GWMor.comp_mk (gwIsoU_iso om S hD hS hF hδ0 hδ g
      (gwIso_actG A S δ h0 hmono h 0 q.1.2)) (gwIsoU_iso om S hD hS hF hδ0 hδ h q.1.2)).symm
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoU_obj om hD hS hF hδ0 hδ)
      (gwIso_actG_mul A S δ h0 hmono g h 0 q.1.2)) fun z => heq_of_eq ?_
    exact gwIsoF_dIsoU_mul g h z
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ (g * h) hz,
      gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g (q := ACT h q) hz,
      gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ h hz]
    refine Eq.trans ?_ (GWMor.comp_mk (gwIsoG_iso om S hD hS hβ hz
      (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) g (gwIso_actG A S δ h0 hmono h 0 q.1.2))
      (gwIsoG_iso om S hD hS hβ hz (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2) h q.1.2)).symm
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoG_obj om hD hS hβ hz
      (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2)) (gwIso_actG_mul A S δ h0 hmono g h 0 q.1.2))
      fun z => heq_of_eq ?_
    exact gwIsoG_dIso_mul hz _ g h z

/-- **`Ψ(1, q)` is the identity of `Ψ(q)`.** -/
theorem gwIsoLF_morG_one (q : KK) :
    MG 1 q = ⟨PF q, PF q, StableMap.Iso.refl (PF q)⟩ := by
  by_cases hz : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ 1 hz,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ hz]
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoU_obj om hD hS hF hδ0 hδ)
      (gwIso_actG_one A S δ h0 hmono 0 q.1.2)) fun z => heq_of_eq ?_
    exact gwIsoF_dIsoU_one z
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ 1 hz,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ hz]
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoG_obj om hD hS hβ hz
      (gwIsoLG_core_lt S j hD hF hδ0 hβ q.2)) (gwIso_actG_one A S δ h0 hmono 0 q.1.2))
      fun z => heq_of_eq ?_
    exact gwIsoG_dIso_one hz _ z

/-- Equal morphisms `Ψ(g, q) = Ψ(g', q)` have `g = g'`. -/
theorem gwIsoLF_morG_inj {g g' : Multiplicative (ZMod 2)} {q : KK} (h : MG g q = MG g' q) :
    g = g' := by
  by_cases hz : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g hz,
      gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g' hz] at h
    have e : (gwIsoU_dIso g).φ (pt 2) = (gwIsoU_dIso g').φ (pt 2) :=
      eq_of_heq (gwIsoF_sigma_heq h (pt 2))
    rw [gwIsoU_dIso_apply, gwIsoU_dIso_apply] at e
    exact gwIsoU_dom_pt2_inj e
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g hz,
      gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g' hz] at h
    exact gwIsoF_dIso_inj hz _ fun y => eq_of_heq (gwIsoF_sigma_heq h y)

/-- The isomorphisms between two objects `Ψ(q)`, `Ψ(q')` on the level of the domains are
finite in number. -/
lemma gwIsoLF_finite_dom (q q' : KK) : Finite ((PF q).dom.Iso (PF q').dom) := by
  by_cases h : q.1.1 = 0 <;> by_cases h' : q'.1.1 = 0
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ h,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ h']
    exact gwIsoU_finite_dIso
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ h,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ h']
    exact Finite.of_injective (β := Empty) (fun f => (gwIsoF_no_iso_ST (ha0 := h') f).elim)
      fun f => (gwIsoF_no_iso_ST (ha0 := h') f).elim
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ h,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ h']
    exact Finite.of_injective (β := Empty) (fun f => (gwIsoF_no_iso_TS (ha0 := h) f).elim)
      fun f => (gwIsoF_no_iso_TS (ha0 := h) f).elim
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ h,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ h']
    exact gwIsoF_finite_T _ _ _ _

/-- The objects: the stable maps `Ψ(q)`, `q` in the core. -/
def gwIsoLF_Ob : Set (StableMap om 1 3 (δ 0)) := range PF

lemma gwIsoLF_Ob_finite : ∀ α ∈ gwIsoLF_Ob om S j hD hS hF hδ0 hδ hβ,
    ∀ β ∈ gwIsoLF_Ob om S j hD hS hF hδ0 hδ hβ, Finite (StableMap.Iso α β) := by
  rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
  have := gwIsoLF_finite_dom om S j hD hS hF hδ0 hδ hβ q q'
  exact Finite.of_injective (β := (PF q).dom.Iso (PF q').dom)
    (fun f : StableMap.Iso (PF q) (PF q') => f.φ)
    fun f f' h => StableMap.Iso.ext fun y =>
      congrArg (fun φ : (PF q).dom.Iso (PF q').dom => φ.φ y) h

/-- **The full subcategory of the stable maps `Ψ(a, v)`**, `(a, v)` in the core. -/
abbrev gwIsoLF_cat : GroupoidalCategory.{1} :=
  gwSub (gwIsoLF_Ob om S j hD hS hF hδ0 hδ hβ) (gwIsoLF_Ob_finite om S j hD hS hF hδ0 hδ hβ)

/-- The object `Ψ(q)` of `gwIsoLF_cat`. -/
def gwIsoLF_objC (q : KK) : (gwIsoLF_cat om S j hD hS hF hδ0 hδ hβ).Obj := ⟨PF q, q, rfl⟩

/-- The morphism `Ψ(g, q)` of `gwIsoLF_cat`. -/
def gwIsoLF_morC (g : Multiplicative (ZMod 2)) (q : KK) :
    (gwIsoLF_cat om S j hD hS hF hδ0 hδ hβ).Mor :=
  ⟨MG g q, ⟨q, (gwIsoLF_morG_src om S j hD hS hF hδ0 hδ hβ g q).symm⟩,
    ⟨ACT g q, (gwIsoLF_morG_tgt om S j hD hS hF hδ0 hδ hβ g q).symm⟩⟩

include hS in
/-- **`Ψ` is injective on the core** (Proposition 3.12): `sphereNode` and `S_a` are not
isomorphic, `S_a` determines `a`, `η_v` determines `v`, and `⊕_a η_v` determines `v` on the
core over `a ≠ 0`. -/
theorem gwIsoLF_Psi_injective : Injective PF := by
  rintro ⟨⟨a, v⟩, hq⟩ ⟨⟨a', v'⟩, hq'⟩ h
  by_cases hz : a = 0 <;> by_cases hz' : a' = 0
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    exact Subtype.ext (Prod.ext (hz.trans hz'.symm) (gwIsoU_obj_injective om hD hS hF hδ0 hδ h))
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    exact (gwIsoF_no_iso_ST (ha0 := hz') (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some).elim
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    exact (gwIsoF_no_iso_TS (ha0 := hz) (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some).elim
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz,
      gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at h
    have ha : a = a' := gwIsoF_surf_eq hz (gwIsoLG_core_lt S j hD hF hδ0 hβ hq) hz'
      (gwIsoLG_core_lt S j hD hF hδ0 hβ hq') (gwIsoF_iso_of_eq (congrArg StableMap.dom h)).some
    subst ha
    have hu : gwIsoG_u β a (gwIsoU_eta hD v) = gwIsoG_u β a (gwIsoU_eta hD v') :=
      eq_of_heq (congr_arg_heq StableMap.u h)
    exact Subtype.ext (Prod.ext rfl (gwIsoLI_eta_inj S hβ hD hS hF hδ0 hz hq hq' hu))

include hS in
/-- **Every isomorphism `Ψ(q) → Ψ(q')` is `Ψ(g, q)` for some `g ∈ ℤ/2`, with `q' = g ∗ q`**
(Proposition 3.12, `Ψ` full). -/
theorem gwIsoLF_full_aux (q q' : KK) {α α' : StableMap om 1 3 (δ 0)} (f : StableMap.Iso α α')
    (hα : α = PF q) (hα' : α' = PF q') :
    ∃ g : Multiplicative (ZMod 2), ACT g q = q' ∧ MG g q = ⟨α, α', f⟩ := by
  obtain ⟨⟨a, v⟩, hq⟩ := q
  obtain ⟨⟨a', v'⟩, hq'⟩ := q'
  by_cases hz : a = 0 <;> by_cases hz' : a' = 0
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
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
    rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g (q := ⟨(a, v), hq⟩) hz]
    refine gwIsoF_sigma_eq _ _ (congrArg (gwIsoU_obj om hD hS hF hδ0 hδ) hx) fun z =>
      heq_of_eq ?_
    exact (gwIsoU_dIso_apply g z).trans (hg z).symm
  · rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    exact (gwIsoF_no_iso_ST (ha0 := hz') f.φ).elim
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    exact (gwIsoF_no_iso_TS (ha0 := hz) f.φ).elim
  · rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a, v), hq⟩) hz] at hα
    rw [gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := ⟨(a', v'), hq'⟩) hz'] at hα'
    subst hα hα'
    have ha : a = a' := gwIsoF_surf_eq hz (gwIsoLG_core_lt S j hD hF hδ0 hβ hq) hz'
      (gwIsoLG_core_lt S j hD hF hδ0 hβ hq') f.φ
    subst ha
    have hlt : ‖a‖ < 1 / 2 := gwIsoLG_core_lt S j hD hF hδ0 hβ hq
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
      refine gwIsoLI_eta_inj S hβ hD hS hF hδ0 hz (gwIsoLG_core_act S j hD hF hδ0 hβ g hq) hq'
        (funext fun y => ?_)
      exact (gwIsoG_obj_act S hD hβ hz hlt g v y).trans ((hcomm _).symm.trans
        (congrArg (gwIsoG_u β a (gwIsoU_eta hD v')) ((hg _).trans (gwIsoG_dIso_invol hz hlt g y))))
    refine ⟨g, Subtype.ext (Prod.ext rfl hx), ?_⟩
    rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g (q := ⟨(a, v), hq⟩) hz]
    exact gwIsoF_sigma_eq _ _ (congrArg (gwIsoG_obj om hD hS hβ hz hlt) hx) fun z =>
      heq_of_eq (hg z).symm

end Obj

/-! ## 3. The uniformizer -/

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "PF" => gwIsoLF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "ACT" => gwIsoLF_act S j hD hF hδ0 hβ
local notation "MG" => gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ
local notation "CC" => gwIsoLF_cat om S j hD hS hF hδ0 hδ hβ

/-- The core on `ULift`. -/
abbrev gwIsoLF_O : Type 1 := ULift.{1} KK

/-- The point `(0, 0)` of the core. -/
def gwIsoLF_o0 : KK :=
  ⟨(0, 0), by
    change ‖(0 : ℂ)‖ < gwIsoKP_a1 A hF ∧ gwIsoLS_proj S j hβ hF hD 0 0 = 0
    exact ⟨by rw [norm_zero]; exact gwIsoKP_a1_pos hF, map_zero _⟩⟩

/-- **The core as an M-polyfold**: the sc-smooth retract `gwIsoLS_isScRetract_core` of
`ℂ ⊕ H^{3,δ₀}_c` with its single chart. -/
abbrev gwIsoLF_poly : MPolyfold (gwIsoLF_O S j hD hF hδ0 hβ) :=
  saUPolyR (gwIsoLS_isScRetract_core S j hβ hF hD hδ0) (gwIsoLF_o0 S j hD hF hδ0 hβ)

/-- **The action of `ℤ/2` on the core**, `g ∗ (a, v) = (a, g v)` (Definition 3.11). -/
@[reducible] def gwIsoLF_mulAction : MulAction GwIsoUG (gwIsoLF_O S j hD hF hδ0 hβ) where
  smul g x := ULift.up (ACT g.down x.down)
  one_smul x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_one A S δ h0 hmono 0 x.down.1.2)))
  mul_smul g h x := ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (gwIso_actG_mul A S δ h0 hmono g.down h.down 0 x.down.1.2)))

/-- Every `g ∈ ℤ/2` acts by an sc-smooth map of the M-polyfold `O`. -/
theorem gwIsoLF_smooth_smul (g : GwIsoUG) :
    letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    (gwIsoLF_poly S j hD hF hδ0 hβ).IsScSmoothMap (gwIsoLF_poly S j hD hF hδ0 hβ)
      fun y => g • y :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    (gwIsoF_act_isScSmooth S hD g.down) (fun _ _ => trivial) fun _ _ => rfl

/-- **The functor `Ψ : ℤ/2 ⋉ O → gwIsoLF_cat`**, `Ψ(a, v)` and `Ψ(g, (a, v))`. -/
def gwIsoLF_functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation GwIsoUG (gwIsoLF_O S j hD hF hδ0 hβ) _
      (gwIsoLF_mulAction S j hD hF hδ0 hβ)) (CC).toGroupoidStr :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  { obj x := gwIsoLF_objC om S j hD hS hF hδ0 hδ hβ x.down
    mor p := gwIsoLF_morC om S j hD hS hF hδ0 hδ hβ p.1.down p.2.down
    src_mor p := Subtype.ext (gwIsoLF_morG_src om S j hD hS hF hδ0 hδ hβ p.1.down p.2.down)
    tgt_mor p := Subtype.ext (gwIsoLF_morG_tgt om S j hD hS hF hδ0 hδ hβ p.1.down p.2.down)
    mor_comp := by
      rintro ⟨g, x⟩ ⟨h, y⟩ (e : x = h • y)
      subst e
      change gwIsoLF_morC om S j hD hS hF hδ0 hδ hβ (g * h).down y.down =
        (CC).toGroupoidStr.comp (gwIsoLF_morC om S j hD hS hF hδ0 hδ hβ g.down (ACT h.down y.down))
          (gwIsoLF_morC om S j hD hS hF hδ0 hδ hβ h.down y.down)
      refine Subtype.ext ((gwIsoU_fullSub_comp (Ob := gwIsoLF_Ob om S j hD hS hF hδ0 hδ hβ) _ _
        ((gwIsoLF_morG_src om S j hD hS hF hδ0 hδ hβ _ _).trans
          (gwIsoLF_morG_tgt om S j hD hS hF hδ0 hδ hβ _ _).symm)).trans ?_).symm
      exact (gwIsoLF_morG_mul om S j hD hS hF hδ0 hδ hβ g.down h.down y.down).symm
    mor_unit x := Subtype.ext (gwIsoLF_morG_one om S j hD hS hF hδ0 hδ hβ x.down) }

/-- **The uniformizer at the self-node over the core at the length `φ(|a|) + 2`** (Def. 3.9, Prop.
3.12): `O = {(a, v) : |a| < a₁, π_a v = v}` (an M-polyfold, the core of the sc-smooth splicing),
`G = ℤ/2` acting by `g ∗ (a, v) = (a, g v)` through sc-smooth maps, `Ψ(0, v) = η_v` on
`sphereNode`, `Ψ(a, v) = ⊕_a η_v` on the torus `S_a` for `a ≠ 0`; injective on objects, full and
faithful. -/
def gwIsoLF_unif : (CC).Uniformizer where
  O := gwIsoLF_O S j hD hF hδ0 hβ
  P := gwIsoLF_poly S j hD hF hδ0 hβ
  G := GwIsoUG
  act := gwIsoLF_mulAction S j hD hF hδ0 hβ
  smooth_smul := gwIsoLF_smooth_smul S j hD hF hδ0 hβ
  functor := gwIsoLF_functor om S j hD hS hF hδ0 hδ hβ
  injective_obj x x' h := ULift.ext _ _
    (gwIsoLF_Psi_injective om S j hD hS hF hδ0 hδ hβ (congrArg Subtype.val h))
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    obtain ⟨⟨α, α', f⟩, hm⟩ := φ
    obtain ⟨g, hx, hf⟩ := gwIsoLF_full_aux om S j hD hS hF hδ0 hδ hβ x.down x'.down f
      (congrArg Subtype.val hs) (congrArg Subtype.val ht)
    exact ⟨(ULift.up g, x), rfl, ULift.ext _ _ hx, Subtype.ext hf⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ he => ?_
    obtain ⟨g, x⟩ := p
    obtain ⟨g', x'⟩ := p'
    change x = x' at hs
    subst hs
    exact Prod.ext (ULift.ext _ _ (gwIsoLF_morG_inj om S j hD hS hF hδ0 hδ hβ
      (congrArg Subtype.val he))) rfl

theorem gwIsoLF_unif_obj (x : (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).O) :
    ((gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).obj x).1 = PF x.down := rfl

/-- **Over `a ≠ 0` the uniformizer is the glued map `⊕_a η_v` on the torus `S_a`.** -/
theorem gwIsoLF_unif_obj_ne (x : (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).O)
    (h : x.down.1.1 ≠ 0) :
    ((gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).obj x).1 =
      gwIsoG_obj om hD hS hβ h (gwIsoLG_core_lt S j hD hF hδ0 hβ x.down.2) x.down.1.2 :=
  gwIsoLF_Psi_ne om S j hD hS hF hδ0 hδ hβ h

/-- The point `(0, 0)` of `O`. -/
def gwIsoLF_zero : gwIsoLF_O S j hD hF hδ0 hβ := ULift.up (gwIsoLF_o0 S j hD hF hδ0 hβ)

/-- The constant map `nodalStableMap` as an object of `gwIsoLF_cat`. -/
def gwIsoLF_center : (CC).Obj :=
  gwIsoLF_objC om S j hD hS hF hδ0 hδ hβ (gwIsoLF_o0 S j hD hF hδ0 hβ)

theorem gwIsoLF_center_val :
    (gwIsoLF_center om S j hD hS hF hδ0 hδ hβ).1 = nodalStableMap om (0 : E) 3 (δ 0) :=
  (gwIsoLF_Psi_zero om S j hD hS hF hδ0 hδ hβ (q := gwIsoLF_o0 S j hD hF hδ0 hβ) rfl).trans
    (gwIsoU_obj_zero om hD hS hF hδ0 hδ)

/-- **`Ψ` is centred at the constant map** (Definition 19.1.2): `Ψ(0, 0) = nodalStableMap`, and
`(0, 0)` is invariant under `ℤ/2`. -/
theorem gwIsoLF_unif_isCentredAt :
    (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).IsCentredAt
      (gwIsoLF_center om S j hD hS hF hδ0 hδ hβ) :=
  ⟨gwIsoLF_zero S j hD hF hδ0 hβ, rfl, fun _ => ULift.ext _ _ (Subtype.ext (Prod.ext rfl
    (map_zero _)))⟩

theorem gwIsoLF_unif_surjective (α : (CC).Obj) :
    ∃ x : (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).O,
      (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).obj x = α := by
  obtain ⟨_, q, rfl⟩ := α
  exact ⟨ULift.up q, rfl⟩

/-- **The uniformizer construction** `F(α) = {Ψ}` on `gwIsoLF_cat` (2021 Definition 19.1.3). -/
def gwIsoLF_UC : (CC).UniformizerConstruction where
  F _ := {gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    exact gwIsoLF_unif_surjective om S j hD hS hF hδ0 hδ hβ α

/-- **Memoir Proposition 3.10 on `gwIsoLF_cat`**: every class meets the uniformizer. -/
theorem gwIsoLF_UC_hasClassUniformizers :
    (gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

end Unif

end GWMemoir
