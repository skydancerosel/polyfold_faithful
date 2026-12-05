import GWMemoir.TorusBase
import GWMemoir.NodeDef212

/-!
# The smooth part of `Z_{0,4}(T^{2n})` in class `0`: the four-point family and its polyfold
structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 30) and
§3 (the polyfold structure on `Z`, pp. 62–91), Proposition 3.10, Theorems 3.13 and 3.22, for the
target `Q = T^{2n} = E / Λ` with the flat `ω₀` (`GWMemoir.TorusTarget`), genus `0`, four marked
points and area `0`, away from the nodal domains.  Read against the 2021 book, Definitions
19.1.2–19.1.3 and Theorem 19.2.2.

The domains are the normal forms `S(κ) = (S², j, (e₀, -e₂, e₂, χ⁻¹(κ)), ∅)` of `NodeDef212`
(in the coordinate `χ` the marked points are `1, ∞, 0, κ`), with `κ` in an open set
`Λ₀ ⊆ ℂ \ {0, 1}`.  The fourth marked point moves with `κ`; the maps are the `π ∘ ξ`,
`ξ ∈ E₀ = H^{3,δ₀}_c(S², E)` (`secSc` of `sphere3`: the section space does not see the marked
points), as for three marked points (`GWMemoir.TorusBase`).

## What is formalized

* `torus4Dom κ = S(κ)`, `torus4Dom_not_unstable` (four special points),
  `torus4Dom_iso_apply` / `torus4Dom_iso_eq`: an isomorphism `S(κ) → S(κ')` is the identity and
  `κ = κ'` (it fixes `e₀, -e₂, e₂`, `nodeSa_eq_id_of_fix`).
* **`torus4StableMap κ x`**: `π ∘ ξ_x` on `S(κ)` as a stable map of class `(3, d)` with four
  marked points.
* `torus4Cat`: the full subcategory of these maps; every morphism is a unit
  (`torus4Cat_mor_eq_unit`).
* **`torus4Unif`**: the uniformizer `Ψ : {1} ⋉ (Λ₀ × E₀ / Λ') → torus4Cat`,
  `(κ, [ξ]) ↦ (S(κ), π ∘ ξ)`, bijective on objects; `O` carries the product of the manifold `Λ₀`
  and the descended `E₀ / Λ'`.
* With no named proposition: Proposition 3.10, Theorem 3.13, `CSClosed`, `PointFinite`,
  Theorems 3.22 and 1.6 (second countability), and the faithfulness of the actions;
  **`memoir_polyfold_structure_torus4_smooth`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. The domains `S(κ)` -/

section Dom

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1)

/-- **The four-pointed sphere `S(κ)`** (`nodeDef212_sph`), `κ ∈ Λ₀`. -/
abbrev torus4Dom (κ : Λ₀) : NodalSurface 4 :=
  nodeDef212_sph κ.1 (hΛ κ.1 κ.2).1 (hΛ κ.1 κ.2).2

/-- The only component of `S(κ)` carries four special points: it is stable. -/
theorem torus4Dom_not_unstable (κ : Λ₀) (x : (torus4Dom Λ₀ hΛ κ).S) :
    ¬ (torus4Dom Λ₀ hΛ κ).IsUnstableComponent x := by
  have hC : connectedComponent x = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (X := S2) x
  have hsp : (torus4Dom Λ₀ hΛ κ).special ∩ connectedComponent x =
      (range (nodeDef212_pts κ.1) : Set S2) := by
    rw [hC, inter_univ]
    ext y
    exact ⟨fun h => h.elim id fun ⟨_, hp, _⟩ => absurd hp (Set.notMem_empty _), Or.inl⟩
  have h4 : ((torus4Dom Λ₀ hΛ κ).special ∩ connectedComponent x).ncard = 4 := by
    rw [hsp]
    exact (ncard_range_of_injective
      (nodeDef212_pts_injective (hΛ κ.1 κ.2).1 (hΛ κ.1 κ.2).2)).trans (by simp)
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · rw [h, ncard_empty] at h4; omega

variable {Λ₀ hΛ}

/-- **An isomorphism `S(κ) → S(κ')` is the identity of `S²`**: it fixes `e₀, -e₂, e₂`. -/
theorem torus4Dom_iso_apply {κ κ' : Λ₀}
    (f : (torus4Dom Λ₀ hΛ κ).Iso (torus4Dom Λ₀ hΛ κ')) (x : S2) : f.φ x = x :=
  nodeSa_eq_id_of_fix (ψ := f.φ) (f.marked 0) (f.marked 1) (f.marked 2) f.holo x

/-- **Isomorphic `S(κ) ≅ S(κ')` have `κ = κ'`** (`nodeDef212_sph_iso_eq`). -/
theorem torus4Dom_iso_eq {κ κ' : Λ₀} (f : (torus4Dom Λ₀ hΛ κ).Iso (torus4Dom Λ₀ hΛ κ')) :
    κ = κ' :=
  Subtype.ext (nodeDef212_sph_iso_eq f)

end Dom

/-! ### 2. The stable maps `π ∘ ξ` on `S(κ)` -/

section Stable

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1)
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- **The map `π ∘ ξ_x : S(κ) → T^{2n}` as a stable map of class `(3, d)` with four marked
points** (memoir Definition 1.4): no nodes, `H³_loc` (`torus_isHlocNear`), area `0`
(`torus_area_eq_zero`), and `S(κ)` has no unstable component. -/
def torus4StableMap (κ : Λ₀) (x : (secSc A δ h0 hmono) 0) (d : ℝ) :
    StableMap (torusOmega L J₀ hsq hskew) 4 3 d where
  dom := torus4Dom Λ₀ hΛ κ
  u := torusPi L ∘ torusEta x
  continuous := (torus_continuous_pi L).comp (torusEta_continuous x)
  nodal p hp := absurd hp (Set.notMem_empty p)
  regular y _ := torus_isHlocNear L (torus4Dom Λ₀ hΛ κ) S2_target (torusEta_sobInvHloc x y)
  matching _ _ h := absurd h (Set.notMem_empty _)
  area_nonneg y :=
    (torus_area_eq_zero L hsq hskew (torus4Dom Λ₀ hΛ κ) (torusEta_contMDiff x) y).symm.le
  stable y h := absurd h (torus4Dom_not_unstable Λ₀ hΛ κ y)

lemma torus4StableMap_dom (κ : Λ₀) (x : (secSc A δ h0 hmono) 0) (d : ℝ) :
    (torus4StableMap Λ₀ hΛ L hsq hskew κ x d).dom = torus4Dom Λ₀ hΛ κ := rfl

lemma torus4StableMap_u (κ : Λ₀) (x : (secSc A δ h0 hmono) 0) (d : ℝ) :
    (torus4StableMap Λ₀ hΛ L hsq hskew κ x d).u = torusPi L ∘ torusEta x := rfl

variable {Λ₀ hΛ L hsq hskew} {d : ℝ}

lemma torus4StableMap_eq_of_u {κ : Λ₀} {x x' : (secSc A δ h0 hmono) 0}
    (h : torusPi L ∘ torusEta x = torusPi L ∘ torusEta x') :
    torus4StableMap Λ₀ hΛ L hsq hskew κ x d = torus4StableMap Λ₀ hΛ L hsq hskew κ x' d := by
  unfold torus4StableMap
  congr 1

/-- An isomorphism of the maps `π ∘ ξ_x` on `S(κ)` and `π ∘ ξ_{x'}` on `S(κ')` gives `κ = κ'`
and `π ∘ ξ_x = π ∘ ξ_{x'}`. -/
lemma torus4StableMap_of_iso {κ κ' : Λ₀} {x x' : (secSc A δ h0 hmono) 0}
    (f : (torus4StableMap Λ₀ hΛ L hsq hskew κ x d).Iso
      (torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d)) :
    κ = κ' ∧ torusPi L ∘ torusEta x = torusPi L ∘ torusEta x' := by
  have hφ : (torus4Dom Λ₀ hΛ κ).Iso (torus4Dom Λ₀ hΛ κ') := f.φ
  refine ⟨torus4Dom_iso_eq hφ, funext fun z => ?_⟩
  have h := f.comm z
  rw [show f.φ.φ z = z from torus4Dom_iso_apply (hΛ := hΛ) (κ := κ) (κ' := κ') f.φ z] at h
  exact h.symm

/-- An isomorphism of two maps `π ∘ ξ` is the identity of `S²`. -/
lemma torus4StableMap_iso_apply {κ κ' : Λ₀} {x x' : (secSc A δ h0 hmono) 0}
    (f : (torus4StableMap Λ₀ hΛ L hsq hskew κ x d).Iso
      (torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d)) (z : S2) : f.φ.φ z = z :=
  torus4Dom_iso_apply (hΛ := hΛ) (κ := κ) (κ' := κ') f.φ z

/-- Two isomorphisms of maps `π ∘ ξ` are equal.  (The point `z` is passed through `S²` with
`id`, so that the domains of the two maps are only compared through `S²`.) -/
lemma torus4StableMap_iso_eq {κ κ' : Λ₀} {x x' : (secSc A δ h0 hmono) 0}
    (f g : (torus4StableMap Λ₀ hΛ L hsq hskew κ x d).Iso
      (torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d)) : f = g :=
  StableMap.Iso.ext fun z =>
    (torus4StableMap_iso_apply f (@id S2 z)).trans (torus4StableMap_iso_apply g (@id S2 z)).symm

end Stable

/-! ### 3. The category -/

section Cat

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1)
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (d : ℝ)

/-- The stable maps `π ∘ ξ` on the spheres `S(κ)`, `κ ∈ Λ₀`, `ξ ∈ E₀`. -/
def torus4Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 4 3 d) :=
  range fun p : Λ₀ × (secSc A δ h0 hmono) 0 => torus4StableMap Λ₀ hΛ L hsq hskew p.1 p.2 d

variable {Λ₀ hΛ L hsq hskew A δ h0 hmono d}

lemma torus4Ob_finite : ∀ α ∈ torus4Ob Λ₀ hΛ L hsq hskew A δ h0 hmono d,
    ∀ β ∈ torus4Ob Λ₀ hΛ L hsq hskew A δ h0 hmono d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
  have : Subsingleton ((torus4StableMap Λ₀ hΛ L hsq hskew p.1 p.2 d).Iso
      (torus4StableMap Λ₀ hΛ L hsq hskew p'.1 p'.2 d)) := ⟨torus4StableMap_iso_eq⟩
  exact Finite.of_subsingleton

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- **The full subcategory of the stable maps `π ∘ ξ : S(κ) → T^{2n}`**, `κ ∈ Λ₀` (class `0`,
the smooth part of `Z_{0,4}(T^{2n})` over `Λ₀`). -/
abbrev torus4Cat : GroupoidalCategory.{1} :=
  gwSub (torus4Ob Λ₀ hΛ L hsq hskew A δ h0 hmono d) torus4Ob_finite

/-- The object `π ∘ ξ_x` on `S(κ)`. -/
def torus4Obj (κ : Λ₀) (x : (secSc A δ h0 hmono) 0) :
    (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).Obj :=
  ⟨torus4StableMap Λ₀ hΛ L hsq hskew κ x d, (κ, x), rfl⟩

lemma torus4Obj_eq_iff (κ κ' : Λ₀) (x x' : (secSc A δ h0 hmono) 0) :
    torus4Obj (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew) (d := d) κ x =
      torus4Obj κ' x' ↔ κ = κ' ∧ -x + x' ∈ torusLat L A δ h0 hmono := by
  constructor
  · intro h
    have h1 : torus4StableMap Λ₀ hΛ L hsq hskew κ x d =
        torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d := congrArg Subtype.val h
    have f : (torus4StableMap Λ₀ hΛ L hsq hskew κ x d).Iso
        (torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d) := h1 ▸ StableMap.Iso.refl _
    obtain ⟨hκ, hu⟩ := torus4StableMap_of_iso f
    obtain ⟨l, hl, hx'⟩ := (torusU_eq_iff L x x').1 hu
    refine ⟨hκ, l, hl, ?_⟩
    rw [hx']
    change cstSc0 δ h0 hmono l = -x + (x + cstSc0 δ h0 hmono l)
    abel
  · rintro ⟨rfl, l, hl, hx⟩
    refine Subtype.ext (torus4StableMap_eq_of_u ((torusU_eq_iff L x x').2 ⟨l, hl, ?_⟩))
    change cstSc0 δ h0 hmono l = -x + x' at hx
    rw [hx]; abel

variable (Λ₀ L A δ h0 hmono) in
/-- **The base `Λ₀ × E₀ / Λ'`** of the four-point family. -/
abbrev Torus4O : Type 1 := Λ₀ × ULift.{1} (TorusX L A δ h0 hmono)

/-- `Ψ` on `Λ₀ × E₀ / Λ'`: `(κ, [ξ]) ↦ π ∘ ξ` on `S(κ)`. -/
def torus4ObjX (p : Torus4O Λ₀ L A δ h0 hmono) : (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).Obj :=
  Quotient.lift (s := QuotientAddGroup.leftRel (torusLat L A δ h0 hmono))
    (fun x => torus4Obj (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew) (d := d)
      p.1 x)
    (fun _ _ h => (torus4Obj_eq_iff _ _ _ _).2 ⟨rfl, QuotientAddGroup.leftRel_apply.1 h⟩)
    p.2.down

lemma torus4ObjX_mk (κ : Λ₀) (x : (secSc A δ h0 hmono) 0) :
    torus4ObjX (hΛ := hΛ) (hsq := hsq) (hskew := hskew) (d := d)
      ((κ, ULift.up (QuotientAddGroup.mk x : TorusX L A δ h0 hmono)) :
        Torus4O Λ₀ L A δ h0 hmono) = torus4Obj κ x := rfl

theorem torus4ObjX_injective :
    Injective (torus4ObjX (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq) (hskew := hskew)
      (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d)) := by
  rintro ⟨κ, ⟨z⟩⟩ ⟨κ', ⟨z'⟩⟩ h
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective z'
  obtain ⟨hκ, hl⟩ := (torus4Obj_eq_iff κ κ' x x').1 h
  exact Prod.ext hκ (ULift.ext _ _ (QuotientAddGroup.eq.2 hl))

theorem exists_torus4ObjX (a : (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).Obj) :
    ∃ p, torus4ObjX p = a := by
  obtain ⟨_, ⟨κ, x⟩, rfl⟩ := a
  exact ⟨(κ, ULift.up (QuotientAddGroup.mk x)), rfl⟩

/-- **Every morphism of `torus4Cat` is a unit**: an isomorphism of two maps `π ∘ ξ` is the
identity of `S²` between equal domains `S(κ)` (`torus4StableMap_of_iso`). -/
theorem torus4Cat_mor_eq_unit (φ : (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).Mor) :
    φ = (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).toGroupoidStr.unit
      ((torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨⟨κ, x⟩, hx⟩ := hα
  obtain ⟨⟨κ', x'⟩, hx'⟩ := hβ
  change torus4StableMap Λ₀ hΛ L hsq hskew κ x d = α at hx
  change torus4StableMap Λ₀ hΛ L hsq hskew κ' x' d = β at hx'
  subst hx
  have hb : β = torus4StableMap Λ₀ hΛ L hsq hskew κ x d := by
    subst hx'
    obtain ⟨hκ, hu⟩ := torus4StableMap_of_iso f
    subst hκ
    exact (torus4StableMap_eq_of_u hu).symm
  subst hb
  have hf : f = StableMap.Iso.refl _ := torus4StableMap_iso_eq _ _
  subst hf
  rfl

theorem torus4Cat_src_eq_tgt (φ : (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).Mor) :
    (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).toGroupoidStr.src φ =
      (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [torus4Cat_mor_eq_unit φ]
  exact ((torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).toGroupoidStr.tgt_unit _).symm

/-- Transitions are determined by their source. -/
theorem torus4_trans_eq_of_src
    {Ψ Ψ' : (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).Uniformizer}
    {a b : Ψ.Trans Ψ'} (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ', c.mor =
      (torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (torus4Cat_mor_eq_unit c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((torus4Cat_src_eq_tgt c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

end Cat

/-! ### 4. The uniformizer and the uniformizer construction -/

section Unif

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1)
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (d : ℝ)

/-- `Λ₀ ⊆ ℂ` as a finite-dimensional M-polyfold (`manifoldMPolyfold`). -/
abbrev torus4ΛPoly : MPolyfold Λ₀ := manifoldMPolyfold 𝓘(ℝ, ℂ) Λ₀ (Homeomorph.refl Λ₀)

instance torus4O_paracompact : ParacompactSpace (Torus4O Λ₀ L A δ h0 hmono) :=
  MPolyfold.paracompactSpace_prod (torus4ΛPoly Λ₀) (torusPoly L A δ h0 hmono)

/-- **The M-polyfold `Λ₀ × E₀ / Λ'`**: the product of the manifold `Λ₀` and the descended
`E₀ / Λ'` (`torusPoly`). -/
abbrev torus4Poly : MPolyfold (Torus4O Λ₀ L A δ h0 hmono) :=
  (torus4ΛPoly Λ₀).prod (torusPoly L A δ h0 hmono)

/-- The trivial action of `{1}` on `Λ₀ × E₀ / Λ'`. -/
@[instance_reducible] def torus4Act : MulAction PUnit.{2} (Torus4O Λ₀ L A δ h0 hmono) where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local notation "𝒞" => torus4Cat Λ₀ hΛ L hsq hskew A δ h0 hmono d

/-- The functor `{1} ⋉ (Λ₀ × E₀/Λ') → C`, `(κ, [ξ]) ↦ π ∘ ξ` on `S(κ)`, every morphism to a
unit. -/
def torus4Functor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (Torus4O Λ₀ L A δ h0 hmono) _ (torus4Act Λ₀ L A δ h0 hmono))
    (𝒞).toGroupoidStr :=
  letI := torus4Act Λ₀ L A δ h0 hmono
  { obj := fun z => torus4ObjX z
    mor := fun p => (𝒞).toGroupoidStr.unit (torus4ObjX p.2)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (𝒞).toGroupoidStr.unit (torus4ObjX y.2) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (torus4ObjX x.2)) ((𝒞).toGroupoidStr.unit (torus4ObjX y.2))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the four-point family** (memoir Definition 2.12 on the smooth part,
2021 Definition 19.1.2): `O = Λ₀ × E₀/Λ'`, `G = {1}`, `Ψ(κ, [ξ]) = (S(κ), π ∘ ξ)`; fully faithful
and injective on objects. -/
def torus4Unif : (𝒞).Uniformizer where
  O := Torus4O Λ₀ L A δ h0 hmono
  P := torus4Poly Λ₀ L A δ h0 hmono
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := torus4Act Λ₀ L A δ h0 hmono
  smooth_smul _ := (torus4Poly Λ₀ L A δ h0 hmono).isScSmoothMap_id
  functor := torus4Functor Λ₀ hΛ L hsq hskew A δ h0 hmono d
  injective_obj z z' h := torus4ObjX_injective h
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := torus4ObjX_injective
      (hs.symm.trans ((torus4Cat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (torus4ObjX z) = φ
    rw [torus4Cat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def torus4U : (𝒞).UniformizerConstruction where
  F _ := {torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨z, rfl⟩ := exists_torus4ObjX α
    exact ⟨z, rfl⟩

variable {Λ₀ hΛ L hsq hskew A δ h0 hmono d}

theorem torus4U_unif_eq (Ψ : (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d).Unif) :
    Ψ.1 = torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

variable (Λ₀ hΛ L hsq hskew A δ h0 hmono d) in
/-- **Memoir Proposition 3.10 on the four-point family**: every class meets a uniformizer. -/
theorem torus4U_hasClassUniformizers :
    (torus4U Λ₀ hΛ L hsq hskew A δ h0 hmono d).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem torus4Unif_surjective (a : (𝒞).Obj) :
    ∃ z : (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).O,
      (torus4Unif Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj z = a :=
  exists_torus4ObjX a

end Unif

end GWMemoir
