import GWMemoir.TorusMaps
import GWMemoir.ConstantBase
import GWMemoir.SaSepLevels
import GWMemoir.SaCoreShrink
import Polyfold.Chapter9.DescentPolyfold
import Polyfold.Chapter4.Recentre

/-!
# The base `Z_{0,3}(T^{2n})` of class `0`: category, uniformizer and polyfold structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3 (the polyfold structure
on `Z`, pp. 62–91), for the target `Q = T^{2n} = E / Λ` with the flat `ω₀` (`GWMemoir.TorusTarget`),
genus `0`, three marked points and area `0`.  Read against the 2021 book, Definitions 19.1.2–19.1.3
and Theorem 19.2.2, and the descent of M-polyfolds (Chapter 9).

As we read Definition 1.4, a stable map of area `0` with three marked points has the three-pointed
sphere as domain (an unstable sphere component would need positive area), so `M̄_{0,3}` is a
point and every isomorphism of domains is the identity (`sphere3_iso_apply`).  The maps
`S² → T^{2n}` of class `H³` are the `π ∘ ξ`, `ξ ∈ E₀ = H^{3,δ₀}_c(S², E)` (`secSc`, base point
absorbed in `ξ`), and `π ∘ ξ = π ∘ ξ'` iff `ξ' − ξ` is a constant lattice vector
(`torusU_eq_iff`).

## What is formalized

* `torusLat`: the lattice `Λ' = {ξ ≡ λ : λ ∈ Λ}` of `E₀`, uniformly separated and closed;
  `TorusX = E₀ / Λ'`, metrizable, and `torusPoly`: the M-polyfold structure descended from `E₀`
  along the quotient map (`MPolyfold.descend`; transitions are the translations by `Λ'`, which are
  sc-smooth since the constants are smooth points, `cstSc0_mem_smooth`).
* `torusCat`: the full subcategory of the stable maps `π ∘ ξ`; every morphism is a unit
  (`torusCat_mor_eq_unit`).
* **`torusUnif`**: the uniformizer `Ψ : {1} ⋉ (E₀ / Λ') → torusCat`, `[ξ] ↦ π ∘ ξ`, bijective on
  objects (Definition 19.1.2); `torusU`: `F(α) = {Ψ}`.
* With no named proposition: **Proposition 3.10** (`torusU_hasClassUniformizers`), **Theorem
  3.13** (`torusU_theorem_3_13`), `CSClosed`, `PointFinite`, **Theorem 3.22** and **Theorem 1.6**
  (second countability) for every transition data, and the faithfulness of the actions;
  **`memoir_polyfold_structure_torus`**.

## Readings

* As for the constant maps (`GWMemoir.ConstantBase`), the objects of the category are the maps
  with the domain `sphere3` itself; isomorphic copies with other domains are not objects.
* The base is infinite-dimensional: `E₀ / Λ'` is locally `H^{3,δ₀}_c(S², E)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. The lattice of constant sections -/

section Lattice

variable (L : TorusLattice E)
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

variable (A δ h0 hmono) in
/-- **The constant sections are smooth points** of `H^{3,δ₀}_c` (they lie in every level). -/
lemma cstSc0_mem_smooth (c : E) :
    cstSc0 (A := A) δ h0 hmono c ∈ (secSc A δ h0 hmono).smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun m => ⟨⟨constBlocksL A δ h0 hmono m c, ?_⟩, ?_⟩
  · rw [ScBanach.mem_levelSub, toBase_constBlocksL]
    exact constBlocks_mem_sectionSpace δ h0 hmono c
  · apply Subtype.ext
    exact (ScBanach.ofSubspace_toBase_coe _ m _).trans (toBase_constBlocksL A δ h0 hmono m c)

variable (A δ h0 hmono) in
lemma cstSc0_injective : Injective (cstSc0 (A := A) δ h0 hmono) := by
  intro c c' h
  have := congrArg torusEta h
  rw [torusEta_cst, torusEta_cst] at this
  exact congrFun this (pt 0)

variable (A δ h0 hmono) in
/-- `‖c‖ ≤ K ‖ξ_c‖` for the constant sections. -/
lemma exists_cstSc0_bound : ∃ K > 0, ∀ c : E, ‖c‖ ≤ K * ‖cstSc0 (A := A) δ h0 hmono c‖ := by
  set f := cstSc0 (A := A) δ h0 hmono
  let e := (LinearEquiv.ofInjective f (cstSc0_injective A δ h0 hmono)).toContinuousLinearEquiv
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, by positivity, fun c => ?_⟩
  have h1 : c = e.symm (e c) := (e.symm_apply_apply c).symm
  have h2 : ‖e c‖ = ‖f c‖ := rfl
  calc ‖c‖ = ‖e.symm.toContinuousLinearMap (e c)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e c‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖f c‖ := by
        rw [h2]; gcongr; linarith

variable (A δ h0 hmono) in
/-- **The lattice `Λ' = {ξ ≡ λ : λ ∈ Λ}` of constant sections.** -/
def torusLat : AddSubgroup ((secSc A δ h0 hmono) 0) :=
  L.Λ.map (cstSc0 (A := A) δ h0 hmono).toAddMonoidHom

variable (A δ h0 hmono) in
/-- `Λ'` is uniformly separated. -/
lemma torusLat_sep : ∃ r > 0, ∀ v : (secSc A δ h0 hmono) 0, v ∈ torusLat L A δ h0 hmono →
    v ≠ 0 → r ≤ ‖v‖ := by
  obtain ⟨K, hK, hb⟩ := exists_cstSc0_bound A δ h0 hmono
  refine ⟨K⁻¹, inv_pos.2 hK, ?_⟩
  rintro _ ⟨l, hl, rfl⟩ hne
  have hl0 : l ≠ 0 := fun h => hne (by rw [h]; exact map_zero _)
  have h1 := L.sep l hl hl0
  have h2 := hb l
  change K⁻¹ ≤ ‖cstSc0 (A := A) δ h0 hmono l‖
  rw [inv_le_iff_one_le_mul₀ hK]
  linarith

instance torusLat_isClosed : IsClosed (torusLat L A δ h0 hmono : Set ((secSc A δ h0 hmono) 0)) := by
  obtain ⟨r, hr, hsep⟩ := torusLat_sep L A δ h0 hmono
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos hr)
  by_contra hxn
  have hne : x ≠ v := fun h => hxn (h ▸ hv)
  have hd : 0 < dist x v := dist_pos.2 hne
  obtain ⟨w, hw, hxw⟩ := Metric.mem_closure_iff.1 hx (dist x v) hd
  have hvw : v - w ∈ torusLat L A δ h0 hmono := sub_mem hv hw
  have hlt : ‖v - w‖ < r := by
    rw [← dist_eq_norm]
    calc dist v w ≤ dist v x + dist x w := dist_triangle _ _ _
      _ < r / 2 + r / 2 := by rw [dist_comm]; exact add_lt_add hxv (lt_of_lt_of_le hxw hxv.le)
      _ = r := add_halves r
  have hvw0 : v - w = 0 := by
    by_contra h
    exact absurd (hsep _ hvw h) (not_le.2 hlt)
  rw [sub_eq_zero] at hvw0
  rw [hvw0] at hxw
  exact lt_irrefl _ hxw

end Lattice

/-! ### 2. The quotient `E₀ / Λ'` and its M-polyfold structure -/

section Quot

variable (L : TorusLattice E)
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The quotient `E₀ / Λ'`** of `H^{3,δ₀}_c(S², E)` by the constant lattice sections. -/
abbrev TorusX : Type := (secSc A δ h0 hmono) 0 ⧸ torusLat L A δ h0 hmono

/-- The points of `E₀` as `ULift` of `univ`, the M-polyfold of the retract `E₀`. -/
abbrev TorusE : Type 1 := ULift.{1} (univ : Set ((secSc A δ h0 hmono) 0))

/-- `E₀` as an M-polyfold (`saUPolyR` of the retract `univ`). -/
abbrev torusEPoly : MPolyfold (TorusE A δ h0 hmono) :=
  saUPolyR (isScRetract_univ (secSc A δ h0 hmono)) ⟨0, trivial⟩

/-- The quotient map `E₀ → E₀ / Λ'` on `ULift`. -/
def torusP (a : TorusE A δ h0 hmono) : ULift.{1} (TorusX L A δ h0 hmono) :=
  ULift.up (QuotientAddGroup.mk a.down.1)

lemma torusP_eq_iff (a b : TorusE A δ h0 hmono) :
    torusP L A δ h0 hmono a = torusP L A δ h0 hmono b ↔
      -a.down.1 + b.down.1 ∈ torusLat L A δ h0 hmono := by
  unfold torusP
  rw [ULift.up_inj]
  exact QuotientAddGroup.eq

/-- **The quotient map is a descent map** (2021 Chapter 9): continuous, open, surjective, injective
on balls of radius `r/2` (`torusLat_sep`), and the translations by `Λ'` are sc-smooth. -/
theorem torusP_isDescentMap :
    (torusEPoly A δ h0 hmono).IsDescentMap (torusP L A δ h0 hmono) := by
  obtain ⟨r, hr, hsep⟩ := torusLat_sep L A δ h0 hmono
  have hval : Continuous fun a : TorusE A δ h0 hmono => a.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  refine ⟨continuous_uliftUp.comp (continuous_quot_mk.comp hval), ?_, ?_, fun a => ?_,
    fun a b hab => ?_⟩
  · have h1 : IsOpenMap fun a : TorusE A δ h0 hmono => a.down :=
      Homeomorph.ulift.isOpenMap
    have h2 : IsOpenMap fun x : (univ : Set ((secSc A δ h0 hmono) 0)) => x.1 :=
      isOpen_univ.isOpenMap_subtype_val
    have h3 : IsOpenMap (QuotientAddGroup.mk (s := torusLat L A δ h0 hmono)) :=
      QuotientAddGroup.isOpenMap_coe
    have h4 : IsOpenMap
        (ULift.up.{1} : TorusX L A δ h0 hmono → ULift.{1} (TorusX L A δ h0 hmono)) :=
      Homeomorph.ulift.symm.isOpenMap
    exact h4.comp (h3.comp (h2.comp h1))
  · rintro ⟨z⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨ULift.up ⟨x, trivial⟩, rfl⟩
  · refine ⟨{b | dist b.down.1 a.down.1 < r / 2}, isOpen_lt (continuous_dist.comp
      (hval.prodMk continuous_const)) continuous_const, by simp [hr], fun b hb b' hb' h => ?_⟩
    have hm := (torusP_eq_iff L A δ h0 hmono b b').1 h
    have hlt : ‖-b.down.1 + b'.down.1‖ < r := by
      rw [neg_add_eq_sub, ← dist_eq_norm]
      have h1 : dist b'.down.1 a.down.1 < r / 2 := hb'
      have h2 : dist b.down.1 a.down.1 < r / 2 := hb
      calc dist b'.down.1 b.down.1 ≤ dist b'.down.1 a.down.1 + dist a.down.1 b.down.1 :=
            dist_triangle _ _ _
        _ < r / 2 + r / 2 := by rw [dist_comm a.down.1]; exact add_lt_add h1 h2
        _ = r := add_halves r
    have h0' : -b.down.1 + b'.down.1 = 0 := by
      by_contra hne
      exact absurd (hsep _ hm hne) (not_le.2 hlt)
    have : b.down.1 = b'.down.1 := by
      rw [neg_add_eq_sub, sub_eq_zero] at h0'; exact h0'.symm
    exact ULift.ext _ _ (Subtype.ext this)
  · have hm := (torusP_eq_iff L A δ h0 hmono a b).1 hab
    set c := -a.down.1 + b.down.1 with hcdef
    have hcs : c ∈ (secSc A δ h0 hmono).smooth := by
      obtain ⟨l, -, hl⟩ := hm
      rw [← hl]
      exact cstSc0_mem_smooth A δ h0 hmono l
    refine ⟨univ, fun y => ULift.up ⟨y.down.1 + c, trivial⟩, isOpen_univ, trivial, ?_, ?_,
      fun y _ => ?_⟩
    · exact saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
        (isScSmooth_add_const hcs (isScDomain_univ _)) (fun _ _ => trivial) fun _ _ => rfl
    · refine ULift.ext _ _ (Subtype.ext ?_)
      change a.down.1 + (-a.down.1 + b.down.1) = b.down.1
      abel
    · refine (torusP_eq_iff L A δ h0 hmono _ _).2 ?_
      change -(y.down.1 + c) + y.down.1 ∈ _
      have : -(y.down.1 + c) + y.down.1 = -c := by abel
      rw [this]
      exact neg_mem hm

/-- **The M-polyfold `E₀ / Λ'`**, descended from `E₀` (2021 Chapter 9, `MPolyfold.descend`). -/
abbrev torusPoly : MPolyfold (ULift.{1} (TorusX L A δ h0 hmono)) :=
  MPolyfold.descend (torusP_isDescentMap L A δ h0 hmono)

end Quot

/-! ### 3. The category -/

section Cat

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (d : ℝ)

/-- The stable maps `π ∘ ξ`, `ξ ∈ E₀`. -/
def torusOb : Set (StableMap (torusOmega L J₀ hsq hskew) 3 3 d) :=
  range fun x : (secSc A δ h0 hmono) 0 => torusStableMap L hsq hskew x d

variable {L hsq hskew A δ h0 hmono d}

lemma torusStableMap_eq_of_u {x x' : (secSc A δ h0 hmono) 0}
    (h : torusPi L ∘ torusEta x = torusPi L ∘ torusEta x') :
    torusStableMap L hsq hskew x d = torusStableMap L hsq hskew x' d := by
  unfold torusStableMap
  congr 1

lemma torusStableMap_u_of_iso {x x' : (secSc A δ h0 hmono) 0}
    (f : (torusStableMap L hsq hskew x d).Iso (torusStableMap L hsq hskew x' d)) :
    torusPi L ∘ torusEta x = torusPi L ∘ torusEta x' := by
  funext z
  have h := f.comm z
  rw [show f.φ.φ z = z from sphere3_iso_apply f.φ z] at h
  exact h.symm

lemma torusOb_finite : ∀ α ∈ torusOb L hsq hskew A δ h0 hmono d,
    ∀ β ∈ torusOb L hsq hskew A δ h0 hmono d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
  have : Subsingleton ((torusStableMap L hsq hskew x d).Iso (torusStableMap L hsq hskew x' d)) :=
    ⟨fun f g => StableMap.Iso.ext fun z =>
      (sphere3_iso_apply f.φ z).trans (sphere3_iso_apply g.φ z).symm⟩
  exact Finite.of_subsingleton

variable (L hsq hskew A δ h0 hmono d) in
/-- **The full subcategory of the stable maps `π ∘ ξ : S² → T^{2n}`** with three marked points
(class `0`, `Z_{0,3}(T^{2n})`). -/
abbrev torusCat : GroupoidalCategory.{1} :=
  gwSub (torusOb L hsq hskew A δ h0 hmono d) torusOb_finite

/-- The object `π ∘ ξ_x`. -/
def torusObj (x : (secSc A δ h0 hmono) 0) : (torusCat L hsq hskew A δ h0 hmono d).Obj :=
  ⟨torusStableMap L hsq hskew x d, x, rfl⟩

lemma torusObj_eq_iff (x x' : (secSc A δ h0 hmono) 0) :
    torusObj (L := L) (hsq := hsq) (hskew := hskew) (d := d) x = torusObj x' ↔
      -x + x' ∈ torusLat L A δ h0 hmono := by
  constructor
  · intro h
    have h1 : torusStableMap L hsq hskew x d = torusStableMap L hsq hskew x' d :=
      congrArg Subtype.val h
    have f : (torusStableMap L hsq hskew x d).Iso (torusStableMap L hsq hskew x' d) :=
      h1 ▸ StableMap.Iso.refl _
    obtain ⟨l, hl, hx'⟩ := (torusU_eq_iff L x x').1 (torusStableMap_u_of_iso f)
    refine ⟨l, hl, ?_⟩
    rw [hx']
    change cstSc0 δ h0 hmono l = -x + (x + cstSc0 δ h0 hmono l)
    abel
  · rintro ⟨l, hl, hx⟩
    refine Subtype.ext (torusStableMap_eq_of_u ((torusU_eq_iff L x x').2 ⟨l, hl, ?_⟩))
    change cstSc0 δ h0 hmono l = -x + x' at hx
    rw [hx]; abel

/-- `Ψ` on `E₀ / Λ'`: `[ξ] ↦ π ∘ ξ`. -/
def torusObjX (z : TorusX L A δ h0 hmono) : (torusCat L hsq hskew A δ h0 hmono d).Obj :=
  Quotient.lift (s := QuotientAddGroup.leftRel (torusLat L A δ h0 hmono))
    (fun x => torusObj (L := L) (hsq := hsq) (hskew := hskew) (d := d) x)
    (fun _ _ h => (torusObj_eq_iff _ _).2 (QuotientAddGroup.leftRel_apply.1 h)) z

lemma torusObjX_mk (x : (secSc A δ h0 hmono) 0) :
    torusObjX (hsq := hsq) (hskew := hskew) (d := d) (QuotientAddGroup.mk x :
      TorusX L A δ h0 hmono) = torusObj x := rfl

theorem torusObjX_injective :
    Injective (torusObjX (L := L) (hsq := hsq) (hskew := hskew) (A := A) (δ := δ) (h0 := h0)
      (hmono := hmono) (d := d)) := by
  intro z z' h
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective z'
  exact QuotientAddGroup.eq.2 ((torusObj_eq_iff x x').1 h)

theorem exists_torusObjX (a : (torusCat L hsq hskew A δ h0 hmono d).Obj) :
    ∃ z, torusObjX z = a := by
  obtain ⟨_, x, rfl⟩ := a
  exact ⟨QuotientAddGroup.mk x, rfl⟩

/-- **Every morphism of `torusCat` is a unit**: an isomorphism `π ∘ ξ → π ∘ ξ'` is the identity of
`sphere3` (`sphere3_iso_apply`), so `π ∘ ξ = π ∘ ξ'`. -/
theorem torusCat_mor_eq_unit (φ : (torusCat L hsq hskew A δ h0 hmono d).Mor) :
    φ = (torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.unit
      ((torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨x', hx'⟩ := hβ
  change torusStableMap L hsq hskew x d = α at hx
  change torusStableMap L hsq hskew x' d = β at hx'
  subst hx
  have hb : β = torusStableMap L hsq hskew x d := by
    subst hx'
    exact (torusStableMap_eq_of_u (torusStableMap_u_of_iso f)).symm
  subst hb
  have hf : f = StableMap.Iso.refl _ := StableMap.Iso.ext fun z => sphere3_iso_apply f.φ z
  subst hf
  rfl

theorem torusCat_src_eq_tgt (φ : (torusCat L hsq hskew A δ h0 hmono d).Mor) :
    (torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.src φ =
      (torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [torusCat_mor_eq_unit φ]
  exact ((torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.tgt_unit _).symm

/-- Transitions are determined by their source. -/
theorem torus_trans_eq_of_src {Ψ Ψ' : (torusCat L hsq hskew A δ h0 hmono d).Uniformizer}
    {a b : Ψ.Trans Ψ'} (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ', c.mor =
      (torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (torusCat_mor_eq_unit c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((torusCat_src_eq_tgt c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

end Cat

/-! ### 4. The uniformizer and the uniformizer construction -/

section Unif

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (d : ℝ)

local notation "𝒞" => torusCat L hsq hskew A δ h0 hmono d

/-- The functor `{1} ⋉ (E₀/Λ') → C`, `[ξ] ↦ π ∘ ξ`, every morphism to a unit. -/
def torusFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} (TorusX L A δ h0 hmono)) _ trivAct)
    (𝒞).toGroupoidStr :=
  letI := trivAct (Q := TorusX L A δ h0 hmono)
  { obj := fun z => torusObjX z.down
    mor := fun p => (𝒞).toGroupoidStr.unit (torusObjX p.2.down)
    src_mor := fun _ => (𝒞).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (𝒞).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (𝒞).toGroupoidStr.unit (torusObjX y.2.down) =
        (𝒞).toGroupoidStr.comp ((𝒞).toGroupoidStr.unit
          (torusObjX x.2.down)) ((𝒞).toGroupoidStr.unit (torusObjX y.2.down))
      rw [h']
      exact ((𝒞).toGroupoidStr.unit_comp_of_eq ((𝒞).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the maps `π ∘ ξ`** (2021 Definition 19.1.2): `O = E₀/Λ'` with the
descended M-polyfold structure, `G = {1}`, `Ψ([ξ]) = π ∘ ξ`; fully faithful and injective on
objects (`torusU_eq_iff`). -/
def torusUnif : (𝒞).Uniformizer where
  O := ULift.{1} (TorusX L A δ h0 hmono)
  P := torusPoly L A δ h0 hmono
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (torusPoly L A δ h0 hmono).isScSmoothMap_id
  functor := torusFunctor L hsq hskew A δ h0 hmono d
  injective_obj z z' h := ULift.ext _ _ (torusObjX_injective h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := ULift.ext _ _ (torusObjX_injective
      (hs.symm.trans ((torusCat_src_eq_tgt φ).trans ht)))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (𝒞).toGroupoidStr.unit (torusObjX z.down) = φ
    rw [torusCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def torusU : (𝒞).UniformizerConstruction where
  F _ := {torusUnif L hsq hskew A δ h0 hmono d}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨z, rfl⟩ := exists_torusObjX α
    exact ⟨ULift.up z, rfl⟩

variable {L hsq hskew A δ h0 hmono d}

theorem torusU_unif_eq (Ψ : (torusU L hsq hskew A δ h0 hmono d).Unif) :
    Ψ.1 = torusUnif L hsq hskew A δ h0 hmono d :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

variable (L hsq hskew A δ h0 hmono d) in
/-- **Memoir Proposition 3.10 on the maps `π ∘ ξ`**: every class meets a uniformizer. -/
theorem torusU_hasClassUniformizers : (torusU L hsq hskew A δ h0 hmono d).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem torusUnif_surjective (a : (𝒞).Obj) :
    ∃ z : (torusUnif L hsq hskew A δ h0 hmono d).O,
      (torusUnif L hsq hskew A δ h0 hmono d).obj z = a := by
  obtain ⟨z, rfl⟩ := exists_torusObjX a
  exact ⟨ULift.up z, rfl⟩

end Unif

/-! ### 5. Core-smoothness, Theorem 3.13 and point-finiteness -/

section Core

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {d : ℝ}

local notation "𝒞" => torusCat L hsq hskew A δ h0 hmono d
local notation "𝒰" => torusU L hsq hskew A δ h0 hmono d

theorem torus_domEq {α : StableMap (torusOmega L J₀ hsq hskew) 3 3 d}
    (h : α ∈ torusOb L hsq hskew A δ h0 hmono d) : α.dom.S = S2 := by
  obtain ⟨x, rfl⟩ := h
  rfl

/-- The domain isomorphism of a morphism, read on the core `S²` (memoir pp. 27–28). -/
def torusCoreMap (φ : (𝒞).Mor) (z : S2) : S2 :=
  cast (torus_domEq φ.2.2) (φ.1.2.2.φ.φ (cast (torus_domEq (α := φ.1.1) φ.2.1).symm z))

theorem torusCoreMap_eq (φ : (𝒞).Mor) (z : S2) : torusCoreMap φ z = z := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨x', hx'⟩ := hβ
  change torusStableMap L hsq hskew x d = α at hx
  change torusStableMap L hsq hskew x' d = β at hx'
  subst hx hx'
  exact sphere3_iso_apply f.φ z

variable (L hsq hskew A δ h0 hmono d) in
/-- **Core-smoothness** (memoir pp. 27–28, no nodes, the core is all of `S²`): the family
`(z, w) ↦ φ_z(w)` of domain isomorphisms is sc-smooth on `V × S²`. -/
def torusCS : CSPred 𝒰 := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P s2Poly
  (Ψ.1.P.prod s2Poly).IsScSmoothOn s2Poly (fun x => torusCoreMap (Φ x.1).mor x.2) (V ×ˢ univ)

theorem torusCS_iff {Ψ Ψ' : (𝒰).Unif} {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1} {V : Set Ψ.1.O} :
    torusCS L hsq hskew A δ h0 hmono d Ψ Ψ' Φ V ↔ IsOpen V := by
  let _ := MPolyfold.paracompactSpace_prod Ψ.1.P s2Poly
  constructor
  · intro h
    have ho : IsOpen (V ×ˢ (univ : Set S2)) := h.isOpen
    have hc : Continuous fun z : Ψ.1.O => (z, (pt 0 : S2)) := continuous_id.prodMk continuous_const
    have := ho.preimage hc
    rwa [show (fun z : Ψ.1.O => (z, (pt 0 : S2))) ⁻¹' (V ×ˢ univ) = V by ext z; simp] at this
  · intro hV
    have he : (fun x : Ψ.1.O × S2 => torusCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => torusCoreMap_eq _ _
    change (Ψ.1.P.prod s2Poly).IsScSmoothOn s2Poly (fun x => torusCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P s2Poly).mono (hV.prod isOpen_univ) (subset_univ _)

/-- **`CSClosed`**: core-smoothness is closed under the operations on germs. -/
theorem torusU_csClosed : CSClosed 𝒰 (torusCS L hsq hskew A δ h0 hmono d) where
  hat _ _ := torusCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := torusCS_iff.2 (torusCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := torusCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := torusCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **Memoir Theorem 3.13 on the maps `π ∘ ξ`** (p. 70): every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem torusU_theorem_3_13 : Theorem_3_13 𝒰 (torusCS L hsq hskew A δ h0 hmono d) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((torusU_unif_eq Ψ').trans (torusU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun z => Ψ'.1.hat (1, z), ?_⟩, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ?_⟩
  · have hh : Ψ'.1.hat (1, h.src) = h := torus_trans_eq_of_src rfl
    have := hatGerm torusU_csClosed Ψ' 1 h.src
    rw [hh] at this
    exact this
  · exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun z hz =>
      torus_trans_eq_of_src ((g₁.2.2.2.1 z hz.1).trans (g₂.2.2.2.1 z hz.2).symm)⟩

/-- **The family `F(α) = {Ψ}` is point-finite.** -/
theorem torusU_pointFinite : PointFinite 𝒰 := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((torusU_unif_eq Ψ').trans (torusU_unif_eq Ψ).symm))

end Core

/-! ### 6. Theorems 3.22 and 1.6, and the polyfold structure on `Z` -/

section Structure

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ} {d : ℝ}


variable (T : (torusU L hsq hskew A δ h0 hmono d).TransitionData)

/-- The natural topology of `Z` (2021 Definition 19.2.1) for the transition data `T`. -/
abbrev torusTop : TopologicalSpace (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace :=
  (basicOf (torusU L hsq hskew A δ h0 hmono d) T).natTop
    (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d)

theorem continuous_torusπ :
    Continuous[_, torusTop T] fun z : (torusUnif L hsq hskew A δ h0 hmono d).O =>
      (torusCat L hsq hskew A δ h0 hmono d).π ((torusUnif L hsq hskew A δ h0 hmono d).obj z) :=
  (basicOf (torusU L hsq hskew A δ h0 hmono d) T).continuous_π_obj
    (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d)
    (α := torusObj 0) (mem_singleton _)

theorem surjective_torusπ : Surjective fun z : (torusUnif L hsq hskew A δ h0 hmono d).O =>
    (torusCat L hsq hskew A δ h0 hmono d).π ((torusUnif L hsq hskew A δ h0 hmono d).obj z) := by
  intro w
  obtain ⟨a, rfl⟩ := (torusCat L hsq hskew A δ h0 hmono d).toGroupoidStr.surjective_π w
  obtain ⟨z, hz⟩ := torusUnif_surjective a
  exact ⟨z, congrArg (torusCat L hsq hskew A δ h0 hmono d).π hz⟩

/-- `Z` is metrizable: `|Ψ|` is onto (2021 Theorem 19.2.2 (3)). -/
theorem torusU_metrizable : @TopologicalSpace.MetrizableSpace _ (torusTop T) :=
  (basicOf (torusU L hsq hskew A δ h0 hmono d) T).metrizableSpace_natTop_of_surjective
    (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d) (α := torusObj 0)
    (Ψ := torusUnif L hsq hskew A δ h0 hmono d) (mem_singleton _) surjective_torusπ

/-- **Memoir Theorem 3.22 on the maps `π ∘ ξ`** (properness (v1) of Definition 19.4.1), from the
metrizability of `Z` (2021 Propositions 19.4.7 and 19.4.2). -/
theorem torusU_theorem_3_22 : Theorem_3_22 (torusU L hsq hskew A δ h0 hmono d) T :=
  ((basicOf (torusU L hsq hskew A δ h0 hmono d) T).proposition_19_4_2_one_iff_two
      (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d)).2
    (((basicOf (torusU L hsq hskew A δ h0 hmono d) T).proposition_19_4_7
      (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d)).1 (torusU_metrizable T)).1

/-- `E₀ / Λ'` is separable: the image of the second countable `E₀` (`scSC_sectionSc`). -/
theorem torusX_separable :
    TopologicalSpace.SeparableSpace (torusUnif L hsq hskew A δ h0 hmono d).O := by
  have : SecondCountableTopology ((secSc A δ h0 hmono) 0) :=
    scSC_sectionSc (sphere3_sectionsDense q A δ h0 hmono) 0
  have h1 : Surjective fun x : (secSc A δ h0 hmono) 0 =>
      (ULift.up (QuotientAddGroup.mk x : TorusX L A δ h0 hmono)) := by
    rintro ⟨z⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨x, rfl⟩
  exact h1.denseRange.separableSpace (continuous_uliftUp.comp continuous_quot_mk)

/-- **Memoir Theorem 1.6, second countability, on the maps `π ∘ ξ`**: `Z` is the continuous image
of the separable `E₀/Λ'`, and metrizable. -/
theorem torusU_theorem_1_6_sc :
    Theorem_1_6_sc (torusU L hsq hskew A δ h0 hmono d) T
      (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d) := by
  let _ := torusTop T
  have := torusU_metrizable T
  have := torusX_separable (L := L) (hsq := hsq) (hskew := hskew) (A := A) (h0 := h0)
    (hmono := hmono) (d := d)
  have : TopologicalSpace.SeparableSpace (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace :=
    surjective_torusπ.denseRange.separableSpace (continuous_torusπ T)
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity
    (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated
    (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

/-- The actions are tangent-faithful at every smooth point (`G = {1}`). -/
theorem torusU_tangentFaithful :
    ∀ (α : (torusCat L hsq hskew A δ h0 hmono d).Obj),
    ∀ Ψ ∈ (torusU L hsq hskew A δ h0 hmono d).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

/-- The actions are locally faithful (`G = {1}`). -/
theorem torusU_locallyFaithful :
    ∀ (α : (torusCat L hsq hskew A δ h0 hmono d).Obj),
    ∀ Ψ ∈ (torusU L hsq hskew A δ h0 hmono d).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (L hsq hskew A δ h0 hmono d) in
/-- The transition data of Theorem 3.13 on the maps `π ∘ ξ` (`reduction_3_13`). -/
abbrev torusT : (torusU L hsq hskew A δ h0 hmono d).TransitionData :=
  gwTransitionData torusU_theorem_3_13 torusU_csClosed torusU_pointFinite

variable (L hsq hskew A δ h0 hmono d) in
/-- **The polyfold structure of `Z_{0,3}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), with no named proposition: Proposition 3.10, Theorem 3.13 for
`torusCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second countability) and the
faithfulness of the actions all hold. The base `E₀/Λ'` is infinite-dimensional. -/
theorem memoir_polyfold_structure_torus :
    ∃ (hm : @TopologicalSpace.MetrizableSpace (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace
        ((basicOf (torusU L hsq hskew A δ h0 hmono d) (torusT L hsq hskew A δ h0 hmono d)).natTop
          (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d))),
      (basicOf (torusU L hsq hskew A δ h0 hmono d) (torusT L hsq hskew A δ h0 hmono d)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass
          ((basicOf (torusU L hsq hskew A δ h0 hmono d)
            (torusT L hsq hskew A δ h0 hmono d)).toGCTOfMetrizable
          (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d) hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (torusU_hasClassUniformizers L hsq hskew A δ h0 hmono d)
    torusU_theorem_3_13 torusU_csClosed torusU_pointFinite (torusU_theorem_3_22 _)
    (torusU_theorem_1_6_sc _) torusU_tangentFaithful torusU_locallyFaithful

end Structure

end GWMemoir
