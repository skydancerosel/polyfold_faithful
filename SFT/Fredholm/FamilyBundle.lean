import SFT.Fredholm.BasicGerm
import SFT.Orbit.FamilyTools

/-!
# Linear actions of a finite-dimensional group of parameters, as strong bundle isomorphisms

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 2.6.1 and 3.1.11; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28 (the decoration `ϑ` at a
periodic orbit).

Let `A_λ : E → E` and `B_λ : F → F`, `λ ∈ Λ`, be sc-operators with `A_0 = 1`, `A_{λ + λ'} = A_λ A_{λ'}`, the same for `B`, for which `(λ, x) ↦ A_λ x` and `(λ, y) ↦ B_λ y` are sc-smooth, and let `x₀` be a smooth point
of `E`.  Then

`((g, λ, x), y) ↦ ((g, λ, A_λ (x₀ + x) - x₀), B_λ y)`

is a strong bundle isomorphism of `(G ⊕ Λ ⊕ E) ◁ F`.  The operators `A_λ` are in general not continuous in `λ` in the operator norm.  There is no condition on the levels: the isomorphism is defined on the whole space.

* `LinAction A`: the conditions on `A_λ`; `LinAction.neg`: the action `A_{-λ}`.
* `actBase`, `actBundle`: the map above; **`isStrongBundleIso_actBundle`**.
* `actSection f = B_{-λ} f(g, λ, A_λ (x₀ + x) - x₀)`: the section in the new coordinates.
* **`isConjugateToBasicGerm_of_act`**: if `actSection f - actSection f (0)` is conjugate to a basic germ, then so is `f - s` for the sc⁺-section `s(g, λ, x) = B_λ f(0)`; `isScSmooth_actConst`.
* **`linAction_patch`**: let `ρ_n : E → X_n`, `η_n : X_n → E` be restrictions to finitely many disjoint pieces and extensions, and let `S_n` be an action on `X_n` which is the identity where `ρ_n η_n` is not. Then
  `λ ↦ 1 + ∑_n η_n (S_n(λ_n) - 1) ρ_n` is an action on `E`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped ContDiff
open Polyfold GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Fredholm

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-! ## 1. Actions -/

/-- **A linear action** of the group `Λ` on `E` by sc-operators, sc-smooth in the class of `IsScFam`. -/
structure LinAction {E : ScBanach} (A : Λ → ScOperator E E) : Prop where
  zero : ∀ m x, A 0 m x = x
  add : ∀ a b m x, A (a + b) m x = A a m (A b m x)
  fam : ∀ n, IsScFam n Λ E E univ A

namespace LinAction

variable {E : ScBanach} {A : Λ → ScOperator E E} (h : LinAction A)
include h

lemma neg_apply (a : Λ) (m : ℕ) (x : E m) : A (-a) m (A a m x) = x := by rw [← h.add, neg_add_cancel, h.zero]

lemma apply_neg (a : Λ) (m : ℕ) (x : E m) : A a m (A (-a) m x) = x := by rw [← h.add, add_neg_cancel, h.zero]

theorem neg : LinAction fun a => A (-a) where
  zero m x := by rw [neg_zero, h.zero]
  add a b m x := by rw [neg_add, h.add]
  fam n := isScFam_comp_contDiffOn (h.fam n) isOpen_univ contDiff_neg.contDiffOn fun _ _ => mem_univ _

/-- The constant action. -/
theorem _root_.SFT.Fredholm.linAction_id (E : ScBanach) : LinAction fun _ : Λ => ScOperator.id E :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun n => isScFam_const n univ _⟩

end LinAction

/-! ## 2. The strong bundle isomorphism -/

section Bundle

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {E F : ScBanach}

/-- **The map** `(g, λ, x) ↦ (g, λ, A_λ (x₀ + x) - x₀)`. -/
def actBase (A : Λ → ScOperator E E) (x₀ : E 0) (u : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 :=
  (u.1, (u.2.1, A u.2.1 0 (x₀ + u.2.2) - x₀))

/-- **The map** `(u, y) ↦ (actBase u, B_λ y)`. -/
def actBundle (A : Λ → ScOperator E E) (B : Λ → ScOperator F F) (x₀ : E 0) (p : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 × F 0) :
    (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 × F 0 := (actBase A x₀ p.1, B p.1.2.1 0 p.2)

variable {A : Λ → ScOperator E E} {B : Λ → ScOperator F F} (hA : LinAction A) (hB : LinAction B) {x₀ : E 0} (hx : x₀ ∈ E.smooth)

/-- `(g, λ, x) ↦ λ`. -/
def getPar (G Λ : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (E : ScBanach) :
    ScOperator (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (ScBanach.const Λ) where
  lvl m := (ContinuousLinearMap.fst ℝ Λ (E m)).comp (ContinuousLinearMap.snd ℝ G (Λ × E m))
  incl_comm _ _ := rfl

/-- `(g, λ, x) ↦ x`. -/
def getVec (G Λ : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (E : ScBanach) :
    ScOperator (ScBanach.paramProd G (ScBanach.paramProd Λ E)) E where
  lvl m := (ContinuousLinearMap.snd ℝ Λ (E m)).comp (ContinuousLinearMap.snd ℝ G (Λ × E m))
  incl_comm _ _ := rfl

include hA in
lemma actBase_neg (u : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) : actBase (fun a => A (-a)) x₀ (actBase A x₀ u) = u := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change A (-u.2.1) 0 (x₀ + (A u.2.1 0 (x₀ + u.2.2) - x₀)) - x₀ = u.2.2
  rw [add_sub_cancel, hA.neg_apply, add_sub_cancel_left]

include hA in
lemma actBase_neg' (u : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) : actBase A x₀ (actBase (fun a => A (-a)) x₀ u) = u := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change A u.2.1 0 (x₀ + (A (-u.2.1) 0 (x₀ + u.2.2) - x₀)) - x₀ = u.2.2
  rw [add_sub_cancel, hA.apply_neg, add_sub_cancel_left]

include hA in
@[simp] lemma actBase_zero : actBase A x₀ (0 : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change A 0 0 (x₀ + 0) - x₀ = 0
  rw [hA.zero, add_zero, sub_self]

include hA hx in
/-- **The map of the base is sc-smooth.** -/
theorem isScSmooth_actBase {U : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)} (hU : IsScDomain _ U) :
    IsScSmooth (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := ScBanach.paramProd G (ScBanach.paramProd Λ E)) U (actBase A x₀) := by
  have h1 := (getPar G Λ E).isScSmooth hU
  have h2 := (isScSmooth_const_of_mem_smooth hU hx).add hU ((getVec G Λ E).isScSmooth hU)
  have h3 := (isScSmooth_family_comp hU isOpen_univ hA.fam h1 h2 fun _ _ => mem_univ _).sub hU (isScSmooth_const_of_mem_smooth hU hx)
  exact ((ScBanach.fstOp (ScBanach.const G) (ScBanach.paramProd Λ E)).isScSmooth hU).scPair hU (h1.scPair hU h3)

include hA hx in
/-- The base of the isomorphism maps relatively open subsets of a partial quadrant in `G` to such sets. -/
theorem isRelOpenInQuadrant_actBase {Ct : Set G} {U : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)}
    (hU : IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (Ct ×ˢ univ) U) :
    IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (Ct ×ˢ univ) (actBase A x₀ ⁻¹' U) := by
  obtain ⟨O, hO, hUO⟩ := hU.relOpen
  have hd : IsScDomain (ScBanach.paramProd G (ScBanach.paramProd Λ E)) univ :=
    (show IsRelOpenInQuadrant _ univ univ from ⟨isPartialQuadrant_univ _, univ, isOpen_univ, (inter_univ _).symm⟩).isScDomain
  have hc : Continuous (actBase A x₀ : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 → _) := by
    rw [← continuousOn_univ]
    exact (isScSmooth_actBase hA hx hd).isSc1.isSc0.continuousOn_base
  refine ⟨hU.isPartialQuadrant, actBase A x₀ ⁻¹' O, hO.preimage hc, ?_⟩
  rw [hUO, preimage_inter]
  rfl

include hA hB hx in
/-- The map is a strong bundle map. -/
theorem isStrongBundleMap_actBundle {Ct : Set G} {U U₁ : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)}
    (hU : IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (Ct ×ˢ univ) U) (hm : MapsTo (actBase A x₀) U U₁) :
    IsStrongBundleMap (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := F) (E' := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F' := F) U U₁ (actBundle A B x₀) where
  mapsTo p hp := ⟨hm hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun a b => map_add (B u.2.1 0) a b, fun c a => map_smul (B u.2.1 0) c a⟩
  preserves_filtration m k _ u _ hu h hh := by
    obtain ⟨v, rfl⟩ := hu
    obtain ⟨k', rfl⟩ := hh
    obtain ⟨z, hz⟩ := E.mem_smooth_iff.1 hx m
    refine ⟨⟨(v.1, (v.2.1, A v.2.1 m (z + v.2.2) - z)), ?_⟩, ⟨B v.2.1 k k', ?_⟩⟩
    · change _ = actBase A x₀ _
      rw [ScBanach.paramProd_toBase, ScBanach.paramProd_toBase, ScBanach.paramProd_toBase, ScBanach.paramProd_toBase]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change E.toBase m (A v.2.1 m (z + v.2.2) - z) = A v.2.1 0 (x₀ + E.toBase m v.2.2) - x₀
      rw [map_sub, (A v.2.1).toBase_comm, map_add, hz]
    · change _ = B _ 0 _
      rw [(B v.2.1).toBase_comm, ScBanach.paramProd_toBase, ScBanach.paramProd_toBase]
  isScSmooth_zero := by
    have hd := (hU.prod_univ F).isScDomain
    have h1 := (ScBanach.fstOp (ScBanach.paramProd G (ScBanach.paramProd Λ E)) F).isScSmooth hd
    have h2 := (ScBanach.sndOp (ScBanach.paramProd G (ScBanach.paramProd Λ E)) F).isScSmooth hd
    have h3 := IsScSmooth.comp hd hU.isScDomain (isScSmooth_actBase hA hx hU.isScDomain) h1 fun p hp => hp.1
    have h4 := isScSmooth_family_comp hd isOpen_univ hB.fam (((getPar G Λ E).comp (ScBanach.fstOp _ F)).isScSmooth hd) h2 fun _ _ => mem_univ _
    exact h3.scPair hd h4
  isScSmooth_one := by
    have hd := (hU.prod_univ F.shift).isScDomain
    have h1 := (ScBanach.fstOp (ScBanach.paramProd G (ScBanach.paramProd Λ E)) F.shift).isScSmooth hd
    have h2 := (ScBanach.sndOp (ScBanach.paramProd G (ScBanach.paramProd Λ E)) F.shift).isScSmooth hd
    have h3 := IsScSmooth.comp hd hU.isScDomain (isScSmooth_actBase hA hx hU.isScDomain) h1 fun p hp => hp.1
    have h4 := isScSmooth_family_comp hd isOpen_univ (fun n => (hB.fam n).shift) (((getPar G Λ E).comp (ScBanach.fstOp _ F.shift)).isScSmooth hd) h2 fun _ _ => mem_univ _
    refine (h3.scPair hd h4).congr hd fun p _ => ?_
    refine Prod.ext rfl ?_
    symm
    change Function.invFun (F.toBase 1) (B p.1.2.1 0 (F.toBase 1 p.2)) = B p.1.2.1 1 p.2
    rw [← (B p.1.2.1).toBase_comm, Function.leftInverse_invFun (F.toBase_injective 1)]

include hA hB hx in
/-- **The strong bundle isomorphism** `((g, λ, x), y) ↦ ((g, λ, A_λ (x₀ + x) - x₀), B_λ y)`. -/
theorem isStrongBundleIso_actBundle {Ct : Set G} {U : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)}
    (hU : IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (Ct ×ˢ univ) U) :
    IsStrongBundleIso (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := F) (E' := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F' := F) U (actBase A x₀ ⁻¹' U)
      (actBundle (fun a => A (-a)) (fun a => B (-a)) x₀) (actBundle A B x₀) where
  toFun := isStrongBundleMap_actBundle hA.neg hB.neg hx hU fun u hu => by rw [mem_preimage, actBase_neg' hA]; exact hu
  invFun := isStrongBundleMap_actBundle hA hB hx (isRelOpenInQuadrant_actBase hA hx hU) fun u hu => hu
  left_inv p _ := Prod.ext (actBase_neg' hA p.1) (hB.apply_neg p.1.2.1 0 p.2)
  right_inv p _ := Prod.ext (actBase_neg hA p.1) (hB.neg_apply p.1.2.1 0 p.2)

/-- **The section in the new coordinates**, `B_{-λ} f(g, λ, A_λ (x₀ + x) - x₀)`. -/
def actSection (A : Λ → ScOperator E E) (B : Λ → ScOperator F F) (x₀ : E 0) (f : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 → F 0) (u : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) : F 0 :=
  B (-u.2.1) 0 (f (actBase A x₀ u))

include hA hB in
lemma actSection_zero (f : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 → F 0) : actSection A B x₀ f 0 = f 0 := by
  rw [actSection, actBase_zero hA]
  change B (-0) 0 (f 0) = f 0
  rw [neg_zero, hB.zero]

include hA hB hx in
/-- The section in the new coordinates is sc-smooth. -/
theorem isScSmooth_actSection {Ct : Set G} {U : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)}
    (hU : IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (Ct ×ˢ univ) U) {f : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 → F 0} (hf : IsScSmooth U f) :
    IsScSmooth (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := F) (actBase A x₀ ⁻¹' U) (actSection A B x₀ f) := by
  have hd := (isRelOpenInQuadrant_actBase hA hx hU).isScDomain
  exact isScSmooth_family_comp hd isOpen_univ hB.neg.fam ((getPar G Λ E).isScSmooth hd) (IsScSmooth.comp hd hU.isScDomain hf (isScSmooth_actBase hA hx hd) fun u hu => hu) fun _ _ => mem_univ _

include hB in
/-- `(g, λ, x) ↦ B_λ y₀` is an sc⁺-section, if `y₀` is a smooth point; here `y₁ ∈ F_1` is the element `y₀`. -/
theorem isScSmooth_actConst {U : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)} (hU : IsScDomain _ U) {y₁ : F.shift 0} (hy : y₁ ∈ F.shift.smooth) :
    IsScSmooth (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := F.shift) U fun u => B u.2.1 1 y₁ :=
  isScSmooth_family_comp hU isOpen_univ (fun n => (hB.fam n).shift) ((getPar G Λ E).isScSmooth hU) (isScSmooth_const_of_mem_smooth hU hy) fun _ _ => mem_univ _

include hA hB hx in
/-- **The conjugation to a basic germ may be proved in the new coordinates.** Let `f₁ = actSection f`. If `f₁ - f₁(0)` is conjugate to a basic germ near `0`, then `f - s` is, for the sc⁺-section
`s(g, λ, x) = B_λ f(0)`. If `f(0) = 0`, then `s = 0`. -/
theorem isConjugateToBasicGerm_of_act {Ct : Set G} {U : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)} (hU : IsRelOpenInQuadrant (ScBanach.paramProd G (ScBanach.paramProd Λ E)) (Ct ×ˢ univ) U)
    (h0U : (0 : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) ∈ U) {f : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 → F 0}
    {V₁ : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0)} (hV₁ : IsOpen V₁) (h0V : (0 : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) ∈ V₁)
    (h : IsConjugateToBasicGerm (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := F) ((actBase A x₀ ⁻¹' U) ∩ V₁) fun u => actSection A B x₀ f u - actSection A B x₀ f 0) :
    ∃ V : Set ((ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0), IsOpen V ∧ (0 : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) ∈ V ∧
      IsConjugateToBasicGerm (E := ScBanach.paramProd G (ScBanach.paramProd Λ E)) (F := F) (U ∩ V) fun u => f u - B u.2.1 0 (f 0) := by
  have hd : IsScDomain (ScBanach.paramProd G (ScBanach.paramProd Λ E)) univ :=
    (show IsRelOpenInQuadrant _ univ univ from ⟨isPartialQuadrant_univ _, univ, isOpen_univ, (inter_univ _).symm⟩).isScDomain
  have hc : Continuous (actBase (fun a => A (-a)) x₀ : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0 → _) := by
    rw [← continuousOn_univ]
    exact (isScSmooth_actBase hA.neg hx hd).isSc1.isSc0.continuousOn_base
  set V := actBase (fun a => A (-a)) x₀ ⁻¹' V₁
  have hV : IsOpen V := hV₁.preimage hc
  have h0' : (0 : (ScBanach.paramProd G (ScBanach.paramProd Λ E)) 0) ∈ V := by rw [mem_preimage, actBase_zero hA.neg]; exact h0V
  have hUV := hU.inter_isOpen hV
  have e : actBase A x₀ ⁻¹' (U ∩ V) = (actBase A x₀ ⁻¹' U) ∩ V₁ := by
    rw [preimage_inter]
    congr 1
    ext u
    rw [mem_preimage, mem_preimage, actBase_neg hA]
  rw [← e] at h
  refine ⟨V, hV, h0', IsConjugateToBasicGerm.of_strongBundleIso hUV (isRelOpenInQuadrant_actBase hA hx hUV) ⟨h0U, h0'⟩ (isStrongBundleIso_actBundle hA hB hx hUV) (actBase_zero hA.neg)
    (Eventually.of_forall fun u _ => ?_) h⟩
  change B (-u.2.1) 0 (f u - B u.2.1 0 (f 0)) = B (-u.2.1) 0 (f (actBase A x₀ (actBase (fun a => A (-a)) x₀ u))) - actSection A B x₀ f 0
  rw [actBase_neg' hA, actSection_zero hA hB, map_sub, hB.neg_apply]

end Bundle

/-! ## 3. Actions on disjoint pieces -/

section Patch

variable {𝒩 : Type} [Fintype 𝒩] {E : ScBanach} {X : 𝒩 → ScBanach} (ρ : ∀ n, ScOperator E (X n)) (η : ∀ n, ScOperator (X n) E) (S : ∀ n, ℝ → ScOperator (X n) (X n))

/-- **The operators** `1 + ∑_n η_n (S_n(λ_n) - 1) ρ_n`. -/
def patchAct (l : 𝒩 → ℝ) : ScOperator E E := ScOperator.id E + sumOp Finset.univ fun n => (η n).comp ((S n (l n) + smulSc (-1) (ScOperator.id _)).comp (ρ n))

lemma patchAct_apply (l : 𝒩 → ℝ) (m : ℕ) (x : E m) : patchAct ρ η S l m x = x + ∑ n, η n m (S n (l n) m (ρ n m x) - ρ n m x) := by
  have h1 : ∀ n, (η n).comp ((S n (l n) + smulSc (-1) (ScOperator.id (X n))).comp (ρ n)) m x = η n m (S n (l n) m (ρ n m x) - ρ n m x) := fun n => by
    have h2 : (S n (l n) + smulSc (-1) (ScOperator.id (X n))) m (ρ n m x) = S n (l n) m (ρ n m x) - ρ n m x := by
      rw [ScOperator.add_apply, sub_eq_add_neg]
      exact congrArg _ (neg_one_smul ℝ (ρ n m x))
    exact congrArg (η n m) h2
  rw [patchAct, ScOperator.add_apply, sumOp_apply, Finset.sum_congr rfl fun n _ => h1 n]
  rfl

/-- `ρ_n` carries the action on `E` to the action on `X_n`. -/
theorem ρ_patchAct (disj : ∀ n k, n ≠ k → ∀ m x, ρ n m (η k m x) = 0) (hone : ∀ n l m x, ρ n m (η n m (S n l m x - x)) = S n l m x - x) (l : 𝒩 → ℝ) (n : 𝒩) (m : ℕ) (x : E m) :
    ρ n m (patchAct ρ η S l m x) = S n (l n) m (ρ n m x) := by
  classical
  rw [patchAct_apply, map_add, map_sum, Finset.sum_eq_single n (fun k _ hk => disj n k hk.symm m _) fun h => absurd (Finset.mem_univ _) h, hone, add_sub_cancel]

/-- **The action on the disjoint pieces.** -/
theorem linAction_patch (hS : ∀ n, LinAction (S n)) (disj : ∀ n k, n ≠ k → ∀ m x, ρ n m (η k m x) = 0) (hone : ∀ n l m x, ρ n m (η n m (S n l m x - x)) = S n l m x - x) :
    LinAction (patchAct ρ η S) where
  zero m x := by
    rw [patchAct_apply, Finset.sum_eq_zero fun n _ => ?_, add_zero]
    rw [Pi.zero_apply, (hS n).zero, sub_self, map_zero]
  add a b m x := by
    have h1 : ∀ n, ρ n m (patchAct ρ η S b m x) = S n (b n) m (ρ n m x) := fun n => ρ_patchAct ρ η S disj hone b n m x
    rw [patchAct_apply ρ η S a]
    simp only [h1]
    rw [patchAct_apply, patchAct_apply, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [← map_add, Pi.add_apply, (hS n).add]
    congr 1
    abel
  fam k := by
    have h1 : ∀ n, IsScFam k (𝒩 → ℝ) (X n) (X n) univ fun l => S n (l n) := fun n =>
      isScFam_comp_contDiffOn ((hS n).fam k) isOpen_univ (φ := fun l : 𝒩 → ℝ => l n) (contDiff_apply ℝ ℝ n).contDiffOn fun _ _ => mem_univ _
    have h2 : ∀ n, IsScFam k (𝒩 → ℝ) (X n) (X n) univ fun l => S n (l n) + smulSc (-1) (ScOperator.id _) := fun n => (h1 n).add (isScFam_const k univ _)
    have h3 : ∀ n, IsScFam k (𝒩 → ℝ) E E univ fun l => (η n).comp ((S n (l n) + smulSc (-1) (ScOperator.id _)).comp (ρ n)) := fun n => (h2 n).sandwich (η n) (ρ n)
    have h4 : IsScFam k (𝒩 → ℝ) E E univ fun l => sumOp Finset.univ fun n => (η n).comp ((S n (l n) + smulSc (-1) (ScOperator.id _)).comp (ρ n)) := isScFam_sum Finset.univ fun n _ => h3 n
    exact (isScFam_const k univ (ScOperator.id E)).add h4

end Patch

end SFT.Fredholm
