import Polyfold.Chapter11.EpFormsWedge
import Polyfold.Chapter11.MeasureGeneralizedIso
import Polyfold.Chapter16.FormsPullback

/-!
# The wedge product of sc-differential forms on a polyfold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9: the integrand
`ev₁^*α₁ ∧ … ∧ ev_m^*α_m` is a product of sc-differential forms on the polyfold `Z`.  HWZ, *Polyfold and Fredholm Theory*
(2021), §4.4, §8.2, §16.2: the graded differential algebra of the forms on an M-polyfold, the forms `Ω*_{ep,∞}(X)` on an
ep-groupoid, the forms `Ω*_sc(Z, c)` on a polyfold `(Z, c)`.

The wedge product of the forms on an M-polyfold and its rules are those of `Polyfold.Chapter4.ScFormsWedge`.  Here the
product is carried to `Ω*_{ep,∞}(X)`, by representatives on a common lift `Xⁿ`, and to `Ω*_sc(Z, c)`, by representatives on
a structure of the class `c`; it does not depend on this structure, since the pull-back by a generalized map is
multiplicative.

## Main results

* `epWedge`, `epWedge_of_of`: the product on `Ω*_{ep,∞}(X)`; `epFormsInftyPullback_epWedge`, `formsPullback_epWedge`:
  the pull-backs by functors and by generalized maps are multiplicative.
* `scWedge`: the bilinear product `Ωᵏ_sc(Z, c) × Ωˡ_sc(Z, c) → Ωᵏ⁺ˡ_sc(Z, c)`; `toStructure_scWedge`, `mk_scWedge_mk`:
  on every structure of the class it is the product of the representatives.
* **`pullback_scWedge`**: `f^*(α ∧ β) = f^*α ∧ f^*β` for an sc-smooth map `f` of polyfolds.
* **`d_scWedge`**: `d(α ∧ β) = dα ∧ β + (-1)ᵏ α ∧ dβ`.
* **`scWedge_comm`**: `α ∧ β = (-1)^{kl} β ∧ α`; `scWedge_assoc`, `scWedge_scOne`, `scOne_scWedge`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function
open Polyfold Polyfold.MPolyfold Polyfold.EP Polyfold.PolyfoldClass Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc

noncomputable section

namespace GWMemoir.General

universe u v

/-! ## 1. The product on an ep-groupoid -/

section Ep

variable {A : EP.{u}} {k l r : ℕ}

/-- `Ωᵏ_{ep,∞}(X)` is an additive monoid (stated directly, as in Part I). -/
@[reducible] def epFormsInftyAddCommMonoid (A : EP.{u}) (j : ℕ) : AddCommMonoid (A.epFormsInfty j) :=
  Module.DirectLimit.addCommMonoid _ _

/-- `Ωᵏ_{ep,∞}(X)` is a real vector space (stated directly, as in Part I). -/
@[reducible] def epFormsInftyModule (A : EP.{u}) (j : ℕ) : Module ℝ (A.epFormsInfty j) :=
  Module.DirectLimit.module _ _

attribute [local instance high] epFormsInftyAddCommMonoid epFormsInftyModule

/-- The product of two forms on the same lift `Xⁿ`. -/
def epLevelWedge (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) : A.epForms (k + l) n :=
  ⟨formWedge ω.1 τ.1, (A.lift n).X.formWedge_mem_epForms ω.2 τ.2⟩

private lemma epLevelWedge_step (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    A.epFormsStep (k + l) n (epLevelWedge n ω τ) =
      epLevelWedge (n + 1) (A.epFormsStep k n ω) (A.epFormsStep l n τ) :=
  Subtype.ext (formLower_formWedge ω.1 τ.1)

private lemma epLevelWedge_map {i j : ℕ} (h : i ≤ j) (ω : A.epForms k i) (τ : A.epForms l i) :
    A.epFormsMap (k + l) i j h (epLevelWedge i ω τ) =
      epLevelWedge j (A.epFormsMap k i j h ω) (A.epFormsMap l i j h τ) := by
  induction j, h using Nat.le_induction with
  | base => simp only [epFormsMap_self, LinearMap.id_apply]
  | succ j hij ih =>
    rw [epFormsMap_succ A _ hij, LinearMap.comp_apply, ih, epLevelWedge_step, epFormsMap_succ A k hij,
      epFormsMap_succ A l hij, LinearMap.comp_apply, LinearMap.comp_apply]

/-- A class has representatives on all sufficiently high lifts. -/
private lemma exists_rep_ge (a : A.epFormsInfty k) : ∃ i, ∀ n, i ≤ n → ∃ ω : A.epForms k n, A.epFormsInftyOf k n ω = a := by
  obtain ⟨i, ω, rfl⟩ := A.exists_epFormsInftyOf_eq k a
  exact ⟨i, fun n h => ⟨A.epFormsMap k i n h ω, A.epFormsInftyOf_epFormsMap k h ω⟩⟩

/-- Two classes have representatives on a common lift. -/
theorem exists_common_rep₂ (a : A.epFormsInfty k) (b : A.epFormsInfty l) :
    ∃ (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n), A.epFormsInftyOf k n ω = a ∧ A.epFormsInftyOf l n τ = b := by
  obtain ⟨i, hi⟩ := exists_rep_ge a
  obtain ⟨j, hj⟩ := exists_rep_ge b
  obtain ⟨ω, hω⟩ := hi (max i j) (le_max_left i j)
  obtain ⟨τ, hτ⟩ := hj (max i j) (le_max_right i j)
  exact ⟨_, ω, τ, hω, hτ⟩

/-- Three classes have representatives on a common lift. -/
theorem exists_common_rep₃ (a : A.epFormsInfty k) (b : A.epFormsInfty l) (c : A.epFormsInfty r) :
    ∃ (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) (η : A.epForms r n), A.epFormsInftyOf k n ω = a ∧
      A.epFormsInftyOf l n τ = b ∧ A.epFormsInftyOf r n η = c := by
  obtain ⟨i, hi⟩ := exists_rep_ge a
  obtain ⟨j, hj⟩ := exists_rep_ge b
  obtain ⟨p, hp⟩ := exists_rep_ge c
  obtain ⟨ω, hω⟩ := hi (i + j + p) (by omega)
  obtain ⟨τ, hτ⟩ := hj (i + j + p) (by omega)
  obtain ⟨η, hη⟩ := hp (i + j + p) (by omega)
  exact ⟨_, ω, τ, η, hω, hτ, hη⟩

private lemma epLevelWedge_wellDefined {n n' : ℕ} {ω : A.epForms k n} {τ : A.epForms l n} {ω' : A.epForms k n'}
    {τ' : A.epForms l n'} (h1 : A.epFormsInftyOf k n ω = A.epFormsInftyOf k n' ω')
    (h2 : A.epFormsInftyOf l n τ = A.epFormsInftyOf l n' τ') :
    A.epFormsInftyOf (k + l) n (epLevelWedge n ω τ) = A.epFormsInftyOf (k + l) n' (epLevelWedge n' ω' τ') := by
  obtain ⟨p, hp, hp', e⟩ := (A.epFormsInftyOf_eq_iff k ω ω').1 h1
  obtain ⟨q, hq, hq', e'⟩ := (A.epFormsInftyOf_eq_iff l τ τ').1 h2
  have up : ∀ {j : ℕ} {i i' : ℕ} (x : A.epForms j i) (y : A.epForms j i') (s : ℕ) (hi : i ≤ s) (hi' : i' ≤ s)
      (t : ℕ) (hst : s ≤ t), A.epFormsMap j i s hi x = A.epFormsMap j i' s hi' y →
      A.epFormsMap j i t (hi.trans hst) x = A.epFormsMap j i' t (hi'.trans hst) y := by
    intro j i i' x y s hi hi' t hst h
    have e1 := LinearMap.congr_fun (A.epFormsMap_comp j hi hst) x
    have e2 := LinearMap.congr_fun (A.epFormsMap_comp j hi' hst) y
    exact e1.symm.trans ((congrArg (A.epFormsMap j s t hst) h).trans e2)
  refine (A.epFormsInftyOf_eq_iff (k + l) _ _).2 ⟨max p q, hp.trans (le_max_left _ _), hp'.trans (le_max_left _ _), ?_⟩
  rw [epLevelWedge_map, epLevelWedge_map, up ω ω' p hp hp' _ (le_max_left _ _) e,
    up τ τ' q hq hq' _ (le_max_right _ _) e']

private def epWedgeFun (a : A.epFormsInfty k) (b : A.epFormsInfty l) : A.epFormsInfty (k + l) :=
  A.epFormsInftyOf (k + l) (exists_common_rep₂ a b).choose (epLevelWedge _ (exists_common_rep₂ a b).choose_spec.choose
    (exists_common_rep₂ a b).choose_spec.choose_spec.choose)

private lemma epWedgeFun_of_of (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    epWedgeFun (A.epFormsInftyOf k n ω) (A.epFormsInftyOf l n τ) = A.epFormsInftyOf (k + l) n (epLevelWedge n ω τ) :=
  epLevelWedge_wellDefined (exists_common_rep₂ _ _).choose_spec.choose_spec.choose_spec.1
    (exists_common_rep₂ _ _).choose_spec.choose_spec.choose_spec.2

private lemma epLevelWedge_add_left (n : ℕ) (ω ω' : A.epForms k n) (τ : A.epForms l n) :
    epLevelWedge n (ω + ω') τ = epLevelWedge n ω τ + epLevelWedge n ω' τ :=
  Subtype.ext (funext fun _ => altWedge_add_left _ _ _)

private lemma epLevelWedge_smul_left (n : ℕ) (c : ℝ) (ω : A.epForms k n) (τ : A.epForms l n) :
    epLevelWedge n (c • ω) τ = c • epLevelWedge n ω τ :=
  Subtype.ext (funext fun _ => altWedge_smul_left _ _ _)

private lemma epLevelWedge_add_right (n : ℕ) (ω : A.epForms k n) (τ τ' : A.epForms l n) :
    epLevelWedge n ω (τ + τ') = epLevelWedge n ω τ + epLevelWedge n ω τ' :=
  Subtype.ext (funext fun _ => altWedge_add_right _ _ _)

private lemma epLevelWedge_smul_right (n : ℕ) (c : ℝ) (ω : A.epForms k n) (τ : A.epForms l n) :
    epLevelWedge n ω (c • τ) = c • epLevelWedge n ω τ :=
  Subtype.ext (funext fun _ => altWedge_smul_right _ _ _)

private lemma epWedgeFun_add_left (a a' : A.epFormsInfty k) (b : A.epFormsInfty l) :
    epWedgeFun (a + a') b = epWedgeFun a b + epWedgeFun a' b := by
  obtain ⟨n, ω, ω', τ, rfl, rfl, rfl⟩ := exists_common_rep₃ a a' b
  rw [← map_add, epWedgeFun_of_of, epWedgeFun_of_of, epWedgeFun_of_of, epLevelWedge_add_left, map_add]

private lemma epWedgeFun_smul_left (c : ℝ) (a : A.epFormsInfty k) (b : A.epFormsInfty l) :
    epWedgeFun (c • a) b = c • epWedgeFun a b := by
  obtain ⟨n, ω, τ, rfl, rfl⟩ := exists_common_rep₂ a b
  rw [← map_smul, epWedgeFun_of_of, epWedgeFun_of_of, epLevelWedge_smul_left, map_smul]

private lemma epWedgeFun_add_right (a : A.epFormsInfty k) (b b' : A.epFormsInfty l) :
    epWedgeFun a (b + b') = epWedgeFun a b + epWedgeFun a b' := by
  obtain ⟨n, ω, τ, τ', rfl, rfl, rfl⟩ := exists_common_rep₃ a b b'
  rw [← map_add, epWedgeFun_of_of, epWedgeFun_of_of, epWedgeFun_of_of, epLevelWedge_add_right, map_add]

private lemma epWedgeFun_smul_right (c : ℝ) (a : A.epFormsInfty k) (b : A.epFormsInfty l) :
    epWedgeFun a (c • b) = c • epWedgeFun a b := by
  obtain ⟨n, ω, τ, rfl, rfl⟩ := exists_common_rep₂ a b
  rw [← map_smul, epWedgeFun_of_of, epWedgeFun_of_of, epLevelWedge_smul_right, map_smul]

/-- **The wedge product on `Ω*_{ep,∞}(X)`**, bilinear. -/
def epWedge (A : EP.{u}) (k l : ℕ) : A.epFormsInfty k →ₗ[ℝ] A.epFormsInfty l →ₗ[ℝ] A.epFormsInfty (k + l) :=
  LinearMap.mk₂ ℝ epWedgeFun epWedgeFun_add_left epWedgeFun_smul_left epWedgeFun_add_right epWedgeFun_smul_right

/-- `[ω] ∧ [τ] = [ω ∧ τ]` for forms on the same lift. -/
theorem epWedge_of_of (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    epWedge A k l (A.epFormsInftyOf k n ω) (A.epFormsInftyOf l n τ) =
      A.epFormsInftyOf (k + l) n (epLevelWedge n ω τ) :=
  epWedgeFun_of_of n ω τ

/-- `F^*(a ∧ b) = F^*a ∧ F^*b` for an sc-smooth functor `F`. -/
theorem epFormsInftyPullback_epWedge {B : EP.{v}} (F : EpFunctor A.X B.X) (a : B.epFormsInfty k)
    (b : B.epFormsInfty l) : epFormsInftyPullback F (k + l) (epWedge B k l a b) =
      epWedge A k l (epFormsInftyPullback F k a) (epFormsInftyPullback F l b) := by
  obtain ⟨n, ω, τ, rfl, rfl⟩ := exists_common_rep₂ a b
  rw [epWedge_of_of, epFormsInftyPullback_of, epFormsInftyPullback_of, epFormsInftyPullback_of, epWedge_of_of]
  exact congrArg _ (Subtype.ext (formPullback_formWedge (liftFunctor F n).isScSmoothMap_obj ω.1 τ.1))

private lemma epFormsInftyPullback_injective {B : EP.{u}} {F : EpFunctor A.X B.X} (hF : F.IsEquivalence) (j : ℕ) :
    Injective (epFormsInftyPullback F j) := fun x y h =>
  (epFormsInftyPush_epFormsInftyPullback hF j x).symm.trans
    ((congrArg (epFormsInftyPush hF j) h).trans (epFormsInftyPush_epFormsInftyPullback hF j y))

/-- **`f^*(a ∧ b) = f^*a ∧ f^*b` for a generalized map `f`.** -/
theorem formsPullback_epWedge {X Y : EP.{u}} (f : EPLoc.of X ⟶ EPLoc.of Y) (a : Y.epFormsInfty k)
    (b : Y.epFormsInfty l) : EPLoc.formsPullback f (k + l) (epWedge Y k l a b) =
      epWedge X k l (EPLoc.formsPullback f k a) (EPLoc.formsPullback f l b) := by
  refine epFormsInftyPullback_injective (rep f).isEquivalence_F (k + l) ?_
  refine (pullback_formsPullback f _).trans ((epFormsInftyPullback_epWedge _ a b).trans ?_)
  refine Eq.trans ?_ (epFormsInftyPullback_epWedge _ _ _).symm
  exact (congrArg₂ (fun x y => epWedge _ k l x y) (pullback_formsPullback f a) (pullback_formsPullback f b)).symm

/-- Reading the degree `k` as `k' = k`. -/
def epCast (A : EP.{u}) {k' : ℕ} (h : k = k') : A.epFormsInfty k →ₗ[ℝ] A.epFormsInfty k' := h ▸ LinearMap.id

private def epLevelCast {k' : ℕ} (h : k = k') (n : ℕ) (ω : A.epForms k n) : A.epForms k' n := h ▸ ω

private lemma coe_epLevelCast {k' : ℕ} (h : k = k') (n : ℕ) (ω : A.epForms k n) :
    (epLevelCast h n ω).1 = formCast h ω.1 := by subst h; rfl

private lemma epCast_of {k' : ℕ} (h : k = k') (n : ℕ) (ω : A.epForms k n) :
    epCast A h (A.epFormsInftyOf k n ω) = A.epFormsInftyOf k' n (epLevelCast h n ω) := by subst h; rfl

private lemma epCast_of' {k' : ℕ} (h : k = k') (n : ℕ) (ω : A.epForms k n) (ω' : A.epForms k' n)
    (e : ω'.1 = formCast h ω.1) : A.epFormsInftyOf k' n ω' = epCast A h (A.epFormsInftyOf k n ω) := by
  rw [epCast_of]
  exact congrArg _ (Subtype.ext (e.trans (coe_epLevelCast h n ω).symm))

/-- Associativity on `Ω*_{ep,∞}(X)`. -/
theorem epWedge_assoc (a : A.epFormsInfty k) (b : A.epFormsInfty l) (c : A.epFormsInfty r) :
    epWedge A (k + l) r (epWedge A k l a b) c =
      epCast A (Nat.add_assoc k l r).symm (epWedge A k (l + r) a (epWedge A l r b c)) := by
  obtain ⟨n, ω, τ, η, rfl, rfl, rfl⟩ := exists_common_rep₃ a b c
  rw [epWedge_of_of, epWedge_of_of, epWedge_of_of, epWedge_of_of]
  exact epCast_of' _ n _ _ (formWedge_assoc ω.1 τ.1 η.1)

/-- Graded commutativity on `Ω*_{ep,∞}(X)`. -/
theorem epWedge_comm (a : A.epFormsInfty k) (b : A.epFormsInfty l) :
    epWedge A k l a b = ((-1 : ℝ) ^ (k * l)) • epCast A (Nat.add_comm l k) (epWedge A l k b a) := by
  obtain ⟨n, ω, τ, rfl, rfl⟩ := exists_common_rep₂ a b
  have e : epLevelWedge n ω τ = ((-1 : ℝ) ^ (k * l)) • epLevelCast (Nat.add_comm l k) n (epLevelWedge n τ ω) :=
    Subtype.ext ((formWedge_comm ω.1 τ.1).trans
      (congrArg (((-1 : ℝ) ^ (k * l)) • ·) (coe_epLevelCast (Nat.add_comm l k) n (epLevelWedge n τ ω)).symm))
  rw [epWedge_of_of, epWedge_of_of, epCast_of, e, map_smul]

private lemma epOf_step (n : ℕ) (ω : A.epForms k n) :
    A.epFormsInftyOf k (n + 1) (A.epFormsStep k n ω) = A.epFormsInftyOf k n ω := by
  have h := A.epFormsInftyOf_epFormsMap k (Nat.le_succ n) ω
  rwa [epFormsMap_succ A k le_rfl, epFormsMap_self, LinearMap.comp_id] at h

private lemma epFormsD_epLevelWedge (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    A.epFormsD (k + l) n (epLevelWedge n ω τ) =
      epLevelCast (Nat.add_right_comm k 1 l) (n + 1) (epLevelWedge (n + 1) (A.epFormsD k n ω) (A.epFormsStep l n τ)) +
        ((-1 : ℝ) ^ k) • epLevelWedge (n + 1) (A.epFormsStep k n ω) (A.epFormsD l n τ) := by
  refine Subtype.ext ((extD_formWedge (Nat.add_right_comm k 1 l) ω.2.1 τ.2.1).trans ?_)
  exact congrArg (· + ((-1 : ℝ) ^ k) • formWedge (formLower ω.1) (extD τ.1))
    (coe_epLevelCast (Nat.add_right_comm k 1 l) (n + 1)
      (epLevelWedge (n + 1) (A.epFormsD k n ω) (A.epFormsStep l n τ))).symm

private lemma epWedge_d_left (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    A.epFormsInftyOf (k + 1 + l) (n + 1) (epLevelWedge (n + 1) (A.epFormsD k n ω) (A.epFormsStep l n τ)) =
      epWedge A (k + 1) l (A.epFormsInftyD k (A.epFormsInftyOf k n ω)) (A.epFormsInftyOf l n τ) := by
  rw [epFormsInftyD_of, ← epOf_step n τ, epWedge_of_of]

private lemma epWedge_d_right (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    A.epFormsInftyOf (k + (l + 1)) (n + 1) (epLevelWedge (n + 1) (A.epFormsStep k n ω) (A.epFormsD l n τ)) =
      epWedge A k (l + 1) (A.epFormsInftyOf k n ω) (A.epFormsInftyD l (A.epFormsInftyOf l n τ)) := by
  rw [epFormsInftyD_of, ← epOf_step n ω, epWedge_of_of]

private lemma epFormsInftyD_epWedge_of (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) :
    A.epFormsInftyD (k + l) (epWedge A k l (A.epFormsInftyOf k n ω) (A.epFormsInftyOf l n τ)) =
      epCast A (Nat.add_right_comm k 1 l)
          (epWedge A (k + 1) l (A.epFormsInftyD k (A.epFormsInftyOf k n ω)) (A.epFormsInftyOf l n τ)) +
        ((-1 : ℝ) ^ k) • epWedge A k (l + 1) (A.epFormsInftyOf k n ω) (A.epFormsInftyD l (A.epFormsInftyOf l n τ)) := by
  rewrite [epWedge_of_of, epFormsInftyD_of, epFormsD_epLevelWedge]
  refine (LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (epCast_of (Nat.add_right_comm k 1 l) (n + 1) _).symm.trans (congrArg _ (epWedge_d_left n ω τ))
  · exact (LinearMap.map_smul _ _ _).trans (congrArg _ (epWedge_d_right n ω τ))

private lemma epFormsInftyD_epWedge_aux (n : ℕ) (ω : A.epForms k n) (τ : A.epForms l n) {a : A.epFormsInfty k}
    {b : A.epFormsInfty l} (ha : A.epFormsInftyOf k n ω = a) (hb : A.epFormsInftyOf l n τ = b) :
    A.epFormsInftyD (k + l) (epWedge A k l a b) =
      epCast A (Nat.add_right_comm k 1 l) (epWedge A (k + 1) l (A.epFormsInftyD k a) b) +
        ((-1 : ℝ) ^ k) • epWedge A k (l + 1) a (A.epFormsInftyD l b) := by
  subst ha hb
  exact epFormsInftyD_epWedge_of n ω τ

/-- **The Leibniz rule on `Ω*_{ep,∞}(X)`.** -/
theorem epFormsInftyD_epWedge (a : A.epFormsInfty k) (b : A.epFormsInfty l) :
    A.epFormsInftyD (k + l) (epWedge A k l a b) =
      epCast A (Nat.add_right_comm k 1 l) (epWedge A (k + 1) l (A.epFormsInftyD k a) b) +
        ((-1 : ℝ) ^ k) • epWedge A k (l + 1) a (A.epFormsInftyD l b) := by
  obtain ⟨n, ω, τ, ha, hb⟩ := exists_common_rep₂ a b
  exact epFormsInftyD_epWedge_aux n ω τ ha hb

private lemma epOne_mem (n : ℕ) : formOne (A.lift n).X.PObj ∈ (A.lift n).X.epForms 0 :=
  ⟨formOne_mem_scForms, fun _ _ _ _ _ _ => by ext a; rfl⟩

/-- The unit `1 ∈ Ω⁰_{ep,∞}(X)`. -/
def epOne (A : EP.{u}) : A.epFormsInfty 0 := A.epFormsInftyOf 0 0 ⟨formOne _, epOne_mem 0⟩

private lemma epOne_eq (n : ℕ) : epOne A = A.epFormsInftyOf 0 n ⟨formOne _, epOne_mem n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ih, ← epOf_step]; exact congrArg _ (Subtype.ext rfl)

theorem epWedge_epOne (b : A.epFormsInfty l) : epWedge A l 0 b (epOne A) = b := by
  obtain ⟨n, τ, rfl⟩ := A.exists_epFormsInftyOf_eq l b
  rw [epOne_eq n, epWedge_of_of]
  exact congrArg _ (Subtype.ext (formWedge_formOne τ.1))

theorem epOne_epWedge (b : A.epFormsInfty l) : epCast A (Nat.zero_add l) (epWedge A 0 l (epOne A) b) = b := by
  obtain ⟨n, τ, rfl⟩ := A.exists_epFormsInftyOf_eq l b
  rw [epOne_eq n, epWedge_of_of]
  exact (epCast_of' _ n _ _ (formCast_formWedge_formOne τ.1).symm).symm

theorem formsPullback_epOne {X Y : EP.{u}} (f : EPLoc.of X ⟶ EPLoc.of Y) :
    EPLoc.formsPullback f 0 (epOne Y) = epOne X := by
  have h : ∀ {C D : EP.{u}} (F : EpFunctor C.X D.X), epFormsInftyPullback F 0 (epOne D) = epOne C := fun F => by
    rw [epOne, epFormsInftyPullback_of]
    exact congrArg _ (Subtype.ext rfl)
  refine epFormsInftyPullback_injective (rep f).isEquivalence_F 0 ?_
  exact (pullback_formsPullback f _).trans ((h _).trans (h _).symm)

end Ep

/-! ## 2. The product on a polyfold -/

section Class

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z} {k l r : ℕ}

private def scWedgeFun (α : ScForm c k) (β : ScForm c l) : ScForm c (k + l) :=
  ScForm.mk c.out (Quotient.out_eq c) (epWedge c.out.X k l (ScForm.toStructure c.out (Quotient.out_eq c) α)
    (ScForm.toStructure c.out (Quotient.out_eq c) β))

private lemma toStructure_add' (q : PolyfoldStructure Z) (hq : (⟦q⟧ : PolyfoldClass Z) = c) (α β : ScForm c k) :
    ScForm.toStructure q hq (α + β) = ScForm.toStructure q hq α + ScForm.toStructure q hq β :=
  (ScForm.toStructureₗ q hq).map_add α β

private lemma toStructure_smul' (q : PolyfoldStructure Z) (hq : (⟦q⟧ : PolyfoldClass Z) = c) (r : ℝ) (α : ScForm c k) :
    ScForm.toStructure q hq (r • α) = r • ScForm.toStructure q hq α :=
  (ScForm.toStructureₗ q hq).map_smul r α

private lemma scWedgeFun_add_left (α α' : ScForm c k) (β : ScForm c l) :
    scWedgeFun (α + α') β = scWedgeFun α β + scWedgeFun α' β := by
  unfold scWedgeFun
  rw [toStructure_add', LinearMap.map_add₂]
  exact ScForm.mk_add _ _ _ _

private lemma scWedgeFun_smul_left (r : ℝ) (α : ScForm c k) (β : ScForm c l) :
    scWedgeFun (r • α) β = r • scWedgeFun α β := by
  unfold scWedgeFun
  rw [toStructure_smul', LinearMap.map_smul₂]
  exact ScForm.mk_smul _ _ _ _

private lemma scWedgeFun_add_right (α : ScForm c k) (β β' : ScForm c l) :
    scWedgeFun α (β + β') = scWedgeFun α β + scWedgeFun α β' := by
  unfold scWedgeFun
  rw [toStructure_add', LinearMap.map_add]
  exact ScForm.mk_add _ _ _ _

private lemma scWedgeFun_smul_right (r : ℝ) (α : ScForm c k) (β : ScForm c l) :
    scWedgeFun α (r • β) = r • scWedgeFun α β := by
  unfold scWedgeFun
  rw [toStructure_smul', LinearMap.map_smul]
  exact ScForm.mk_smul _ _ _ _

/-- **The wedge product `Ωᵏ_sc(Z, c) × Ωˡ_sc(Z, c) → Ωᵏ⁺ˡ_sc(Z, c)`** on the forms on a polyfold, bilinear. -/
def scWedge (c : PolyfoldClass Z) (k l : ℕ) : ScForm c k →ₗ[ℝ] ScForm c l →ₗ[ℝ] ScForm c (k + l) :=
  LinearMap.mk₂ ℝ scWedgeFun scWedgeFun_add_left scWedgeFun_smul_left scWedgeFun_add_right scWedgeFun_smul_right

private lemma scWedge_apply (α : ScForm c k) (β : ScForm c l) : scWedge c k l α β =
    ScForm.mk c.out (Quotient.out_eq c) (epWedge c.out.X k l (ScForm.toStructure c.out (Quotient.out_eq c) α)
      (ScForm.toStructure c.out (Quotient.out_eq c) β)) := rfl

/-- **On every structure of the class the product is the product of the representatives.** -/
theorem toStructure_scWedge (q : PolyfoldStructure Z) (hq : (⟦q⟧ : PolyfoldClass Z) = c) (α : ScForm c k)
    (β : ScForm c l) : ScForm.toStructure q hq (scWedge c k l α β) =
      epWedge q.X k l (ScForm.toStructure q hq α) (ScForm.toStructure q hq β) := by
  obtain ⟨h, hh, hβ⟩ := ScForm.exists_iso (Quotient.out_eq c) hq
  have e : ∀ {j : ℕ} (γ : ScForm c j), ScForm.toStructure q hq γ =
      EPLoc.formsPullback hh.choose j (ScForm.toStructure c.out (Quotient.out_eq c) γ) := fun γ =>
    ScForm.toStructure_eq_formsPush_out q hq hh hβ γ
  rw [e α, e β, ← formsPullback_epWedge, scWedge_apply]
  exact ScForm.toStructure_mk_of (Quotient.out_eq c) hq _ hh hβ

/-- `[(ω, q)] ∧ [(τ, q)] = [(ω ∧ τ, q)]`. -/
theorem mk_scWedge_mk (q : PolyfoldStructure Z) (hq : (⟦q⟧ : PolyfoldClass Z) = c) (ω : q.X.epFormsInfty k)
    (τ : q.X.epFormsInfty l) : scWedge c k l (ScForm.mk q hq ω) (ScForm.mk q hq τ) =
      ScForm.mk q hq (epWedge q.X k l ω τ) := by
  rw [← ScForm.mk_toStructure q hq (scWedge c k l _ _), toStructure_scWedge, ScForm.toStructure_mk,
    ScForm.toStructure_mk]

/-- **Naturality of the wedge product**: `f^*(α ∧ β) = f^*α ∧ f^*β` for an sc-smooth map `f` of polyfolds. -/
theorem pullback_scWedge {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} (f : ScMap c d) (α : ScForm d k)
    (β : ScForm d l) : ScMap.pullback f (k + l) (scWedge d k l α β) =
      scWedge c k l (ScMap.pullback f k α) (ScMap.pullback f l β) := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep c
  obtain ⟨q, hq⟩ := Quotient.exists_rep d
  obtain ⟨φ, rfl⟩ := ScMap.exists_rep f p hp q hq
  rw [← ScForm.mk_toStructure q hq α, ← ScForm.mk_toStructure q hq β, mk_scWedge_mk, ScMap.pullback_mk,
    ScMap.pullback_mk, ScMap.pullback_mk, mk_scWedge_mk, formsPullback_epWedge]

/-- Reading the degree `k` as `k' = k`. -/
def scCast (c : PolyfoldClass Z) {k' : ℕ} (h : k = k') : ScForm c k →ₗ[ℝ] ScForm c k' := h ▸ LinearMap.id

private lemma scCast_mk {k' : ℕ} (h : k = k') (q : PolyfoldStructure Z) (hq : (⟦q⟧ : PolyfoldClass Z) = c)
    (ω : q.X.epFormsInfty k) : scCast c h (ScForm.mk q hq ω) = ScForm.mk q hq (epCast q.X h ω) := by
  subst h; rfl

/-- A form and its reading in an equal degree are the same homogeneous element. -/
theorem gradedMonoid_mk_scCast {k' : ℕ} (h : k = k') (α : ScForm c k) :
    (GradedMonoid.mk k' (scCast c h α) : GradedMonoid fun j => ScForm c j) = GradedMonoid.mk k α := by
  subst h; rfl

/-- **The Leibniz rule**: `d(α ∧ β) = dα ∧ β + (-1)ᵏ α ∧ dβ`. -/
theorem d_scWedge (α : ScForm c k) (β : ScForm c l) :
    ScForm.d (scWedge c k l α β) = scCast c (Nat.add_right_comm k 1 l) (scWedge c (k + 1) l (ScForm.d α) β) +
      ((-1 : ℝ) ^ k) • scWedge c k (l + 1) α (ScForm.d β) := by
  obtain ⟨q, hq⟩ := Quotient.exists_rep c
  rw [← ScForm.mk_toStructure q hq α, ← ScForm.mk_toStructure q hq β, mk_scWedge_mk, ScForm.d_mk, ScForm.d_mk,
    ScForm.d_mk, mk_scWedge_mk, mk_scWedge_mk, scCast_mk, epFormsInftyD_epWedge]
  exact ScForm.mk_add_smul q hq _ _ _ |>.symm

/-- **Graded commutativity**: `α ∧ β = (-1)^{kl} β ∧ α`. -/
theorem scWedge_comm (α : ScForm c k) (β : ScForm c l) :
    scWedge c k l α β = ((-1 : ℝ) ^ (k * l)) • scCast c (Nat.add_comm l k) (scWedge c l k β α) := by
  obtain ⟨q, hq⟩ := Quotient.exists_rep c
  rw [← ScForm.mk_toStructure q hq α, ← ScForm.mk_toStructure q hq β, mk_scWedge_mk, mk_scWedge_mk, scCast_mk,
    epWedge_comm]
  exact ScForm.mk_smul q hq _ _

/-- **Associativity**: `(α ∧ β) ∧ γ = α ∧ (β ∧ γ)`. -/
theorem scWedge_assoc (α : ScForm c k) (β : ScForm c l) (γ : ScForm c r) :
    scWedge c (k + l) r (scWedge c k l α β) γ =
      scCast c (Nat.add_assoc k l r).symm (scWedge c k (l + r) α (scWedge c l r β γ)) := by
  obtain ⟨q, hq⟩ := Quotient.exists_rep c
  rw [← ScForm.mk_toStructure q hq α, ← ScForm.mk_toStructure q hq β, ← ScForm.mk_toStructure q hq γ, mk_scWedge_mk,
    mk_scWedge_mk, mk_scWedge_mk, mk_scWedge_mk, scCast_mk, epWedge_assoc]

/-- The constant function `1`. -/
def scOne (c : PolyfoldClass Z) : ScForm c 0 := ScForm.mk c.out (Quotient.out_eq c) (epOne c.out.X)

/-- On every structure of the class `1` is the constant function `1`. -/
theorem scOne_eq_mk (q : PolyfoldStructure Z) (hq : (⟦q⟧ : PolyfoldClass Z) = c) :
    scOne c = ScForm.mk q hq (epOne q.X) := by
  obtain ⟨h, hh, hβ⟩ := ScForm.exists_iso (Quotient.out_eq c) hq
  rw [scOne, ScForm.mk_eq_mk_formsPush _ hq _ hh hβ]
  exact congrArg _ (formsPullback_epOne hh.choose)

/-- `β ∧ 1 = β`. -/
theorem scWedge_scOne (β : ScForm c l) : scWedge c l 0 β (scOne c) = β := by
  obtain ⟨q, hq⟩ := Quotient.exists_rep c
  rw [scOne_eq_mk q hq, ← ScForm.mk_toStructure q hq β, mk_scWedge_mk, epWedge_epOne]

/-- `1 ∧ β = β`. -/
theorem scOne_scWedge (β : ScForm c l) : scCast c (Nat.zero_add l) (scWedge c 0 l (scOne c) β) = β := by
  obtain ⟨q, hq⟩ := Quotient.exists_rep c
  rw [scOne_eq_mk q hq, ← ScForm.mk_toStructure q hq β, mk_scWedge_mk, scCast_mk, epOne_epWedge]

/-- `f^*1 = 1`. -/
theorem pullback_scOne {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} (f : ScMap c d) :
    ScMap.pullback f 0 (scOne d) = scOne c := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep c
  obtain ⟨q, hq⟩ := Quotient.exists_rep d
  obtain ⟨φ, rfl⟩ := ScMap.exists_rep f p hp q hq
  rw [scOne_eq_mk q hq, ScMap.pullback_mk, scOne_eq_mk p hp, formsPullback_epOne]

end Class

end GWMemoir.General
