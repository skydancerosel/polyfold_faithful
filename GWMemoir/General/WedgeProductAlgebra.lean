import GWMemoir.General.WedgeProductForms
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The differential graded algebra of the sc-differential forms on a polyfold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9: the products
`ev₁^*α₁ ∧ … ∧ ev_m^*α_m` of `m` forms of arbitrary degrees.  HWZ, *Polyfold and Fredholm Theory* (2021), §4.4, p. 198, and
§16.2: the graded differential algebra `Ω*_sc(Z, c)`.

The products of `m` factors are taken in the algebra `Ω*_sc(Z, c) = ⨁ₖ Ωᵏ_sc(Z, c)`; the part of degree `n` of such a
product is its component in `Ωⁿ_sc(Z, c)`.

## Main results

* `ScForms c`: the graded `ℝ`-algebra `Ω*_sc(Z, c)`, with `ofForm_mul_ofForm`, `ofForm_mul_comm`.
* `dForms`, `dForms_dForms`, **`dForms_mul`**: the differential, `d(ab) = da · b + ε(a) · db`, `ε = (-1)^{deg}`.
* `pullbackForms`: `f^*` as a homomorphism of algebras, with `dForms_pullbackForms`.
* `dForms_list_prod_eq_zero`: a product of closed forms is closed.
* **`exists_dForms_eq_of_prod`**: a product of closed forms changes by an exact form if exact forms are added to the factors.
* **`prod_ofFn_swap`**: exchanging two neighbouring factors of degrees `k` and `l` multiplies the product by `(-1)^{kl}`.
* `formPart_prod_ofFn`: the product of forms of degrees `kᵢ` has only a component of degree `∑ kᵢ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function
open Polyfold Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir.General

universe u

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z} {k l r : ℕ}

/-! ## 1. The graded algebra -/

instance scFormGMul (c : PolyfoldClass Z) : GradedMonoid.GMul fun k => ScForm c k := ⟨fun a b => scWedge c _ _ a b⟩

instance scFormGOne (c : PolyfoldClass Z) : GradedMonoid.GOne fun k => ScForm c k := ⟨scOne c⟩

private lemma mk_scWedge_assoc (α : ScForm c k) (β : ScForm c l) (γ : ScForm c r) :
    (GradedMonoid.mk (k + l + r) (scWedge c (k + l) r (scWedge c k l α β) γ) : GradedMonoid fun j => ScForm c j) =
      GradedMonoid.mk (k + (l + r)) (scWedge c k (l + r) α (scWedge c l r β γ)) := by
  rw [scWedge_assoc]; exact gradedMonoid_mk_scCast _ _

private lemma mk_scOne_scWedge (β : ScForm c l) :
    (GradedMonoid.mk (0 + l) (scWedge c 0 l (scOne c) β) : GradedMonoid fun j => ScForm c j) = GradedMonoid.mk l β :=
  (gradedMonoid_mk_scCast (Nat.zero_add l) _).symm.trans (congrArg (GradedMonoid.mk l) (scOne_scWedge β))

/-- **`Ω*_sc(Z, c)` is a graded semiring** under the wedge product. -/
instance scFormGSemiring (c : PolyfoldClass Z) : DirectSum.GSemiring fun k => ScForm c k where
  mul := GradedMonoid.GMul.mul
  mul_zero a := LinearMap.map_zero _
  zero_mul b := LinearMap.map_zero₂ _ b
  mul_add a b b' := LinearMap.map_add _ b b'
  add_mul a a' b := LinearMap.map_add₂ _ a a' b
  one := GradedMonoid.GOne.one
  one_mul := by
    rintro ⟨i, a⟩
    exact mk_scOne_scWedge a
  mul_one := by
    rintro ⟨i, a⟩
    exact congrArg (GradedMonoid.mk i) (scWedge_scOne a)
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨p, e⟩
    exact mk_scWedge_assoc a b e
  natCast n := n • scOne c
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n

private lemma mk_smul_scOne_scWedge (t : ℝ) (β : ScForm c l) :
    (GradedMonoid.mk (0 + l) (scWedge c 0 l (t • scOne c) β) : GradedMonoid fun j => ScForm c j) =
      GradedMonoid.mk l (t • β) := by
  rw [LinearMap.map_smul₂, ← LinearMap.map_smul]
  exact mk_scOne_scWedge (t • β)

/-- **`Ω*_sc(Z, c)` is a graded `ℝ`-algebra.** -/
instance scFormGAlgebra (c : PolyfoldClass Z) : DirectSum.GAlgebra ℝ fun k => ScForm c k where
  toFun := (LinearMap.toSpanSingleton ℝ _ (scOne c)).toAddMonoidHom
  map_one := one_smul ℝ (scOne c)
  map_mul s t := by
    change (GradedMonoid.mk 0 ((s * t) • scOne c) : GradedMonoid fun j => ScForm c j) =
      GradedMonoid.mk (0 + 0) (scWedge c 0 0 (s • scOne c) (t • scOne c))
    rw [mk_smul_scOne_scWedge, mul_smul]
  commutes t := by
    rintro ⟨i, x⟩
    change (GradedMonoid.mk (0 + i) (scWedge c 0 i (t • scOne c) x) : GradedMonoid fun j => ScForm c j) =
      GradedMonoid.mk (i + 0) (scWedge c i 0 x (t • scOne c))
    rw [mk_smul_scOne_scWedge, LinearMap.map_smul, scWedge_scOne]
    rfl
  smul_def t := by
    rintro ⟨i, x⟩
    exact (mk_smul_scOne_scWedge t x).symm

/-- **The algebra `Ω*_sc(Z, c) = ⨁ₖ Ωᵏ_sc(Z, c)`** of the sc-differential forms on the polyfold `(Z, c)`. -/
abbrev ScForms (c : PolyfoldClass Z) : Type (u + 1) := DirectSum ℕ fun k => ScForm c k

/-- A `k`-form as an element of `Ω*_sc(Z, c)`. -/
abbrev ofForm (c : PolyfoldClass Z) (k : ℕ) : ScForm c k →ₗ[ℝ] ScForms c := DirectSum.lof ℝ ℕ (fun k => ScForm c k) k

/-- The component of degree `k`. -/
abbrev formPart (c : PolyfoldClass Z) (k : ℕ) : ScForms c →ₗ[ℝ] ScForm c k :=
  DirectSum.component ℝ ℕ (fun k => ScForm c k) k

theorem formPart_ofForm (α : ScForm c k) : formPart c k (ofForm c k α) = α := DirectSum.component.lof_self ℝ _ _

theorem formPart_ofForm_ne (h : k ≠ l) (α : ScForm c k) : formPart c l (ofForm c k α) = 0 := by
  rw [formPart, DirectSum.component.of]
  exact dif_neg h

/-- The product of homogeneous elements is the wedge product. -/
theorem ofForm_mul_ofForm (α : ScForm c k) (β : ScForm c l) :
    ofForm c k α * ofForm c l β = ofForm c (k + l) (scWedge c k l α β) :=
  DirectSum.of_mul_of α β

theorem ofForm_scOne : ofForm c 0 (scOne c) = 1 := rfl

theorem ofForm_scCast {k' : ℕ} (h : k = k') (α : ScForm c k) : ofForm c k' (scCast c h α) = ofForm c k α :=
  DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_mk_scCast h α)

/-- **Graded commutativity**: `αβ = (-1)^{kl} βα`. -/
theorem ofForm_mul_comm (α : ScForm c k) (β : ScForm c l) :
    ofForm c k α * ofForm c l β = ((-1 : ℝ) ^ (k * l)) • (ofForm c l β * ofForm c k α) := by
  rw [ofForm_mul_ofForm, ofForm_mul_ofForm, scWedge_comm, map_smul, ofForm_scCast]

/-! ## 2. The differential -/

/-- **The differential of `Ω*_sc(Z, c)`.** -/
def dForms (c : PolyfoldClass Z) : ScForms c →ₗ[ℝ] ScForms c :=
  DirectSum.toModule ℝ ℕ _ fun k => (ofForm c (k + 1)).comp ScForm.d

theorem dForms_ofForm (α : ScForm c k) : dForms c (ofForm c k α) = ofForm c (k + 1) (ScForm.d α) :=
  DirectSum.toModule_lof ℝ _ _

theorem dForms_dForms (x : ScForms c) : dForms c (dForms c x) = 0 := by
  have h : (dForms c).comp (dForms c) = 0 := DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [dForms_ofForm, dForms_ofForm, ScForm.d_d, map_zero]
  exact LinearMap.congr_fun h x

/-- The component of degree `k + 1` of `dx` is `d` of the component of degree `k`. -/
theorem formPart_dForms (x : ScForms c) : formPart c (k + 1) (dForms c x) = ScForm.d (formPart c k x) := by
  have h : (formPart c (k + 1)).comp (dForms c) = ScForm.d.comp (formPart c k) :=
    DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
      simp only [LinearMap.comp_apply]
      rw [dForms_ofForm]
      by_cases hj : j = k
      · subst hj; rw [formPart_ofForm, formPart_ofForm]
      · rw [formPart_ofForm_ne (by omega), formPart_ofForm_ne hj, map_zero]
  exact LinearMap.congr_fun h x

theorem formPart_zero_dForms (x : ScForms c) : formPart c 0 (dForms c x) = 0 := by
  have h : (formPart c 0).comp (dForms c) = 0 := DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [dForms_ofForm, formPart_ofForm_ne (by omega)]
  exact LinearMap.congr_fun h x

/-- The sign `ε = (-1)^{deg}`. -/
def signForms (c : PolyfoldClass Z) : ScForms c →ₗ[ℝ] ScForms c :=
  DirectSum.toModule ℝ ℕ _ fun k => ((-1 : ℝ) ^ k) • ofForm c k

theorem signForms_ofForm (α : ScForm c k) : signForms c (ofForm c k α) = ((-1 : ℝ) ^ k) • ofForm c k α :=
  DirectSum.toModule_lof ℝ _ _

theorem signForms_signForms (x : ScForms c) : signForms c (signForms c x) = x := by
  have h : (signForms c).comp (signForms c) = LinearMap.id := DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [signForms_ofForm, map_smul, signForms_ofForm, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact LinearMap.congr_fun h x

theorem dForms_signForms (x : ScForms c) : dForms c (signForms c x) = (-1 : ℝ) • signForms c (dForms c x) := by
  have h : (dForms c).comp (signForms c) = (-1 : ℝ) • (signForms c).comp (dForms c) :=
    DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [signForms_ofForm, map_smul, dForms_ofForm, signForms_ofForm, smul_smul, pow_succ]
      congr 1
      ring
  exact LinearMap.congr_fun h x

/-- **The Leibniz rule** `d(ab) = da · b + ε(a) · db` on `Ω*_sc(Z, c)`. -/
theorem dForms_mul (x y : ScForms c) : dForms c (x * y) = dForms c x * y + signForms c x * dForms c y := by
  have h : (LinearMap.mul ℝ (ScForms c)).compr₂ (dForms c) =
      (LinearMap.mul ℝ (ScForms c)).comp (dForms c) +
        (LinearMap.mul ℝ (ScForms c)).compl₁₂ (signForms c) (dForms c) :=
    DirectSum.linearMap_ext ℝ fun i => LinearMap.ext fun α => DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun β => by
      change dForms c (ofForm c i α * ofForm c j β) =
        dForms c (ofForm c i α) * ofForm c j β + signForms c (ofForm c i α) * dForms c (ofForm c j β)
      rw [ofForm_mul_ofForm, dForms_ofForm, d_scWedge, map_add, ofForm_scCast, map_smul, dForms_ofForm, dForms_ofForm,
        signForms_ofForm, smul_mul_assoc, ofForm_mul_ofForm, ofForm_mul_ofForm]
      rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem dForms_one : dForms c 1 = 0 := by
  have h := dForms_mul (c := c) 1 1
  have h1 : signForms c 1 = 1 := by
    rw [← ofForm_scOne, signForms_ofForm, pow_zero, one_smul]
  rw [h1, mul_one, mul_one, one_mul] at h
  exact left_eq_add.1 h

/-! ## 3. Products of closed forms -/

/-- **A product of closed forms is closed.** -/
theorem dForms_mul_eq_zero {x y : ScForms c} (hx : dForms c x = 0) (hy : dForms c y = 0) : dForms c (x * y) = 0 := by
  rw [dForms_mul, hx, hy, zero_mul, mul_zero, add_zero]

theorem dForms_list_prod_eq_zero (L : List (ScForms c)) (h : ∀ x ∈ L, dForms c x = 0) : dForms c L.prod = 0 := by
  induction L with
  | nil => exact dForms_one
  | cons x L ih =>
    rw [List.prod_cons]
    exact dForms_mul_eq_zero (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- `m` closed forms have a closed product. -/
theorem dForms_prod_ofFn_eq_zero {m : ℕ} (a : Fin m → ScForms c) (h : ∀ i, dForms c (a i) = 0) :
    dForms c (List.ofFn a).prod = 0 :=
  dForms_list_prod_eq_zero _ fun _ hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h i

/-- The product of an exact form and a closed form is exact. -/
theorem dForms_mul_of_closed_right (η : ScForms c) {y : ScForms c} (hy : dForms c y = 0) :
    dForms c (η * y) = dForms c η * y := by
  rw [dForms_mul, hy, mul_zero, add_zero]

/-- The product of a closed form and an exact form is exact. -/
theorem dForms_signForms_mul {x : ScForms c} (hx : dForms c x = 0) (η : ScForms c) :
    dForms c (signForms c x * η) = x * dForms c η := by
  rw [dForms_mul, dForms_signForms, hx, map_zero, smul_zero, zero_mul, zero_add, signForms_signForms]

/-- **The class of a product depends only on the classes of the factors**: if exact forms are added to the closed forms
`b₁, …, b_m`, the product `b₁ ⋯ b_m` changes by an exact form. -/
theorem exists_dForms_eq_of_prod {m : ℕ} (b η : Fin m → ScForms c) (hb : ∀ i, dForms c (b i) = 0) :
    ∃ θ, (List.ofFn fun i => b i + dForms c (η i)).prod = (List.ofFn b).prod + dForms c θ := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨θ, hθ⟩ := ih (fun i => b i.succ) (fun i => η i.succ) fun i => hb i.succ
    have hP : dForms c (List.ofFn fun i : Fin m => b i.succ).prod = 0 :=
      dForms_prod_ofFn_eq_zero _ fun i => hb i.succ
    have hP' : dForms c (List.ofFn fun i : Fin m => b i.succ + dForms c (η i.succ)).prod = 0 :=
      dForms_prod_ofFn_eq_zero _ fun i => by rw [map_add, hb, dForms_dForms, add_zero]
    refine ⟨signForms c (b 0) * θ + η 0 * (List.ofFn fun i : Fin m => b i.succ + dForms c (η i.succ)).prod, ?_⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, map_add, dForms_signForms_mul (hb 0),
      dForms_mul_of_closed_right _ hP', add_mul, ← add_assoc]
    congr 1
    rw [hθ, mul_add]

/-! ## 4. The exchange of two factors and the degree -/

/-- Exchanging two neighbouring factors which commute up to the scalar `s` multiplies the product by `s`. -/
theorem prod_ofFn_swap_of_comm {A : Type*} [Semiring A] [Algebra ℝ A] (s : ℝ) :
    ∀ {m : ℕ} (a : Fin m → A) (i : ℕ) (hi : i + 1 < m),
      a ⟨i, by omega⟩ * a ⟨i + 1, hi⟩ = s • (a ⟨i + 1, hi⟩ * a ⟨i, by omega⟩) →
      (List.ofFn a).prod = s • (List.ofFn fun j => a (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)).prod
  | 0, _, _, hi, _ => absurd hi (by omega)
  | 1, _, _, hi, _ => absurd hi (by omega)
  | m + 2, a, 0, _, h => by
    have e0 : Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, by omega⟩ 0 = 1 := Equiv.swap_apply_left _ _
    have e1 : Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, by omega⟩ (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
    have e2 : ∀ j : Fin m, Equiv.swap (⟨0, by omega⟩ : Fin (m + 2)) ⟨0 + 1, by omega⟩ j.succ.succ = j.succ.succ :=
      fun j => Equiv.swap_apply_of_ne_of_ne (fun h => by simpa using congrArg Fin.val h)
        (fun h => by simpa using congrArg Fin.val h)
    simp only [List.ofFn_succ, List.prod_cons, e0, e1, e2]
    rw [← mul_assoc, ← mul_assoc, ← smul_mul_assoc]
    exact congrArg (· * _) h
  | m + 2, a, i + 1, hi, h => by
    have key := prod_ofFn_swap_of_comm s (fun j : Fin (m + 1) => a j.succ) i (by omega) h
    have e0 : Equiv.swap (⟨i + 1, by omega⟩ : Fin (m + 2)) ⟨i + 1 + 1, hi⟩ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (fun h => by simpa using congrArg Fin.val h)
        (fun h => by simpa using congrArg Fin.val h)
    have e1 : ∀ j : Fin (m + 1), Equiv.swap (⟨i + 1, by omega⟩ : Fin (m + 2)) ⟨i + 1 + 1, hi⟩ j.succ =
        (Equiv.swap (⟨i, by omega⟩ : Fin (m + 1)) ⟨i + 1, by omega⟩ j).succ := fun j =>
      ((Fin.succ_injective (m + 1)).swap_apply ⟨i, by omega⟩ ⟨i + 1, by omega⟩ j)
    have hS : ∀ b : Fin (m + 2) → A, (List.ofFn b).prod = b 0 * (List.ofFn fun j => b j.succ).prod := fun b => by
      rw [List.ofFn_succ, List.prod_cons]
    rw [hS a, hS, key, mul_smul_comm]
    simp only [e0, e1]

/-- **Exchanging two neighbouring factors of degrees `k` and `l` multiplies a product of forms by `(-1)^{kl}`.** -/
theorem prod_ofFn_swap {m : ℕ} (d : Fin m → ℕ) (α : ∀ i, ScForm c (d i)) (i : ℕ) (hi : i + 1 < m) :
    (List.ofFn fun j => ofForm c (d j) (α j)).prod = ((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) •
      (List.ofFn fun j => ofForm c (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))
        (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))).prod :=
  prod_ofFn_swap_of_comm _ (fun j => ofForm c (d j) (α j)) i hi (ofForm_mul_comm _ _)

/-- **The product of forms of degrees `k₁, …, k_m` is a form of degree `k₁ + … + k_m`.** -/
theorem exists_prod_ofFn_eq_ofForm {m : ℕ} (d : Fin m → ℕ) (α : ∀ i, ScForm c (d i)) :
    ∃ β, (List.ofFn fun i => ofForm c (d i) (α i)).prod = ofForm c (∑ i, d i) β := by
  induction m with
  | zero => exact ⟨scOne c, by simp; rfl⟩
  | succ m ih =>
    obtain ⟨β, hβ⟩ := ih (fun i => d i.succ) fun i => α i.succ
    refine ⟨scCast c (Fin.sum_univ_succ d).symm (scWedge c _ _ (α 0) β), ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hβ, ofForm_mul_ofForm, ofForm_scCast]

/-- The components of the other degrees vanish. -/
theorem formPart_prod_ofFn {m : ℕ} (d : Fin m → ℕ) (α : ∀ i, ScForm c (d i)) {n : ℕ} (hn : ∑ i, d i ≠ n) :
    formPart c n (List.ofFn fun i => ofForm c (d i) (α i)).prod = 0 := by
  obtain ⟨β, hβ⟩ := exists_prod_ofFn_eq_ofForm d α
  rw [hβ, formPart_ofForm_ne hn]

/-! ## 5. The pull-back -/

section Pullback

variable {W : Type u} [TopologicalSpace W] {e : PolyfoldClass W}

/-- **The pull-back `f^* : Ω*_sc(W, e) → Ω*_sc(Z, c)`** by an sc-smooth map `f`, a homomorphism of algebras. -/
def pullbackForms (f : ScMap c e) : ScForms e →ₐ[ℝ] ScForms c :=
  DirectSum.toAlgebra ℝ (fun k => ScForm e k) (fun k => (ofForm c k).comp (ScMap.pullback f k))
    (congrArg (ofForm c 0) (pullback_scOne f)) fun {i j} a b =>
      (congrArg (ofForm c (i + j)) (pullback_scWedge f a b)).trans (ofForm_mul_ofForm _ _).symm

theorem pullbackForms_ofForm (f : ScMap c e) (α : ScForm e k) :
    pullbackForms f (ofForm e k α) = ofForm c k (ScMap.pullback f k α) :=
  DirectSum.toModule_lof ℝ (φ := fun k => (ofForm c k).comp (ScMap.pullback f k)) _ _

/-- The components of the pull-back are the pull-backs of the components. -/
theorem formPart_pullbackForms (f : ScMap c e) (x : ScForms e) :
    formPart c k (pullbackForms f x) = ScMap.pullback f k (formPart e k x) := by
  have h : (formPart c k).comp (pullbackForms f).toLinearMap = (ScMap.pullback f k).comp (formPart e k) :=
    DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
      change formPart c k (pullbackForms f (ofForm e j α)) = ScMap.pullback f k (formPart e k (ofForm e j α))
      rw [pullbackForms_ofForm]
      by_cases hj : j = k
      · subst hj; rw [formPart_ofForm, formPart_ofForm]
      · rw [formPart_ofForm_ne hj, formPart_ofForm_ne hj, map_zero]
  exact LinearMap.congr_fun h x

/-- `d f^* = f^* d`. -/
theorem dForms_pullbackForms (f : ScMap c e) (x : ScForms e) :
    dForms c (pullbackForms f x) = pullbackForms f (dForms e x) := by
  have h : (dForms c).comp (pullbackForms f).toLinearMap = (pullbackForms f).toLinearMap.comp (dForms e) :=
    DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun α => by
      change dForms c (pullbackForms f (ofForm e j α)) = pullbackForms f (dForms e (ofForm e j α))
      rw [pullbackForms_ofForm, dForms_ofForm, dForms_ofForm, pullbackForms_ofForm]
      exact congrArg _ (LinearMap.congr_fun (ScMap.d_comp_pullback f j) α)
  exact LinearMap.congr_fun h x

/-- `f^*` of a product of `m` forms is the product of their pull-backs. -/
theorem pullbackForms_prod_ofFn (f : ScMap c e) {m : ℕ} (a : Fin m → ScForms e) :
    pullbackForms f (List.ofFn a).prod = (List.ofFn fun i => pullbackForms f (a i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

end Pullback

end GWMemoir.General
