import GWMemoir.General.WedgeProductAlgebra
import Mathlib.LinearAlgebra.Multilinear.DirectSum

/-!
# Products of cohomology classes of sc-differential forms and multilinear functionals

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9: the invariants are the
multilinear maps `(α₁, …, α_m) ↦ ∫ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on cohomology, super-symmetric with respect to the grading by
even and odd forms.

Let `p₁, …, p_m : (Z, c) → (W, b)` be sc-smooth maps of polyfolds, for instance the projections `Q^m → Q`.  A linear
functional `Ψ` on the closed `n`-forms of `Z` which vanishes on the exact ones defines a multilinear form on `H^*(W)`, with
value `Ψ(p₁^*α₁ ∧ … ∧ p_m^*α_m)` on the classes of closed forms `α_i` of degrees `d_i`.

## Main results

* `exactScForms`, `ScCohomology c k`, `scClassOf`, `TotalScCohomology c`: the cohomology of the sc-differential forms.
* **`productForm p n α`**: the component of degree `n` of `p₁^*α₁ ∧ … ∧ p_m^*α_m`; it is the product if `∑ d_i = n`
  (`ofForm_productForm`) and `0` otherwise (`productForm_eq_zero`); **`d_productForm`**: it is closed for closed `α_i`;
  **`productForm_sub_mem_exact`**: its class depends only on the classes of the `α_i`; `productForm_mem_exact`: it is exact if
  one of the closed forms `α_i` is exact.
* **`pullback_productForm`**: `f^*(p₁^*α₁ ∧ … ∧ p_m^*α_m) = f₁^*α₁ ∧ … ∧ f_m^*α_m` if `f_i^* = f^* p_i^*`.
* **`exists_multilinear`**: the multilinear form of `Ψ` on `H^*(W)`; `multilinear_ext_scClass`: it is unique.
* **`productForm_swap`**: exchanging two neighbouring forms `α_i`, `α_{i+1}` together with the maps `p_i`, `p_{i+1}` gives the
  sign `(-1)^{d_i d_{i+1}}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function
open Polyfold Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. The cohomology of the sc-differential forms -/

section Cohomology

variable {Z : Type u} [TopologicalSpace Z] (c : PolyfoldClass Z)

/-- The exact sc-forms of degree `n`; `0` for `n = 0`. -/
def exactScForms : ∀ n : ℕ, Submodule ℝ (ScForm c n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (ScForm.d (c := c) (k := n))

/-- The closed sc-forms of degree `n`. -/
abbrev closedScForms (n : ℕ) : Submodule ℝ (ScForm c n) := LinearMap.ker (ScForm.d (c := c) (k := n))

/-- **The de Rham cohomology `Hⁿ(Z, c)` of the sc-differential forms** on a polyfold. -/
def ScCohomology (n : ℕ) : Type _ := closedScForms c n ⧸ (exactScForms c n).comap (closedScForms c n).subtype

instance (n : ℕ) : AddCommGroup (ScCohomology c n) :=
  inferInstanceAs (AddCommGroup (closedScForms c n ⧸ (exactScForms c n).comap (closedScForms c n).subtype))

instance (n : ℕ) : Module ℝ (ScCohomology c n) :=
  inferInstanceAs (Module ℝ (closedScForms c n ⧸ (exactScForms c n).comap (closedScForms c n).subtype))

/-- The class of a closed sc-form. -/
def scClassOf (n : ℕ) : closedScForms c n →ₗ[ℝ] ScCohomology c n :=
  ((exactScForms c n).comap (closedScForms c n).subtype).mkQ

theorem scClassOf_surjective (n : ℕ) : Surjective (scClassOf c n) := Submodule.mkQ_surjective _

variable {c} in
theorem scClassOf_eq_iff {n : ℕ} {α β : closedScForms c n} :
    scClassOf c n α = scClassOf c n β ↔ α.1 - β.1 ∈ exactScForms c n := Submodule.Quotient.eq _

/-- `H^*(Z, c) = ⨁ₙ Hⁿ(Z, c)`. -/
abbrev TotalScCohomology : Type _ := DirectSum ℕ fun n => ScCohomology c n

/-- The class of a closed form of degree `n` as an element of `H^*(Z, c)`. -/
def totalScClass (n : ℕ) : closedScForms c n →ₗ[ℝ] TotalScCohomology c :=
  (DirectSum.lof ℝ ℕ (fun n => ScCohomology c n) n).comp (scClassOf c n)

variable {c}

theorem formPart_dForms_mem (n : ℕ) (x : ScForms c) : formPart c n (dForms c x) ∈ exactScForms c n := by
  cases n with
  | zero => exact (Submodule.mem_bot ℝ).2 (formPart_zero_dForms x)
  | succ n => exact ⟨formPart c n x, (formPart_dForms x).symm⟩

theorem exists_dForms_of_mem_exact {n : ℕ} {α : ScForm c n} (h : α ∈ exactScForms c n) :
    ∃ η, dForms c η = ofForm c n α := by
  cases n with
  | zero => exact ⟨0, by rw [(Submodule.mem_bot ℝ).1 h, map_zero, map_zero]⟩
  | succ n =>
    obtain ⟨η, rfl⟩ := h
    exact ⟨ofForm c n η, dForms_ofForm η⟩

theorem dForms_ofForm_closed {n : ℕ} (α : closedScForms c n) : dForms c (ofForm c n α.1) = 0 := by
  rw [dForms_ofForm, LinearMap.mem_ker.1 α.2, map_zero]

end Cohomology

/-! ## 2. The product `p₁^*α₁ ∧ … ∧ p_m^*α_m` -/

section Product

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z} {W : Type u} [TopologicalSpace W] {b : PolyfoldClass W}
  {m : ℕ} (p : Fin m → ScMap c b)

/-- The product `p₁^*x₁ ⋯ p_m^*x_m` in the algebra of forms, multilinear in the `x_i`. -/
def productMultilinear : MultilinearMap ℝ (fun _ : Fin m => ScForms b) (ScForms c) :=
  (MultilinearMap.mkPiAlgebraFin ℝ m (ScForms c)).compLinearMap fun i => (pullbackForms (p i)).toLinearMap

theorem productMultilinear_apply (x : Fin m → ScForms b) :
    productMultilinear p x = (List.ofFn fun i => pullbackForms (p i) (x i)).prod :=
  MultilinearMap.mkPiAlgebraFin_apply (R := ℝ) (A := ScForms c) _

/-- A product of closed forms is closed. -/
theorem dForms_productMultilinear {x : Fin m → ScForms b} (hx : ∀ i, dForms b (x i) = 0) :
    dForms c (productMultilinear p x) = 0 := by
  rw [productMultilinear_apply]
  exact dForms_prod_ofFn_eq_zero _ fun i => by rw [dForms_pullbackForms, hx, map_zero]

/-- The class of the product depends only on the classes of the factors. -/
theorem exists_productMultilinear_add {x : Fin m → ScForms b} (hx : ∀ i, dForms b (x i) = 0) (η : Fin m → ScForms b) :
    ∃ θ, productMultilinear p (fun i => x i + dForms b (η i)) = productMultilinear p x + dForms c θ := by
  obtain ⟨θ, hθ⟩ := exists_dForms_eq_of_prod (fun i => pullbackForms (p i) (x i))
    (fun i => pullbackForms (p i) (η i)) fun i => by rw [dForms_pullbackForms, hx, map_zero]
  refine ⟨θ, ?_⟩
  rw [productMultilinear_apply, productMultilinear_apply, ← hθ]
  simp only [map_add, dForms_pullbackForms]

variable {d : Fin m → ℕ}

/-- **The form `p₁^*α₁ ∧ … ∧ p_m^*α_m` on `Z`** for forms `α_i` of degrees `d_i` on `W`: the component of degree `n`, that is,
the product itself if `d₁ + … + d_m = n`, and `0` otherwise. -/
def productForm (n : ℕ) (α : ∀ i, ScForm b (d i)) : ScForm c n :=
  formPart c n (productMultilinear p fun i => ofForm b (d i) (α i))

private lemma productMultilinear_ofForm (α : ∀ i, ScForm b (d i)) :
    productMultilinear p (fun i => ofForm b (d i) (α i)) =
      (List.ofFn fun i => ofForm c (d i) (ScMap.pullback (p i) (d i) (α i))).prod := by
  rw [productMultilinear_apply]
  simp only [pullbackForms_ofForm]

/-- If `d₁ + … + d_m = n`, then `productForm` is the product of the forms `p_i^*α_i`. -/
theorem ofForm_productForm {n : ℕ} (hn : ∑ i, d i = n) (α : ∀ i, ScForm b (d i)) :
    ofForm c n (productForm p n α) = (List.ofFn fun i => ofForm c (d i) (ScMap.pullback (p i) (d i) (α i))).prod := by
  unfold productForm
  rw [productMultilinear_ofForm]
  obtain ⟨β, hβ⟩ := exists_prod_ofFn_eq_ofForm d fun i => ScMap.pullback (p i) (d i) (α i)
  subst hn
  rw [hβ, formPart_ofForm]

/-- If `d₁ + … + d_m ≠ n`, the component of degree `n` vanishes. -/
theorem productForm_eq_zero {n : ℕ} (hn : ∑ i, d i ≠ n) (α : ∀ i, ScForm b (d i)) : productForm p n α = 0 := by
  unfold productForm
  rw [productMultilinear_ofForm]
  exact formPart_prod_ofFn d _ hn

/-- **`p₁^*α₁ ∧ … ∧ p_m^*α_m` is closed for closed forms `α_i`.** -/
theorem d_productForm (n : ℕ) (α : ∀ i, closedScForms b (d i)) : ScForm.d (productForm p n fun i => (α i).1) = 0 := by
  unfold productForm
  rw [← formPart_dForms, dForms_productMultilinear _ fun i => dForms_ofForm_closed (α i), map_zero]

/-- The closed form `p₁^*α₁ ∧ … ∧ p_m^*α_m`. -/
def closedProductForm (n : ℕ) (α : ∀ i, closedScForms b (d i)) : closedScForms c n :=
  ⟨productForm p n fun i => (α i).1, LinearMap.mem_ker.2 (d_productForm p n α)⟩

/-- **The class of `p₁^*α₁ ∧ … ∧ p_m^*α_m` depends only on the classes of the `α_i`.** -/
theorem productForm_sub_mem_exact (n : ℕ) {α β : ∀ i, closedScForms b (d i)}
    (e : ∀ i, (α i).1 - (β i).1 ∈ exactScForms b (d i)) :
    productForm p n (fun i => (α i).1) - productForm p n (fun i => (β i).1) ∈ exactScForms c n := by
  choose η hη using fun i => exists_dForms_of_mem_exact (e i)
  obtain ⟨θ, hθ⟩ := exists_productMultilinear_add p (fun i => dForms_ofForm_closed (β i)) η
  have h1 : (fun i => ofForm b (d i) (α i).1) = fun i => ofForm b (d i) (β i).1 + dForms b (η i) := by
    funext i; rw [hη, map_sub, add_sub_cancel]
  unfold productForm
  rw [h1, hθ, map_add, add_sub_cancel_left]
  exact formPart_dForms_mem n θ

/-- **If the `α_i` are closed and one of them is exact, then `p₁^*α₁ ∧ … ∧ p_m^*α_m` is exact.** -/
theorem productForm_mem_exact (n : ℕ) (α : ∀ i, closedScForms b (d i)) (i : Fin m) (hi : (α i).1 ∈ exactScForms b (d i)) :
    productForm p n (fun i => (α i).1) ∈ exactScForms c n := by
  have key := productForm_sub_mem_exact p n (α := α) (β := Function.update α i 0) fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Submodule.coe_zero, sub_zero]
      exact hi
    · rw [Function.update_of_ne hj, sub_self]
      exact Submodule.zero_mem _
  have h0 : productForm p n (fun j => (Function.update α i 0 j).1) = 0 := by
    unfold productForm
    refine (congrArg _ (MultilinearMap.map_coord_zero _ i ?_)).trans (map_zero _)
    change ofForm b (d i) (Function.update α i 0 i).1 = 0
    rw [Function.update_self, Submodule.coe_zero, map_zero]
  rwa [h0, sub_zero] at key

/-- **The pull-back**: `f^*(p₁^*α₁ ∧ … ∧ p_m^*α_m) = f₁^*α₁ ∧ … ∧ f_m^*α_m` for maps `f`, `f_i` with `f_i^* = f^* p_i^*`, that
is, `f_i = p_i ∘ f`. -/
theorem pullback_productForm {Z' : Type u} [TopologicalSpace Z'] {c' : PolyfoldClass Z'} (f : ScMap c' c)
    (f' : Fin m → ScMap c' b) (hf : ∀ i k, ScMap.pullback (f' i) k = (ScMap.pullback f k).comp (ScMap.pullback (p i) k))
    (n : ℕ) (α : ∀ i, ScForm b (d i)) : ScMap.pullback f n (productForm p n α) = productForm f' n α := by
  unfold productForm
  rw [← formPart_pullbackForms, productMultilinear_ofForm, productMultilinear_ofForm, pullbackForms_prod_ofFn]
  simp only [pullbackForms_ofForm, hf, LinearMap.comp_apply]

/-- The product depends only on the forms `p_i^*α_i`. -/
theorem productForm_congr {p p' : Fin m → ScMap c b} {α : ∀ i, ScForm b (d i)}
    (e : ∀ i, ScMap.pullback (p i) (d i) (α i) = ScMap.pullback (p' i) (d i) (α i)) (n : ℕ) :
    productForm p n α = productForm p' n α := by
  unfold productForm
  rw [productMultilinear_ofForm, productMultilinear_ofForm]
  simp only [e]

/-- **The exchange of two neighbouring factors**: if `α_i` and `α_{i+1}` are exchanged together with `p_i` and `p_{i+1}`, the
product is multiplied by `(-1)^{d_i d_{i+1}}`. -/
theorem productForm_swap (n : ℕ) (α : ∀ i, ScForm b (d i)) (i : ℕ) (hi : i + 1 < m) :
    productForm p n α = ((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) •
      productForm (fun j => p (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) n
        fun j => α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j) := by
  unfold productForm
  rw [productMultilinear_ofForm, productMultilinear_ofForm,
    prod_ofFn_swap d (fun j => ScMap.pullback (p j) (d j) (α j)) i hi, map_smul]

end Product

/-! ## 3. The multilinear form of a functional on closed forms -/

section Multilinear

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z} {W : Type u} [TopologicalSpace W] {b : PolyfoldClass W}
  {m : ℕ} (p : Fin m → ScMap c b)

/-- A linear choice of closed forms in the classes. -/
private lemma exists_section (k : ℕ) : ∃ s : ScCohomology b k →ₗ[ℝ] closedScForms b k,
    (scClassOf b k).comp s = LinearMap.id :=
  (scClassOf b k).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (scClassOf_surjective b k))

variable (b) in
/-- The chosen representatives. -/
private def representatives : TotalScCohomology b →ₗ[ℝ] ScForms b :=
  DirectSum.toModule ℝ ℕ _ fun k => (ofForm b k).comp ((closedScForms b k).subtype.comp (exists_section (b := b) k).choose)

private lemma representatives_totalScClass {k : ℕ} (α : closedScForms b k) :
    representatives b (totalScClass b k α) = ofForm b k ((exists_section (b := b) k).choose (scClassOf b k α)).1 :=
  DirectSum.toModule_lof ℝ _ _

private lemma dForms_representatives (x : TotalScCohomology b) : dForms b (representatives b x) = 0 := by
  have e : (dForms b).comp (representatives b) = 0 := DirectSum.linearMap_ext ℝ fun k => LinearMap.ext fun a => by
    obtain ⟨α, rfl⟩ := scClassOf_surjective b k a
    exact (congrArg (dForms b) (representatives_totalScClass α)).trans (dForms_ofForm_closed _)
  exact LinearMap.congr_fun e x

/-- The multilinear map from classes to closed `n`-forms, for the chosen representatives. -/
private def closedProduct (n : ℕ) : MultilinearMap ℝ (fun _ : Fin m => TotalScCohomology b) (closedScForms c n) :=
  ((formPart c n).compMultilinearMap ((productMultilinear p).compLinearMap fun _ => representatives b)).codRestrict _
    fun v => by
      refine LinearMap.mem_ker.2 ?_
      change ScForm.d (formPart c n (productMultilinear p fun i => representatives b (v i))) = 0
      rw [← formPart_dForms, dForms_productMultilinear _ fun i => dForms_representatives (v i), map_zero]

private lemma closedProduct_totalScClass (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedScForms b (d i)) :
    (closedProduct p n fun i => totalScClass b (d i) (α i)).1 = productForm p n fun i =>
      ((exists_section (b := b) (d i)).choose (scClassOf b (d i) (α i))).1 := by
  change formPart c n (productMultilinear p fun i => representatives b (totalScClass b (d i) (α i))) = _
  simp only [representatives_totalScClass]
  rfl

/-- **The multilinear form of a functional.**  Let `Ψ` be a linear functional on the closed `n`-forms on `Z` which vanishes on
the exact ones.  There is a multilinear form `Φ` on `H^*(W)` with `Φ([α₁], …, [α_m]) = Ψ(p₁^*α₁ ∧ … ∧ p_m^*α_m)` for all closed
forms `α₁, …, α_m` on `W`. -/
theorem exists_multilinear {n : ℕ} (Ψ : closedScForms c n →ₗ[ℝ] ℝ) (hΨ : ∀ τ : closedScForms c n, τ.1 ∈ exactScForms c n → Ψ τ = 0) :
    ∃ Φ : MultilinearMap ℝ (fun _ : Fin m => TotalScCohomology b) ℝ,
      ∀ (d : Fin m → ℕ) (α : ∀ i, closedScForms b (d i)),
        Φ (fun i => totalScClass b (d i) (α i)) = Ψ (closedProductForm p n α) := by
  refine ⟨Ψ.compMultilinearMap (closedProduct p n), fun d α => ?_⟩
  change Ψ (closedProduct p n fun i => totalScClass b (d i) (α i)) = _
  rw [← sub_eq_zero, ← map_sub]
  refine hΨ _ ?_
  rw [Submodule.coe_sub, closedProduct_totalScClass]
  exact productForm_sub_mem_exact p n fun i => scClassOf_eq_iff.1
    (LinearMap.congr_fun (exists_section (b := b) (d i)).choose_spec (scClassOf b (d i) (α i)))

/-- Two multilinear forms on `H^*(W)` which agree on the classes of forms of pure degree are equal. -/
theorem multilinear_ext_scClass {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalScCohomology b) ℝ}
    (e : ∀ (d : Fin m → ℕ) (α : ∀ i, closedScForms b (d i)),
      Φ (fun i => totalScClass b (d i) (α i)) = Φ' fun i => totalScClass b (d i) (α i)) : Φ = Φ' := by
  refine MultilinearMap.directSum_ext fun d => MultilinearMap.ext fun a => ?_
  choose α hα using fun i => scClassOf_surjective b (d i) (a i)
  obtain rfl : (fun i => scClassOf b (d i) (α i)) = a := funext hα
  exact e d α

end Multilinear

end GWMemoir.General
