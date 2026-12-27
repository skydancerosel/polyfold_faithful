import Polyfold.Chapter15.RestrictedClassOpen

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §15.3: proofs of
**Theorem 15.3.7** (General Position), "From local to global", p. 696, and of **Theorem 15.3.9**
(Transversal Extension Theorem), steps (c)–(d), pp. 698–699.

# Relative general position with parameter families from a prescribed class

## The text, paraphrased

Steps (c)–(d) of the proof of Theorem 15.3.9 take parameter families `t ↦ Λ_t` with domain
support away from `∂X`, finitely many of which fill the cokernels along the compact set
`|supp(Λ₀ ∘ f)|`, and `Λ̃ = Λ₀ ⊕ Λ_t` for a small regular `t`.

## What is formalized (namespace `Polyfold.SBLocalization`)

The only operations on the families are sums, so the argument stays inside every class of
sc⁺-multisections which is closed under `⊕`.

* `IsFamilyClass 𝓕`: a property of linear families of sc⁺-multisections which holds for the
  empty family and passes to sums.
* **`exists_family_of_compact`** ("From local to global"): if `T ⊆ supp(Λ₀ ∘ f)` has compact
  orbit set and at *each point* `x ∈ T` some family in `𝓕` has (15.1) relative to `Λ₀` at `x`,
  then one family in `𝓕` has it at all points of `T`.
* `IsPerturbationClass 𝒢`: a class of sc⁺-multisections with the trivial one, closed under `⊕`.
* `HasClassFamilyAt 𝒢 f Λ₀ N U g x`: a linear family in `𝒢` with `N(Λ_t) ≤ c |t|₁ g`,
  `dom-supp(Λ_t) ⊆ U` and (15.1) relative to `Λ₀` at the point `x`.
* **`generalPosition_class_relative`**: steps (c)–(d) for a class `𝒢` and a subset `Z` of `X`
  in place of `∂X`: from general position of `(f, Λ₀)` along `supp(Λ₀ ∘ f) ∩ Z` and families of `𝒢`
  at the other points of `supp(Λ₀ ∘ f)` one gets `Λ₁ ∈ 𝒢`, trivial on a neighbourhood of `Z`,
  such that `Λ₀ ⊕ Λ₁` has all properties of the text.  Structurability is not used and not
  claimed.
* `smulFam`, `isLinearFamily_smulFam`: `t ↦ tΛ` is a linear family; with it a class closed
  under constant multiples has families as soon as it has multisections.
* `isPerturbationClass_isScPlusMultisection`, `hasClassFamilyAt_of_seeds`,
  **`generalPosition_scPlus_relative`**: the class of all sc⁺-multisections satisfies the
  hypotheses, by the atomic families of the proof of Theorem 15.3.7.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter MeasureTheory

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle MPolyfold

variable {A : SEP.{u}}

/-! ### Classes of families -/

/-- **A class of parameter families** (the families `t ↦ Λ_t` of the proof of Theorem 15.3.7,
pp. 694–696): a property of linear families of sc⁺-multisections which holds for the family
without parameters and passes to sums `(t, t') ↦ Λ_t ⊕ Λ'_{t'}`. -/
structure IsFamilyClass (𝓕 : ∀ ⦃ℓ : ℕ⦄, ((Fin ℓ → ℝ) → A.W → ℚ≥0) → Prop) : Prop where
  isScPlus : ∀ ⦃ℓ : ℕ⦄ ⦃Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0⦄, 𝓕 Λ → ∀ t, IsScPlusMultisection A (Λ t)
  isLinear : ∀ ⦃ℓ : ℕ⦄ ⦃Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0⦄, 𝓕 Λ → IsLinearFamily Λ
  zero : 𝓕 (fun _ : Fin 0 → ℝ => zeroMultisection A)
  add : ∀ ⦃ℓ ℓ' : ℕ⦄ ⦃Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0⦄ ⦃Λ' : (Fin ℓ' → ℝ) → A.W → ℚ≥0⦄,
    𝓕 Λ → 𝓕 Λ' → 𝓕 (famAdd Λ Λ')

variable {𝓕 : ∀ ⦃ℓ : ℕ⦄, ((Fin ℓ → ℝ) → A.W → ℚ≥0) → Prop}

/-- Finite sums in a class of families: families `Λ^i`, `i ∈ s`, with (15.1) relative to `Λ₀` on
`T i` give one with (15.1) relative to `Λ₀` on `⋃_{i ∈ s} T i`. -/
theorem IsFamilyClass.exists_biUnion (h𝓕 : IsFamilyClass 𝓕) {f : A.Obj → A.W} {Λ₀ : A.W → ℚ≥0}
    {ι : Type*} (T : ι → Set (A.X.PObj.Level 1))
    (H : ∀ i, ∃ (ℓ : ℕ) (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0), 𝓕 Λ ∧
      ∀ x ∈ T i, IsParamOntoAtRel f Λ₀ Λ x) (s : Finset ι) :
    ∃ (ℓ : ℕ) (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0), 𝓕 Λ ∧
      ∀ i ∈ s, ∀ x ∈ T i, IsParamOntoAtRel f Λ₀ Λ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, _, h𝓕.zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    obtain ⟨ℓ, Λ, hΛ, hon⟩ := ih
    obtain ⟨ℓ', Λ', hΛ', hon'⟩ := H a
    refine ⟨_, _, h𝓕.add hΛ' hΛ, fun i hi x hx => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (hon' x hx).famAdd_left (h𝓕.isLinear hΛ)
    · exact IsParamOntoAtRel.famAdd_right (h𝓕.isLinear hΛ') (hon i hi x hx)

/-- **"From local to global" (p. 696) for a class of families, relative to `Λ₀`**: let `X` be tame
with sc-smooth bump functions, `f` an sc-Fredholm section functor with tame germ data, `Λ₀` an
sc⁺-multisection, and let `T ⊆ supp(Λ₀ ∘ f)` have compact orbit set.  If at each point of `T`
there is a family in `𝓕` with (15.1) relative to `Λ₀` at this point, then there is a family in
`𝓕` with (15.1) relative to `Λ₀` at all points of `T`. -/
theorem exists_family_of_compact (h𝓕 : IsFamilyClass 𝓕) (hX : A.X.IsTame)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) {T : Set A.Obj}
    (hT : IsCompact (A.X.π '' T)) (hTs : ∀ x ∈ T, 0 < Λ₀ (f x))
    (hloc : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ T →
      ∃ (ℓ : ℕ) (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0), 𝓕 Λ ∧ IsParamOntoAtRel f Λ₀ Λ x) :
    ∃ (ℓ : ℕ) (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0), 𝓕 Λ ∧
      ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ T → IsParamOntoAtRel f Λ₀ Λ x := by
  classical
  have key : ∀ z : T, ∃ W : Set A.Obj, IsOpen W ∧ (z : A.Obj) ∈ W ∧
      ∃ (ℓ : ℕ) (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0), 𝓕 Λ ∧ ∀ y : A.X.PObj.Level 1,
        A.X.PObj.levelVal 1 y ∈ W → 0 < Λ₀ (f (A.X.PObj.levelVal 1 y)) →
          IsParamOntoAtRel f Λ₀ Λ y := by
    rintro ⟨z, hz⟩
    have hz1 := mem_levelSet_one_of_pos hf hΛ₀ (hTs z hz)
    have e := A.X.PObj.levelVal_levelMk 1 z hz1
    obtain ⟨ℓ, Λ, hΛ, hon⟩ := hloc (A.X.PObj.levelMk 1 z hz1) (by rw [e]; exact hz)
    obtain ⟨W, hWo, hzW, hW⟩ :=
      hon.exists_isOpen hX hbump hf hft hΛ₀ (by rw [e]; exact hTs z hz)
    rw [e] at hzW
    exact ⟨W, hWo, hzW, ℓ, Λ, hΛ, hW⟩
  choose W hWo hzW hfam using key
  have hcov : A.X.π '' T ⊆ ⋃ z : T, A.X.π '' W z := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_iUnion.2 ⟨⟨z, hz⟩, z, hzW _, rfl⟩
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover (fun z => A.X.π '' W z)
    (fun z => A.X.proposition_7_1_8 _ (hWo z)) hcov
  obtain ⟨ℓ, Λ, hΛ, hon⟩ := h𝓕.exists_biUnion (f := f) (Λ₀ := Λ₀)
    (fun z : T => {y : A.X.PObj.Level 1 | A.X.PObj.levelVal 1 y ∈ W z ∧
      0 < Λ₀ (f (A.X.PObj.levelVal 1 y))})
    (fun z => by
      obtain ⟨ℓ, Λ, hΛ, hW⟩ := hfam z
      exact ⟨ℓ, Λ, hΛ, fun y hy => hW y hy.1 hy.2⟩) s
  refine ⟨ℓ, Λ, hΛ, fun x hx => ?_⟩
  obtain ⟨z, hzs, a, haW, hax⟩ := mem_iUnion₂.1 (hs ⟨_, hx, rfl⟩)
  obtain ⟨φ, hφs, hφt⟩ := A.X.π_eq_π_iff.1 hax
  have h1 := src_mem_levelSet_one (z := x) hφt.symm
  have hpa : 0 < Λ₀ (f (A.X.src φ)) := by
    rw [← comp_tgt_eq_src hf hΛ₀ φ, hφt]; exact hTs _ hx
  have H := hon z hzs (A.X.PObj.levelMk 1 (A.X.src φ) h1)
    ⟨by rw [A.X.PObj.levelVal_levelMk, hφs]; exact haW,
      by rw [A.X.PObj.levelVal_levelMk]; exact hpa⟩
  exact H.of_mor hf hΛ₀ (fun t => (h𝓕.isScPlus hΛ t).1) φ
    (A.X.PObj.levelVal_levelMk _ _ _) hφt.symm

/-! ### Change of the parameter -/

/-- `Σ_j t_j (c s_j) = Σ_j (c t_j) s_j`. -/
theorem paramSec_sectionSmul_const {ℓ : ℕ} {s : Fin ℓ → A.Obj → A.W}
    (hs : ∀ j, IsSection A.P (s j)) (c : ℝ) (t : Fin ℓ → ℝ) :
    paramSec (fun j => Polyfold.sectionSmul A.P (fun _ => c) (s j)) t = paramSec s (c • t) := by
  funext y
  rw [paramSec_apply (fun j => (hs j).sectionSmul), paramSec_apply hs]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (⟨Polyfold.sectionSmul A.P (fun _ => c) (s j) y, (hs j).sectionSmul y⟩ :
      A.P ⁻¹' {y}) = c • ⟨s j y, hs j y⟩ :=
    Subtype.ext (sectionSmul_apply (f := fun _ => c) (hs j) y)
  rw [e, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A linear family stays linear under `t ↦ c t`. -/
theorem IsLinearFamily.comp_smul {ℓ : ℕ} {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} (h : IsLinearFamily Λ)
    (c : ℝ) : IsLinearFamily fun t => Λ (c • t) := by
  intro x₀
  obtain ⟨O, k, s, σ, hO, hx, hs, hr⟩ := h x₀
  refine ⟨O, k, fun i j => Polyfold.sectionSmul A.P (fun _ => c) (s i j), σ, hO, hx,
    fun i j => (hs i j).sectionSmul, fun t => ?_⟩
  simp only [paramSec_sectionSmul_const (hs _)]
  exact hr (c • t)

/-- (15.1) relative to `Λ₀` is invariant under `t ↦ c t`, `c ≠ 0`. -/
theorem IsParamOntoAtRel.comp_smul {f : A.Obj → A.W} {Λ₀ : A.W → ℚ≥0} {ℓ : ℕ}
    {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0} {x : A.X.PObj.Level 1} (h : IsParamOntoAtRel f Λ₀ Λ x)
    {c : ℝ} (hc : c ≠ 0) : IsParamOntoAtRel f Λ₀ (fun t => Λ (c • t)) x := by
  obtain ⟨O, k, s, σ, hs, hO, hx, hr, hon⟩ := h
  refine ⟨O, k, fun i j => Polyfold.sectionSmul A.P (fun _ => c) (s i j), σ,
    fun i j => (hs i j).sectionSmul, hO, hx, fun t => ?_, ?_⟩
  · simp only [paramSec_sectionSmul_const (hs _)]
    exact hr (c • t)
  · intro L hL φ hφ hxφ m V T hT i w
    obtain ⟨v, hv, τ, hτ⟩ := hon L hL φ hφ hxφ m V T hT i w
    refine ⟨v, hv, c⁻¹ • τ, ?_⟩
    rw [← hτ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (⟨Polyfold.sectionSmul A.P (fun _ => c) (s i j) (A.X.PObj.levelVal 1 x),
        (hs i j).sectionSmul _⟩ : A.P ⁻¹' {A.X.PObj.levelVal 1 x}) = c • ⟨s i j _, hs i j _⟩ :=
      Subtype.ext (sectionSmul_apply (f := fun _ => c) (hs i j) _)
    rw [e, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm c⁻¹, inv_mul_cancel_right₀ hc]

/-! ### The one-parameter family of multiples -/

/-- **The family `t ↦ tΛ`** (Definition 13.2.10), `t ∈ ℝ¹`. -/
def smulFam (Λ : A.W → ℚ≥0) (t : Fin 1 → ℝ) : A.W → ℚ≥0 := multisectionSmul (t 0) Λ

/-- **`t ↦ tΛ` is a linear family** with the branches of `Λ` as sections. -/
theorem isLinearFamily_smulFam {Λ : A.W → ℚ≥0} (hΛ : IsScPlusMultisection A Λ) :
    IsLinearFamily (smulFam Λ) := by
  intro x₀
  obtain ⟨O, k, s, σ, hO, hx, h⟩ := hΛ.exists_isLocalRepOn x₀
  have h' := h.extendZero
  have hs : ∀ i, IsSection A.P (extendZero O (s i)) := fun i => isSection_extendZero _ _
  have e : ∀ i (t : Fin 1 → ℝ), paramSec (fun _ : Fin 1 => extendZero O (s i)) t =
      Polyfold.sectionSmul A.P (fun _ => t 0) (extendZero O (s i)) := fun i t => by
    funext y
    rw [paramSec_apply (fun _ => hs i), sectionSmul_apply (hs i), Fin.sum_univ_one]
  refine ⟨O, k, fun i _ => extendZero O (s i), σ, hO, hx, fun i _ => hs i, fun t => ?_⟩
  simp only [e]
  exact ⟨h.1, fun i => (h'.2.1 i).sectionSmul_const hO (hs i) (t 0), h.2.2.1, fun w hw =>
    multisectionSmul_eq_sum_of_isLocalRepOn h' hs (t 0) hw⟩

/-! ### Classes of multisections -/

/-- **A class of perturbations**: a set `𝒢` of sc⁺-multisections (Definition 13.2.1) which
contains the trivial multisection and is closed under the sum of Definition 13.2.9. -/
structure IsPerturbationClass (𝒢 : (A.W → ℚ≥0) → Prop) : Prop where
  isScPlus : ∀ ⦃Λ⦄, 𝒢 Λ → IsScPlusMultisection A Λ
  zero : 𝒢 (zeroMultisection A)
  add : ∀ ⦃Λ Λ'⦄, 𝒢 Λ → 𝒢 Λ' → 𝒢 (multisectionAdd Λ Λ')

/-- **A family of the class `𝒢` at `x`** (the local constructions of pp. 694–696 and 698–699 at
one point): a linear family `t ↦ Λ_t` in `𝒢` with `N(Λ_t) ≤ c |t|₁ g` for some `c`,
`dom-supp(Λ_t) ⊆ U`, and (15.1) relative to `Λ₀` at `x`. -/
def HasClassFamilyAt (𝒢 : (A.W → ℚ≥0) → Prop) (f : A.Obj → A.W) (Λ₀ : A.W → ℚ≥0)
    (N : A.B.One → ℝ) (U : Set A.Obj) (g : A.Obj → ℝ) (x : A.X.PObj.Level 1) : Prop :=
  ∃ (ℓ : ℕ) (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0) (c : ℝ), (∀ t, 𝒢 (Λ t)) ∧ IsLinearFamily Λ ∧
    (∀ t y, pointwiseNorm N (Λ t) y ≤ c * (∑ j, |t j|) * g y) ∧ (∀ t, domSupp (Λ t) ⊆ U) ∧
    IsParamOntoAtRel f Λ₀ Λ x

/-- The families of a class with a norm bound and a bound on the domain support form a class
of families. -/
theorem IsPerturbationClass.isFamilyClass {𝒢 : (A.W → ℚ≥0) → Prop} (h𝒢 : IsPerturbationClass 𝒢)
    {N : A.B.One → ℝ} (hN : A.B.IsAuxNorm N) (U : Set A.Obj) {g : A.Obj → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    IsFamilyClass (A := A) fun ℓ Λ => (∀ t, 𝒢 (Λ t)) ∧ IsLinearFamily Λ ∧
      (∃ c : ℝ, 0 ≤ c ∧ ∀ (t : Fin ℓ → ℝ) y,
        pointwiseNorm N (Λ t) y ≤ c * (∑ j, |t j|) * g y) ∧ ∀ t, domSupp (Λ t) ⊆ U where
  isScPlus _ _ h t := h𝒢.isScPlus (h.1 t)
  isLinear _ _ h := h.2.1
  zero := ⟨fun _ => h𝒢.zero, isLinearFamily_zero, ⟨0, le_rfl, fun t y => by
      rw [pointwiseNorm_zeroMultisection hN]; simp⟩,
    fun _ => by rw [domSupp_zeroMultisection]; exact empty_subset _⟩
  add := by
    rintro ℓ ℓ' Λ Λ' ⟨h1, h2, ⟨c, hc, h3⟩, h4⟩ ⟨h1', h2', ⟨c', hc', h3'⟩, h4'⟩
    refine ⟨fun t => h𝒢.add (h1 _) (h1' _), h2.famAdd h2', ⟨max c c', hc.trans (le_max_left _ _),
      fun t y => ?_⟩, fun t => (domSupp_multisectionAdd_subset _ _).trans
        (union_subset (h4 _) (h4' _))⟩
    refine (pointwiseNorm_multisectionAdd_le hN (h𝒢.isScPlus (h1 _)) (h𝒢.isScPlus (h1' _))
      y).trans ?_
    have hL : 0 ≤ ∑ j, |parL t j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hR : 0 ≤ ∑ j, |parR t j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have e : ∑ j, |t j| = ∑ j, |parL t j| + ∑ j, |parR t j| := by
      rw [Fin.sum_univ_add]; rfl
    have a1 : pointwiseNorm N (Λ (parL t)) y ≤ max c c' * (∑ j, |parL t j|) * g y :=
      (h3 _ y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (hg y))
    have a2 : pointwiseNorm N (Λ' (parR t)) y ≤ max c c' * (∑ j, |parR t j|) * g y :=
      (h3' _ y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hR) (hg y))
    rw [e, mul_add, add_mul]
    exact add_le_add a1 a2

set_option maxHeartbeats 800000 in
-- the local-to-global step, the change of the parameter and the choice of the parameter
/-- **Steps (c)–(d) of the proof of Theorem 15.3.9 (pp. 698–699) with families from a class
`𝒢`.**  Let `X` be tame with sc-smooth bump functions, `f` an sc-Fredholm section functor with
tame germ data, `(N, U)` controlling compactness, `0 < h ≤ 1`, and `Λ₀` an sc⁺-multisection with
`dom-supp(Λ₀) ⊆ U` and `N(Λ₀) < h`.  Let `Z ⊆ X` (`Z = ∂X` in the text) be such that `(f, Λ₀)` is
in general position at the points of `supp(Λ₀ ∘ f) ∩ Z`, and let at every other point `x` of
`supp(Λ₀ ∘ f)` a family of `𝒢` be given with domain support in `U ∖ Z`, with
`N(Λ_t) ≤ c |t|₁ (h − N(Λ₀))` and with (15.1) relative to `Λ₀` at `x`.  Then there is `Λ₁ ∈ 𝒢`
such that `Λ' = Λ₀ ⊕ Λ₁` equals `Λ₀` over an open neighbourhood of `Z`, `dom-supp(Λ') ⊆ U`,
`N(Λ') < h`, and `(f, Λ')` is transversal and in general position. -/
theorem generalPosition_class_relative {𝒢 : (A.W → ℚ≥0) → Prop} (h𝒢 : IsPerturbationClass 𝒢)
    (hX : A.X.IsTame) (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {N : A.B.One → ℝ} {U : Set A.Obj} (hcc : ControlsCompactness A f N U) {h : A.Obj → ℝ}
    (hh1 : ∀ x, h x ≤ 1) {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀)
    (hdom₀ : domSupp Λ₀ ⊆ U) (hN₀ : ∀ x, pointwiseNorm N Λ₀ x < h x) {Z : Set A.Obj}
    (hZ : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ Z →
      0 < Λ₀ (f (A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt f Λ₀ x)
    (hfam : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∉ Z →
      0 < Λ₀ (f (A.X.PObj.levelVal 1 x)) →
        HasClassFamilyAt 𝒢 f Λ₀ N (U ∩ Zᶜ) (fun y => h y - pointwiseNorm N Λ₀ y) x) :
    ∃ Λ₁ : A.W → ℚ≥0, 𝒢 Λ₁ ∧
      (∃ O : Set A.Obj, IsOpen O ∧ Z ⊆ O ∧ ∀ w, A.P w ∈ O → multisectionAdd Λ₀ Λ₁ w = Λ₀ w) ∧
      domSupp (multisectionAdd Λ₀ Λ₁) ⊆ U ∧
      (∀ x, pointwiseNorm N (multisectionAdd Λ₀ Λ₁) x < h x) ∧
      IsTransversal f (multisectionAdd Λ₀ Λ₁) ∧
      IsInGeneralPosition A f (multisectionAdd Λ₀ Λ₁) := by
  classical
  have hN : A.B.IsAuxNorm N := hcc.1.isAuxNorm
  have hfc : Continuous f := continuousOn_univ.1 hft.isScSmooth.2.continuousOn
  have hN1 : ∀ x, pointwiseNorm N Λ₀ x ≤ 1 := fun x => (hN₀ x).le.trans (hh1 x)
  have hg : ∀ x, 0 ≤ h x - pointwiseNorm N Λ₀ x := fun x => (sub_pos.2 (hN₀ x)).le
  have h𝓕 := h𝒢.isFamilyClass hN (U ∩ Zᶜ) hg
  have hK := isCompact_image_supp_comp hf hfc hΛ₀ hcc hN1 hdom₀
  obtain ⟨ℓ, Λ, ⟨hmem, hlin, ⟨c, hc, hbd⟩, hdom⟩, hon⟩ :=
    exists_family_of_compact h𝓕 hX hbump hf hft hΛ₀ hK (fun x hx => hx) (fun x hx => by
      by_cases hxZ : A.X.PObj.levelVal 1 x ∈ Z
      · exact ⟨0, _, h𝓕.zero, IsParamOntoAtRel.of_reducedOnto (hZ x hxZ hx) isLinearFamily_zero⟩
      · obtain ⟨ℓ, Λ, c, h1, h2, h3, h4, h5⟩ := hfam x hxZ hx
        refine ⟨ℓ, Λ, ⟨h1, h2, ⟨max c 0, le_max_right _ _, fun t y => (h3 t y).trans ?_⟩, h4⟩, h5⟩
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.sum_nonneg fun j _ => abs_nonneg _)) (hg y))
  -- change the parameter to have the constant `1`
  set a : ℝ := (c + 1)⁻¹ with hadef
  have ha : 0 < a := inv_pos.2 (by linarith)
  have hbd' : ∀ (t : Fin ℓ → ℝ) y, pointwiseNorm N (Λ (a • t)) y ≤
      (∑ j, |t j|) * (h y - pointwiseNorm N Λ₀ y) := fun t y => by
    refine (hbd _ y).trans (mul_le_mul_of_nonneg_right ?_ (hg y))
    have e : ∑ j, |(a • t) j| = a * ∑ j, |t j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
    rw [e, ← mul_assoc]
    refine mul_le_of_le_one_left (Finset.sum_nonneg fun j _ => abs_nonneg _) ?_
    rw [hadef, ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have hdomU : ∀ t : Fin ℓ → ℝ, domSupp (Λ (a • t)) ⊆ U := fun t =>
    (hdom _).trans inter_subset_left
  obtain ⟨ε, hε, hae⟩ := hasParametricGeneralPositionRel hX hf hft hcc hΛ₀ hN1 hdom₀ ℓ
    (fun t => Λ (a • t)) (fun t => h𝒢.isScPlus (hmem _)) (hlin.comp_smul a)
    (fun t y => (hbd' t y).trans (mul_le_mul_of_nonneg_left (by linarith [hh1 y])
      (Finset.sum_nonneg fun j _ => abs_nonneg _)))
    hdomU (fun x hx => (hon x hx).comp_smul ha.ne')
  have hr : (0 : ℝ) < min ε (1 / (ℓ + 1)) := lt_min hε (by positivity)
  obtain ⟨t, ht, hgp⟩ := exists_norm_lt_of_ae hr (min_le_left _ _) hae
  have hsum : ∑ j, |t j| < 1 := sum_abs_lt_one (ht.trans_le (min_le_right _ _))
  have hΛt : IsScPlusMultisection A (Λ (a • t)) := h𝒢.isScPlus (hmem _)
  have hsc : IsScPlusMultisection A (multisectionAdd Λ₀ (Λ (a • t))) := definition_13_2_9 hΛ₀ hΛt
  refine ⟨Λ (a • t), hmem _, ⟨(domSupp (Λ (a • t)))ᶜ, isClosed_closure.isOpen_compl,
    fun z hz hd => (hdom _ hd).2 hz, fun w hw =>
      multisectionAdd_eq_left_of_notMem_domSupp hΛ₀ hΛt hw⟩,
    (domSupp_multisectionAdd_subset _ _).trans (union_subset hdom₀ (hdomU t)), fun x => ?_,
    isTransversal_of_isInGeneralPosition hf hsc hgp, hgp⟩
  refine (pointwiseNorm_multisectionAdd_le hN hΛ₀ hΛt x).trans_lt ?_
  have hm : 0 < h x - pointwiseNorm N Λ₀ x := sub_pos.2 (hN₀ x)
  have h1 : pointwiseNorm N (Λ (a • t)) x < h x - pointwiseNorm N Λ₀ x :=
    (hbd' t x).trans_lt (mul_lt_of_lt_one_left hm hsum)
  linarith

/-! ### The class of all sc⁺-multisections -/

/-- **All sc⁺-multisections form a class of perturbations** (Definition 13.2.9). -/
theorem isPerturbationClass_isScPlusMultisection :
    IsPerturbationClass (A := A) (IsScPlusMultisection A) where
  isScPlus _ h := h
  zero := isScPlusMultisection_zeroMultisection A
  add _ _ h h' := definition_13_2_9 h h'

/-- **The atomic families of the proof of Theorem 15.3.7 as families of the class of all
sc⁺-multisections**, at the points of `supp(Λ₀ ∘ f) ∖ ∂X` (pp. 698–699). -/
theorem hasClassFamilyAt_of_seeds {f : A.Obj → A.W} {Λ₀ : A.W → ℚ≥0} {N : A.B.One → ℝ}
    {U : Set A.Obj} (hf : A.E.IsScFredholmSectionFunctor f) (hcc : ControlsCompactness A f N U)
    (hΛ₀ : IsScPlusMultisection A Λ₀) (hdom₀ : domSupp Λ₀ ⊆ U) {h : A.Obj → ℝ}
    (hhc : Continuous h) (hhφ : ∀ φ, h (A.X.src φ) = h (A.X.tgt φ)) (hh1 : ∀ x, h x ≤ 1)
    (hN₀ : ∀ x, pointwiseNorm N Λ₀ x < h x) (H : HasLocalParamSeedsRel A f Λ₀ N)
    (x : A.X.PObj.Level 1) (hxb : A.X.PObj.levelVal 1 x ∉ A.X.PObj.boundary)
    (hx : 0 < Λ₀ (f (A.X.PObj.levelVal 1 x))) :
    HasClassFamilyAt (IsScPlusMultisection A) f Λ₀ N (U ∩ A.X.PObj.boundaryᶜ)
      (fun y => h y - pointwiseNorm N Λ₀ y) x := by
  set y₀ := A.X.PObj.levelVal 1 x with hy₀
  have hNB : A.B.IsAuxNorm N := hcc.1.isAuxNorm
  have hxU : y₀ ∈ U := (auxLe_of_pos hf.1.1.1 hΛ₀ hcc.2.2.2.1
    (fun y => (hN₀ y).le.trans (hh1 y)) hdom₀ hx).1
  set c : ℝ := (h y₀ - pointwiseNorm N Λ₀ y₀) / 4 with hcdef
  set r : ℝ := (h y₀ + pointwiseNorm N Λ₀ y₀) / 2 with hrdef
  have hc : 0 < c := by have := hN₀ y₀; rw [hcdef]; linarith
  set W₁ : Set A.Obj := (U ∩ A.X.PObj.boundaryᶜ) ∩
    ({y | pointwiseNorm N Λ₀ y < r} ∩ {y | r + c < h y}) with hW₁def
  have hW₁ : IsOpen W₁ := (hcc.2.1.inter A.X.PObj.isClosed_boundary.isOpen_compl).inter
    ((isOpen_pointwiseNorm_lt hNB hΛ₀ continuous_const).inter (isOpen_lt continuous_const hhc))
  have hxW₁ : y₀ ∈ W₁ := by
    refine ⟨⟨hxU, hxb⟩, ?_, ?_⟩
    · change pointwiseNorm N Λ₀ y₀ < r
      have := hN₀ y₀; rw [hrdef]; linarith
    · change r + c < h y₀
      have := hN₀ y₀; rw [hrdef, hcdef]; linarith
  obtain ⟨R, V, hprop, hRU, hVo, hxV, hVinv, hVcl⟩ := exists_atomicNbhd y₀ hW₁ hxW₁
  obtain ⟨ℓ, s, hs, hsV, hsN, W, hWo, hxW, hW⟩ := H y₀ hx V hVo hxV c hc
  let S : SeedData A := ⟨y₀, R, hprop, V, hVo, hxV, hVinv, hVcl, ℓ, s, hs, hsV⟩
  have hch : ∀ y ∈ A.X.saturation S.R.U, c ≤ h y - pointwiseNorm N Λ₀ y := by
    rintro y ⟨a, haU, hay⟩
    obtain ⟨φ, hφs, hφt⟩ := A.X.π_eq_π_iff.1 hay
    have e1 : h y = h a := by rw [← hφt, ← hφs, hhφ φ]
    have e2 : pointwiseNorm N Λ₀ y = pointwiseNorm N Λ₀ a := by
      rw [← hφt, ← hφs]; exact pointwiseNorm_tgt hcc.1 hΛ₀ φ
    rw [e1, e2]
    have h1 : pointwiseNorm N Λ₀ a < r := (hRU haU).2.1
    have h2 : r + c < h a := (hRU haU).2.2
    linarith
  have hUsat : A.X.saturation S.R.U ⊆ U ∩ A.X.PObj.boundaryᶜ :=
    EpGroupoid.saturation_subset_of_isSaturated (X := A.X)
      (isSaturated_inter_boundary_compl hcc.2.2.1) (hRU.trans inter_subset_left)
  have hxQ : y₀ ∈ ⋂ k, S.R.U ∩ S.R.Φ k ⁻¹' W :=
    mem_iInter.2 fun k => ⟨S.R.mem_U, by rw [mem_preimage, S.R.Φ_self]; exact hxW⟩
  refine ⟨S.ℓ, S.Λ, 1, S.isScPlusMultisection_Λ, S.isLinearFamily, fun t y => ?_,
    fun t => (S.domSupp_Λ_subset t).trans hUsat, S.isParamOntoAtRel hf hΛ₀ hW x hxQ hx⟩
  rw [one_mul]
  exact S.norm_le (h := fun y => h y - pointwiseNorm N Λ₀ y) hcc.1 hc.le hsN hch
    (fun y => (sub_pos.2 (hN₀ y)).le) t y

/-- **Steps (c)–(d) of the proof of Theorem 15.3.9 (pp. 698–699) for sc⁺-multisections**, the case
`𝒢` = all sc⁺-multisections, `Z = ∂X` of `generalPosition_class_relative`: no good system, no
partition of unity and no structurability; `Λ'` equals `Λ₀` over a neighbourhood of `∂X`. -/
theorem generalPosition_scPlus_relative (hX : A.X.IsTame)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {N : A.B.One → ℝ} {U : Set A.Obj} (hcc : ControlsCompactness A f N U) {h : A.Obj → ℝ}
    (hhc : Continuous h) (hhφ : ∀ φ, h (A.X.src φ) = h (A.X.tgt φ)) (hh1 : ∀ x, h x ≤ 1)
    {Λ₀ : A.W → ℚ≥0} (hΛ₀ : IsScPlusMultisection A Λ₀) (hdom₀ : domSupp Λ₀ ⊆ U)
    (hN₀ : ∀ x, pointwiseNorm N Λ₀ x < h x)
    (hbd : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ A.X.PObj.boundary →
      0 < Λ₀ (f (A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt f Λ₀ x) :
    ∃ Λ' : A.W → ℚ≥0, IsScPlusMultisection A Λ' ∧
      (∃ O : Set A.Obj, IsOpen O ∧ A.X.PObj.boundary ⊆ O ∧ ∀ w, A.P w ∈ O → Λ' w = Λ₀ w) ∧
      domSupp Λ' ⊆ U ∧ (∀ x, pointwiseNorm N Λ' x < h x) ∧ IsTransversal f Λ' ∧
      IsInGeneralPosition A f Λ' := by
  obtain ⟨Λ₁, h1, h2⟩ := generalPosition_class_relative
    (isPerturbationClass_isScPlusMultisection (A := A)) hX hbump hf hft hcc hh1 hΛ₀ hdom₀ hN₀ hbd
    (hasClassFamilyAt_of_seeds hf hcc hΛ₀ hdom₀ hhc hhφ hh1 hN₀
      (hasLocalParamSeedsRel hX hbump hf hft hΛ₀ hcc.1.isAuxNorm))
  exact ⟨_, definition_13_2_9 hΛ₀ h1, h2⟩

end SBLocalization

end Polyfold
