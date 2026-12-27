import Polyfold.Chapter15.RestrictedClassFamilies
import Polyfold.Chapter15.RestrictedClassSolutions
import Polyfold.Chapter13.StructuredExtensionData

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 13.2.1,
13.2.9, 13.2.10, Lemma 13.2.11 (pp. 607–612), §12.3 (bump functions), and the use of cut-off
functions in §15.3, proof of Theorem 15.3.9, step (a), p. 698.

# Multisections over open sets, classes given by germs, and cut-offs

## The text, paraphrased

The product `β ⊙ Λ` of an sc-smooth functor `β` and an sc⁺-multisection `Λ` (Lemma 13.2.11) cuts an
extension off away from the boundary.  Here `Λ` is given over an open saturated set only, and it
belongs to a class of multisections defined by a condition near each point.

## What is formalized (namespace `Polyfold.SBLocalization`)

* `multisectionSmul_one`, `exists_of_multisectionSmul_pos`, `multisectionAdd_congr`,
  `multisectionSmulFun_μ`: fibrewise rules;
* `linearization_congr`, `IsReducedOntoAtPt.congr`, `IsParamOntoAtRel.congr`: the linearization
  `T(f, Λ)(x)` and (15.1) depend only on the germ of `Λ` at `x`;
* `MultisectionGermClass`: a class of multisections given by a condition `mem Λ x` at each point,
  invariant under a change of `Λ` away from `x`, with local section structures, containing the
  trivial multisection, closed under `⊕` and under `β ⊙ ·` for the functions `β` of a class `fn`;
  `IsOver V Λ`: `Λ` is a functor on `W|V` of the class at every point of `V`;
* `exists_cutoff_functor`: for `C ⊆ V` saturated, `|C|` compact, `V` open, an sc-smooth functor
  `ψ : X → [0, 1]` with `tsupport ψ ⊆ V` and `ψ = 1` on an open saturated neighbourhood of `C`;
* `isScPlusMultisection_cutoff`, `isLinearFamily_cutoff`, `domSupp_multisectionSmulFun_subset`:
  `ψ ⊙ Λ` is an sc⁺-multisection on all of `W`, and the same for linear families;
* `isSaturatedOn_scaledSol`: the sets `scaledSol f Θ Λ` are invariant under morphisms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped ContDiff

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle MPolyfold

variable {A : SEP.{u}}

/-! ### Fibrewise rules -/

/-- `1Λ = Λ`. -/
theorem multisectionSmul_one (Λ : A.W → ℚ≥0) : multisectionSmul 1 Λ = Λ := by
  funext w
  unfold multisectionSmul smulAt
  rw [if_neg one_ne_zero, inv_one, one_smul]
  rfl

/-- `(aΛ)(u) > 0` means `u = a e` with `Λ(e) > 0` (for `a = 0` this uses that `Λ` is positive
somewhere on the fibre). -/
theorem exists_of_multisectionSmul_pos {a : ℝ} {Λ : A.W → ℚ≥0} {x : A.Obj}
    (hne : ∃ e : A.P ⁻¹' {x}, 0 < Λ e) {u : A.P ⁻¹' {x}} (h : 0 < multisectionSmul a Λ u) :
    ∃ e : A.P ⁻¹' {x}, 0 < Λ e ∧ u = a • e := by
  rw [multisectionSmul_fib] at h
  unfold smulAt at h
  by_cases ha : a = 0
  · rw [if_pos ha] at h
    obtain ⟨e, he⟩ := hne
    refine ⟨e, he, ?_⟩
    rw [ha, zero_smul]
    by_contra hu
    rw [if_neg hu] at h
    exact lt_irrefl _ h
  · rw [if_neg ha] at h
    exact ⟨_, h, by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]⟩

/-- `Λ ⊕ Λ'` over `x` depends only on the values over `x`. -/
theorem multisectionAdd_congr {Λ₁ Λ₂ Λ₁' Λ₂' : A.W → ℚ≥0} {w : A.W}
    (h : ∀ v, A.P v = A.P w → Λ₁ v = Λ₂ v) (h' : ∀ v, A.P v = A.P w → Λ₁' v = Λ₂' v) :
    multisectionAdd Λ₁ Λ₁' w = multisectionAdd Λ₂ Λ₂' w := by
  unfold multisectionAdd addAt
  exact finsum_congr fun p => by rw [h p.1 p.1.2, h' p.2 p.2.2]

/-- `β ⊙ Λ` over `x` depends only on `β(x)` and the values of `Λ` over `x`. -/
theorem multisectionSmulFun_congr {β β' : A.Obj → ℝ} {Λ Λ' : A.W → ℚ≥0} {w : A.W}
    (hβ : β (A.P w) = β' (A.P w)) (h : ∀ v, A.P v = A.P w → Λ v = Λ' v) :
    multisectionSmulFun β Λ w = multisectionSmulFun β' Λ' w := by
  unfold multisectionSmulFun multisectionSmul smulAt
  rw [hβ]
  split_ifs
  · rfl
  · rfl
  · exact h _ ((β' (A.P w))⁻¹ • toFib w).2

/-- **`β ⊙ Λ` is invariant along a morphism `φ`** if `β` is, and if `Λ` is, unless
`β(s(φ)) = 0`. -/
theorem multisectionSmulFun_μ {β : A.Obj → ℝ} {Λ : A.W → ℚ≥0} {φ : A.Mor}
    (hβ : β (A.X.tgt φ) = β (A.X.src φ))
    (hΛ : β (A.X.src φ) ≠ 0 → ∀ u : A.P ⁻¹' {A.X.src φ}, Λ (A.E.μ ⟨(φ, (u : A.W)), u.2⟩) = Λ u)
    {w : A.W} (hw : A.P w = A.X.src φ) :
    multisectionSmulFun β Λ (A.E.μ ⟨(φ, w), hw⟩) = multisectionSmulFun β Λ w := by
  change multisectionSmul (β (A.P (A.E.μ ⟨(φ, w), hw⟩))) Λ (A.E.μ ⟨(φ, w), hw⟩) =
    multisectionSmul (β (A.P w)) Λ w
  rw [A.E.P_μ]
  change multisectionSmul (β (A.X.tgt φ)) Λ _ = _
  rw [hβ, hw]
  by_cases h0 : β (A.X.src φ) = 0
  · rw [h0, multisectionSmul_zero]
    exact isWFunctor_zeroMultisection A ⟨(φ, w), hw⟩
  · set e := (A.E.fiberMorEquiv φ).toLinearEquiv
    have h1 := smulAt_map (β (A.X.src φ)) e (hΛ h0) ⟨w, hw⟩
    have e1 : multisectionSmul (β (A.X.src φ)) Λ (A.E.μ ⟨(φ, w), hw⟩) =
        smulAt (β (A.X.src φ)) Λ (A.X.tgt φ) (e ⟨w, hw⟩) :=
      fib_congr (smulAt (β (A.X.src φ)) Λ) (A.E.P_μ _) _ _ (A.E.μ_congr rfl)
    have e2 : multisectionSmul (β (A.X.src φ)) Λ w = smulAt (β (A.X.src φ)) Λ (A.X.src φ) ⟨w, hw⟩ :=
      fib_congr (smulAt (β (A.X.src φ)) Λ) hw _ _ rfl
    rw [e1, e2, h1]

/-! ### The germ of `Λ` determines the linearization -/

/-- **`T(f, Λ)(x)` depends only on the germ of `Λ` at `x`** (Theorem 15.1.1: independence of the
local section structure). -/
theorem linearization_congr {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    {Λ Λ' : A.W → ℚ≥0} {x : A.X.PObj.Level 1}
    (hrep : ∃ (O : Set A.Obj) (k : ℕ) (s : Fin k → A.Obj → A.W) (σ : Fin k → ℚ≥0), IsOpen O ∧
      A.X.PObj.levelVal 1 x ∈ O ∧ IsLocalRepOn A Λ O s σ)
    (h : ∃ O : Set A.Obj, IsOpen O ∧ A.X.PObj.levelVal 1 x ∈ O ∧ ∀ w, A.P w ∈ O → Λ' w = Λ w) :
    linearization f Λ' x = linearization f Λ x := by
  obtain ⟨O, k, s, σ, hO, hxO, hr⟩ := hrep
  obtain ⟨O', hO', hxO', he⟩ := h
  have hOO : IsOpen (O ∩ O') := hO.inter hO'
  have hr1 := hr.mono hOO inter_subset_left
  have hr2 : IsLocalRepOn A Λ' (O ∩ O') s σ :=
    ⟨hr1.1, hr1.2.1, hr1.2.2.1, fun w hw => by rw [he w hw.2, hr1.2.2.2 w hw]⟩
  obtain ⟨c₀, hc₀, hxc₀⟩ := StrongBundle.exists_chart_mem A.B (A.X.PObj.levelVal 1 x)
  have hso : IsOpen (c₀.φ.source ∩ (O ∩ O')) := c₀.φ.isOpen_source.inter hOO
  set c := c₀.restrict inter_subset_left hso
  have hc : A.B.IsChart c := (StrongBundle.isChart_of_mem A.B hc₀).restrict inter_subset_left hso
  have hsub : c.φ.source ⊆ O ∩ O' := inter_subset_right
  have hxc : A.X.PObj.levelVal 1 x ∈ c.φ.source := ⟨hxc₀, hxO, hxO'⟩
  let d : LocalLinData A Λ x := ⟨O ∩ O', hOO, k, s, σ, hr1, c, hc, hsub, hxc⟩
  let d' : LocalLinData A Λ' x := ⟨O ∩ O', hOO, k, s, σ, hr2, c, hc, hsub, hxc⟩
  rw [linearization_eq hf d, linearization_eq hf d']
  rfl

/-- The property that `Λ` has a local section structure near `x`. -/
def HasRepNear (Λ : A.W → ℚ≥0) (x : A.Obj) : Prop :=
  ∃ (O : Set A.Obj) (k : ℕ) (s : Fin k → A.Obj → A.W) (σ : Fin k → ℚ≥0), IsOpen O ∧ x ∈ O ∧
    IsLocalRepOn A Λ O s σ

/-- `Λ' = Λ` over a neighbourhood of `x`. -/
def EqNear (Λ' Λ : A.W → ℚ≥0) (x : A.Obj) : Prop :=
  ∃ O : Set A.Obj, IsOpen O ∧ x ∈ O ∧ ∀ w, A.P w ∈ O → Λ' w = Λ w

theorem EqNear.symm {Λ' Λ : A.W → ℚ≥0} {x : A.Obj} (h : EqNear Λ' Λ x) : EqNear Λ Λ' x := by
  obtain ⟨O, hO, hx, he⟩ := h
  exact ⟨O, hO, hx, fun w hw => (he w hw).symm⟩

theorem HasRepNear.congr {Λ' Λ : A.W → ℚ≥0} {x : A.Obj} (h : HasRepNear Λ x)
    (he : EqNear Λ' Λ x) : HasRepNear Λ' x := by
  obtain ⟨O, k, s, σ, hO, hx, hr⟩ := h
  obtain ⟨O', hO', hx', he⟩ := he
  have hr1 := hr.mono (hO.inter hO') inter_subset_left
  exact ⟨O ∩ O', k, s, σ, hO.inter hO', ⟨hx, hx'⟩, hr1.1, hr1.2.1, hr1.2.2.1, fun w hw => by
    rw [he w hw.2, hr1.2.2.2 w hw]⟩

theorem IsScPlusMultisection.hasRepNear {Λ : A.W → ℚ≥0} (h : IsScPlusMultisection A Λ)
    (x : A.Obj) : HasRepNear Λ x := h.exists_isLocalRepOn x

/-- `Λ` is positive somewhere on the fibre over `x`. -/
theorem HasRepNear.exists_pos {Λ : A.W → ℚ≥0} {x : A.Obj} (h : HasRepNear Λ x) :
    ∃ e : A.P ⁻¹' {x}, 0 < Λ e := by
  obtain ⟨O, k, s, σ, -, hx, hr⟩ := h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd hr.2.2.1 (by simp)
    · exact hk
  have hm : s ⟨0, hk⟩ x ∈ suppAt Λ x := by rw [hr.suppAt_eq hx]; exact ⟨_, rfl⟩
  exact ⟨⟨_, hm.1⟩, hm.2⟩

/-- General position at `x` depends only on the germ of `Λ`. -/
theorem IsReducedOntoAtPt.congr {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    {Λ Λ' : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (hrep : HasRepNear Λ (A.X.PObj.levelVal 1 x))
    (h : EqNear Λ' Λ (A.X.PObj.levelVal 1 x)) (H : IsReducedOntoAtPt f Λ x) :
    IsReducedOntoAtPt f Λ' x := by
  unfold IsReducedOntoAtPt at H ⊢
  rw [linearization_congr hf hrep h]
  exact H

/-- (15.1) relative to `Λ₀` at `x` depends only on the germs of `Λ₀` and of the family. -/
theorem IsParamOntoAtRel.congr {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    {Λ₀ Λ₀' : A.W → ℚ≥0} {ℓ : ℕ} {Λ Λ' : (Fin ℓ → ℝ) → A.W → ℚ≥0} {x : A.X.PObj.Level 1}
    (hrep : HasRepNear Λ₀ (A.X.PObj.levelVal 1 x))
    (h₀ : EqNear Λ₀' Λ₀ (A.X.PObj.levelVal 1 x)) (h : ∃ O : Set A.Obj, IsOpen O ∧
      A.X.PObj.levelVal 1 x ∈ O ∧ ∀ t w, A.P w ∈ O → Λ' t w = Λ t w)
    (H : IsParamOntoAtRel f Λ₀ Λ x) : IsParamOntoAtRel f Λ₀' Λ' x := by
  obtain ⟨O, k, s, σ, hs, hO, hx, hr, hon⟩ := H
  obtain ⟨O', hO', hx', he⟩ := h
  refine ⟨O ∩ O', k, s, σ, hs, hO.inter hO', ⟨hx, hx'⟩, fun t => ?_, ?_⟩
  · have hr1 := (hr t).mono (hO.inter hO') inter_subset_left
    exact ⟨hr1.1, hr1.2.1, hr1.2.2.1, fun w hw => by rw [he t w hw.2, hr1.2.2.2 w hw]⟩
  · rw [linearization_congr hf hrep h₀]
    exact hon

/-! ### Classes given by germs -/

/-- **A class of multisections given by germs**: a condition `mem Λ x` on the germ of `Λ` at each
point `x` (for the class of all sc⁺-multisections: a local section structure near `x`,
Definition 13.2.1), and a condition `fn β x` on the germs of functions, such that the trivial
multisection belongs to the class, and with `Λ`, `Λ'` also `Λ ⊕ Λ'` (Definition 13.2.9) and
`β ⊙ Λ` (Lemma 13.2.11). -/
structure MultisectionGermClass (A : SEP.{u}) where
  /-- `Λ` satisfies the condition near `x`. -/
  mem : (A.W → ℚ≥0) → A.Obj → Prop
  /-- The function `β` satisfies the condition near `x`. -/
  fn : (A.Obj → ℝ) → A.Obj → Prop
  congr : ∀ ⦃Λ Λ' : A.W → ℚ≥0⦄ ⦃x : A.Obj⦄, mem Λ x → EqNear Λ' Λ x → mem Λ' x
  hasRepNear : ∀ ⦃Λ : A.W → ℚ≥0⦄ ⦃x : A.Obj⦄, mem Λ x → HasRepNear Λ x
  zero : ∀ x, mem (zeroMultisection A) x
  add : ∀ ⦃Λ Λ' : A.W → ℚ≥0⦄ ⦃x : A.Obj⦄, mem Λ x → mem Λ' x → mem (multisectionAdd Λ Λ') x
  smul : ∀ ⦃β : A.Obj → ℝ⦄ ⦃Λ : A.W → ℚ≥0⦄ ⦃x : A.Obj⦄, fn β x → mem Λ x →
    mem (multisectionSmulFun β Λ) x

/-- **`Λ` is a multisection of the class over `V`**: a functor on `W|V` which satisfies the
condition at every point of `V`.  Only the values of `Λ` over `V` matter. -/
def MultisectionGermClass.IsOver (𝒞 : MultisectionGermClass A) (V : Set A.Obj)
    (Λ : A.W → ℚ≥0) : Prop :=
  IsWFunctorOn A V Λ ∧ ∀ x ∈ V, 𝒞.mem Λ x

theorem IsWFunctorOn.mono {V V' : Set A.Obj} {Λ : A.W → ℚ≥0} (h : IsWFunctorOn A V Λ)
    (hV : V' ⊆ V) : IsWFunctorOn A V' Λ := fun q h1 h2 => h q (hV h1) (hV h2)

theorem IsWFunctorOn.congr {V : Set A.Obj} {Λ Λ' : A.W → ℚ≥0} (h : IsWFunctorOn A V Λ)
    (he : ∀ w, A.P w ∈ V → Λ' w = Λ w) : IsWFunctorOn A V Λ' := fun q h1 h2 => by
  rw [he _ h1, he _ h2, h q h1 h2]

theorem MultisectionGermClass.IsOver.mono {𝒞 : MultisectionGermClass A} {V V' : Set A.Obj}
    {Λ : A.W → ℚ≥0} (h : 𝒞.IsOver V Λ) (hV : V' ⊆ V) : 𝒞.IsOver V' Λ :=
  ⟨h.1.mono hV, fun x hx => h.2 x (hV hx)⟩

/-- Over an open `V` only the values over `V` matter. -/
theorem MultisectionGermClass.IsOver.congr {𝒞 : MultisectionGermClass A} {V : Set A.Obj}
    (hV : IsOpen V) {Λ Λ' : A.W → ℚ≥0} (h : 𝒞.IsOver V Λ) (he : ∀ w, A.P w ∈ V → Λ' w = Λ w) :
    𝒞.IsOver V Λ' :=
  ⟨h.1.congr he, fun x hx => 𝒞.congr (h.2 x hx) ⟨V, hV, hx, he⟩⟩

/-- Invariance along a morphism with source in the saturated set `V`. -/
theorem IsWFunctorOn.apply_μ {V : Set A.Obj} (hV : A.X.IsSaturated V) {Λ : A.W → ℚ≥0}
    (h : IsWFunctorOn A V Λ) {φ : A.Mor} (hφ : A.X.src φ ∈ V) (u : A.P ⁻¹' {A.X.src φ}) :
    Λ (A.E.μ ⟨(φ, (u : A.W)), u.2⟩) = Λ u := by
  refine h ⟨(φ, (u : A.W)), u.2⟩ ?_ ?_
  · change A.P (u : A.W) ∈ V
    rw [show A.P (u : A.W) = A.X.src φ from u.2]; exact hφ
  · rw [A.E.P_μ]
    exact A.X.isSaturated_iff.1 hV φ hφ

/-! ### Invariance of the solution sets -/

/-- **`scaledSol f Θ Λ` is invariant under morphisms** over a saturated set on which `Λ` is a
functor. -/
theorem tgt_mem_scaledSol {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    {Θ : Set ℝ} {V : Set A.Obj} (hV : A.X.IsSaturated V) {Λ : A.W → ℚ≥0}
    (hΛ : IsWFunctorOn A V Λ) (φ : A.Mor) (hφ : A.X.src φ ∈ V)
    (h : A.X.src φ ∈ scaledSol f Θ Λ) : A.X.tgt φ ∈ scaledSol f Θ Λ := by
  obtain ⟨θ, hθ, e, he, hfe⟩ := h
  refine ⟨θ, hθ, A.E.fiberMor φ e, ?_, ?_⟩
  · rw [A.E.fiberMor_apply, hΛ.apply_μ hV hφ e]; exact he
  · rw [← map_smul, A.E.fiberMor_apply, hf.1.2 φ]
    exact A.E.μ_congr (Prod.ext rfl hfe)

theorem isSaturated_scaledSol_inter {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    {Θ : Set ℝ} {V : Set A.Obj} (hV : A.X.IsSaturated V) {Λ : A.W → ℚ≥0}
    (hΛ : IsWFunctorOn A V Λ) : A.X.IsSaturated (scaledSol f Θ Λ ∩ V) :=
  A.X.isSaturated_iff.2 fun φ h =>
    ⟨tgt_mem_scaledSol hf hV hΛ φ h.2 h.1, A.X.isSaturated_iff.1 hV φ h.2⟩

theorem IsWFunctor.isWFunctorOn {Λ : A.W → ℚ≥0} (h : IsWFunctor A Λ) (V : Set A.Obj) :
    IsWFunctorOn A V Λ := fun q _ _ => h q

theorem isSaturated_scaledSol {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f)
    {Θ : Set ℝ} {Λ : A.W → ℚ≥0} (hΛ : IsWFunctor A Λ) : A.X.IsSaturated (scaledSol f Θ Λ) := by
  have h := isSaturated_scaledSol_inter hf (Θ := Θ) A.X.isSaturated_univ (hΛ.isWFunctorOn univ)
  rwa [inter_univ] at h

/-- Zeros of `f` lie in `scaledSol f [0, 1] Λ` (`θ = 0`). -/
theorem mem_scaledSol_of_isZeroAt {f : A.Obj → A.W} {Λ : A.W → ℚ≥0} {x : A.Obj}
    (hx : IsZeroAt A.P f x) (hrep : HasRepNear Λ x) : x ∈ scaledSol f (Icc 0 1) Λ := by
  obtain ⟨e, he⟩ := hrep.exists_pos
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, e, he, by rw [zero_smul]; exact hx⟩

/-- For the trivial multisection `scaledSol` is the set of zeros. -/
theorem isZeroAt_of_mem_scaledSol_zero {f : A.Obj → A.W} {Θ : Set ℝ} {x : A.Obj}
    (hx : x ∈ scaledSol f Θ (zeroMultisection A)) : IsZeroAt A.P f x := by
  obtain ⟨θ, -, e, he, h⟩ := hx
  have h0 : e = 0 := by
    unfold zeroMultisection at he
    by_contra hne
    rw [if_neg] at he
    · exact lt_irrefl _ he
    · intro h'
      apply hne
      rw [show A.P (e : A.W) = x from e.2] at h'
      exact Subtype.ext h'
  rw [h0, smul_zero] at h
  exact h

/-- `scaledSol f [0, 1] (β ⊙ Λ) ⊆ scaledSol f [0, 1] Λ` where `0 ≤ β ≤ 1`. -/
theorem mem_scaledSol_of_smulFun {f : A.Obj → A.W} {β : A.Obj → ℝ} {Λ : A.W → ℚ≥0} {x : A.Obj}
    (hβ : β x ∈ Icc (0 : ℝ) 1) (hrep : HasRepNear Λ x)
    (hx : x ∈ scaledSol f (Icc 0 1) (multisectionSmulFun β Λ)) : x ∈ scaledSol f (Icc 0 1) Λ := by
  obtain ⟨θ, hθ, e, he, h⟩ := hx
  have he' : 0 < multisectionSmul (β x) Λ (e : A.W) := by
    have := he
    unfold multisectionSmulFun at this
    rwa [show A.P (e : A.W) = x from e.2] at this
  obtain ⟨e', h1, h2⟩ := exists_of_multisectionSmul_pos hrep.exists_pos he'
  refine ⟨θ * β x, ⟨mul_nonneg hθ.1 hβ.1, mul_le_one₀ hθ.2 hβ.1 hβ.2⟩, e', h1, ?_⟩
  rw [h, h2, smul_smul]

/-! ### Cut-off functors -/

/-- A finite sum of sc-smooth functions is sc-smooth. -/
theorem isScSmoothMap_real_finsetSum {ι : Type*} (s : Finset ι) {g : ι → A.Obj → ℝ}
    (hg : ∀ i ∈ s, A.X.PObj.IsScSmoothMap realPolyfold (g i)) :
    A.X.PObj.IsScSmoothMap realPolyfold fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isScSmoothMap_real_const (PX := A.X.PObj) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).real_add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- **Cut-off functors** (§12.3): for a saturated `C` with `|C|` compact inside a saturated open
`V` there are an sc-smooth functor `ψ : X → [0, 1]` with `tsupport ψ ⊆ V` and a saturated open `Q`,
`C ⊆ Q ⊆ V`, with `ψ = 1` on `Q`. -/
theorem exists_cutoff_functor (hbump : A.X.PObj.AdmitsBumpFunctions) {V C : Set A.Obj}
    (hV : IsOpen V) (hVs : A.X.IsSaturated V) (hC : IsCompact (A.X.π '' C)) (hCV : C ⊆ V) :
    ∃ ψ : A.Obj → ℝ, A.X.PObj.IsScSmoothMap realPolyfold ψ ∧
      (∀ φ : A.Mor, ψ (A.X.tgt φ) = ψ (A.X.src φ)) ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport ψ ⊆ V ∧ ∃ Q : Set A.Obj, IsOpen Q ∧ A.X.IsSaturated Q ∧ C ⊆ Q ∧ Q ⊆ V ∧
        ∀ x ∈ Q, ψ x = 1 := by
  classical
  have hb := A.X.theorem_12_3_2_1.2 hbump
  choose g hg hg01 hg1 hgV hgφ using fun x : C => A.X.theorem_12_3_2_2 hb hV hVs (hCV x.2)
  have hgc : ∀ x : C, Continuous (g x) := fun x =>
    continuousOn_univ.1 (hg x).continuousOn
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => A.X.π '' {y | 1 / 2 < g x y})
    (fun x => A.X.proposition_7_1_8 _ (isOpen_lt continuous_const (hgc x))) (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.2 ⟨⟨z, hz⟩, z, by
        change 1 / 2 < g ⟨z, hz⟩ z
        rw [hg1]; norm_num, rfl⟩)
  set G : A.Obj → ℝ := fun y => ∑ x ∈ s, g x y with hG
  have hGs : A.X.PObj.IsScSmoothMap realPolyfold G := isScSmoothMap_real_finsetSum s fun x _ => hg x
  have hGφ : ∀ φ : A.Mor, G (A.X.tgt φ) = G (A.X.src φ) := fun φ =>
    Finset.sum_congr rfl fun x _ => (hgφ x φ).symm
  have hτ : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  set ψ : A.Obj → ℝ := (fun r : ℝ => Real.smoothTransition (2 * r)) ∘ G with hψ
  set Q : Set A.Obj := {y | 1 / 2 < G y} with hQ
  have hψsupp : support ψ ⊆ ⋃ x ∈ s, tsupport (g x) := by
    intro y hy
    by_contra hn
    apply hy
    have h0 : G y = 0 := Finset.sum_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hn (mem_iUnion₂.2 ⟨x, hx, h⟩)
    change Real.smoothTransition (2 * G y) = 0
    rw [h0, mul_zero, Real.smoothTransition.zero]
  have hcl : IsClosed (⋃ x ∈ s, tsupport (g x)) :=
    s.finite_toSet.isClosed_biUnion fun x _ => isClosed_tsupport _
  have hψV : tsupport ψ ⊆ V :=
    (closure_minimal hψsupp hcl).trans (iUnion₂_subset fun x _ => hgV x)
  have hψ1 : ∀ x ∈ Q, ψ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      have : 1 / 2 < G x := hx
      linarith)
  refine ⟨ψ, (isScSmoothMap_real_of_contDiff hτ).comp hGs, fun φ => ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hψV, Q,
    isOpen_lt continuous_const (continuousOn_univ.1 hGs.continuousOn),
    A.X.isSaturated_iff.2 fun φ h => ?_,
    fun z hz => ?_, fun x hx => hψV (subset_tsupport _ ?_), hψ1⟩
  · change Real.smoothTransition (2 * G _) = Real.smoothTransition (2 * G _)
    rw [hGφ]
  · change 1 / 2 < G (A.X.tgt φ)
    rw [hGφ]; exact h
  · obtain ⟨x, hx, y, hy, hyz⟩ := mem_iUnion₂.1 (hs ⟨z, hz, rfl⟩)
    obtain ⟨φ, hφs, hφt⟩ := A.X.π_eq_π_iff.1 hyz
    change 1 / 2 < G z
    rw [← hφt, hGφ, hφs]
    exact lt_of_lt_of_le hy (Finset.single_le_sum (f := fun x => g x y)
      (fun x _ => (hg01 x y).1) hx)
  · rw [mem_support, hψ1 x hx]; exact one_ne_zero

/-- **`ψ ⊙ Λ` is an sc⁺-multisection on all of `W`** (Lemma 13.2.11) if `ψ` is an sc-smooth
functor with support in the saturated open `V` and `Λ` is a functor on `W|V` with local section
structures near the points of `V`. -/
theorem isScPlusMultisection_cutoff {V : Set A.Obj} (hVs : A.X.IsSaturated V)
    {Λ : A.W → ℚ≥0} (hΛ : IsWFunctorOn A V Λ) (hrep : ∀ x ∈ V, HasRepNear Λ x) {ψ : A.Obj → ℝ}
    (hψ : A.X.PObj.IsScSmoothMap realPolyfold ψ)
    (hψφ : ∀ φ : A.Mor, ψ (A.X.tgt φ) = ψ (A.X.src φ)) (hψV : tsupport ψ ⊆ V) :
    IsScPlusMultisection A (multisectionSmulFun ψ Λ) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨⟨φ, w⟩, hq⟩
    refine multisectionSmulFun_μ (hψφ φ) (fun h0 u => hΛ.apply_μ hVs ?_ u) hq
    exact hψV (subset_tsupport _ h0)
  · by_cases hx : x ∈ V
    · obtain ⟨O, k, s, σ, hO, hxO, h⟩ := hrep x hx
      have h' := h.extendZero
      have hs : ∀ i, IsSection A.P (extendZero O (s i)) := fun i => isSection_extendZero _ _
      refine hasLocalSectionStructure_of_isLocalRepOn hO hxO (s := fun i =>
        Polyfold.sectionSmul A.P ψ (extendZero O (s i))) (σ := σ)
        ⟨h.1, fun i => (h'.2.1 i).sectionSmul hO (hs i) hψ, h.2.2.1, fun w hw => ?_⟩
      exact multisectionSmul_eq_sum_of_isLocalRepOn h' hs (ψ (A.P w)) hw
    · have hO : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
      have hxO : x ∈ (tsupport ψ)ᶜ := fun h => hx (hψV h)
      have hr : HasRepNear (multisectionSmulFun ψ Λ) x :=
        ((isScPlusMultisection_zeroMultisection A).hasRepNear x).congr ⟨_, hO, hxO, fun w hw => by
          unfold multisectionSmulFun
          rw [image_eq_zero_of_notMem_tsupport hw, multisectionSmul_zero]⟩
      obtain ⟨O, k, s, σ, hO, hxO, h⟩ := hr
      exact hasLocalSectionStructure_of_isLocalRepOn hO hxO h

/-- `β (Σ_j t_j s_j) = Σ_j t_j (β s_j)`. -/
theorem paramSec_sectionSmul {ℓ : ℕ} {s : Fin ℓ → A.Obj → A.W} (hs : ∀ j, IsSection A.P (s j))
    (β : A.Obj → ℝ) (t : Fin ℓ → ℝ) :
    paramSec (fun j => Polyfold.sectionSmul A.P β (s j)) t =
      Polyfold.sectionSmul A.P β (paramSec s t) := by
  funext y
  rw [paramSec_apply (fun j => (hs j).sectionSmul), sectionSmul_apply (isSection_paramSec s t),
    paramFib hs t y, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (⟨Polyfold.sectionSmul A.P β (s j) y, (hs j).sectionSmul y⟩ : A.P ⁻¹' {y}) =
      β y • ⟨s j y, hs j y⟩ := Subtype.ext (sectionSmul_apply (hs j) y)
  rw [e, smul_comm]

/-- **Linear families over an open set** (the families `Σ_j t_j s_{ij}` of the proof of
Theorem 15.3.7, near the points of `V`). -/
def IsLinearFamilyOn (V : Set A.Obj) {ℓ : ℕ} (Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0) : Prop :=
  ∀ x ∈ V, ∃ (O : Set A.Obj) (k : ℕ) (s : Fin k → Fin ℓ → A.Obj → A.W) (σ : Fin k → ℚ≥0),
    IsOpen O ∧ x ∈ O ∧ (∀ i j, IsSection A.P (s i j)) ∧
      ∀ t, IsLocalRepOn A (Λ t) O (fun i => paramSec (s i) t) σ

/-- **`ψ ⊙ Λ_t` is a linear family on all of `W`** if `Λ_t` is one over `V ⊇ tsupport ψ`. -/
theorem isLinearFamily_cutoff {V : Set A.Obj} {ℓ : ℕ} {Λ : (Fin ℓ → ℝ) → A.W → ℚ≥0}
    (hΛ : IsLinearFamilyOn V Λ) {ψ : A.Obj → ℝ} (hψ : A.X.PObj.IsScSmoothMap realPolyfold ψ)
    (hψV : tsupport ψ ⊆ V) : IsLinearFamily fun t => multisectionSmulFun ψ (Λ t) := by
  intro x
  by_cases hx : x ∈ V
  · obtain ⟨O, k, s, σ, hO, hxO, hs, h⟩ := hΛ x hx
    refine ⟨O, k, fun i j => Polyfold.sectionSmul A.P ψ (s i j), σ, hO, hxO,
      fun i j => (hs i j).sectionSmul, fun t => ?_⟩
    simp only [paramSec_sectionSmul (hs _)]
    exact ⟨(h t).1, fun i => ((h t).2.1 i).sectionSmul hO (isSection_paramSec _ t) hψ,
      (h t).2.2.1, fun w hw => multisectionSmul_eq_sum_of_isLocalRepOn (h t)
        (fun i => isSection_paramSec _ t) (ψ (A.P w)) hw⟩
  · have hO : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    refine ⟨(tsupport ψ)ᶜ, 1, fun _ _ => fiberZero A.P, fun _ => 1, hO, fun h => hx (hψV h),
      fun _ _ y => (0 : A.P ⁻¹' {y}).2, fun t => ?_⟩
    simp only [paramSec_fiberZero]
    refine ⟨fun _ => one_pos, fun _ => isScPlusSectionOn_fiberZero hO, by simp, fun w hw => ?_⟩
    unfold multisectionSmulFun
    rw [image_eq_zero_of_notMem_tsupport hw, multisectionSmul_zero]
    simp [zeroMultisection]

/-- `dom-supp(β ⊙ Λ) ⊆ dom-supp(Λ) ∩ tsupport β`. -/
theorem domSupp_multisectionSmulFun_subset (β : A.Obj → ℝ) (Λ : A.W → ℚ≥0) :
    domSupp (multisectionSmulFun β Λ) ⊆ domSupp Λ ∩ tsupport β := by
  have key : ∀ x, (∃ w, A.P w = x ∧ w ≠ fiberZero A.P x ∧ 0 < multisectionSmulFun β Λ w) →
      β x ≠ 0 ∧ ∃ w, A.P w = x ∧ w ≠ fiberZero A.P x ∧ 0 < Λ w := by
    rintro x ⟨w, hwx, hw0, hw⟩
    set u : A.P ⁻¹' {x} := ⟨w, hwx⟩
    have hu0 : u ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
    have hw' : 0 < multisectionSmul (β x) Λ (u : A.W) := by
      have h := hw
      unfold multisectionSmulFun at h
      rwa [hwx] at h
    rw [multisectionSmul_fib] at hw'
    unfold smulAt at hw'
    by_cases h0 : β x = 0
    · rw [if_pos h0, if_neg hu0] at hw'
      exact absurd hw' (lt_irrefl _)
    · rw [if_neg h0] at hw'
      refine ⟨h0, _, ((β x)⁻¹ • u).2, fun h => hu0 ?_, hw'⟩
      have h1 : (β x)⁻¹ • u = 0 := Subtype.ext h
      exact (smul_eq_zero_iff_right (inv_ne_zero h0)).1 h1
  exact subset_inter (closure_mono fun x hx => (key x hx).2) (closure_mono fun x hx => (key x hx).1)

end SBLocalization

end Polyfold
