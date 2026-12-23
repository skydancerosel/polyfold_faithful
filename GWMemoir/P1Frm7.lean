import GWMemoir.P1Frm5
import GWMemoir.P1Frm6
import GWMemoir.P1Fin11

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` and arbitrary `2`-forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`, genus `0`, three marked points and the class `[ℙ¹]`:
`Ψ(α₁, α₂, α₃) = (∫_{S²} α₁)(∫_{S²} α₂)(∫_{S²} α₃)` for all smooth `2`-forms `αᵢ` on `S²`.

## What is formalized

* `p1fmTau α`: the sc-form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on the polyfold `(S²)³` (`p1fm_form_block`,
  `p1fm_form_eq_wedge`); **`p1fm_tau_alpha`**: it is `p1Tau D` for disc data; `p1fm_tau_add`,
  `p1fm_tau_smul`: it is multilinear; **`p1fm_tau_exact`**: it is exact if one `αᵢ` is.
* **`p1fm_functional`**: a linear functional on the `6`-forms of `(S²)³` vanishing on exact forms has
  on `p1fmTau α` the value `∏ ∫ αᵢ` times its value on `p1Tau D`; `p1fm_suborbifold_value`: the
  case of `P ↦ ∫_P f^*τ` on a polyfold without boundary; `p1fm_value_add`, `p1fm_value_smul`.
* **`p1fm_model_value`**: the value `∏ ∫_{S²} αᵢ` on every model `M : P1fbModel` with the natural
  orientation, for every control pair and every admissible perturbation (`p1fm_model_value_three`
  with the forms written out); `p1fm_model_value_cohomologous`, `p1fm_model_value_perm`.
* **`memoir_theorem_1_12_p1_forms`**: Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` and all smooth `2`-forms.
  There are no hypotheses.

## Route

`αᵢ = (∫ αᵢ) γᵢ + dβᵢ` with `γᵢ` the forms of disc data (`p1fmInt_eq_iff`), and the invariant
vanishes on exact forms, since `∂Z = ∅`; the value for disc data is `p1fb_model_value`.
-/

noncomputable section

namespace GWMemoir

/-! ## 1. The sc-form `τ(α₁, α₂, α₃)` -/

/-- **The sc-form `τ(α) = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`** on the polyfold `(S²)³`, for smooth
`2`-forms `αᵢ` on `S²` (`p1fm_form_block`). -/
abbrev p1fmTau (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    PolyfoldClass.ScForm (powClass E2 S2 3) 6 :=
  toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift (p1fmForm α) (p1fm_form_contMDiff hα)

/-- **For disc data `τ(α)` is `p1Tau`.** -/
theorem p1fm_tau_alpha (D : P1DiscData) : p1fmTau D.alpha D.alpha_contMDiff = p1Tau D :=
  p1fm_toScForm_congr (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _ _ (p1fm_form_alpha D)

variable {α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}

lemma p1fm_update_smooth (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3)
    {γ : ManifoldForm 𝓘(ℝ, E2) S2 2} (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ) :
    ∀ j, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (update α i γ j) := fun j => by
  by_cases h : j = i
  · subst h; rwa [update_self]
  · rw [update_of_ne h]; exact hα j

lemma p1fm_smul_smooth {k : ℕ} (c : ℝ) {γ : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (c • γ) :=
  hγ.smulFun le_rfl (f := fun _ => c) contMDiff_const

lemma p1fm_smooth_three {α₁ α₂ α₃ : ManifoldForm 𝓘(ℝ, E2) S2 2}
    (h₁ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₁)
    (h₂ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₂)
    (h₃ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₃) (i : Fin 3) :
    ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ ((![α₁, α₂, α₃] : Fin 3 → _) i) := by
  fin_cases i
  exacts [h₁, h₂, h₃]

lemma p1fm_form_update (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2) (i : Fin 3)
    (γ : ManifoldForm 𝓘(ℝ, E2) S2 2) (w : Fin 3 → S2) :
    p1fmForm (update α i γ) w =
      ((p1fmCo γ (w i) * p1fmCoErase i α w) • p1Det p1Basis : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ) := by
  have h : ∏ j, p1fmCo (update α i γ j) (w j) = p1fmCo γ (w i) * p1fmCoErase i α w := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, p1fmCoErase]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  exact congrArg (fun r : ℝ => (r • p1Det p1Basis : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ)) h

/-- **`τ` is additive in each `αᵢ`.** -/
theorem p1fm_tau_add (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3)
    {γ γ' : ManifoldForm 𝓘(ℝ, E2) S2 2} (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ)
    (hγ' : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ') :
    p1fmTau (update α i (γ + γ')) (p1fm_update_smooth hα i (hγ.add hγ')) =
      p1fmTau (update α i γ) (p1fm_update_smooth hα i hγ) +
        p1fmTau (update α i γ') (p1fm_update_smooth hα i hγ') := by
  have h : p1fmForm (update α i (γ + γ')) =
      p1fmForm (update α i γ) + p1fmForm (update α i γ') := by
    funext w
    have h1 := p1fm_form_update α i (γ + γ') w
    have h2 := congrArg₂ (· + ·) (p1fm_form_update α i γ w) (p1fm_form_update α i γ' w)
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine (congrArg (fun a : ℝ => (a • p1Det p1Basis : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ)) ?_).trans
      (add_smul _ _ (p1Det p1Basis))
    exact add_mul (p1fmCo γ (w i)) (p1fmCo γ' (w i)) (p1fmCoErase i α w)
  exact (p1fm_toScForm_congr (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _
    ((p1fm_form_contMDiff (p1fm_update_smooth hα i hγ)).add
      (p1fm_form_contMDiff (p1fm_update_smooth hα i hγ'))) h).trans
    (p1fm_toScForm_add (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _ _ _)

/-- **`τ` is homogeneous in each `αᵢ`.** -/
theorem p1fm_tau_smul (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3) (r : ℝ)
    {γ : ManifoldForm 𝓘(ℝ, E2) S2 2} (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ) :
    p1fmTau (update α i (r • γ)) (p1fm_update_smooth hα i (p1fm_smul_smooth r hγ)) =
      r • p1fmTau (update α i γ) (p1fm_update_smooth hα i hγ) := by
  have h : p1fmForm (update α i (r • γ)) = r • p1fmForm (update α i γ) := by
    funext w
    have h1 := p1fm_form_update α i (r • γ) w
    have h2 := congrArg (r • ·) (p1fm_form_update α i γ w)
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine (congrArg (fun a : ℝ => (a • p1Det p1Basis : (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ)) ?_).trans
      (mul_smul r _ (p1Det p1Basis))
    exact mul_assoc r (p1fmCo γ (w i)) (p1fmCoErase i α w)
  have hs : ManifoldForm.ContMDiffForm (powModel E2 3) ∞ (r • p1fmForm (update α i γ)) :=
    h ▸ p1fm_form_contMDiff (p1fm_update_smooth hα i (p1fm_smul_smooth r hγ))
  exact (p1fm_toScForm_congr (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _ hs h).trans
    (p1fm_toScForm_smul (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift r _ hs)

/-- **If one `αᵢ` is exact, `τ(α)` is exact**: `τ(…, dβ, …) = d(… ∧ pr_i^*β ∧ …)`. -/
theorem p1fm_tau_exact (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3)
    {β : ManifoldForm 𝓘(ℝ, E2) S2 1} (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β) :
    p1fmTau (update α i (ManifoldForm.extDeriv β))
        (p1fm_update_smooth hα i (p1fm_contMDiffForm_extDeriv hβ)) =
      PolyfoldClass.ScForm.d (toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift
        (p1fmForm5 i β α) (p1fm_form5_contMDiff i hβ hα)) := by
  have h5 := p1fm_form5_contMDiff i hβ hα
  rw [p1fm_d_toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift h5
    (p1fm_contMDiffForm_extDeriv h5)]
  exact p1fm_toScForm_congr (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _ _
    (p1fm_extDeriv_form5 i hβ hα).symm

/-! ## 2. Functionals which vanish on exact forms -/

/-- **A linear functional on the `6`-forms of `(S²)³` which vanishes on exact forms**: replacing `αᵢ`
by `γ` with `∫ γ = 1` divides its value by `∫ αᵢ`. -/
theorem p1fm_functional_step (ℓ : PolyfoldClass.ScForm (powClass E2 S2 3) 6 →ₗ[ℝ] ℝ)
    (hℓ : ∀ η, ℓ (PolyfoldClass.ScForm.d η) = 0)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3)
    {γ : ManifoldForm 𝓘(ℝ, E2) S2 2} (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ)
    (h1 : p1fmInt γ = 1) :
    ℓ (p1fmTau α hα) = p1fmInt (α i) * ℓ (p1fmTau (update α i γ) (p1fm_update_smooth hα i hγ)) := by
  obtain ⟨β, hβ, e⟩ := (p1fmInt_eq_iff (hα i) (p1fm_smul_smooth (p1fmInt (α i)) hγ)).1
    (by rw [p1fmInt_smul, h1, mul_one])
  have h2 : p1fmTau α hα = p1fmTau (update α i (p1fmInt (α i) • γ + ManifoldForm.extDeriv β))
      (p1fm_update_smooth hα i ((p1fm_smul_smooth _ hγ).add (p1fm_contMDiffForm_extDeriv hβ))) :=
    p1fm_toScForm_congr (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _ _
      (congrArg p1fmForm (by rw [← e, update_eq_self]))
  rw [h2, p1fm_tau_add hα i (p1fm_smul_smooth _ hγ) (p1fm_contMDiffForm_extDeriv hβ),
    p1fm_tau_smul hα i _ hγ, p1fm_tau_exact hα i hβ, map_add, hℓ, map_smul, add_zero, smul_eq_mul]

/-- **A linear functional on the `6`-forms of `(S²)³` which vanishes on exact forms** takes on
`τ(α₁, α₂, α₃)` the value `∏ ∫ αᵢ` times its value on `p1Tau D`, for all disc data `D`. -/
theorem p1fm_functional (ℓ : PolyfoldClass.ScForm (powClass E2 S2 3) 6 →ₗ[ℝ] ℝ)
    (hℓ : ∀ η, ℓ (PolyfoldClass.ScForm.d η) = 0)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (D : P1DiscData) :
    ℓ (p1fmTau α hα) = (∏ i, p1fmInt (α i)) * ℓ (p1Tau D) := by
  have hD := D.alpha_contMDiff
  have s0 := p1fm_update_smooth hα 0 (hD 0)
  have s1 := p1fm_update_smooth s0 1 (hD 1)
  have s2 := p1fm_update_smooth s1 2 (hD 2)
  have e : update (update (update α 0 (D.alpha 0)) 1 (D.alpha 1)) 2 (D.alpha 2) = D.alpha := by
    funext j; fin_cases j <;> rfl
  have h3 : p1fmTau _ s2 = p1Tau D :=
    (p1fm_toScForm_congr (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift _
      (p1fm_form_contMDiff hD) (congrArg p1fmForm e)).trans (p1fm_tau_alpha D)
  rw [p1fm_functional_step ℓ hℓ hα 0 (hD 0) (p1fmInt_alpha D 0),
    p1fm_functional_step ℓ hℓ s0 1 (hD 1) (p1fmInt_alpha D 1),
    p1fm_functional_step ℓ hℓ s1 2 (hD 2) (p1fmInt_alpha D 2), h3, Fin.prod_univ_three]
  have a1 : update α 0 (D.alpha 0) 1 = α 1 := rfl
  have a2 : update (update α 0 (D.alpha 0)) 1 (D.alpha 1) 2 = α 2 := rfl
  rw [a1, a2]
  ring

/-- **On a polyfold without boundary**: for an sc-smooth map `f : Z → (S²)³` and a compact oriented
branched suborbifold of dimension `6`, `∫ f^*τ(α) = ∏ ∫ αᵢ · ∫ f^*(p1Tau D)`. -/
theorem p1fm_suborbifold_value {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}
    (hbd : c.boundary = ∅) (f : ScMap c (powClass E2 S2 3)) (P : CompactOrientedSuborbifold c 5)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (D : P1DiscData) :
    P.integral (ScMap.pullback f 6 (p1fmTau α hα)) =
      (∏ i, p1fmInt (α i)) * P.integral (ScMap.pullback f 6 (p1Tau D)) := by
  refine p1fm_functional ((p1fmIntegralₗ P).comp (ScMap.pullback f 6)) (fun η => ?_) hα D
  have h := LinearMap.congr_fun (ScMap.d_comp_pullback f 5) η
  change P.integral (ScMap.pullback f 6 (PolyfoldClass.ScForm.d η)) = 0
  have h' : ScMap.pullback f 6 (PolyfoldClass.ScForm.d η) =
    PolyfoldClass.ScForm.d (ScMap.pullback f 5 η) := h.symm
  rw [h']
  exact p1fm_integral_d hbd P _

/-- **The value is additive in each `αᵢ`**, for every sc-smooth map to `(S²)³` and every compact
oriented branched suborbifold of dimension `6`. -/
theorem p1fm_value_add {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}
    (f : ScMap c (powClass E2 S2 3)) (P : CompactOrientedSuborbifold c 5)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3)
    {γ γ' : ManifoldForm 𝓘(ℝ, E2) S2 2} (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ)
    (hγ' : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ') :
    P.integral (ScMap.pullback f 6 (p1fmTau (update α i (γ + γ'))
        (p1fm_update_smooth hα i (hγ.add hγ')))) =
      P.integral (ScMap.pullback f 6 (p1fmTau (update α i γ) (p1fm_update_smooth hα i hγ))) +
      P.integral (ScMap.pullback f 6 (p1fmTau (update α i γ') (p1fm_update_smooth hα i hγ'))) := by
  rw [p1fm_tau_add hα i hγ hγ']
  exact map_add ((p1fmIntegralₗ P).comp (ScMap.pullback f 6)) _ _

/-- **The value is homogeneous in each `αᵢ`.** -/
theorem p1fm_value_smul {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}
    (f : ScMap c (powClass E2 S2 3)) (P : CompactOrientedSuborbifold c 5)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (i : Fin 3) (r : ℝ)
    {γ : ManifoldForm 𝓘(ℝ, E2) S2 2} (hγ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ γ) :
    P.integral (ScMap.pullback f 6 (p1fmTau (update α i (r • γ))
        (p1fm_update_smooth hα i (p1fm_smul_smooth r hγ)))) =
      r * P.integral (ScMap.pullback f 6
        (p1fmTau (update α i γ) (p1fm_update_smooth hα i hγ))) := by
  rw [p1fm_tau_smul hα i r hγ]
  exact map_smul ((p1fmIntegralₗ P).comp (ScMap.pullback f 6)) r _

/-! ## 3. The value on the models -/

section Model

variable (M : P1fbModel) (h : M.Oriented) {n : M.WPt → ℝ} {U : Set M.ZPt}

/-- **`Ψ^{ℙ¹}_{[ℙ¹],0,3}(α₁, α₂, α₃) = (∫_{S²} α₁)(∫_{S²} α₂)(∫_{S²} α₃)` for all smooth `2`-forms**
(memoir Theorem 1.12, p. 9): on every model `W → Z` with the natural orientation, for every pair
`(n, U)` controlling compactness and every admissible perturbation. -/
theorem p1fm_model_value (hn : M.dbar.1.ControlsCompactness n U)
    {P : OrientedPerturbation M.dbar.1 5} (hP : M.Admissible h n U P)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) :
    P.integral (ScMap.pullback M.ev 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i) := by
  obtain ⟨-, hbd, -, -, -, hv⟩ := p1fb_model_value M h
  obtain ⟨D⟩ := p1DiscData_nonempty
  have h1 := p1fm_suborbifold_value hbd M.ev P.toCompactOrientedSuborbifold hα D
  have h2 := (hv n U hn).2 P hP D
  exact h1.trans ((congrArg (_ * ·) h2).trans (mul_one _))

/-- The same with the three forms written out. -/
theorem p1fm_model_value_three (hn : M.dbar.1.ControlsCompactness n U)
    {P : OrientedPerturbation M.dbar.1 5} (hP : M.Admissible h n U P)
    {α₁ α₂ α₃ : ManifoldForm 𝓘(ℝ, E2) S2 2} (h₁ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₁)
    (h₂ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₂)
    (h₃ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₃) :
    P.integral (ScMap.pullback M.ev 6 (p1fmTau ![α₁, α₂, α₃] (p1fm_smooth_three h₁ h₂ h₃))) =
      p1fmInt α₁ * p1fmInt α₂ * p1fmInt α₃ := by
  rw [p1fm_model_value M h hn hP (p1fm_smooth_three h₁ h₂ h₃), Fin.prod_univ_three]
  rfl

/-- **The value depends on the cohomology classes only**: two triples of smooth `2`-forms with
`αᵢ − α'ᵢ` exact for all `i` have the same value. -/
theorem p1fm_model_value_cohomologous (hn : M.dbar.1.ControlsCompactness n U)
    {P : OrientedPerturbation M.dbar.1 5} (hP : M.Admissible h n U P)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i))
    {α' : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2}
    (hα' : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α' i))
    (hd : ∀ i, ∃ β : ManifoldForm 𝓘(ℝ, E2) S2 1, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ β ∧
      α i = α' i + ManifoldForm.extDeriv β) :
    P.integral (ScMap.pullback M.ev 6 (p1fmTau α hα)) =
      P.integral (ScMap.pullback M.ev 6 (p1fmTau α' hα')) := by
  rw [p1fm_model_value M h hn hP hα, p1fm_model_value M h hn hP hα']
  exact Finset.prod_congr rfl fun i _ => (p1fmInt_eq_iff (hα i) (hα' i)).2 (hd i)

/-- **The value is invariant under permutations of the `αᵢ`** (their degree is even). -/
theorem p1fm_model_value_perm (hn : M.dbar.1.ControlsCompactness n U)
    {P : OrientedPerturbation M.dbar.1 5} (hP : M.Admissible h n U P)
    (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)) (σ : Equiv.Perm (Fin 3)) :
    P.integral (ScMap.pullback M.ev 6 (p1fmTau (fun i => α (σ i)) fun i => hα (σ i))) =
      P.integral (ScMap.pullback M.ev 6 (p1fmTau α hα)) := by
  rw [p1fm_model_value M h hn hP hα, p1fm_model_value M h hn hP fun i => hα (σ i)]
  exact Equiv.prod_comp σ fun i => p1fmInt (α i)

end Model

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` and all smooth `2`-forms** (p. 9):
`Ψ^{ℙ¹}_{[ℙ¹],0,3}(α₁, α₂, α₃) = (∫_{S²} α₁)(∫_{S²} α₂)(∫_{S²} α₃)`.

There is a strong polyfold bundle `W → Z` over stable maps with `∂Z = ∅`.  The Cauchy–Riemann
section `∂̄_J` is naturally oriented, of index `6`, with compact solution set.  Control pairs exist;
for every control pair `(n, U)` admissible perturbations `λ` exist, and for all of them and all
smooth `2`-forms `α₁, α₂, α₃` on `S²`,
`∫_{S(∂̄_J, λ)} ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∏ᵢ ∫_{S²} αᵢ`, with the integrals over `S²` for the
complex orientation (`p1fmInt`).  Every holomorphic stable map of arithmetic genus `0` with three
marked points and class `[ℙ¹]` is isomorphic to an object of `Z`.

Readings.  Those of `memoir_theorem_1_12_p1`, except for the forms: every `2`-form on `S²` is
closed, and forms of other degrees do not contribute (`p1fm_degrees`). -/
theorem memoir_theorem_1_12_p1_forms :
    ∃ (M : P1fbModel) (h : M.Oriented),
      (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P →
          ∀ (α : Fin 3 → ManifoldForm 𝓘(ℝ, E2) S2 2)
            (hα : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ (α i)),
            P.integral (ScMap.pullback M.ev 6 (p1fmTau α hα)) = ∏ i, p1fmInt (α i)) ∧
      ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
        ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) := by
  obtain ⟨M, h, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := memoir_theorem_1_12_p1
  exact ⟨M, h, ⟨h1, h2, h3, h4, fun n U hn => ⟨(h5 n U hn).1, fun P hP α hα =>
    p1fm_model_value M h hn hP hα⟩⟩, h6⟩

end GWMemoir
