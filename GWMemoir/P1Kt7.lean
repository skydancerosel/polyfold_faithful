import GWMemoir.P1Kt6

/-!
# Theorem 1.12 on the cohomology of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`, genus `0`, three marked points and the class `[ℙ¹]`: the multilinear map `Ψ` on the
cohomology `H*(S²; ℝ)` with values in `H*(M̄_{0,3}; ℝ)`.  The space `M̄_{0,3}` is a point, so that its
cohomology is `ℝ` in degree `0`; here `Ψ` has values in `ℝ`, and `M̄_{0,3}` and the map to it do not
occur.

* `p1ktFm k`, `p1ktD k`: the smooth `k`-forms on `S²` and the exterior derivative;
  **`P1ktHk k`**: the de Rham cohomology `ker d / im d` in degree `k`, **`P1ktH`** its direct sum over
  all degrees, `p1ktCl α` the class of a closed form;
* `p1ktHk_deg`: `Hᵏ(S²) = 0` for `k > 2`; **`p1ktIntEquiv`**: the integral is an isomorphism
  `H²(S²) ≃ ℝ`;
* `p1ktTri α₁ α₂ α₃`: the `6`-form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³` for forms of degrees with sum
  `6` (`p1ktTri_eq_wedge`), `p1ktTri_eq_zero`: it is zero unless all degrees are `2`;
* **`p1ktPsi`**: `Ψ(c₁, c₂, c₃) = ∏ᵢ ∫ cᵢ⁽²⁾`, `c⁽²⁾` the component of degree `2`;
  **`p1ktPsi_symm`**: `Ψ` is super-symmetric; `p1ktPsi_two`: its value on `H² ⊗ H² ⊗ H²`;
* `P1ktRep s o ev Ψ`: `Ψ` is represented by the integrals over the perturbed solution sets of the
  oriented section `(s, o)`; **`p1kt_rep_unique`**: `p1ktPsi` is the only multilinear map with this
  property;
* **`p1kt_theorem_1_12_coh`**: this holds on the space of all stable maps, for every sequence of
  weights.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Module
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.GroupoidalCategory
  Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. The de Rham cohomology of `S²` -/

section DeRham

/-- `d(c τ) = c dτ`. -/
lemma p1kt_extDeriv_smul {k : ℕ} (c : ℝ) {τ : ManifoldForm 𝓘(ℝ, E2) S2 k}
    (_ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ τ) :
    ManifoldForm.extDeriv (c • τ) = c • ManifoldForm.extDeriv τ := by
  funext x
  have e : ManifoldForm.chartForm 𝓘(ℝ, E2) (chartAt E2 x) (c • τ) =
      c • ManifoldForm.chartForm 𝓘(ℝ, E2) (chartAt E2 x) τ := by
    funext y
    ext v
    rfl
  change ManifoldForm.extDeriv (c • τ) x = c • ManifoldForm.extDeriv τ x
  rw [ManifoldForm.extDeriv_apply, ManifoldForm.extDeriv_apply, e]
  exact extDerivWithin_smul c _ (𝓘(ℝ, E2).uniqueDiffOn _ (mem_range_self _))

/-- **The smooth `k`-forms on `S²`.** -/
def p1ktFm (k : ℕ) : Submodule ℝ (ManifoldForm 𝓘(ℝ, E2) S2 k) where
  carrier := {τ | ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ τ}
  add_mem' h h' := h.add h'
  zero_mem' := ManifoldForm.contMDiffForm_zero_form _
  smul_mem' c _ h := p1fm_smul_smooth c h

/-- **The exterior derivative** `Ωᵏ(S²) → Ωᵏ⁺¹(S²)`. -/
def p1ktD (k : ℕ) : p1ktFm k →ₗ[ℝ] p1ktFm (k + 1) where
  toFun τ := ⟨ManifoldForm.extDeriv τ.1, p1fm_contMDiffForm_extDeriv τ.2⟩
  map_add' τ η := Subtype.ext (ManifoldForm.extDeriv_add (τ.2.of_le (by simp)) (η.2.of_le (by simp)))
  map_smul' c τ := Subtype.ext (p1kt_extDeriv_smul c τ.2)

/-- `d² = 0`. -/
theorem p1kt_dd (k : ℕ) (τ : p1ktFm k) : p1ktD (k + 1) (p1ktD k τ) = 0 :=
  Subtype.ext (ManifoldForm.extDeriv_extDeriv (τ.2.of_le (WithTop.coe_le_coe.2 le_top)))

/-- The exact forms: `0` in degree `0`, `im d` in positive degree. -/
def p1ktEx : ∀ k : ℕ, Submodule ℝ (p1ktFm k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (p1ktD k)

/-- **The de Rham cohomology `Hᵏ(S²)`**: closed smooth forms modulo exact ones. -/
def P1ktHk (k : ℕ) : Type _ :=
  LinearMap.ker (p1ktD k) ⧸ (p1ktEx k).comap (LinearMap.ker (p1ktD k)).subtype

instance (k : ℕ) : AddCommGroup (P1ktHk k) := inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (k : ℕ) : Module ℝ (P1ktHk k) := inferInstanceAs (Module ℝ (_ ⧸ _))

/-- The class in `Hᵏ(S²)` of a closed smooth `k`-form. -/
def p1ktMk (k : ℕ) : LinearMap.ker (p1ktD k) →ₗ[ℝ] P1ktHk k := Submodule.mkQ _

lemma p1ktMk_surj (k : ℕ) : Surjective (p1ktMk k) := Submodule.mkQ_surjective _

/-- **Two closed forms have the same class exactly when their difference is exact.** -/
theorem p1ktMk_eq {k : ℕ} {α β : LinearMap.ker (p1ktD k)} :
    p1ktMk k α = p1ktMk k β ↔ (α - β).1 ∈ p1ktEx k := Submodule.Quotient.eq _

/-- **`H*(S²)`**, the direct sum over all degrees. -/
abbrev P1ktH : Type _ := ⨁ k : ℕ, P1ktHk k

/-- **The class in `H*(S²)` of a closed smooth `k`-form.** -/
def p1ktCl {k : ℕ} (α : LinearMap.ker (p1ktD k)) : P1ktH :=
  DirectSum.lof ℝ ℕ P1ktHk k (p1ktMk k α)

/-- `Hᵏ(S²) = 0` for `k > 2`. -/
theorem p1ktHk_deg {k : ℕ} (hk : 2 < k) : Subsingleton (P1ktHk k) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := p1ktMk_surj k a
  obtain ⟨b, rfl⟩ := p1ktMk_surj k b
  exact congrArg _ (Subtype.ext (Subtype.ext ((p1fm_deg_gt_two hk _).trans
    (p1fm_deg_gt_two hk _).symm)))

/-- Every smooth `2`-form on `S²` is closed. -/
def p1ktC2 (α : ManifoldForm 𝓘(ℝ, E2) S2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α) :
    LinearMap.ker (p1ktD 2) :=
  ⟨⟨α, hα⟩, LinearMap.mem_ker.2 (Subtype.ext (p1fm_deg_gt_two (by norm_num) _))⟩

/-- The integral of closed smooth `2`-forms. -/
def p1ktInt0 : LinearMap.ker (p1ktD 2) →ₗ[ℝ] ℝ where
  toFun α := p1fmInt α.1.1
  map_add' α β := p1fmInt_add α.1.2 β.1.2
  map_smul' c α := p1fmInt_smul c α.1.1

lemma p1ktInt0_ker : (p1ktEx 2).comap (LinearMap.ker (p1ktD 2)).subtype = LinearMap.ker p1ktInt0 := by
  ext α
  rw [LinearMap.mem_ker]
  refine Iff.trans ?_ (p1fmInt_eq_zero_iff α.1.2).symm
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β.1, β.2, (congrArg Subtype.val hβ).symm⟩
  · rintro ⟨β, hβ, e⟩
    exact ⟨⟨β, hβ⟩, Subtype.ext e.symm⟩

/-- **The integral on `H²(S²)`.** -/
def p1ktInt : P1ktHk 2 →ₗ[ℝ] ℝ := Submodule.liftQ _ p1ktInt0 p1ktInt0_ker.le

lemma p1ktInt_mk (α : LinearMap.ker (p1ktD 2)) :
    p1ktInt (p1ktMk 2 α) = p1fmInt α.1.1 := rfl

/-- **The integral is an isomorphism `H²(S²) ≃ ℝ`.** -/
def p1ktIntEquiv : P1ktHk 2 ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective p1ktInt ⟨by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ p1ktInt0_ker.ge, by
    intro r
    obtain ⟨D⟩ := p1DiscData_nonempty
    refine ⟨r • p1ktMk 2 (p1ktC2 (D.alpha 0) (D.alpha_contMDiff 0)), ?_⟩
    rw [map_smul]
    exact (congrArg (r * ·) (p1fmInt_alpha D 0)).trans (mul_one r)⟩

end DeRham

/-! ## 2. The form on `(S²)³` -/

section Tri

variable {k₁ k₂ k₃ : ℕ}

open Classical in
/-- **The `6`-form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` on `(S²)³`**, for forms `αᵢ` on `S²` of degrees with sum
`6` (`p1ktTri_eq_wedge`): it is `p1fmForm` if all degrees are `2`, and `0` otherwise. -/
def p1ktTri (α₁ : ManifoldForm 𝓘(ℝ, E2) S2 k₁) (α₂ : ManifoldForm 𝓘(ℝ, E2) S2 k₂)
    (α₃ : ManifoldForm 𝓘(ℝ, E2) S2 k₃) : ManifoldForm (powModel E2 3) (Fin 3 → S2) 6 :=
  if h : k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2 then p1fmForm ![h.1 ▸ α₁, h.2.1 ▸ α₂, h.2.2 ▸ α₃] else 0

lemma p1ktTri_two (α₁ α₂ α₃ : ManifoldForm 𝓘(ℝ, E2) S2 2) :
    p1ktTri α₁ α₂ α₃ = p1fmForm ![α₁, α₂, α₃] := dif_pos ⟨rfl, rfl, rfl⟩

/-- The form is zero unless all degrees are `2`. -/
lemma p1ktTri_eq_zero (h : ¬(k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2)) (α₁ : ManifoldForm 𝓘(ℝ, E2) S2 k₁)
    (α₂ : ManifoldForm 𝓘(ℝ, E2) S2 k₂) (α₃ : ManifoldForm 𝓘(ℝ, E2) S2 k₃) :
    p1ktTri α₁ α₂ α₃ = 0 := dif_neg h

/-- `2 + 2 + 2 = 6` in the index type of an alternating form. -/
lemma p1kt_congr6 {V : Type*} [AddCommGroup V] [Module ℝ V] (hk : 2 + 2 + 2 = 6)
    (g : V [⋀^Fin 6]→ₗ[ℝ] ℝ) (f : V [⋀^Fin (2 + 2 + 2)]→ₗ[ℝ] ℝ) (h : g = f) :
    g = f.domDomCongr (finCongr hk) := by
  subst h
  rfl

/-- **`p1ktTri` is the wedge product of the pull-backs under the projections**, at every point of
`(S²)³`, for the wedge product `altWedge` of the library. -/
theorem p1ktTri_eq_wedge (hk : k₁ + k₂ + k₃ = 6) (α₁ : ManifoldForm 𝓘(ℝ, E2) S2 k₁)
    (α₂ : ManifoldForm 𝓘(ℝ, E2) S2 k₂) (α₃ : ManifoldForm 𝓘(ℝ, E2) S2 k₃) (w : Fin 3 → S2) :
    (show (Fin 3 → E2) [⋀^Fin 6]→L[ℝ] ℝ from p1ktTri α₁ α₂ α₃ w).toAlternatingMap =
      (altWedge (altWedge (p1fmPr 0 α₁ w) (p1fmPr 1 α₂ w)) (p1fmPr 2 α₃ w)).domDomCongr
        (finCongr hk) := by
  by_cases h : k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [p1ktTri_two]
    exact p1kt_congr6 hk _ _ (p1fm_form_eq_wedge ![α₁, α₂, α₃] w)
  · rw [p1ktTri_eq_zero h]
    have h0 : altWedge (altWedge (p1fmPr 0 α₁ w) (p1fmPr 1 α₂ w)) (p1fmPr 2 α₃ w) = 0 := by
      by_contra hne
      exact h (p1fm_degrees hk α₁ α₂ α₃ hne)
    rw [h0]
    rfl

/-- **The form is smooth.** -/
theorem p1ktTri_smooth {α₁ : ManifoldForm 𝓘(ℝ, E2) S2 k₁} {α₂ : ManifoldForm 𝓘(ℝ, E2) S2 k₂}
    {α₃ : ManifoldForm 𝓘(ℝ, E2) S2 k₃} (h₁ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₁)
    (h₂ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₂)
    (h₃ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E2) ∞ α₃) :
    ManifoldForm.ContMDiffForm (powModel E2 3) ∞ (p1ktTri α₁ α₂ α₃) := by
  by_cases h : k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [p1ktTri_two]
    exact p1fm_form_contMDiff (p1fm_smooth_three h₁ h₂ h₃)
  · rw [p1ktTri_eq_zero h]
    exact ManifoldForm.contMDiffForm_zero_form _

/-- **The sc-form `pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`** on the polyfold `(S²)³`, for closed smooth forms. -/
def p1ktTau (α₁ : LinearMap.ker (p1ktD k₁)) (α₂ : LinearMap.ker (p1ktD k₂))
    (α₃ : LinearMap.ker (p1ktD k₃)) : PolyfoldClass.ScForm (powClass E2 S2 3) 6 :=
  toScForm (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift (p1ktTri α₁.1.1 α₂.1.1 α₃.1.1)
    (p1ktTri_smooth α₁.1.2 α₂.1.2 α₃.1.2)

/-- The sc-form is zero unless all degrees are `2`. -/
lemma p1ktTau_eq_zero (h : ¬(k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2)) (α₁ : LinearMap.ker (p1ktD k₁))
    (α₂ : LinearMap.ker (p1ktD k₂)) (α₃ : LinearMap.ker (p1ktD k₃)) : p1ktTau α₁ α₂ α₃ = 0 := by
  have h1 : ManifoldForm.ContMDiffForm (powModel E2 3) ∞
      (0 : ManifoldForm (powModel E2 3) (Fin 3 → S2) 6) := ManifoldForm.contMDiffForm_zero_form _
  have h2 : ManifoldForm.ContMDiffForm (powModel E2 3) ∞
      ((0 : ℝ) • (0 : ManifoldForm (powModel E2 3) (Fin 3 → S2) 6)) := by rwa [smul_zero]
  refine (p1fm_toScForm_congr _ _ _ _ h2 ?_).trans
    ((p1fm_toScForm_smul (powModel E2 3) (Fin 3 → S2) Homeomorph.ulift 0 h1 h2).trans
      (zero_smul ℝ _))
  rw [p1ktTri_eq_zero h, smul_zero]

end Tri

/-! ## 3. The multilinear map -/

section Psi

/-- The integral of the component of degree `2`. -/
def p1ktI : P1ktH →ₗ[ℝ] ℝ := p1ktInt ∘ₗ DirectSum.component ℝ ℕ P1ktHk 2

/-- **The map `Ψ : H*(S²) × H*(S²) × H*(S²) → ℝ`**, `Ψ(c₁, c₂, c₃) = ∏ᵢ ∫_{S²} cᵢ⁽²⁾`, where `c⁽²⁾` is the
component of degree `2`. -/
def p1ktPsi : MultilinearMap ℝ (fun _ : Fin 3 => P1ktH) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 3) ℝ).compLinearMap fun _ => p1ktI

lemma p1ktPsi_apply (c : Fin 3 → P1ktH) : p1ktPsi c = ∏ i, p1ktI (c i) := rfl

lemma p1ktI_lof (c : P1ktHk 2) : p1ktI (DirectSum.lof ℝ ℕ P1ktHk 2 c) = p1ktInt c :=
  congrArg p1ktInt (DirectSum.component.lof_self ℝ (M := P1ktHk) 2 c)

lemma p1ktI_lof_ne {k : ℕ} (hk : k ≠ 2) (c : P1ktHk k) : p1ktI (DirectSum.lof ℝ ℕ P1ktHk k c) = 0 := by
  have h : DirectSum.component ℝ ℕ P1ktHk 2 (DirectSum.lof ℝ ℕ P1ktHk k c) = 0 := by
    rw [DirectSum.component.of, dif_neg hk]
  exact (congrArg p1ktInt h).trans (map_zero _)

/-- **`Ψ(c₁, c₂, c₃) = ∫c₁ · ∫c₂ · ∫c₃` on `H²(S²) ⊗ H²(S²) ⊗ H²(S²)`.** -/
theorem p1ktPsi_two (c : Fin 3 → P1ktHk 2) :
    p1ktPsi (fun i => DirectSum.lof ℝ ℕ P1ktHk 2 (c i)) = ∏ i, p1ktInt (c i) :=
  (p1ktPsi_apply _).trans (Finset.prod_congr rfl fun i _ => p1ktI_lof (c i))

/-- **`Ψ` vanishes on homogeneous classes unless all degrees are `2`.** -/
theorem p1ktPsi_ne {k : Fin 3 → ℕ} (hk : ¬ ∀ i, k i = 2) (c : ∀ i, P1ktHk (k i)) :
    p1ktPsi (fun i => DirectSum.lof ℝ ℕ P1ktHk (k i) (c i)) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 hk
  rw [p1ktPsi_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (p1ktI_lof_ne hi (c i))

/-- **`Ψ` is super-symmetric** for the grading by even and odd forms: if two neighbouring homogeneous
classes of degrees `a`, `b` are interchanged, the value is multiplied by `(-1)^{ab}`. -/
theorem p1ktPsi_symm {k : Fin 3 → ℕ} (c : ∀ i, P1ktHk (k i)) (j : Fin 2) :
    p1ktPsi (fun i => DirectSum.lof ℝ ℕ P1ktHk (k (Equiv.swap j.castSucc j.succ i))
      (c (Equiv.swap j.castSucc j.succ i))) =
      (-1) ^ (k j.castSucc * k j.succ) * p1ktPsi fun i => DirectSum.lof ℝ ℕ P1ktHk (k i) (c i) := by
  have h : p1ktPsi (fun i => DirectSum.lof ℝ ℕ P1ktHk (k (Equiv.swap j.castSucc j.succ i))
      (c (Equiv.swap j.castSucc j.succ i))) =
      p1ktPsi fun i => DirectSum.lof ℝ ℕ P1ktHk (k i) (c i) :=
    (p1ktPsi_apply _).trans ((Equiv.prod_comp (Equiv.swap j.castSucc j.succ)
      fun i => p1ktI (DirectSum.lof ℝ ℕ P1ktHk (k i) (c i))).trans (p1ktPsi_apply _).symm)
  rw [h]
  by_cases hk : ∀ i, k i = 2
  · rw [hk, hk]; norm_num
  · rw [p1ktPsi_ne hk, mul_zero]

end Psi

/-! ## 4. The representation by integrals -/

section Rep

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  {c : StrongPolyfoldBundle pr}

/-- **`Ψ` is represented by the integrals over the perturbed solution sets** of the oriented Fredholm
section `(s, o)` with the map `ev : Z → (S²)³`:

* for closed smooth forms `α₁, α₂, α₃` on `S²` of any degrees with sum `6`, every control pair and every
  admissible perturbation with the orientation inherited from `o`, the integral of
  `ev^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃)` over the perturbed solution set is `Ψ([α₁], [α₂], [α₃])`;
* `Ψ` is zero on homogeneous classes of total degree different from `6`, the index. -/
def P1ktRep (s : FredholmSection c) (o : OrientationRep s)
    (ev : ScMap c.polyfold (powClass E2 S2 3))
    (Ψ : MultilinearMap ℝ (fun _ : Fin 3 => P1ktH) ℝ) : Prop :=
  (∀ (n : Y → ℝ) (V : Set Z), s.1.ControlsCompactness n V →
    ∀ P : OrientedPerturbation s.1 5, (P.IsAdmissible n V ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) →
      ∀ (k : Fin 3 → ℕ), k 0 + k 1 + k 2 = 6 → ∀ α : ∀ i, LinearMap.ker (p1ktD (k i)),
        P.integral (ScMap.pullback ev 6 (p1ktTau (α 0) (α 1) (α 2))) = Ψ fun i => p1ktCl (α i)) ∧
  ∀ (k : Fin 3 → ℕ), k 0 + k 1 + k 2 ≠ 6 → ∀ a : ∀ i, P1ktHk (k i),
    Ψ (fun i => DirectSum.lof ℝ ℕ P1ktHk (k i) (a i)) = 0

/-- **The map `p1ktPsi` is represented by the integrals**, if the invariant of `(s, o)` with `ev` is the
product of the integrals on `2`-forms. -/
theorem p1kt_rep_psi {s : FredholmSection c} {o : OrientationRep s}
    {ev : ScMap c.polyfold (powClass E2 S2 3)} (h : P1jcInv s o ev) : P1ktRep s o ev p1ktPsi := by
  refine ⟨fun n V hn P hP k hk α => ?_, fun k hk a => p1ktPsi_ne (fun h2 => hk ?_) a⟩
  · by_cases h2 : ∀ i, k i = 2
    · obtain rfl : k = fun _ => 2 := funext h2
      have h3 := (h.2.2.2 n V hn).2 P hP ![(α 0).1.1, (α 1).1.1, (α 2).1.1]
        (p1fm_smooth_three (α 0).1.2 (α 1).1.2 (α 2).1.2)
      have e : p1ktTau (α 0) (α 1) (α 2) = p1fmTau ![(α 0).1.1, (α 1).1.1, (α 2).1.1]
          (p1fm_smooth_three (α 0).1.2 (α 1).1.2 (α 2).1.2) :=
        p1fm_toScForm_congr _ _ _ _ _ (p1ktTri_two _ _ _)
      rw [e, h3]
      refine Eq.trans ?_ (p1ktPsi_two fun i => p1ktMk _ (α i)).symm
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      rfl
    · have h3 : p1ktTau (α 0) (α 1) (α 2) = 0 := p1ktTau_eq_zero (fun h => h2 fun i => by
        fin_cases i
        exacts [h.1, h.2.1, h.2.2]) _ _ _
      rw [h3, map_zero]
      exact ((p1fmIntegralₗ P.toCompactOrientedSuborbifold).map_zero).trans
        (p1ktPsi_ne h2 fun i => p1ktMk _ (α i)).symm
  · rw [h2, h2, h2]

/-- **Uniqueness**: the multilinear map which is represented by the integrals is `p1ktPsi`. -/
theorem p1kt_rep_unique {s : FredholmSection c} {o : OrientationRep s}
    {ev : ScMap c.polyfold (powClass E2 S2 3)} (h : P1jcInv s o ev)
    {Ψ : MultilinearMap ℝ (fun _ : Fin 3 => P1ktH) ℝ} (hΨ : P1ktRep s o ev Ψ) : Ψ = p1ktPsi := by
  obtain ⟨n, V, hn⟩ := h.2.2.1
  obtain ⟨P, hP⟩ := (h.2.2.2 n V hn).1
  have h0 := p1kt_rep_psi h
  refine MultilinearMap.dfinsupp_ext fun k => ?_
  ext a
  change Ψ (fun i => DirectSum.lof ℝ ℕ P1ktHk (k i) (a i)) =
    p1ktPsi fun i => DirectSum.lof ℝ ℕ P1ktHk (k i) (a i)
  by_cases hk : k 0 + k 1 + k 2 = 6
  · choose α hα using fun i => p1ktMk_surj (k i) (a i)
    obtain rfl : (fun i => p1ktMk (k i) (α i)) = a := funext hα
    exact (hΨ.1 n V hn P hP k hk α).symm.trans (h0.1 n V hn P hP k hk α)
  · rw [hΨ.2 k hk a, h0.2 k hk a]

end Rep

/-! ## 5. The theorem on the space of all stable maps -/

section Concl

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)}
  {h : P1hmZH Φ A (6 : ℕ)} {T : P1hmShr Φ} {k' : ℕ} {δ' : ℝ}

/-- **`Ψ` on the space of a family of charts**, from the conclusion `P1hqStd` for `2`-forms. -/
theorem p1kt_coh_std {r : OrientationRep (p1hmZDbar h T k' δ')} (H : P1hqStd h T r) :
    P1ktRep (p1hmZDbar h T k' δ') r (p1hqZev h T) p1ktPsi ∧
      ∀ Ψ, P1ktRep (p1hmZDbar h T k' δ') r (p1hqZev h T) Ψ → Ψ = p1ktPsi :=
  ⟨p1kt_rep_psi H.1.2, fun _ H' => p1kt_rep_unique H.1.2 H'⟩

/-- **`Ψ` for an almost complex structure `J`**, from the conclusion `P1hqJ` for `2`-forms. -/
theorem p1kt_coh_J {r : OrientationRep (p1hmZDbar h T k' δ')} {J : AlmostComplexStructure E2 S2}
    {U : P1jcUnif J} {hJ : P1jcTame J} (H : P1hqJ h T r U hJ) :
    P1ktRep (p1hqZDbarJ h T U hJ k' δ') (p1jcOr (p1hqZ_dbarJ_eq h T U hJ k' δ') r)
        (p1hqZevJ h T U) p1ktPsi ∧
      ∀ Ψ, P1ktRep (p1hqZDbarJ h T U hJ k' δ') (p1jcOr (p1hqZ_dbarJ_eq h T U hJ k' δ') r)
        (p1hqZevJ h T U) Ψ → Ψ = p1ktPsi :=
  ⟨p1kt_rep_psi H.1.2, fun _ H' => p1kt_rep_unique H.1.2 H'⟩

end Concl

/-- **The theorem on the cohomology of `S²`** for the weights `p1mob8CT.δ`.  See
`p1kt_theorem_1_12_coh`. -/
theorem p1kt_coh_CT (T : P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) (k' : ℕ)
    (δ' : ℝ) :
    ∃ (o : P1hpZOr p1kr_input.zh T k' δ') (ho : P1hpZNat p1kr_input.zh T o),
      (∀ o', P1hpZNat p1kr_input.zh T o' → o' = o) ∧
      (P1ktRep (p1hmZDbar p1kr_input.zh T k' δ') (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho)
          (p1hqZev p1kr_input.zh T) p1ktPsi ∧
        ∀ Ψ, P1ktRep (p1hmZDbar p1kr_input.zh T k' δ')
          (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho) (p1hqZev p1kr_input.zh T) Ψ →
            Ψ = p1ktPsi) ∧
      ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
        Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
          P1ktRep (p1hqZDbarJ p1kr_input.zh T U ((p1jc_tame_iff J).2 hJ) k' δ')
            (p1jcOr (p1hqZ_dbarJ_eq p1kr_input.zh T U ((p1jc_tame_iff J).2 hJ) k' δ')
              (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho))
            (p1hqZevJ p1kr_input.zh T U) p1ktPsi ∧
          ∀ Ψ, P1ktRep (p1hqZDbarJ p1kr_input.zh T U ((p1jc_tame_iff J).2 hJ) k' δ')
            (p1jcOr (p1hqZ_dbarJ_eq p1kr_input.zh T U ((p1jc_tame_iff J).2 hJ) k' δ')
              (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho))
            (p1hqZevJ p1kr_input.zh T U) Ψ → Ψ = p1ktPsi := by
  have h1 := (p1kr_theorem_1_12.2 T).2 k' δ'
  refine h1.2.2.imp fun o h2 => ?_
  refine h2.imp fun ho h3 => ?_
  refine ⟨h3.1, ?_, ?_⟩
  · exact p1kt_coh_std h3.2.1
  · intro J hc
    refine ⟨(h3.2.2 J hc).1, fun U => ?_⟩
    exact p1kt_coh_J ((h3.2.2 J hc).2 U)

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kt_coh_CT

section Main

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, the case `g = 0`, `m = 3`, `Q = S²`, `A = [ℙ¹]`, on the
cohomology of `S²`**: the map `Ψ : H*(S²)^{⊗3} → ℝ`, `Ψ(c₁, c₂, c₃) = ∏ᵢ ∫_{S²} cᵢ⁽²⁾` (`p1ktPsi`), is
represented by the integrals over the perturbed solution sets, and it is the only multilinear map with
this property.

Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`, let `T` be a locally finite shrinking
of the charts of the space `Z` of all stable maps of the class, and let `o` be the natural orientation
of `∂̄` over `Z`; the space, the bundle, the section and the orientation are those of
`p1kr_theorem_1_12_weights`.

1. For closed smooth forms `α₁, α₂, α₃` on `S²` of any degrees with sum `6`, for every control pair and
   every admissible perturbation with the orientation of `o`, the integral of
   `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the perturbed solution set is `Ψ([α₁], [α₂], [α₃])`; and `Ψ` is zero
   on homogeneous classes of total degree different from the index `6` (`P1ktRep`).
2. A multilinear map `H*(S²)³ → ℝ` with these two properties is `Ψ`.
3. The same holds, with the same `Ψ`, for every smooth almost complex structure `J` on `S²` compatible
   with `ω` and every biholomorphic map `ψ : (S², jStd) → (S², J)`, where the objects of `Z` are read as
   the maps `ψ ∘ u`, as in `p1kr_theorem_1_12_weights`.

Here `H*(S²)` is the direct sum of the de Rham groups `ker d / im d` of the smooth forms, and a
multilinear map in three variables stands for a linear map on `H*(S²)^{⊗3}`.  The values are real numbers:
that `M̄_{0,3}` is a point, so that `H*(M̄_{0,3}) = ℝ` and the factor `γ^*(PD τ)` is `1` for the class `τ` of
the point, is used in the reading and is not stated.  `Ψ` is super-symmetric by `p1ktPsi_symm`. -/
theorem p1kt_theorem_1_12_coh (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
      (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))) (k' : ℕ) (δ' : ℝ) :
    ∃ (o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ')
      (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T o),
      (∀ o', P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T o' → o' = o) ∧
      (P1ktRep (p1hmZDbar (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ')
          (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho)
          (p1wtT.p1hqZev δ hδ _ T) p1ktPsi ∧
        ∀ Ψ, P1ktRep (p1hmZDbar (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ')
          (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho)
          (p1wtT.p1hqZev δ hδ _ T) Ψ → Ψ = p1ktPsi) ∧
      ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
        Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
          P1ktRep (p1wtT.p1hqZDbarJ δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T U
              ((p1jc_tame_iff J).2 hJ) k' δ')
            (p1jcOr (p1wtT.p1hqZ_dbarJ_eq δ hδ _ T U ((p1jc_tame_iff J).2 hJ) k' δ')
              (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho))
            (p1wtT.p1hqZevJ δ hδ _ T U) p1ktPsi ∧
          ∀ Ψ, P1ktRep (p1wtT.p1hqZDbarJ δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T U
              ((p1jc_tame_iff J).2 hJ) k' δ')
            (p1jcOr (p1wtT.p1hqZ_dbarJ_eq δ hδ _ T U ((p1jc_tame_iff J).2 hJ) k' δ')
              (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho))
            (p1wtT.p1hqZevJ δ hδ _ T U) Ψ → Ψ = p1ktPsi := by
  exact p1wtT.p1kt_coh_CT δ hδ T k' δ'

end Main

end GWMemoir
