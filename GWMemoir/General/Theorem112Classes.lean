import GWMemoir.General.InvariantControlPairs
import GWMemoir.General.WedgeProductDeRham

/-!
# Theorem 1.12: the invariants as multilinear forms on cohomology

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, pp. 9–10: the invariants are the multilinear
maps on `H^*(Q; ℝ)`, super-symmetric with respect to the grading by even and odd forms, given by
`([α₁], …, [α_m]) ↦ ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m`; they vanish if the Fredholm index is not the degree of the form.

Here `H^*(Q; ℝ) = ⨁ₖ Hᵏ(Q; ℝ)` is the de Rham cohomology (`TotalDeRham`), and the products are those of `WedgeProductDeRham`.

## Main results

* `admissiblePerturbations o k`, `admissiblePointPerturbations o`: the perturbations of a section with the orientation
  inherited from `o` which are admissible for some pair `(n, U)` controlling compactness; they exist
  (`admissiblePerturbations_nonempty`, `admissiblePointPerturbations_nonempty`).
* `evProduct ev n α`: the form `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` (its component of degree `n`); `evProduct_eq_pullback`.
* **`existsUnique_class_invariant`**, **`existsUnique_class_invariant_zero`**: for an oriented sc-Fredholm section with compact
  solution set and a map `ev : Z → M^m`, the integrals (for index `0` the counts) of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` define exactly one
  multilinear form on `H^*(M; ℝ)`; `class_invariant_eq_zero`, `class_invariant_zero_eq_zero`: it vanishes on classes with `∑ deg α_i` different from the index.
* **`class_invariant_swap`**, `class_invariant_zero_swap`: super-symmetry, if the integrals are invariant under the exchange of
  two neighbouring factors of `M^m` (`IsFactorInvariant`, `IsFactorInvariantZero`); `isFactorInvariant_of_symmetry`: this holds if a symmetry
  `r : Z → Z` with `ev ∘ r = s ∘ ev` carries one admissible perturbation to another one.
* **`Theorem112Inputs.theorem_1_12_classes`**, **`Theorem112Inputs.theorem_1_12_classes_index_zero`**: Theorem 1.12 for
  `Z_{g,m,A}` in the multilinear form.
* `toFun_evComponent`: `ev_i` maps the class of `(S, j, M, D, u)` to `u(z_i)`.

## Comparison with the statement of the memoir

The statement on super-symmetry uses the symmetry of `Z_{g,m,A}` which renumbers the marked points.  In terms of integrals it is
the invariance `∫ ev^*(s^*τ) = ∫ ev^*τ` for closed forms `τ` on `Q^m` and the exchange `s` of two neighbouring factors.  This is the
hypothesis `IsFactorInvariant` of `class_invariant_swap`.  The factor `γ^*(PD τ)` of the memoir is not included, as in
`Theorem112`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain

/-! ## 1. Admissible perturbations -/

section Perturbations

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}
  {s : FredholmSection c}

/-- The oriented perturbations of dimension `k + 1` which are admissible for some pair `(n, U)` controlling compactness and
carry the orientation inherited from `o`.  The condition `IsInheritedFrom` includes that `λ` is a regular (structurable) perturbation in
the model of `o`; for all `λ` in general position see `canonicalPerturbations` in `Theorem112AllPerturbations`. -/
def admissiblePerturbations (o : OrientationRep s) (k : ℕ) : Set (OrientedPerturbation s.1 k) :=
  {P | (∃ n U, s.1.ControlsCompactness n U ∧ P.IsAdmissible n U) ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P}

/-- The perturbations of dimension `0` which are admissible for some pair `(n, U)` controlling compactness and carry the
signs inherited from `o`.  The condition `IsInheritedFromPoint` includes that `λ` is a regular (structurable) perturbation in the model
of `o`; for all `λ` in general position see `canonicalPointPerturbations` in `Theorem112AllPerturbations`. -/
def admissiblePointPerturbations (o : OrientationRep s) : Set (PointOrientedPerturbation s.1) :=
  {P | (∃ n U, s.1.ControlsCompactness n U ∧ P.IsAdmissible n U) ∧
    IsInheritedFromPoint (fun o P => P.IsCanonical o.hF.2 o.hsec o.o) o P}

private lemma exists_control (hcs : s.1.HasCompactSolutionSet) : ∃ (n : Y → ℝ) (U : Set Z), s.1.ControlsCompactness n U := by
  obtain ⟨n, hn⟩ := proposition_16_3_10 (c := c)
  have hprop : s.1.IsProper := ((theorem_16_6_4 s).out 0 1).1 hcs
  obtain ⟨U, hU, hsU, hcpt⟩ := hprop.2 n hn
  exact ⟨n, U, hn, hU, hsU, hcpt⟩

/-- Admissible perturbations exist. -/
theorem admissiblePerturbations_nonempty {o : OrientationRep s} {k : ℕ} (hbump : c.polyfold.AdmitsBumpFunctions)
    (hbd : c.polyfold.boundary = ∅) (hcs : s.1.HasCompactSolutionSet) (H : CanonicalInput_all o (k + 1)) :
    (admissiblePerturbations o k).Nonempty := by
  obtain ⟨n, U, h⟩ := exists_control hcs
  obtain ⟨⟨P, a, i⟩, -⟩ := theorem_16_6_6_canonical_wellDefined_all hbump hbd hcs h.1 h.2.1 h H
  exact ⟨P, ⟨n, U, h, a⟩, i⟩

/-- Admissible perturbations exist for index `0`. -/
theorem admissiblePointPerturbations_nonempty {o : OrientationRep s} (hbump : c.polyfold.AdmitsBumpFunctions)
    (hbd : c.polyfold.boundary = ∅) (hcs : s.1.HasCompactSolutionSet) (H : CanonicalInput_all o 0) :
    (admissiblePointPerturbations o).Nonempty := by
  obtain ⟨n, U, h⟩ := exists_control hcs
  obtain ⟨⟨P, a, i⟩, -⟩ := theorem_16_6_6_index_zero_wellDefined_all hbump hbd hcs h.1 h.2.1 h H
  exact ⟨P, ⟨n, U, h, a⟩, i⟩

end Perturbations

/-! ## 2. The multilinear form of an oriented sc-Fredholm section -/

section Classes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {X' : Type 1} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M)

/-- The polyfold `M^m`. -/
local notation "Mᵐ" => manifoldClass (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h

section EvProduct

variable {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z} {d : Fin m → ℕ}

/-- **The form `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on `Z`** for smooth forms `α_i` on `M` and the components `ev_i` of `ev : Z → M^m`: its
component of degree `n`, that is, the form itself if `∑ deg α_i = n`, and `0` otherwise. -/
def evProduct (ev : ScMap c Mᵐ) (n : ℕ) (α : ∀ i, closedForms I M (d i)) : ScForm c n :=
  productForm (componentMap h h' ev) n fun i => toScFormₗ h' (d i) (α i).1

/-- `ev₁^*α₁ ∧ … ∧ ev_m^*α_m = ev^*(pr₁^*α₁ ∧ … ∧ pr_m^*α_m)`. -/
theorem evProduct_eq_pullback (ev : ScMap c Mᵐ) (n : ℕ) (α : ∀ i, closedForms I M (d i)) :
    evProduct h h' ev n α = ScMap.pullback ev n (closedPowProduct h h' n α).1 :=
  (pullback_powProductForm h h' ev n fun i => (α i).1).symm

/-- If `∑ deg α_i = n`, then `evProduct` is the product of the forms `ev_i^*α_i` in the algebra of forms on `Z`. -/
theorem ofForm_evProduct (ev : ScMap c Mᵐ) {n : ℕ} (hn : ∑ i, d i = n) (α : ∀ i, closedForms I M (d i)) :
    ofForm c n (evProduct h h' ev n α) =
      (List.ofFn fun i => ofForm c (d i) (ScMap.pullback (componentMap h h' ev i) (d i) (toScFormₗ h' (d i) (α i).1))).prod :=
  ofForm_productForm _ hn _

theorem evProduct_eq_zero (ev : ScMap c Mᵐ) {n : ℕ} (hn : ∑ i, d i ≠ n) (α : ∀ i, closedForms I M (d i)) : evProduct h h' ev n α = 0 :=
  productForm_eq_zero _ hn _

end EvProduct

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}
  {s : FredholmSection c} {o : OrientationRep s}

/-- **The invariant as a multilinear form** (Theorem 1.12, index `k + 1`).  Let `s` be an sc-Fredholm section with compact
solution set and orientation `o` over a polyfold `Z` without boundary, and `ev : Z → M^m` an sc-smooth map.  There is exactly one
multilinear form `Φ` on `H^*(M; ℝ)` with `Φ([α₁], …, [α_m]) = ∫ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the solution sets of all admissible
perturbations. -/
theorem existsUnique_class_invariant {k : ℕ} (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (Ho : CanonicalInput_all o (k + 1)) (ev : ScMap c.polyfold Mᵐ) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ,
      ∀ P ∈ admissiblePerturbations o k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
        P.integral (evProduct h h' ev (k + 1) α) = Φ fun i => totalDeRhamClass I M (d i) (α i) := by
  obtain ⟨Ψ, ⟨h1, h2⟩, -⟩ := existsUnique_invariant hbump hbd hcs Ho ev
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_multilinear h h' Ψ h2
  obtain ⟨P₀, hP₀⟩ := admissiblePerturbations_nonempty hbump hbd hcs Ho
  have key : ∀ P ∈ admissiblePerturbations o k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      P.integral (evProduct h h' ev (k + 1) α) = Φ fun i => totalDeRhamClass I M (d i) (α i) := by
    rintro P ⟨⟨n, U, hc, a⟩, i⟩ d α
    rw [hΦ, evProduct_eq_pullback]
    exact h1 n U hc P a i _
  exact ⟨Φ, key, fun Φ' h' => multilinear_ext_deRham fun d α => (h' P₀ hP₀ d α).symm.trans (key P₀ hP₀ d α)⟩

/-- **The invariant as a multilinear form for index `0`**, with the weighted signed counts of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem existsUnique_class_invariant_zero (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (Ho : CanonicalInput_all o 0) (ev : ScMap c.polyfold Mᵐ) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ,
      ∀ P ∈ admissiblePointPerturbations o, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
        P.count (evProduct h h' ev 0 α) = Φ fun i => totalDeRhamClass I M (d i) (α i) := by
  obtain ⟨Ψ, h1, -⟩ := existsUnique_invariant_zero hbump hbd hcs Ho ev
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_multilinear h h' Ψ fun τ hτ => by
    rw [show τ = 0 from Subtype.ext ((Submodule.mem_bot ℝ).1 hτ), map_zero]
  obtain ⟨P₀, hP₀⟩ := admissiblePointPerturbations_nonempty hbump hbd hcs Ho
  have key : ∀ P ∈ admissiblePointPerturbations o, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      P.count (evProduct h h' ev 0 α) = Φ fun i => totalDeRhamClass I M (d i) (α i) := by
    rintro P ⟨⟨n, U, hc, a⟩, i⟩ d α
    rw [hΦ, evProduct_eq_pullback]
    exact h1 n U hc P a i _
  exact ⟨Φ, key, fun Φ' h' => multilinear_ext_deRham fun d α => (h' P₀ hP₀ d α).symm.trans (key P₀ hP₀ d α)⟩

/-- **The invariant vanishes if the index is not the degree of the form** (p. 10). -/
theorem class_invariant_eq_zero {k : ℕ} {ev : ScMap c.polyfold Mᵐ} {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hne : (admissiblePerturbations o k).Nonempty)
    (hΦ : ∀ P ∈ admissiblePerturbations o k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      P.integral (evProduct h h' ev (k + 1) α) = Φ fun i => totalDeRhamClass I M (d i) (α i))
    {d : Fin m → ℕ} (hd : ∑ i, d i ≠ k + 1) (α : ∀ i, closedForms I M (d i)) :
    Φ (fun i => totalDeRhamClass I M (d i) (α i)) = 0 := by
  obtain ⟨P, hP⟩ := hne
  rw [← hΦ P hP, evProduct_eq_zero h h' ev hd]
  simpa only [zero_smul, zero_mul] using integral_smul_form P.toCompactOrientedSuborbifold 0 0

/-! ## 3. Super-symmetry -/

/-- **The integrals of `ev^*τ` are invariant under the permutation `σ` of the factors of `M^m`**: there are admissible
perturbations `P`, `P'` with `∫_{P'} ev^*τ = ∫_P ev^*(s^*τ)` for all closed forms `τ` on `M^m`, where
`s(w)_i = w_{σ(i)}`. -/
def IsFactorInvariant (o : OrientationRep s) (k : ℕ) (ev : ScMap c.polyfold Mᵐ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ P ∈ admissiblePerturbations o k, ∃ P' ∈ admissiblePerturbations o k, ∀ τ : closedScForms Mᵐ (k + 1),
    P'.integral (ScMap.pullback ev (k + 1) τ.1) =
      P.integral (ScMap.pullback ev (k + 1) (ScMap.pullback (factorPerm (I := I) h σ) (k + 1) τ.1))

/-- **A symmetry of `Z` gives the invariance.**  Let `r : Z → Z` be an sc-smooth map with `ev ∘ r = s ∘ ev` for the permutation `s`
of the factors given by `σ`, for instance the renumbering of the marked points, and let `P`, `P'` be admissible perturbations such
that `∫_{P'} ζ = ∫_P r^*ζ` for all closed forms `ζ` on `Z`, that is, `P' = r_* P`.  Then the integrals are invariant under `σ`. -/
theorem isFactorInvariant_of_symmetry {k : ℕ} {ev : ScMap c.polyfold Mᵐ} {σ : Equiv.Perm (Fin m)}
    (hZ : c.polyfold.IsEffective) (r : ScMap c.polyfold c.polyfold)
    (hr : ScMap.comp hZ r ev = ScMap.comp (manifoldClass_isEffective h) ev (factorPerm (I := I) h σ))
    {P P' : OrientedPerturbation s.1 k} (hP : P ∈ admissiblePerturbations o k) (hP' : P' ∈ admissiblePerturbations o k)
    (e : ∀ ζ : ScForm c.polyfold (k + 1), ScForm.d ζ = 0 → P'.integral ζ = P.integral (ScMap.pullback r (k + 1) ζ)) :
    IsFactorInvariant h o k ev σ := by
  refine ⟨P, hP, P', hP', fun τ => (e _ (d_pullback_eq_zero ev τ.2)).trans ?_⟩
  have h1 := congrArg (fun f => ScMap.pullback f (k + 1) τ.1) hr
  simp only [ScMap.pullback_comp, LinearMap.comp_apply] at h1
  rw [h1]

/-- **Super-symmetry of the invariant.**  If the integrals are invariant under the exchange of the factors `i` and `i + 1`, then
exchanging `α_i` and `α_{i+1}` multiplies `Φ([α₁], …, [α_m])` by `(-1)^{deg α_i deg α_{i+1}}`. -/
theorem class_invariant_swap {k : ℕ} (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (Ho : CanonicalInput_all o (k + 1)) {ev : ScMap c.polyfold Mᵐ}
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hΦ : ∀ P ∈ admissiblePerturbations o k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      P.integral (evProduct h h' ev (k + 1) α) = Φ fun i => totalDeRhamClass I M (d i) (α i))
    (i : ℕ) (hi : i + 1 < m) (hinv : IsFactorInvariant h o k ev (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩))
    {d : Fin m → ℕ} (α : ∀ i, closedForms I M (d i)) :
    Φ (fun j => totalDeRhamClass I M (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Φ fun j => totalDeRhamClass I M (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) := by
  obtain ⟨Ψ, ⟨h1, -⟩, -⟩ := existsUnique_invariant hbump hbd hcs Ho ev
  have h1' : ∀ P ∈ admissiblePerturbations o k, ∀ τ : closedScForms Mᵐ (k + 1),
      P.integral (ScMap.pullback ev (k + 1) τ.1) = Ψ τ := by
    rintro P ⟨⟨n, U, hc, a⟩, i⟩ τ
    exact h1 n U hc P a i τ
  obtain ⟨P, hP, P', hP', e⟩ := hinv
  refine multilinear_swap h h' (Ψ := Ψ) (fun d α => ?_) i hi (fun τ => ?_) α
  · rw [← hΦ P hP, evProduct_eq_pullback]
    exact h1' P hP _
  · exact ((h1' P hP _).symm.trans (e τ).symm).trans (h1' P' hP' τ)

/-- **The counts of `ev^*τ` are invariant under the permutation `σ` of the factors of `M^m`** (index `0`): there are admissible
perturbations `P`, `P'` with equal counts of `ev^*τ` over `P'` and `ev^*(s^*τ)` over `P` for all closed `0`-forms `τ`. -/
def IsFactorInvariantZero (o : OrientationRep s) (ev : ScMap c.polyfold Mᵐ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ P ∈ admissiblePointPerturbations o, ∃ P' ∈ admissiblePointPerturbations o, ∀ τ : closedScForms Mᵐ 0,
    P'.count (ScMap.pullback ev 0 τ.1) =
      P.count (ScMap.pullback ev 0 (ScMap.pullback (factorPerm (I := I) h σ) 0 τ.1))

/-- **The invariant of index `0` vanishes if `∑ deg α_i ≠ 0`.** -/
theorem class_invariant_zero_eq_zero {ev : ScMap c.polyfold Mᵐ} {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hne : (admissiblePointPerturbations o).Nonempty)
    (hΦ : ∀ P ∈ admissiblePointPerturbations o, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      P.count (evProduct h h' ev 0 α) = Φ fun i => totalDeRhamClass I M (d i) (α i))
    {d : Fin m → ℕ} (hd : ∑ i, d i ≠ 0) (α : ∀ i, closedForms I M (d i)) :
    Φ (fun i => totalDeRhamClass I M (d i) (α i)) = 0 := by
  obtain ⟨P, hP⟩ := hne
  rw [← hΦ P hP, evProduct_eq_zero h h' ev hd]
  simpa only [zero_smul, zero_mul] using count_smul_form P.toPointSuborbifold 0 0

/-- **Super-symmetry of the invariant of index `0`**, if the counts are invariant under the exchange of the factors `i`,
`i + 1`. -/
theorem class_invariant_zero_swap (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (Ho : CanonicalInput_all o 0) {ev : ScMap c.polyfold Mᵐ}
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hΦ : ∀ P ∈ admissiblePointPerturbations o, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      P.count (evProduct h h' ev 0 α) = Φ fun i => totalDeRhamClass I M (d i) (α i))
    (i : ℕ) (hi : i + 1 < m) (hinv : IsFactorInvariantZero h o ev (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩))
    {d : Fin m → ℕ} (α : ∀ i, closedForms I M (d i)) :
    Φ (fun j => totalDeRhamClass I M (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Φ fun j => totalDeRhamClass I M (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) := by
  obtain ⟨Ψ, h1, -⟩ := existsUnique_invariant_zero hbump hbd hcs Ho ev
  have h1' : ∀ P ∈ admissiblePointPerturbations o, ∀ τ : closedScForms Mᵐ 0,
      P.count (ScMap.pullback ev 0 τ.1) = Ψ τ := by
    rintro P ⟨⟨n, U, hc, a⟩, i⟩ τ
    exact h1 n U hc P a i τ
  obtain ⟨P, hP, P', hP', e⟩ := hinv
  refine multilinear_swap h h' (Ψ := Ψ) (fun d α => ?_) i hi (fun τ => ?_) α
  · rw [← hΦ P hP, evProduct_eq_pullback]
    exact h1' P hP _
  · exact ((h1' P hP _).symm.trans (e τ).symm).trans (h1' P' hP' τ)

end Classes

/-! ## 4. Theorem 1.12 -/

section GW

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

namespace Theorem112Inputs

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)}
  {CS : CSPred (goodUniformizers om m δ)} (H : Theorem112Inputs J h0 h1 g c CS)
  [Nontrivial E] (hJ : IsCompatible om J)
  (D : PolyfoldData (goodUniformizers om m δ) CS) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)

include H

/-- **The evaluation map `ev_i : Z_{g,m,A} → Q`** at the `i`-th marked point, as an sc-smooth map of polyfolds. -/
def evComponent (i : Fin m) :
    ScMap (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)).polyfold
      (manifoldClass 𝓘(ℝ, E) Q (Homeomorph.ulift.{1})) :=
  componentMap Homeomorph.ulift Homeomorph.ulift (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) i

/-- `ev_i` maps the class of `(S, j, M, D, u)` to `u(z_i)`. -/
theorem toFun_evComponent (a : (typeGCT D.metrizable_natTop h0 h1 g c).Obj) (i : Fin m) :
    ((H.evComponent D A hcov i).toFun ((typeGCT D.metrizable_natTop h0 h1 g c).toGroupoidStr.π a)).down =
      ((typeLabel om m δ D.metrizable_natTop).obj a).u (((typeLabel om m δ D.metrizable_natTop).obj a).dom.marked i) := by
  unfold evComponent
  rw [componentMap_toFun]
  exact toFun_typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) a i

/-- The form `ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on `Z_{g,m,A}` for closed forms `α_i` on `Q`: its component of degree `n`. -/
def gwProduct (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    ScForm (typePolyfoldBundle h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)).polyfold n :=
  evProduct Homeomorph.ulift Homeomorph.ulift (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)) n α

/-- If `∑ deg α_i = n`, then `gwProduct` is the product of the forms `ev_i^*α_i`. -/
theorem ofForm_gwProduct {n : ℕ} {d : Fin m → ℕ} (hn : ∑ i, d i = n) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    ofForm _ n (H.gwProduct D A hcov n α) = (List.ofFn fun i => ofForm _ (d i)
      (ScMap.pullback (H.evComponent D A hcov i) (d i) (toScFormₗ Homeomorph.ulift (d i) (α i).1))).prod :=
  ofForm_evProduct _ _ _ hn α

private theorem canonicalInput {d : ℤ} {n : ℕ} (hd : IsExpectedIndex m J g c d) (hn : d = n) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest),
      O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ∧ CanonicalInput_all O n := by
  obtain ⟨O, hO, hidx⟩ := H.exists_orientation D A hcov hest hd
  refine ⟨O, hO, ?_, fun x hx => hn ▸ hidx x hx⟩
  rw [hO]
  exact (g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
    (type_crProps h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest)).1

include hJ in
/-- **Memoir Theorem 1.12 in the multilinear form, positive index.**  For the section `∂̄_J` of `W → Z_{g,m,A}` of index
`k + 1 = 2 c₁(A) + (dim Q - 6)(1 - g) + 2m` there is an orientation `O` such that admissible perturbations exist and there is
exactly one multilinear form `Φ` on `H^*(Q; ℝ)` with

`Φ([α₁], …, [α_m]) = ∫_{(S(∂̄_J, λ), ϑ)} ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

for all closed forms `α₁, …, α_m` on `Q` and all admissible perturbations, for any pair controlling compactness.  It vanishes
if `∑ deg α_i ≠ k + 1`, and it is super-symmetric in the arguments `i`, `i + 1` whenever the integrals are invariant under the
exchange of the factors `i`, `i + 1` of `Q^m`. -/
theorem theorem_1_12_classes {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest),
      O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ∧
      (admissiblePerturbations O k).Nonempty ∧
      ∃ Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
        (∀ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
          P.integral (H.gwProduct D A hcov (k + 1) α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) ∧
        (∀ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
          (∀ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
            P.integral (H.gwProduct D A hcov (k + 1) α) = Φ' fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) → Φ' = Φ) ∧
        (∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)), ∑ i, d i ≠ k + 1 →
          Φ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) = 0) ∧
        ∀ (i : ℕ) (hi : i + 1 < m),
          IsFactorInvariant Homeomorph.ulift O k (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
            (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) →
          ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
            Φ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
              Φ fun j => totalDeRhamClass 𝓘(ℝ, E) Q (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j))
                (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) := by
  obtain ⟨O, hO, Ho⟩ := H.canonicalInput D A hcov hest hd rfl
  have b1 := type_bump h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)
  have b3 := H.compact_solutionSet hJ D A hcov hest
  have hne := admissiblePerturbations_nonempty b1 b2 b3 Ho
  obtain ⟨Φ, hΦ, hu⟩ := existsUnique_class_invariant (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift b1 b2 b3 Ho
    (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))
  exact ⟨O, hO, hne, Φ, hΦ, hu, fun d α hn => class_invariant_eq_zero _ _ hne hΦ hn α,
    fun i hi hinv d α => class_invariant_swap _ _ b1 b2 b3 Ho hΦ i hi hinv α⟩

include hJ in
/-- **Memoir Theorem 1.12 in the multilinear form for index `0`**, with the weighted signed counts of
`ev₁^*α₁ ∧ … ∧ ev_m^*α_m`, the `α_i` being closed forms on `Q`. -/
theorem theorem_1_12_classes_index_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ O : OrientationRep (typeCRSection h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest),
      O.a = typeCRRep h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A) hest ∧
      (admissiblePointPerturbations O).Nonempty ∧
      ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ,
        ∀ P ∈ admissiblePointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)),
          P.count (H.gwProduct D A hcov 0 α) = Φ fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i) := by
  obtain ⟨O, hO, Ho⟩ := H.canonicalInput D A hcov hest (n := 0) hd rfl
  have b1 := type_bump h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)
  have b2 := type_boundary h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A)
  have b3 := H.compact_solutionSet hJ D A hcov hest
  exact ⟨O, hO, admissiblePointPerturbations_nonempty b1 b2 b3 Ho,
    existsUnique_class_invariant_zero (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift b1 b2 b3 Ho
      (typeEv h0 h1 g c D.metrizable_natTop A hcov (H.transitions D A))⟩

end Theorem112Inputs

end GW

end GWMemoir.General
