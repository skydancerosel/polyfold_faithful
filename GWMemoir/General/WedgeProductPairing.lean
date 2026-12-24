import GWMemoir.General.Theorem112Classes

/-!
# The products `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, pp. 9–10: the integrands of the invariants
are the products of the form `γ^*β` on a polyfold `Z`, for a closed form `β` on a second polyfold and an sc-smooth map `γ`, and of
the forms `ev_i^*α_i`.

* `mixedForm γ p n β α`: the form `γ^*β ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m`, its component of degree `n`; `ofForm_mixedForm`,
  `mixedForm_eq_zero`, `d_mixedForm`, `mixedForm_swap`.
* **`exists_pairing`**: a linear functional on the closed forms on `Z` which vanishes on the exact ones defines a multilinear
  map from `H^*(W)^m` to the dual space of `H^*(W')`.
* `evGammaProduct`: the product for forms `α_i` on a manifold `M` and `ev : Z → M^m`.
* **`existsUnique_pairing_invariant`**, **`existsUnique_pairing_invariant_zero`**: the integrals (for index `0` the counts) of
  `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the solution sets of the admissible perturbations of an oriented sc-Fredholm section define
  exactly one multilinear map from `H^*(M; ℝ)^m` to the dual space of `H^*(W')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.PolyfoldClass Polyfold.StrongPolyfoldBundle Polyfold.SBLocalization

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. The product -/

section Mixed

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z} {W : Type u} [TopologicalSpace W] {b : PolyfoldClass W}
  {W' : Type u} [TopologicalSpace W'] {b' : PolyfoldClass W'} {m : ℕ} (γ : ScMap c b') (p : Fin m → ScMap c b)
  {l : ℕ} {d : Fin m → ℕ}

/-- **The form `γ^*β ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m` on `Z`**: its component of degree `n`, which is the form itself if
`deg β + ∑ deg α_i = n`, and `0` otherwise. -/
def mixedForm (n : ℕ) (β : ScForm b' l) (α : ∀ i, ScForm b (d i)) : ScForm c n :=
  formPart c n (pullbackForms γ (ofForm b' l β) * productMultilinear p fun i => ofForm b (d i) (α i))

private lemma mixed_eq (β : ScForm b' l) (α : ∀ i, ScForm b (d i)) :
    pullbackForms γ (ofForm b' l β) * productMultilinear p (fun i => ofForm b (d i) (α i)) =
      ofForm c l (ScMap.pullback γ l β) * (List.ofFn fun i => ofForm c (d i) (ScMap.pullback (p i) (d i) (α i))).prod := by
  rw [productMultilinear_apply, pullbackForms_ofForm]
  simp only [pullbackForms_ofForm]

/-- If `deg β + ∑ deg α_i = n`, then `mixedForm` is the product in the algebra of the forms on `Z`. -/
theorem ofForm_mixedForm {n : ℕ} (hn : l + ∑ i, d i = n) (β : ScForm b' l) (α : ∀ i, ScForm b (d i)) :
    ofForm c n (mixedForm γ p n β α) =
      ofForm c l (ScMap.pullback γ l β) * (List.ofFn fun i => ofForm c (d i) (ScMap.pullback (p i) (d i) (α i))).prod := by
  unfold mixedForm
  rw [mixed_eq]
  obtain ⟨η, hη⟩ := exists_prod_ofFn_eq_ofForm d fun i => ScMap.pullback (p i) (d i) (α i)
  subst hn
  rw [hη, ofForm_mul_ofForm, formPart_ofForm]

theorem mixedForm_eq_zero {n : ℕ} (hn : l + ∑ i, d i ≠ n) (β : ScForm b' l) (α : ∀ i, ScForm b (d i)) :
    mixedForm γ p n β α = 0 := by
  unfold mixedForm
  rw [mixed_eq]
  obtain ⟨η, hη⟩ := exists_prod_ofFn_eq_ofForm d fun i => ScMap.pullback (p i) (d i) (α i)
  rw [hη, ofForm_mul_ofForm, formPart_ofForm_ne hn]

/-- **`γ^*β ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m` is closed for closed forms.** -/
theorem d_mixedForm (n : ℕ) (β : closedScForms b' l) (α : ∀ i, closedScForms b (d i)) :
    ScForm.d (mixedForm γ p n β.1 fun i => (α i).1) = 0 := by
  unfold mixedForm
  rw [← formPart_dForms, dForms_mul_eq_zero, map_zero]
  · rw [dForms_pullbackForms, dForms_ofForm_closed, map_zero]
  · exact dForms_productMultilinear _ fun i => dForms_ofForm_closed (α i)

/-- The closed form `γ^*β ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m`. -/
def closedMixedForm (n : ℕ) (β : closedScForms b' l) (α : ∀ i, closedScForms b (d i)) : closedScForms c n :=
  ⟨mixedForm γ p n β.1 fun i => (α i).1, LinearMap.mem_ker.2 (d_mixedForm γ p n β α)⟩

/-- **The exchange of two neighbouring factors `α_i`, `α_{i+1}`** together with the maps `p_i`, `p_{i+1}`. -/
theorem mixedForm_swap (n : ℕ) (β : ScForm b' l) (α : ∀ i, ScForm b (d i)) (i : ℕ) (hi : i + 1 < m) :
    mixedForm γ p n β α = ((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) •
      mixedForm γ (fun j => p (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) n β
        fun j => α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j) := by
  unfold mixedForm
  rw [mixed_eq, mixed_eq, prod_ofFn_swap d (fun j => ScMap.pullback (p j) (d j) (α j)) i hi, mul_smul_comm, map_smul]

/-! ## 2. The multilinear map of a functional -/

/-- Representatives of the classes, linear in the class. -/
private lemma exists_representatives (b : PolyfoldClass W) : ∃ r : TotalScCohomology b →ₗ[ℝ] ScForms b,
    ∀ (k : ℕ) (α : closedScForms b k), ∃ η, r (totalScClass b k α) = ofForm b k α.1 + dForms b η := by
  choose s hs using fun k => (scClassOf b k).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (scClassOf_surjective b k))
  refine ⟨DirectSum.toModule ℝ ℕ _ fun k => (ofForm b k).comp ((closedScForms b k).subtype.comp (s k)), fun k α => ?_⟩
  obtain ⟨η, hη⟩ := exists_dForms_of_mem_exact (scClassOf_eq_iff.1 (LinearMap.congr_fun (hs k) (scClassOf b k α)))
  refine ⟨η, ?_⟩
  rw [hη, map_sub, add_sub_cancel]
  exact DirectSum.toModule_lof ℝ _ _

/-- **The multilinear map of a functional.**  Let `Ψ` be a linear functional on the closed `n`-forms on `Z` which vanishes on
the exact ones.  There is a multilinear map `Φ` from `H^*(W)^m` to the dual space of `H^*(W')` with
`Φ([α₁], …, [α_m])([β]) = Ψ(γ^*β ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m)` for all closed forms. -/
theorem exists_pairing {n : ℕ} (Ψ : closedScForms c n →ₗ[ℝ] ℝ) (hΨ : ∀ τ : closedScForms c n, τ.1 ∈ exactScForms c n → Ψ τ = 0) :
    ∃ Φ : MultilinearMap ℝ (fun _ : Fin m => TotalScCohomology b) (TotalScCohomology b' →ₗ[ℝ] ℝ),
      ∀ (d : Fin m → ℕ) (α : ∀ i, closedScForms b (d i)) (l : ℕ) (β : closedScForms b' l),
        Φ (fun i => totalScClass b (d i) (α i)) (totalScClass b' l β) = Ψ (closedMixedForm γ p n β α) := by
  obtain ⟨r, hr⟩ := exists_representatives b
  obtain ⟨r', hr'⟩ := exists_representatives b'
  obtain ⟨T, hT⟩ := LinearMap.exists_extend Ψ
  let L : ScForms c →ₗ[ℝ] TotalScCohomology b' →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun x y => T (formPart c n (pullbackForms γ (r' y) * x)))
    (fun x x' y => by rw [mul_add, map_add, map_add]) (fun t x y => by rw [mul_smul_comm, map_smul, map_smul])
    (fun x y y' => by rw [map_add, map_add, add_mul, map_add, map_add])
    (fun t x y => by rw [map_smul, map_smul, smul_mul_assoc, map_smul, map_smul])
  refine ⟨L.compMultilinearMap ((productMultilinear p).compLinearMap fun _ => r), fun d α l β => ?_⟩
  change T (formPart c n (pullbackForms γ (r' (totalScClass b' l β)) * productMultilinear p fun i => r (totalScClass b (d i) (α i)))) = _
  choose η hη using fun i => hr (d i) (α i)
  obtain ⟨η', hη'⟩ := hr' l β
  obtain ⟨θ, hθ⟩ := exists_productMultilinear_add p (fun i => dForms_ofForm_closed (α i)) η
  simp only [hη]
  rw [hη', hθ]
  let x := pullbackForms γ (ofForm b' l β.1)
  let y := productMultilinear p fun i => ofForm b (d i) (α i).1
  have hx : dForms c x = 0 := by
    change dForms c (pullbackForms γ (ofForm b' l β.1)) = 0
    rw [dForms_pullbackForms, dForms_ofForm_closed, map_zero]
  have hy : dForms c y = 0 := dForms_productMultilinear _ fun i => dForms_ofForm_closed (α i)
  have hy' : dForms c (y + dForms c θ) = 0 := by rw [map_add, hy, dForms_dForms, add_zero]
  have e : pullbackForms γ (ofForm b' l β.1 + dForms b' η') * (y + dForms c θ) =
      x * y + dForms c (signForms c x * θ + pullbackForms γ η' * (y + dForms c θ)) := by
    rw [map_add, map_add, dForms_signForms_mul hx, dForms_mul_of_closed_right _ hy', ← dForms_pullbackForms, add_mul, mul_add,
      add_assoc]
  refine (congrArg (fun z => T (formPart c n z)) e).trans ?_
  rw [map_add, map_add]
  have h1 : T (formPart c n (x * y)) = Ψ (closedMixedForm γ p n β α) := LinearMap.congr_fun hT (closedMixedForm γ p n β α)
  have hex := formPart_dForms_mem n (signForms c x * θ + pullbackForms γ η' * (y + dForms c θ))
  have hcl : ScForm.d (formPart c n (dForms c (signForms c x * θ + pullbackForms γ η' * (y + dForms c θ)))) = 0 := by
    rw [← formPart_dForms, dForms_dForms, map_zero]
  have h2 := (LinearMap.congr_fun hT ⟨_, LinearMap.mem_ker.2 hcl⟩).trans (hΨ ⟨_, LinearMap.mem_ker.2 hcl⟩ hex)
  rw [h1]
  exact (congrArg _ h2).trans (add_zero _)

/-- Two linear forms on `H^*(W')` which agree on the classes of forms of pure degree are equal. -/
theorem linearMap_ext_scClass {f f' : TotalScCohomology b' →ₗ[ℝ] ℝ}
    (e : ∀ (l : ℕ) (β : closedScForms b' l), f (totalScClass b' l β) = f' (totalScClass b' l β)) : f = f' := by
  refine DirectSum.linearMap_ext ℝ fun l => LinearMap.ext fun a => ?_
  obtain ⟨β, rfl⟩ := scClassOf_surjective b' l a
  exact e l β

end Mixed

/-! ## 3. Forms on a manifold -/

section Manifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {X' : Type 1} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M)

/-- The polyfold `M^m`. -/
local notation "Mᵐ" => manifoldClass (ModelWithCorners.pi fun _ : Fin m => I) (Fin m → M) h

variable {W' : Type 1} [TopologicalSpace W'] {b' : PolyfoldClass W'}

section Product

variable {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z} {d : Fin m → ℕ} {l : ℕ} (γ : ScMap c b')

/-- **The form `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` on `Z`** for closed forms `α_i` on `M`, the components `ev_i` of `ev : Z → M^m`, and
a closed form `β` on `W'`: its component of degree `n`. -/
def evGammaProduct (ev : ScMap c Mᵐ) (n : ℕ) (β : closedScForms b' l) (α : ∀ i, closedForms I M (d i)) : ScForm c n :=
  mixedForm γ (componentMap h h' ev) n β.1 fun i => toScFormₗ h' (d i) (α i).1

/-- If `deg β + ∑ deg α_i = n`, then `evGammaProduct` is the product of the forms `γ^*β`, `ev_i^*α_i`. -/
theorem ofForm_evGammaProduct (ev : ScMap c Mᵐ) {n : ℕ} (hn : l + ∑ i, d i = n) (β : closedScForms b' l)
    (α : ∀ i, closedForms I M (d i)) : ofForm c n (evGammaProduct h h' γ ev n β α) = ofForm c l (ScMap.pullback γ l β.1) *
      (List.ofFn fun i => ofForm c (d i) (ScMap.pullback (componentMap h h' ev i) (d i) (toScFormₗ h' (d i) (α i).1))).prod :=
  ofForm_mixedForm _ _ hn _ _

theorem evGammaProduct_eq_zero (ev : ScMap c Mᵐ) {n : ℕ} (hn : l + ∑ i, d i ≠ n) (β : closedScForms b' l)
    (α : ∀ i, closedForms I M (d i)) : evGammaProduct h h' γ ev n β α = 0 := mixedForm_eq_zero _ _ hn _ _

end Product

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z} {c : StrongPolyfoldBundle p}
  {s : FredholmSection c} {o : OrientationRep s} (γ : ScMap c.polyfold b')

/-- Two multilinear maps from `H^*(M; ℝ)^m` to the dual space of `H^*(W')` which agree on the classes of forms of pure degree are
equal. -/
theorem pairing_ext {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) (TotalScCohomology b' →ₗ[ℝ] ℝ)}
    (e : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)) (l : ℕ) (β : closedScForms b' l),
      Φ (fun i => totalDeRhamClass I M (d i) (α i)) (totalScClass b' l β) =
        Φ' (fun i => totalDeRhamClass I M (d i) (α i)) (totalScClass b' l β)) : Φ = Φ' := by
  refine MultilinearMap.ext fun v => LinearMap.ext fun y => ?_
  have key : (LinearMap.applyₗ y).compMultilinearMap Φ = (LinearMap.applyₗ y).compMultilinearMap Φ' :=
    multilinear_ext_deRham fun d α => LinearMap.congr_fun (linearMap_ext_scClass fun l β => e d α l β) y
  exact congrArg (fun f => f v) key

/-- **The invariant with the factor `γ^*β`** (Theorem 1.12, index `k + 1`).  Let `s` be an sc-Fredholm section with compact
solution set and orientation `o` over a polyfold `Z` without boundary, `ev : Z → M^m` and `γ : Z → W'` sc-smooth maps.  There is
exactly one multilinear map `Φ` from `H^*(M; ℝ)^m` to the dual space of `H^*(W')` with
`Φ([α₁], …, [α_m])([β]) = ∫ γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` over the solution sets of all admissible perturbations. -/
theorem existsUnique_pairing_invariant {k : ℕ} (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (Ho : CanonicalInput_all o (k + 1)) (ev : ScMap c.polyfold Mᵐ) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) (TotalScCohomology b' →ₗ[ℝ] ℝ),
      ∀ P ∈ admissiblePerturbations o k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)) (l : ℕ) (β : closedScForms b' l),
        P.integral (evGammaProduct h h' γ ev (k + 1) β α) =
          Φ (fun i => totalDeRhamClass I M (d i) (α i)) (totalScClass b' l β) := by
  obtain ⟨Ψ, ⟨h1, h2⟩, -⟩ := existsUnique_invariant hbump hbd hcs Ho (ScMap.id c.polyfold)
  obtain ⟨Φ, hΦ⟩ := exists_pairing γ (componentMap h h' ev) Ψ h2
  obtain ⟨P₀, hP₀⟩ := admissiblePerturbations_nonempty hbump hbd hcs Ho
  have key : ∀ P ∈ admissiblePerturbations o k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)) (l : ℕ)
      (β : closedScForms b' l), P.integral (evGammaProduct h h' γ ev (k + 1) β α) =
        Φ.compLinearMap (fun _ => totalDeRhamToSc h') (fun i => totalDeRhamClass I M (d i) (α i)) (totalScClass b' l β) := by
    rintro P ⟨⟨n, U, hc, a⟩, i⟩ d α l β
    rw [MultilinearMap.compLinearMap_apply]
    simp only [totalDeRhamToSc_class]
    refine Eq.trans ?_ (hΦ d (fun i => closedToSc h' (d i) (α i)) l β).symm
    refine Eq.trans ?_ (h1 n U hc P a i (closedMixedForm γ (componentMap h h' ev) (k + 1) β fun i => closedToSc h' (d i) (α i)))
    rw [ScMap.pullback_id]
    rfl
  exact ⟨_, key, fun Φ' h' => pairing_ext fun d α l β => (h' P₀ hP₀ d α l β).symm.trans (key P₀ hP₀ d α l β)⟩

/-- **The invariant with the factor `γ^*β` for index `0`**, with the weighted signed counts. -/
theorem existsUnique_pairing_invariant_zero (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    (hcs : s.1.HasCompactSolutionSet) (Ho : CanonicalInput_all o 0) (ev : ScMap c.polyfold Mᵐ) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) (TotalScCohomology b' →ₗ[ℝ] ℝ),
      ∀ P ∈ admissiblePointPerturbations o, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)) (l : ℕ) (β : closedScForms b' l),
        P.count (evGammaProduct h h' γ ev 0 β α) =
          Φ (fun i => totalDeRhamClass I M (d i) (α i)) (totalScClass b' l β) := by
  obtain ⟨Ψ, h1, -⟩ := existsUnique_invariant_zero hbump hbd hcs Ho (ScMap.id c.polyfold)
  obtain ⟨Φ, hΦ⟩ := exists_pairing γ (componentMap h h' ev) Ψ fun τ hτ => by
    rw [show τ = 0 from Subtype.ext ((Submodule.mem_bot ℝ).1 hτ), map_zero]
  obtain ⟨P₀, hP₀⟩ := admissiblePointPerturbations_nonempty hbump hbd hcs Ho
  have key : ∀ P ∈ admissiblePointPerturbations o, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)) (l : ℕ)
      (β : closedScForms b' l), P.count (evGammaProduct h h' γ ev 0 β α) =
        Φ.compLinearMap (fun _ => totalDeRhamToSc h') (fun i => totalDeRhamClass I M (d i) (α i)) (totalScClass b' l β) := by
    rintro P ⟨⟨n, U, hc, a⟩, i⟩ d α l β
    rw [MultilinearMap.compLinearMap_apply]
    simp only [totalDeRhamToSc_class]
    refine Eq.trans ?_ (hΦ d (fun i => closedToSc h' (d i) (α i)) l β).symm
    refine Eq.trans ?_ (h1 n U hc P a i (closedMixedForm γ (componentMap h h' ev) 0 β fun i => closedToSc h' (d i) (α i)))
    rw [ScMap.pullback_id]
    rfl
  exact ⟨_, key, fun Φ' h' => pairing_ext fun d α l β => (h' P₀ hP₀ d α l β).symm.trans (key P₀ hP₀ d α l β)⟩

end Manifold

end GWMemoir.General
