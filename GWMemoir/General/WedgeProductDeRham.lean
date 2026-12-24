import GWMemoir.General.WedgeProductClasses
import GWMemoir.General.WedgeProductManifold

/-!
# De Rham classes `α₁, …, α_m` on `M` and the form `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` on `M^m`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9: the integrals
`∫ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` as a multilinear form on `H^*(Q; ℝ)`, super-symmetric with respect to the grading by even and odd
forms.

Let `M` be a manifold, `pr_i : M^m → M` the projections, and `ev : (Z, c) → M^m` an sc-smooth map of a polyfold with components
`ev_i = pr_i ∘ ev`.

## Main results

* `closedToSc`, `deRhamToSc`, `totalDeRhamToSc`: the maps from the de Rham cohomology of `M` to that of the sc-forms on the
  polyfold `M`; `multilinear_ext_deRham`: multilinear forms on `H^*(M; ℝ)` are determined by the classes of pure degree.
* `componentMap`: the components of a map to `M^m`; `componentMap_toFun`.
* **`powProductForm h h' n α`**: the form `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` on `M^m` (its component of degree `n`), closed for closed
  `α_i` (`closedPowProduct`); **`ofForm_powProductForm`**: it is the product of the sc-forms of the ordinary forms `pr_i^*α_i`;
  **`pullback_powProductForm`**: `ev^*(pr₁^*α₁ ∧ … ∧ pr_m^*α_m) = ev₁^*α₁ ∧ … ∧ ev_m^*α_m`.
* **`existsUnique_multilinear`**: the multilinear form `Φ` on `H^*(M; ℝ)` of a functional `Ψ` on the closed `n`-forms of `M^m`
  which vanishes on exact forms; `multilinear_eq_zero`: it vanishes on classes with `∑ deg α_i ≠ n`.
* `factorPerm`: the permutations of the factors of `M^m`; **`closedPowProduct_swap`**, **`multilinear_swap`**: if `Ψ` is invariant
  under the exchange of the factors `i` and `i + 1`, then exchanging `α_i` and `α_{i+1}` gives the sign `(-1)^{d_i d_{i+1}}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. De Rham classes and classes of sc-forms -/

section ToSc

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)

/-- The closed sc-form of a closed smooth form. -/
def closedToSc (k : ℕ) : closedForms I M k →ₗ[ℝ] closedScForms (manifoldClass I M h) k :=
  LinearMap.codRestrict _ ((toScFormₗ h k).comp (closedForms I M k).subtype) fun α => by
    refine LinearMap.mem_ker.2 ?_
    change ScForm.d (toScFormₗ h k α.1) = 0
    rw [d_toScFormₗ, LinearMap.mem_ker.1 α.2, map_zero]

theorem closedToSc_coe {k : ℕ} (α : closedForms I M k) : (closedToSc h k α).1 = toScFormₗ h k α.1 := rfl

/-- The sc-form of an exact form is exact. -/
theorem closedToSc_mem_exact {k : ℕ} {α : closedForms I M k} (hα : α ∈ exactForms I M k) :
    (closedToSc h k α).1 ∈ exactScForms (manifoldClass I M h) k := by
  cases k with
  | zero =>
    rw [(Submodule.mem_bot ℝ).1 hα, map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨η, hη⟩ := hα
    refine ⟨toScFormₗ h k η, ?_⟩
    rw [d_toScFormₗ, hη]
    rfl

/-- **The map from the de Rham cohomology of `M` to the cohomology of the sc-forms on the polyfold `M`.** -/
def deRhamToSc (k : ℕ) : DeRhamCohomology I M k →ₗ[ℝ] ScCohomology (manifoldClass I M h) k :=
  Submodule.liftQ _ ((scClassOf _ k).comp (closedToSc h k)) fun α hα => by
    refine LinearMap.mem_ker.2 (((scClassOf_eq_iff (β := 0)).2 ?_).trans (map_zero (scClassOf (manifoldClass I M h) k)))
    rw [Submodule.coe_zero, sub_zero]
    exact closedToSc_mem_exact h hα

theorem deRhamToSc_class {k : ℕ} (α : closedForms I M k) :
    deRhamToSc h k (deRhamClassOf I M k α) = scClassOf _ k (closedToSc h k α) := rfl

/-- The map `H^*(M; ℝ) → H^*_sc(M)`. -/
def totalDeRhamToSc : TotalDeRham I M →ₗ[ℝ] TotalScCohomology (manifoldClass I M h) :=
  DirectSum.toModule ℝ ℕ _ fun k => (DirectSum.lof ℝ ℕ (fun n => ScCohomology (manifoldClass I M h) n) k).comp (deRhamToSc h k)

theorem totalDeRhamToSc_class {k : ℕ} (α : closedForms I M k) :
    totalDeRhamToSc h (totalDeRhamClass I M k α) = totalScClass _ k (closedToSc h k α) :=
  DirectSum.toModule_lof ℝ _ _

/-- Two multilinear forms on `H^*(M; ℝ)` which agree on the classes of forms of pure degree are equal. -/
theorem multilinear_ext_deRham {m : ℕ} {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (e : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      Φ (fun i => totalDeRhamClass I M (d i) (α i)) = Φ' fun i => totalDeRhamClass I M (d i) (α i)) : Φ = Φ' := by
  refine MultilinearMap.directSum_ext fun d => MultilinearMap.ext fun a => ?_
  choose α hα using fun i => deRhamClassOf_surjective I M (d i) (a i)
  obtain rfl : (fun i => deRhamClassOf I M (d i) (α i)) = a := funext hα
  exact e d α

end ToSc

/-! ## 2. The form `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` -/

section Pow

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ (Fin m → M))
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h' : Y ≃ₜ M)

/-- The model of `M^m`. -/
local notation "I^" => ModelWithCorners.pi fun _ : Fin m => I
/-- The polyfold `M^m`. -/
local notation "Mᵐ" => manifoldClass I^ (Fin m → M) h
/-- The polyfold `M`. -/
local notation "M₁" => manifoldClass I M h'

variable {d : Fin m → ℕ}

/-- **The form `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` on `M^m`**: its component of degree `n`, which is the form itself if
`∑ deg α_i = n`, and `0` otherwise. -/
def powProductForm (n : ℕ) (α : ∀ i, smoothForms I M (d i)) : ScForm Mᵐ n :=
  productForm (projScMap (I := I) h h') n fun i => toScFormₗ h' (d i) (α i)

/-- The closed form `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` for closed `α_i`. -/
def closedPowProduct (n : ℕ) (α : ∀ i, closedForms I M (d i)) : closedScForms Mᵐ n :=
  closedProductForm (projScMap (I := I) h h') n fun i => closedToSc h' (d i) (α i)

theorem closedPowProduct_coe (n : ℕ) (α : ∀ i, closedForms I M (d i)) :
    (closedPowProduct h h' n α).1 = powProductForm h h' n fun i => (α i).1 := rfl

/-- **`pr₁^*α₁ ∧ … ∧ pr_m^*α_m` is the product of the sc-forms of the ordinary forms `pr_i^*α_i` on `M^m`.** -/
theorem ofForm_powProductForm {n : ℕ} (hn : ∑ i, d i = n) (α : ∀ i, smoothForms I M (d i)) :
    ofForm Mᵐ n (powProductForm h h' n α) =
      (List.ofFn fun i => ofForm Mᵐ (d i) (toScFormₗ h (d i) (projectionForm i (α i)))).prod :=
  (ofForm_productForm _ hn _).trans (by simp only [pullback_projScMap])

theorem powProductForm_eq_zero {n : ℕ} (hn : ∑ i, d i ≠ n) (α : ∀ i, smoothForms I M (d i)) :
    powProductForm h h' n α = 0 := productForm_eq_zero _ hn _

/-- If the closed forms `α_i`, `β_i` have the same classes, the products differ by an exact form. -/
theorem powProductForm_sub_mem_exact (n : ℕ) {α β : ∀ i, closedForms I M (d i)}
    (e : ∀ i, deRhamClassOf I M (d i) (α i) = deRhamClassOf I M (d i) (β i)) :
    powProductForm h h' n (fun i => (α i).1) - powProductForm h h' n (fun i => (β i).1) ∈ exactScForms Mᵐ n :=
  productForm_sub_mem_exact (projScMap (I := I) h h') n (α := fun i => closedToSc h' (d i) (α i))
    (β := fun i => closedToSc h' (d i) (β i)) fun i => scClassOf_eq_iff.1 (congrArg (deRhamToSc h' (d i)) (e i))

/-- If the `α_i` are closed and one of them is exact, then `pr₁^*α₁ ∧ … ∧ pr_m^*α_m` is exact. -/
theorem powProductForm_mem_exact (n : ℕ) (α : ∀ i, closedForms I M (d i)) (i : Fin m) (hi : α i ∈ exactForms I M (d i)) :
    powProductForm h h' n (fun i => (α i).1) ∈ exactScForms Mᵐ n :=
  productForm_mem_exact (projScMap (I := I) h h') n (fun i => closedToSc h' (d i) (α i)) i (closedToSc_mem_exact h' hi)

section Pullback

variable {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z}

/-- **The components `ev_i = pr_i ∘ ev` of an sc-smooth map `ev : Z → M^m`.** -/
def componentMap (ev : ScMap c Mᵐ) (i : Fin m) : ScMap c M₁ :=
  ScMap.comp (manifoldClass_isEffective h) ev (projScMap h h' i)

theorem componentMap_toFun (ev : ScMap c Mᵐ) (i : Fin m) (z : Z) :
    (componentMap h h' ev i).toFun z = h'.symm (h (ev.toFun z) i) := by
  unfold componentMap
  rw [p1jc_comp_toFun]
  exact projScMap_toFun h h' i _

/-- **`ev^*(pr₁^*α₁ ∧ … ∧ pr_m^*α_m) = ev₁^*α₁ ∧ … ∧ ev_m^*α_m`.** -/
theorem pullback_powProductForm (ev : ScMap c Mᵐ) (n : ℕ) (α : ∀ i, smoothForms I M (d i)) :
    ScMap.pullback ev n (powProductForm h h' n α) =
      productForm (componentMap h h' ev) n fun i => toScFormₗ h' (d i) (α i) :=
  pullback_productForm _ ev _ (fun i k => ScMap.pullback_comp _ ev (projScMap h h' i) k) n _

end Pullback

/-! ## 3. The multilinear form of a functional -/

/-- **The multilinear form of a functional.**  Let `Ψ` be a linear functional on the closed `n`-forms on `M^m` which vanishes
on the exact ones.  There is exactly one multilinear form `Φ` on `H^*(M; ℝ)` with
`Φ([α₁], …, [α_m]) = Ψ(pr₁^*α₁ ∧ … ∧ pr_m^*α_m)` for all closed forms `α₁, …, α_m` on `M`. -/
theorem existsUnique_multilinear {n : ℕ} (Ψ : closedScForms Mᵐ n →ₗ[ℝ] ℝ)
    (hΨ : ∀ τ : closedScForms Mᵐ n, τ.1 ∈ exactScForms Mᵐ n → Ψ τ = 0) :
    ∃! Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ,
      ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
        Φ (fun i => totalDeRhamClass I M (d i) (α i)) = Ψ (closedPowProduct h h' n α) := by
  obtain ⟨Φ, hΦ⟩ := exists_multilinear (projScMap (I := I) h h') Ψ hΨ
  have key : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      Φ.compLinearMap (fun _ => totalDeRhamToSc h') (fun i => totalDeRhamClass I M (d i) (α i)) =
        Ψ (closedPowProduct h h' n α) := fun d α => by
    rw [MultilinearMap.compLinearMap_apply]
    simp only [totalDeRhamToSc_class]
    exact hΦ d _
  exact ⟨_, key, fun Φ' hΦ' => multilinear_ext_deRham fun d α => (hΦ' d α).trans (key d α).symm⟩

/-- **`Φ([α₁], …, [α_m]) = 0` if `∑ deg α_i` is not the degree `n`.** -/
theorem multilinear_eq_zero {n : ℕ} {Ψ : closedScForms Mᵐ n →ₗ[ℝ] ℝ} {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hΦ : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      Φ (fun i => totalDeRhamClass I M (d i) (α i)) = Ψ (closedPowProduct h h' n α))
    (hn : ∑ i, d i ≠ n) (α : ∀ i, closedForms I M (d i)) : Φ (fun i => totalDeRhamClass I M (d i) (α i)) = 0 := by
  have : closedPowProduct h h' n α = 0 := Subtype.ext (powProductForm_eq_zero h h' hn _)
  rw [hΦ, this, map_zero]

/-! ## 4. Permutations of the factors -/

/-- The derivative of a permutation of the factors. -/
private def permCLM (σ : Equiv.Perm (Fin m)) : (Fin m → F) →L[ℝ] (Fin m → F) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => F) (σ j)

private lemma contMDiff_permute (σ : Equiv.Perm (Fin m)) :
    ContMDiff I^ I^ ∞ (h ∘ (fun x : X => h.symm fun j => h x (σ j)) ∘ h.symm) := by
  refine (p1ev_contMDiff_pi (f := fun (w : Fin m → M) j => w (σ j)) fun j =>
    contMDiff_projection (I := I) (M := M) (σ j)).congr fun w => ?_
  simp

/-- **The permutation `(w₁, …, w_m) ↦ (w_{σ(1)}, …, w_{σ(m)})` of the factors of `M^m`** as an sc-smooth map. -/
def factorPerm (σ : Equiv.Perm (Fin m)) : ScMap Mᵐ Mᵐ := p1jcScMap h h (contMDiff_permute (I := I) h σ)

theorem factorPerm_toFun (σ : Equiv.Perm (Fin m)) (x : X) :
    (factorPerm (I := I) h σ).toFun x = h.symm fun j => h x (σ j) :=
  congrFun (p1jc_scMap_toFun h h (contMDiff_permute (I := I) h σ)) x

private lemma hasFDerivAt_permute (σ : Equiv.Perm (Fin m)) (w : Fin m → M) :
    HasFDerivAt (extChartAt I^ (h ((fun x : X => h.symm fun j => h x (σ j)) (h.symm w))) ∘
      (h ∘ (fun x : X => h.symm fun j => h x (σ j)) ∘ h.symm) ∘ (extChartAt I^ w).symm)
      (permCLM (F := F) σ) (extChartAt I^ w w) := by
  have e : h ((fun x : X => h.symm fun j => h x (σ j)) (h.symm w)) = fun j => w (σ j) := by simp
  have e' : (h ∘ (fun x : X => h.symm fun j => h x (σ j)) ∘ h.symm) = fun (w : Fin m → M) j => w (σ j) := by
    funext w; simp
  rw [e, e']
  refine (permCLM (F := F) σ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_target (I := I^) w).mem_nhds (mem_extChartAt_target w)] with y hy
  exact funext fun j => congrFun ((extChartAt I^ w).right_inv hy) (σ j)

private lemma projFormFun_permute {k : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (τ : ManifoldForm I M k) (w : Fin m → M)
    (v : Fin k → Fin m → F) :
    projFormFun (σ i) τ w v = projFormFun i τ (h ((fun x : X => h.symm fun j => h x (σ j)) (h.symm w)))
      fun j => permCLM (F := F) σ (v j) := by
  have key : ∀ q : Fin m → M, q = (fun j => w (σ j)) →
      (show F [⋀^Fin k]→L[ℝ] ℝ from τ (w (σ i))) (fun j => v j (σ i)) =
        (show F [⋀^Fin k]→L[ℝ] ℝ from τ (q i)) fun j => v j (σ i) := by rintro _ rfl; rfl
  exact key _ (by simp)

private lemma pullback_factorPerm_aux {k : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (τ : ManifoldForm I M k)
    (h1 : ManifoldForm.ContMDiffForm I^ ∞ (projFormFun i τ)) (h2 : ManifoldForm.ContMDiffForm I^ ∞ (projFormFun (σ i) τ)) :
    ScMap.pullback (p1jcScMap h h (contMDiff_permute (I := I) h σ)) k (toScForm I^ (Fin m → M) h (projFormFun i τ) h1) =
      toScForm I^ (Fin m → M) h (projFormFun (σ i) τ) h2 := by
  refine p1jc_pullback_toScForm I^ (Fin m → M) h I^ (Fin m → M) h (contMDiff_permute (I := I) h σ)
    (fun _ => permCLM (F := F) σ) ?_ (projFormFun i τ) h1 (projFormFun (σ i) τ) h2 ?_
  · exact hasFDerivAt_permute h σ
  · exact projFormFun_permute h σ i τ

/-- `s^* pr_i^*τ = pr_{σ(i)}^*τ` for the permutation `s` of the factors given by `σ`. -/
theorem pullback_factorPerm_projectionForm {k : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (τ : smoothForms I M k) :
    ScMap.pullback (factorPerm h σ) k (toScFormₗ (I := I^) (M := Fin m → M) h k (projectionForm i τ)) =
      toScFormₗ (I := I^) (M := Fin m → M) h k (projectionForm (σ i) τ) := by
  rw [toScFormₗ_apply, toScFormₗ_apply]
  exact pullback_factorPerm_aux h σ i τ.1 (projectionForm i τ).2 (projectionForm (σ i) τ).2

/-- **`s^*(pr₁^*α₁ ∧ … ∧ pr_m^*α_m) = pr_{σ(1)}^*α₁ ∧ … ∧ pr_{σ(m)}^*α_m`.** -/
theorem pullback_factorPerm_powProductForm (σ : Equiv.Perm (Fin m)) (n : ℕ) (α : ∀ i, smoothForms I M (d i)) :
    ScMap.pullback (factorPerm h σ) n (powProductForm h h' n α) =
      productForm (fun i => projScMap (I := I) h h' (σ i)) n fun i => toScFormₗ h' (d i) (α i) := by
  refine (pullback_powProductForm h h' (factorPerm h σ) n α).trans (productForm_congr (fun i => ?_) n)
  unfold componentMap
  rw [ScMap.pullback_comp, LinearMap.comp_apply, pullback_projScMap, pullback_factorPerm_projectionForm, pullback_projScMap]

/-- The pull-back of closed forms by a permutation of the factors. -/
def permuteClosed (σ : Equiv.Perm (Fin m)) (n : ℕ) : closedScForms Mᵐ n →ₗ[ℝ] closedScForms Mᵐ n :=
  LinearMap.restrict (ScMap.pullback (factorPerm (I := I) h σ) n) fun τ hτ => by
    refine LinearMap.mem_ker.2 ((LinearMap.congr_fun (ScMap.d_comp_pullback (factorPerm (I := I) h σ) n) τ).trans ?_)
    rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hτ, map_zero]

theorem permuteClosed_coe (σ : Equiv.Perm (Fin m)) {n : ℕ} (τ : closedScForms Mᵐ n) :
    (permuteClosed (I := I) h σ n τ).1 = ScMap.pullback (factorPerm (I := I) h σ) n τ.1 := rfl

/-- **The exchange of `α_i` and `α_{i+1}`**: if `s` exchanges the factors `i` and `i + 1` of `M^m`, then
`pr₁^*α₁ ∧ … ∧ pr_m^*α_m = (-1)^{d_i d_{i+1}} s^*(pr₁^*α'₁ ∧ … ∧ pr_m^*α'_m)`, where `α'` arises from `α` by exchanging `α_i` and
`α_{i+1}`. -/
theorem closedPowProduct_swap (n : ℕ) (α : ∀ i, closedForms I M (d i)) (i : ℕ) (hi : i + 1 < m) :
    closedPowProduct h h' n α = ((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) •
      permuteClosed h (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) n
        (closedPowProduct h h' n fun j => α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, permuteClosed_coe, closedPowProduct_coe, closedPowProduct_coe, pullback_factorPerm_powProductForm]
  exact productForm_swap (projScMap (I := I) h h') n (fun i => toScFormₗ h' (d i) (α i).1) i hi

private lemma multilinear_perm {n : ℕ} {Ψ : closedScForms Mᵐ n →ₗ[ℝ] ℝ}
    {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hΦ : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      Φ (fun i => totalDeRhamClass I M (d i) (α i)) = Ψ (closedPowProduct h h' n α))
    (σ : Equiv.Perm (Fin m)) (hinv : ∀ τ, Ψ (permuteClosed h σ n τ) = Ψ τ) (r : ℝ) (α : ∀ i, closedForms I M (d i))
    (e : closedPowProduct h h' n α = r • permuteClosed h σ n (closedPowProduct h h' n fun j => α (σ j))) :
    Φ (fun j => totalDeRhamClass I M (d j) (α j)) = r * Φ fun j => totalDeRhamClass I M (d (σ j)) (α (σ j)) := by
  have e' := hΦ (fun j => d (σ j)) fun j => α (σ j)
  rw [hΦ, e, map_smul, hinv, smul_eq_mul]
  exact congrArg (r * ·) e'.symm

/-- **Super-symmetry.**  Let `Φ` be the multilinear form of `Ψ`.  If `Ψ` is invariant under the exchange of the factors `i` and
`i + 1` of `M^m`, then exchanging `α_i` and `α_{i+1}` multiplies `Φ([α₁], …, [α_m])` by `(-1)^{deg α_i deg α_{i+1}}`. -/
theorem multilinear_swap {n : ℕ} {Ψ : closedScForms Mᵐ n →ₗ[ℝ] ℝ} {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham I M) ℝ}
    (hΦ : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms I M (d i)),
      Φ (fun i => totalDeRhamClass I M (d i) (α i)) = Ψ (closedPowProduct h h' n α))
    (i : ℕ) (hi : i + 1 < m)
    (hinv : ∀ τ, Ψ (permuteClosed h (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) n τ) = Ψ τ) (α : ∀ i, closedForms I M (d i)) :
    Φ (fun j => totalDeRhamClass I M (d j) (α j)) = (-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩) *
      Φ fun j => totalDeRhamClass I M (d (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) (α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ j)) :=
  multilinear_perm h h' hΦ _ hinv _ α (closedPowProduct_swap h h' n α i hi)

end Pow

end GWMemoir.General
