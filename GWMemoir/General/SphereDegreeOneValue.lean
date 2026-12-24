import GWMemoir.General.GromovWittenConstant
import GWMemoir.General.GromovWittenTheorem
import GWMemoir.General.SphereDegreeOneOrientation

/-!
# The Gromov–Witten map of `S²` in the class of the identity

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), Theorem 1.12.

Let `Q = S²` with its area form, `A = [id]` the class of the identity, `g = 0` and `m = 3`.  The index is `2 c₁(A) + (2 - 6) + 6 = 6`.  For the
map `Ψ` of Theorem 1.12 and closed `2`-forms `α₁`, `α₂`, `α₃` on `S²`

  `Ψ([α₁], [α₂], [α₃])([1]) = ∫ α₁ · ∫ α₂ · ∫ α₃`.

The map `Ψ` is the one of the general theorem (`gromovWitten_theorem_1_12`); it does not depend on the almost complex structure, the covering and
the perturbation, so that the standard structure and the perturbation `λ = 0` can be used: the linearization of `∂̄_J` is onto at every solution,
on surfaces with nodes as well.  The forms are replaced by cohomologous ones with supports in three disjoint open sets.  Over the product of these
sets `ev` is a bijection of the solution set, it has trivial isotropy there, and `ev` preserves the orientations.

* `integral_sphereClass`: the integral for forms with disjoint supports;
* **`IsGromovWittenMap.sphereClass_eq_prod`**: the value for all closed `2`-forms;
* **`IsGromovWittenMap.sphereClass_eq_one`**: the value `1` for forms with integral `1`;
* `IsGromovWittenMap.sphereClass_ne_zero`: `Ψ ≠ 0`;
* **`existsUnique_gromovWittenMap_sphereClass`**: the same without a hypothesis on `Ψ`: there is exactly one Gromov–Witten map, and it has these
  values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.MPolyfold
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

variable {δ : ℕ → ℝ} {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {h3 : 3 ≤ 2 * (0 : ℤ) + (3 : ℕ)}

/-- There are three nonempty, open, pairwise disjoint sets in `S²`. -/
theorem exists_disjoint_open_sphere : ∃ U : Fin 3 → Set S2, (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧ Pairwise fun i j => Disjoint (U i) (U j) := by
  obtain ⟨V, hV, hd⟩ := (finite_range (GWMemoir.pt : Fin 3 → S2)).t2_separation
  exact ⟨fun i => V (GWMemoir.pt i), fun i => (hV _).2, fun i => ⟨_, (hV _).1⟩,
    fun i j hij => hd (mem_range_self i) (mem_range_self j) fun h => hij (GWMemoir.pt_injective h)⟩

set_option maxHeartbeats 3200000 in -- the section and its orientation are unfolded
/-- **The integral over the solution set**, for forms `α_i` with supports in pairwise disjoint open sets `U_i`. -/
theorem integral_sphereClass (D : PolyfoldData (goodUniformizers omS2 3 δ) (goodCS omS2 3 δ))
    {κ : Type} (A : κ → LiftedChart omS2 3 δ jStd)
    (hcov : ∀ γ : StableMap omS2 3 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space), Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
    (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart isCompatible_jStd.isTame A)
    (M : ModelSolutionSet (gwOrientation isCompatible_jStd h0 h1 0 sphereClass D A hcov hest hA).a 5)
    (hΛ : M.Λ = zeroMultisection (gwOrientation isCompatible_jStd h0 h1 0 sphereClass D A hcov hest hA).a.S.A)
    (hc : IsCanonicalFor M.Λ (gwOrientation isCompatible_jStd h0 h1 0 sphereClass D A hcov hest hA).hF.2
      (gwOrientation isCompatible_jStd h0 h1 0 sphereClass D A hcov hest hA).hsec
      (gwOrientation isCompatible_jStd h0 h1 0 sphereClass D A hcov hest hA).o (5 + 1) M.T)
    (α : Fin 3 → closedForms 𝓘(ℝ, E2) S2 2) {K U : Fin 3 → Set S2} (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsClosed (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hα : ∀ i, ∀ x ∉ K i, valueAt (α i).1.1 x = 0) :
    (M.toOrientedPerturbation (gwOrientation isCompatible_jStd h0 h1 0 sphereClass D A hcov hest hA).ha).integral
        (gwGammaProduct h0 h1 hmono hlt 0 h3 sphereClass D A hcov 6 (closedOne _) (d := fun _ => 2) α) =
      ∏ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (α i).1 := by
  refine Eq.trans ?_ (orientedIntegral_sphereProductForm p1Basis fun i => (α i).1)
  refine integral_gwGammaProduct_of_isOpen h0 h1 hmono hlt 0 h3 sphereClass D A hcov hest isCompatible_jStd hA M hΛ hc α
    (sphereProductForm fun i => (α i).1) (powProductForm_sphere Homeomorph.ulift.{1} Homeomorph.ulift.{1} fun i => (α i).1)
    (isOpen_sphereBox hU) (isClosed_sphereBox hK) (sphereBox_mono hKU) (sphereProductForm_eq_zero_of_notMem hα)
    (fun y hy hyU => subsingleton_isotropy_of_injective_ev h0 h1 D A hcov hest y hy (injective_of_mem_sphereBox hd hyU))
    (fun y y' hy hy' hyU e => γ_eq_of_modelEv_eq h0 h1 D A hcov hest y y' hy hy' (injective_of_mem_sphereBox hd hyU) e)
    (fun w hw => exists_solution_modelEv_eq h0 h1 D A hcov hest (injective_of_mem_sphereBox hd hw)) p1Basis orientedByForm_sphereProduct ?_
  intro x K i y hyK hy hyU v hv
  exact isPos_orTangent_sphere_iff h0 h1 hmono hlt isCompatible_jStd rfl rfl rfl D A hcov hest hA K hyK (injective_of_mem_sphereBox hd hyU) hv

variable {Ψ : MultilinearMap ℝ (fun _ : Fin 3 => TotalDeRham 𝓘(ℝ, E2) S2) (TotalScCohomology (moduliBarClass .logarithmic 0 3) →ₗ[ℝ] ℝ)}

set_option maxHeartbeats 3200000 in -- the section and its orientation are unfolded
/-- **The Gromov–Witten map of `S²` in the class of the identity**, genus `0` and three marked points: for the map `Ψ` of Theorem 1.12 and closed
`2`-forms `α₁`, `α₂`, `α₃`

`Ψ([α₁], [α₂], [α₃])([1]) = ∫ α₁ · ∫ α₂ · ∫ α₃`,

where `S²` has the orientation by its area form. -/
theorem IsGromovWittenMap.sphereClass_eq_prod (h : IsGromovWittenMap (om := omS2) h0 h1 hmono hlt 0 h3 sphereClass Ψ)
    (α : Fin 3 → closedForms 𝓘(ℝ, E2) S2 2) :
    Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E2) S2 2 (α i)) (oneClass _) =
      ∏ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (α i).1 := by
  obtain ⟨κ, -, A, hcov, hest, hA⟩ := exists_gwChoices (m := 3) (h0 := h0) (hmono := hmono) (hlt := hlt) isCompatible_jStd
  obtain ⟨M, hΛ, hc, hP⟩ := exists_canonicalPerturbation_sphereClass isCompatible_jStd h0 h1 hmono hlt (gwPolyfoldData h0 hmono hlt) A hcov hest hA
  obtain ⟨U, hU, hne, hd⟩ := exists_disjoint_open_sphere
  choose β K hK hKU hβ hcl hint using fun i => exists_representative_supported (hU i) (hne i) (α i)
  have e1 : (fun i => totalDeRhamClass 𝓘(ℝ, E2) S2 2 (α i)) = fun i => totalDeRhamClass 𝓘(ℝ, E2) S2 2 (β i) := funext fun i => (hcl i).symm
  have e2 : ∏ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (α i).1 = ∏ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (β i).1 :=
    Finset.prod_congr rfl fun i _ => (hint i).symm
  rw [e1, e2]
  have key := (h.integral jStd isCompatible_jStd κ A hcov hest hA 5 isExpectedIndex_sphereClass).integral_eq_all _ hP (fun _ => 2) β 0 (closedOne _)
  exact key.symm.trans (integral_sphereClass (gwPolyfoldData h0 hmono hlt) A hcov hest hA M hΛ hc β hU hK hKU hd hβ)

/-- **The invariant is `1`**: `Ψ([σ₁], [σ₂], [σ₃])([1]) = 1` for closed `2`-forms with `∫ σ_i = 1`. -/
theorem IsGromovWittenMap.sphereClass_eq_one (h : IsGromovWittenMap (om := omS2) h0 h1 hmono hlt 0 h3 sphereClass Ψ)
    (α : Fin 3 → closedForms 𝓘(ℝ, E2) S2 2) (hα : ∀ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (α i).1 = 1) :
    Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E2) S2 2 (α i)) (oneClass _) = 1 := by
  rw [h.sphereClass_eq_prod α, Finset.prod_congr rfl fun i _ => hα i, Finset.prod_const_one]

/-- There is a closed `2`-form on `S²` with integral `1`. -/
theorem exists_closedForm_integral_one : ∃ σ : closedForms 𝓘(ℝ, E2) S2 2, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank σ.1 = 1 := by
  obtain ⟨γ, K, -, -, -, h⟩ := exists_form_supported (U := univ) isOpen_univ univ_nonempty
  exact ⟨⟨γ, mem_closedForms_of_top two_mul_one_eq_finrank _⟩, (symplecticIntegral_sphere γ).trans h⟩

/-- **The Gromov–Witten map of `S²` in the class of the identity is not `0`.** -/
theorem IsGromovWittenMap.sphereClass_ne_zero (h : IsGromovWittenMap (om := omS2) h0 h1 hmono hlt 0 h3 sphereClass Ψ) : Ψ ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_closedForm_integral_one
  rintro rfl
  exact zero_ne_one (h.sphereClass_eq_one (fun _ => σ) fun _ => hσ)

/-- **Theorem 1.12 for `S²` and the class of the identity, with the value**: there is exactly one map `Ψ` with the integral formula of Theorem 1.12,
and `Ψ([α₁], [α₂], [α₃])([1]) = ∫ α₁ · ∫ α₂ · ∫ α₃` for closed `2`-forms. -/
theorem existsUnique_gromovWittenMap_sphereClass (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (h3 : 3 ≤ 2 * (0 : ℤ) + (3 : ℕ)) :
    ∃ Ψ : MultilinearMap ℝ (fun _ : Fin 3 => TotalDeRham 𝓘(ℝ, E2) S2) (TotalScCohomology (moduliBarClass .logarithmic 0 3) →ₗ[ℝ] ℝ),
      IsGromovWittenMap (om := omS2) h0 h1 hmono hlt 0 h3 sphereClass Ψ ∧
      (∀ Ψ', IsGromovWittenMap (om := omS2) h0 h1 hmono hlt 0 h3 sphereClass Ψ' → Ψ' = Ψ) ∧
      ∀ α : Fin 3 → closedForms 𝓘(ℝ, E2) S2 2, Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E2) S2 2 (α i)) (oneClass _) =
        ∏ i, symplecticIntegral omS2 (d := 1) two_mul_one_eq_finrank (α i).1 := by
  obtain ⟨-, Ψ, h, hu, -⟩ := gromovWitten_theorem_1_12 h0 h1 hmono hlt 0 h3 sphereClass isGromovWittenIndex_sphereClass
  exact ⟨Ψ, h, hu, h.sphereClass_eq_prod⟩

end GWMemoir.General
