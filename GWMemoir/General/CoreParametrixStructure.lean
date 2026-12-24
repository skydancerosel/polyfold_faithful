import GWMemoir.General.FormsStructureChange
import GWMemoir.General.LinearCRIndex
import Polyfold.Chapter3.FredholmGermLinearization

/-!
# The spaces of sections and forms over a surface with another complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1–§3.3: the structures
`j(v)` agree with `j` near the nodal points, so that the spaces of the sections along `u` over
`(S, j)` and over `(S, j(v))` are the same, and the composition with `δ(v)` identifies the spaces of
the `(0,1)`-forms.

* **`secClass_withJ`**: the classes of the sections.
* **`IsCentre.exists_sectionsJ`**: the identification of the spaces of the sections.
* **`IsCentre.exists_formsJ`**: the identification `ξ ↦ ξ ∘ δ` of the spaces of the forms.
* **`isScFredholm_of_conj`**: an operator which is conjugate to an sc-Fredholm operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Conjugate operators -/

/-- **An operator which is conjugate to an sc-Fredholm operator is sc-Fredholm.** -/
theorem isScFredholm_of_conj {E F E' F' : ScBanach} {D : ScOperator E F} {D' : ScOperator E' F'}
    (hD : IsScFredholm D') {S : ScOperator E E'} {S' : ScOperator E' E} {R : ScOperator F F'}
    {R' : ScOperator F' F} (hS : ∀ x, S' 0 (S 0 x) = x) (hS' : ∀ x, S 0 (S' 0 x) = x)
    (hR : ∀ y, R' 0 (R 0 y) = y) (hR' : ∀ y, R 0 (R' 0 y) = y)
    (h : ∀ x, R 0 (D 0 x) = D' 0 (S 0 x)) : IsScFredholm D := by
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hD
  let eS : E 0 ≃L[ℝ] E' 0 := ContinuousLinearEquiv.equivOfInverse (S 0) (S' 0) hS hS'
  let eR : F' 0 ≃L[ℝ] F 0 := ContinuousLinearEquiv.equivOfInverse (R' 0) (R 0) hR' hR
  have e : D 0 = (eR : F' 0 →L[ℝ] F 0).comp ((D' 0).comp (eS : E 0 →L[ℝ] E' 0)) := by
    ext x
    change D 0 x = R' 0 (D' 0 (S 0 x))
    rw [← h, hR]
  refine isScFredholm_iff.2 ⟨?_, fun m x hx => ?_⟩
  · rw [e]
    exact (isFredholm_equiv_comp_equiv hF eS eR).1
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz⟩ := hreg m (S 0 x) ⟨R m y, by rw [R.toBase_comm, hy, h]⟩
    exact ⟨S' m z, by rw [S'.toBase_comm, hz, hS]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {κ : AlmostComplexStructure E2 X.S}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {δ : ℝ}

/-! ## 2. The classes of the sections -/

/-- The class of a function at a nodal point near which the structures agree. -/
lemma NodeClass.of_withJ {f : X.S → V} {x : X.S} (hκ : ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z)
    (h : NodeClass k δ f x) : NodeClass (X := withJ X κ) k δ f x := by
  obtain ⟨φ, hφ, hx, h0, h⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hκ
  have hsrc : (φ.restrOpen U hUo).source = φ.source ∩ U :=
    OpenPartialHomeomorph.restrOpen_source _ _ _
  exact ⟨φ.restrOpen U hUo, holChart_withJ (SmallDiskStructure.P1soHolChart_restrOpen hφ hUo)
    fun z hz => hU z (hsrc ▸ hz).2, by rw [hsrc]; exact ⟨hx, hxU⟩, h0, h⟩

/-- **The classes of the sections** over `(S, j)` and over `(S, k)` agree, if `k = j` near the nodal
points. -/
theorem secClass_withJ (hκ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) {η : Section E X} :
    SecClass (X := withJ X κ) k δ u η ↔ SecClass k δ u η := by
  constructor
  · intro h y
    obtain ⟨ψ, h1, h2, h3⟩ := h y
    exact ⟨ψ, h1, h2, h3.1, fun hy => NodeClass.of_withJ (X := withJ X κ) (κ := X.j)
      ((hκ y hy).mono fun _ h => h.symm) (h3.2 hy)⟩
  · intro h y
    obtain ⟨ψ, h1, h2, h3⟩ := h y
    exact ⟨ψ, h1, h2, h3.1, fun hy => NodeClass.of_withJ (X := X) (hκ y hy) (h3.2 hy)⟩

/-! ## 3. The spaces -/

variable {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) (X := withJ X κ) u} {δ : ℕ → ℝ}

/-- Atlases for the other structure. -/
theorem IsCentre.exists_withJ (h : IsCentre A δ) (κ : AlmostComplexStructure E2 X.S) :
    ∃ A' : HolAtlas (E := E) (X := withJ X κ) u, IsCentre A' δ := by
  obtain ⟨A', hA', -⟩ := HolAtlas.exists_separated (X := withJ X κ) (E := E) h.smooth.continuous
    h.matching (fun _ => univ) fun _ => univ_mem
  exact ⟨A', h.smooth, h.matching, hA', h.pos, h.mono, h.lt⟩

/-- **The spaces of the sections** over `(S, j)` and `(S, k)`. -/
theorem IsCentre.exists_sectionsJ (h : IsCentre A δ) (h' : IsCentre A' δ)
    (hκ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) :
    ∃ (S : ScOperator h.sections h'.sections) (S' : ScOperator h'.sections h.sections),
      (∀ v, h'.sec (S 0 v) = h.sec v) ∧ (∀ v, h.sec (S' 0 v) = h'.sec v) ∧
        (∀ v, S' 0 (S 0 v) = v) ∧ ∀ v, S 0 (S' 0 v) = v := by
  obtain ⟨S, hS⟩ := h'.exists_opSections h.sec h.continuous_sec h.isMatching_sec
    fun n v => (secClass_withJ hκ).2 (h.secClass_toBase v)
  obtain ⟨S', hS'⟩ := h.exists_opSections (G := h'.sections) h'.sec h'.continuous_sec
    h'.isMatching_sec fun n v => (secClass_withJ hκ).1 (h'.secClass_toBase v)
  exact ⟨S, S', hS, hS', fun v => h.sec_injective (by rw [hS', hS]),
    fun v => h'.sec_injective (by rw [hS, hS'])⟩

variable {JJ : ComplexAlong (E := E) u}

/-- The composition with `δ⁻¹`. -/
def unshiftForm (j κ : AlmostComplexStructure E2 X.S) : Form E X →ₗ[ℝ] Form E X where
  toFun ξ y := (ξ y).comp (Ring.inverse (shiftJ j κ y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The spaces of the forms** over `(S, j)` and `(S, k)`: the isomorphism `ξ ↦ ξ ∘ δ`. -/
theorem IsCentre.exists_formsJ (h : IsCentre A δ) (h' : IsCentre A' δ)
    (hκ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z)
    (hi : ∀ y, IsUnit (shiftJ X.j κ y)) :
    ∃ (R : ScOperator (h.forms JJ) (h'.forms (JJ.overJ κ)))
      (R' : ScOperator (h'.forms (JJ.overJ κ)) (h.forms JJ)),
      (∀ v, h'.form (JJ.overJ κ) (R 0 v) = shiftForm X.j κ (h.form JJ v)) ∧
        (∀ v, R' 0 (R 0 v) = v) ∧ ∀ v, R 0 (R' 0 v) = v := by
  have hinj : ∀ y, Injective (shiftJ X.j κ y) := fun y v w hvw => by
    have h1 := congrArg (fun b => Ring.inverse (shiftJ X.j κ y) b) hvw
    have h2 : ∀ v, Ring.inverse (shiftJ X.j κ y) (shiftJ X.j κ y v) = v := fun v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.inverse_mul_cancel _ (hi y))
    simpa only [h2] using h1
  have h1 : ∀ ξ : Form E X, unshiftForm X.j κ (shiftForm X.j κ ξ) = ξ := fun ξ => by
    funext y; ext v
    exact congrArg (ξ y) (congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (Ring.mul_inverse_cancel _ (hi y)))
  obtain ⟨R, hR⟩ := h'.exists_opForms (JJ := JJ.overJ κ) (shiftForm X.j κ ∘ₗ h.form JJ)
    (fun y => (h.continuous_form y).clm_comp continuous_const)
    (fun v => IsForm.shiftForm h.smooth hinj (h.isForm_form v))
    fun n v => (formClass_shiftForm_iff h.smooth hinj hκ (h.isForm_form _).anti).2
      (h.formClass_toBase v)
  have key : ∀ w, ∃ ξ, IsForm JJ ξ ∧ shiftForm X.j κ ξ = h'.form (JJ.overJ κ) w := fun w =>
    exists_shiftForm_eq h.smooth hinj (h'.isForm_form w)
  obtain ⟨R', hR'⟩ := h.exists_opForms (JJ := JJ) (G := h'.forms (JJ.overJ κ))
    (unshiftForm X.j κ ∘ₗ h'.form (JJ.overJ κ))
    (fun y => (h'.continuous_form (JJ := JJ.overJ κ) y).clm_comp continuous_const)
    (fun w => by
      obtain ⟨ξ, h2, h3⟩ := key w
      change IsForm JJ (unshiftForm X.j κ (h'.form (JJ.overJ κ) w))
      rw [← h3, h1]; exact h2)
    fun n w => by
      obtain ⟨ξ, h2, h3⟩ := key ((h'.forms (JJ.overJ κ)).toBase n w)
      change FormClass u _ _ (unshiftForm X.j κ (h'.form (JJ.overJ κ) _))
      rw [← h3, h1, ← formClass_shiftForm_iff h.smooth hinj hκ h2.anti, h3]
      exact h'.formClass_toBase w
  refine ⟨R, R', hR, fun v => h.form_injective (JJ := JJ) ?_,
    fun w => h'.form_injective (JJ := JJ.overJ κ) ?_⟩
  · rw [hR']
    change unshiftForm X.j κ (h'.form (JJ.overJ κ) (R 0 v)) = _
    rw [hR]; exact h1 _
  · obtain ⟨ξ, h2, h3⟩ := key w
    rw [hR]
    change shiftForm X.j κ (h.form JJ (R' 0 w)) = _
    rw [hR']
    change shiftForm X.j κ (unshiftForm X.j κ (h'.form (JJ.overJ κ) w)) = _
    rw [← h3, h1]

end GWMemoir.General
