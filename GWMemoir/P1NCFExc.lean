import GWMemoir.P1NCRProps
import Polyfold.Chapter6.DirectSumDet

/-!
# The index of a Cauchy–Riemann operator on a nodal domain by excision

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Proposition 4.23 (1) (p. 118): the linearization of the section at a smooth point is
sc-Fredholm, with the index of Theorem 1.11.  For a chart at a nodal map whose main component
is not constant (the ghost-bubble charts of `Z_{0,3}(ℙ¹)`) the operator is not a compact
perturbation of the operator of a constant map: the bundle `u₀*TS²` is `O(2)` on the main
sphere.  The index is obtained from operators which are known, by cutting and pasting.

## The statement

Let `A : E_A → F_A` be the operator in question and `B`, `C`, `D` Fredholm operators.  Suppose
there are isomorphisms

  `Φ : E_A × E_D ≅ E_B × E_C`,   `Ψ : F_A × F_D ≅ F_B × F_C`

with `(B × C) ∘ Φ − Ψ ∘ (A × D)` compact.  Then `A` is Fredholm and

  `ind A = ind B + ind C − ind D`   (**`p1ncf_excision`**).

In the application `A` is the Cauchy–Riemann operator of `u₀*TS²` on the two spheres, `B` the
operator of the trivial bundle on the two spheres (the constant map `e₂`,
`GWMemoir.crScN`), `C` the operator of `TS²` on the sphere (the linearization at `u = id`,
`GWMemoir.p1D`) and `D` the operator of the trivial bundle on the sphere; with a partition
`χ² + ψ² = 1`, `χ = 1` near the node and on the ghost sphere, `ψ = 1` away from the chart at
`e₂`, the maps `Φ` and `Ψ` are the rotations

  `(η, v) ↦ (χ Γ⁻¹ η + ψ v, −ψ η + χ Γ v)`,

`Γ` the change of the charts of `S²` from `e₂` to `u₀` (`GWMemoir.p1NGam`); they are inverted
by their transposes, and the difference above is of order zero.  This gives
`ind A = 2 + 6 − 2 = 6` on `H^{3,δ₀}_c(u₀*TS²)`.

## Main results

* `p1ncf_isFredholm_conj`: conjugation by isomorphisms preserves the Fredholm property and the
  index;
* `p1ncf_isFredholm_of_prod`: if `A × D` and `D` are Fredholm, so is `A`, and
  `ind A = ind (A × D) − ind D`;
* **`p1ncf_excision`**: the statement above;
* **`p1ncf_isScFredholm_excision`**: for a regularizing sc-operator `T` with `A = T₀`, `T` is
  sc-Fredholm of index `ind B + ind C − ind D`;
* `p1ncf_excision_witness`: the hypotheses can be met (`A = B`, `C = D`, `Φ`, `Ψ` the
  identities).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Module
open Polyfold

noncomputable section

namespace GWMemoir

section Banach

variable {X Y X' Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- **Conjugation by isomorphisms preserves the Fredholm property and the index.** -/
theorem p1ncf_isFredholm_conj {P : X →L[ℝ] Y} (hP : P.IsFredholm) (Φ : X' ≃L[ℝ] X)
    (Ψ : Y ≃L[ℝ] Y') :
    ((Ψ : Y →L[ℝ] Y') ∘L P ∘L (Φ : X' →L[ℝ] X)).IsFredholm ∧
      fredholmIndex ((Ψ : Y →L[ℝ] Y') ∘L P ∘L (Φ : X' →L[ℝ] X)) = fredholmIndex P := by
  have h1 := (HasFiniteIndex.equiv Φ.toLinearEquiv).comp_and_linIndex (IsFredholm.hasFiniteIndex hP)
  have h2 := h1.1.comp_and_linIndex (HasFiniteIndex.equiv Ψ.toLinearEquiv)
  have hfi : HasFiniteIndex
      (((Ψ : Y →L[ℝ] Y') ∘L P ∘L (Φ : X' →L[ℝ] X) : X' →L[ℝ] Y') : X' →ₗ[ℝ] Y') := h2.1
  have hidx : fredholmIndex ((Ψ : Y →L[ℝ] Y') ∘L P ∘L (Φ : X' →L[ℝ] X)) = fredholmIndex P := by
    have e := h2.2
    rw [h1.2, linIndex_equiv, linIndex_equiv, zero_add, add_zero] at e
    exact e
  refine ⟨isFredholm_of_banach _ hfi.finite_ker ?_ hfi.finite_coker, hidx⟩
  have hr : (((Ψ : Y →L[ℝ] Y') ∘L P ∘L (Φ : X' →L[ℝ] X)).range : Set Y') =
      Ψ.symm ⁻¹' (P.range : Set Y) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Φ x, by simp⟩
    · rintro ⟨x, hx⟩
      refine ⟨Φ.symm x, ?_⟩
      change Ψ (P (Φ (Φ.symm x))) = y
      have hx' : P x = Ψ.symm y := hx
      rw [Φ.apply_symm_apply, hx']
      exact Ψ.apply_symm_apply y
  rw [hr]
  exact hP.isClosed_range.preimage Ψ.symm.continuous

/-- **A factor of a Fredholm product**: if `A × D` and `D` are Fredholm, then `A` is Fredholm
and `ind A = ind (A × D) − ind D`. -/
theorem p1ncf_isFredholm_of_prod {A : X →L[ℝ] Y} {D : X' →L[ℝ] Y'}
    (hAD : (A.prodMap D).IsFredholm) (hD : D.IsFredholm) :
    A.IsFredholm ∧ fredholmIndex A = fredholmIndex (A.prodMap D) - fredholmIndex D := by
  have hk := hAD.finite_ker
  have hc : FiniteDimensional ℝ ((Y × Y') ⧸ LinearMap.range
      ((A.prodMap D : X × X' →L[ℝ] Y × Y') : X × X' →ₗ[ℝ] Y × Y')) := hAD.finite_coker
  have hkA : FiniteDimensional ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y)) := by
    exact FiniteDimensional.of_injective ((kerProdEquiv A D).toLinearMap.comp
        (LinearMap.inl ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y)) (LinearMap.ker (D : X' →ₗ[ℝ] Y'))))
      ((kerProdEquiv A D).injective.comp LinearMap.inl_injective)
  have hcA : FiniteDimensional ℝ (Y ⧸ LinearMap.range (A : X →ₗ[ℝ] Y)) := by
    exact FiniteDimensional.of_injective ((cokerProdEquiv A D).toLinearMap.comp
        (LinearMap.inl ℝ (Y ⧸ LinearMap.range (A : X →ₗ[ℝ] Y))
          (Y' ⧸ LinearMap.range (D : X' →ₗ[ℝ] Y'))))
      ((cokerProdEquiv A D).injective.comp LinearMap.inl_injective)
  have hcl : IsClosed (A.range : Set Y) := by
    have hr : (A.range : Set Y) =
        (fun y : Y => ((y, 0) : Y × Y')) ⁻¹' ((A.prodMap D).range : Set (Y × Y')) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, 0), by simp⟩
      · rintro ⟨⟨x, x'⟩, hx⟩
        exact ⟨x, congrArg Prod.fst hx⟩
    rw [hr]
    exact hAD.isClosed_range.preimage (Continuous.prodMk continuous_id continuous_const)
  have hA : A.IsFredholm := isFredholm_of_banach A hkA hcl hcA
  refine ⟨hA, ?_⟩
  have e1 := finrank_ker_prodMap A D hA hD
  have e2 := finrank_coker_prodMap A D hA hD
  unfold fredholmIndex linIndex
  omega

variable {EA FA ED FD EB FB EC FC : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [NormedAddCommGroup FA] [NormedSpace ℝ FA] [CompleteSpace FA]
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [CompleteSpace ED]
  [NormedAddCommGroup FD] [NormedSpace ℝ FD] [CompleteSpace FD]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  [NormedAddCommGroup FC] [NormedSpace ℝ FC] [CompleteSpace FC]

/-- **Excision**: let `B`, `C`, `D` be Fredholm and let `Φ : E_A × E_D ≅ E_B × E_C`,
`Ψ : F_A × F_D ≅ F_B × F_C` be isomorphisms with `(B × C) ∘ Φ − Ψ ∘ (A × D)` compact.  Then `A`
is Fredholm and `ind A = ind B + ind C − ind D`. -/
theorem p1ncf_excision {A : EA →L[ℝ] FA} {B : EB →L[ℝ] FB} {C : EC →L[ℝ] FC}
    {D : ED →L[ℝ] FD} (hB : B.IsFredholm) (hC : C.IsFredholm) (hD : D.IsFredholm)
    (Φ : (EA × ED) ≃L[ℝ] (EB × EC)) (Ψ : (FA × FD) ≃L[ℝ] (FB × FC))
    (hK : IsCompactOperator ((B.prodMap C) ∘L (Φ : EA × ED →L[ℝ] EB × EC) -
      (Ψ : FA × FD →L[ℝ] FB × FC) ∘L (A.prodMap D))) :
    A.IsFredholm ∧ fredholmIndex A = fredholmIndex B + fredholmIndex C - fredholmIndex D := by
  have hP := isFredholm_prodMap B C hB hC
  have hPi : fredholmIndex (B.prodMap C) = fredholmIndex B + fredholmIndex C := by
    have e1 := finrank_ker_prodMap B C hB hC
    have e2 := finrank_coker_prodMap B C hB hC
    unfold fredholmIndex linIndex
    omega
  obtain ⟨hQ, hQi⟩ := p1ncf_isFredholm_conj hP Φ Ψ.symm
  set k : EA × ED →L[ℝ] FB × FC := (B.prodMap C) ∘L (Φ : EA × ED →L[ℝ] EB × EC) -
    (Ψ : FA × FD →L[ℝ] FB × FC) ∘L (A.prodMap D) with hk
  have hk' : IsCompactOperator (-((Ψ.symm : FB × FC →L[ℝ] FA × FD) ∘L k)) :=
    (hK.clm_comp (Ψ.symm : FB × FC →L[ℝ] FA × FD)).neg
  have e : A.prodMap D = (Ψ.symm : FB × FC →L[ℝ] FA × FD) ∘L (B.prodMap C) ∘L
      (Φ : EA × ED →L[ℝ] EB × EC) + -((Ψ.symm : FB × FC →L[ℝ] FA × FD) ∘L k) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change A.prodMap D x = Ψ.symm (B.prodMap C (Φ x)) +
      -(Ψ.symm (B.prodMap C (Φ x) - Ψ (A.prodMap D x)))
    rw [map_sub, Ψ.symm_apply_apply]
    abel
  have hAD : (A.prodMap D).IsFredholm := by
    rw [e]; exact isFredholm_add_isCompactOperator hQ hk'
  have hADi : fredholmIndex (A.prodMap D) = fredholmIndex B + fredholmIndex C := by
    rw [e, fredholmIndex_add_isCompactOperator hQ hk', hQi, hPi]
  obtain ⟨hA, hAi⟩ := p1ncf_isFredholm_of_prod hAD hD
  exact ⟨hA, by rw [hAi, hADi]⟩

end Banach

/-! ## The sc-version -/

section Sc

variable {E F : ScBanach} {ED FD EB FB EC FC : Type*}
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [CompleteSpace ED]
  [NormedAddCommGroup FD] [NormedSpace ℝ FD] [CompleteSpace FD]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [NormedAddCommGroup FB] [NormedSpace ℝ FB] [CompleteSpace FB]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  [NormedAddCommGroup FC] [NormedSpace ℝ FC] [CompleteSpace FC]

/-- **Excision for a regularizing sc-operator**: a regularizing sc-operator `T` whose level-`0`
operator satisfies the hypotheses of `p1ncf_excision` is sc-Fredholm of index
`ind B + ind C − ind D`. -/
theorem p1ncf_isScFredholm_excision {T : ScOperator E F} (hreg : T.IsRegularizing)
    {B : EB →L[ℝ] FB} {C : EC →L[ℝ] FC} {D : ED →L[ℝ] FD}
    (hB : B.IsFredholm) (hC : C.IsFredholm) (hD : D.IsFredholm)
    (Φ : (E 0 × ED) ≃L[ℝ] (EB × EC)) (Ψ : (F 0 × FD) ≃L[ℝ] (FB × FC))
    (hK : IsCompactOperator ((B.prodMap C) ∘L (Φ : E 0 × ED →L[ℝ] EB × EC) -
      (Ψ : F 0 × FD →L[ℝ] FB × FC) ∘L ((T 0).prodMap D))) :
    IsScFredholm T ∧ scIndex T = fredholmIndex B + fredholmIndex C - fredholmIndex D := by
  obtain ⟨hA, hAi⟩ := p1ncf_excision hB hC hD Φ Ψ hK
  exact ⟨isScFredholm_of_isRegularizing hA hreg, by rw [scIndex_eq_fredholmIndex, hAi]⟩

end Sc

/-- **The hypotheses of `p1ncf_excision` can be met**: `A = B`, `C = D` the identity of `ℝ`,
`Φ` and `Ψ` the identities. -/
theorem p1ncf_excision_witness :
    ∃ (A B C D : ℝ →L[ℝ] ℝ) (Φ Ψ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)), B.IsFredholm ∧ C.IsFredholm ∧
      D.IsFredholm ∧ IsCompactOperator ((B.prodMap C) ∘L (Φ : ℝ × ℝ →L[ℝ] ℝ × ℝ) -
        (Ψ : ℝ × ℝ →L[ℝ] ℝ × ℝ) ∘L (A.prodMap D)) := by
  have hid : (ContinuousLinearMap.id ℝ ℝ).IsFredholm :=
    isFredholm_of_banach _ inferInstance (by
      have : ((ContinuousLinearMap.id ℝ ℝ).range : Set ℝ) = univ := by
        ext y; exact ⟨fun _ => mem_univ _, fun _ => ⟨y, rfl⟩⟩
      rw [this]; exact isClosed_univ) inferInstance
  refine ⟨ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ,
    ContinuousLinearMap.id ℝ ℝ, ContinuousLinearEquiv.refl ℝ (ℝ × ℝ),
    ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), hid, hid, hid, ?_⟩
  have e : ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)) ∘L
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) -
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) ∘L
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  rw [e]
  exact isCompactOperator_zero

end GWMemoir
