import GWMemoir.VarCoeffCR
import GWMemoir.ComplexTransport

/-!
# Cauchy–Riemann operators with variable coefficients on the three-pointed sphere are sc-Fredholm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1), (3)
(p. 118), for the operators which `D₃f(η)` is at smooth `η` (design `GW-NONCONST-DESIGN.md`, P4),
on `sphere3` at a constant map `u ≡ q`:
`D ξ = C ∂̄_J ξ + A ξ`, with `J(y) = C(y)⁻¹ J₀ C(y)` a complex structure varying with `y`,
`C : S² → GL(E)` smooth, and `A` a smooth anti-linear zeroth-order term.

## The argument

By the conjugation identity (`projF_dForm_mul`), `C ∂̄_J ξ = ∂̄_{J₀}(Cξ) - Z_C ξ` with `Z_C` of
order zero.  So on the blocks `D = D₀ ∘ M_C + K_Z`, `Z = A - Z_C`, where `D₀ = crSc` is the
operator with constant coefficients, `M_C` is an sc-isomorphism of the section space
(multiplication by `C`, inverse multiplication by `C⁻¹`), and `K_Z` is an sc⁺-operator: it loses
no derivative and raises the weight, so it maps level `m` of the sections to level `m + 1` of the
fibre.  Then:

* `D₀ ∘ M_C` is sc-Fredholm with the index of `D₀` (`isScFredholm_comp_scIso`), which is `dim E`
  (`scIndex_crSc`);
* adding the sc⁺-operator `K_Z` keeps the sc-Fredholm property and the index (Proposition 1.1.11
  of the book, 2021 p. 9), on every level.

No estimate with variable coefficients is needed: the variable complex structure is removed by the
change of frame `C`, and the remaining terms are of order zero.  Regularity from one level to the
next is part of the sc-Fredholm property (`varCR_isRegularizing`).

## Main results

* **`varCR_isScFredholm`**: `D = D₀ ∘ M_C + K_Z` is sc-Fredholm of index `dim E`, and every level
  map `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of index `dim E` (`0 < δ₀`).
* `varCR_isRegularizing`: `ξ` of class `(3+m, δ_m)` with `Dξ` of class `(3+m, δ_{m+1})` is of
  class `(4+m, δ_{m+1})`.
* **`isFormRep_varCR_dbar`**: for `J₀ C = C J` and `Z = A - Z_C`, `D` represents
  `ξ ↦ C ∂̄_J ξ + Aξ` on the smooth sections.
* **`varCR_jR4`**: the witness on `ℝ⁴` with the non-integrable `J = jR4` along a nonconstant map
  `w : S² → ℝ⁴`: `J(y) = jR4(w(y))`, `C(y) = Φ(w(y))⁻¹`; the operator `C ∂̄_J` is sc-Fredholm of
  index `4`, and `J(y)` is not constant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Composition with an sc-isomorphism on the right -/

section CompIso

variable {E F : ScBanach}

/-- **An sc-isomorphism before an sc-Fredholm operator**: `T ∘ S` is sc-Fredholm and
`ind(T ∘ S) = ind(T)`. -/
theorem isScFredholm_comp_scIso {T : ScOperator E F} (hT : IsScFredholm T) (S : ScIso E E) :
    IsScFredholm (T.comp S.toScOperator) ∧ scIndex (T.comp S.toScOperator) = scIndex T := by
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hu := IsFredholm.hasFiniteIndex hF
  have hv := HasFiniteIndex.equiv (S 0).toLinearEquiv
  have hc := hv.comp_and_linIndex hu
  have e0 : ((T.comp S.toScOperator) 0 : E 0 →ₗ[ℝ] F 0) =
      (T 0 : E 0 →ₗ[ℝ] F 0) ∘ₗ ((S 0).toLinearEquiv : E 0 →ₗ[ℝ] E 0) := rfl
  have hr : (LinearMap.range ((T.comp S.toScOperator) 0 : E 0 →ₗ[ℝ] F 0) : Set (F 0)) =
      LinearMap.range (T 0 : E 0 →ₗ[ℝ] F 0) := by
    ext y
    simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨S 0 x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨(S 0).symm x, by simp⟩
  have hF' : ((T.comp S.toScOperator) 0).IsFredholm := by
    refine isFredholm_of_banach _ ?_ ?_ ?_
    · have := hc.1.finite_ker
      change FiniteDimensional ℝ (LinearMap.ker ((T.comp S.toScOperator) 0 : E 0 →ₗ[ℝ] F 0))
      rw [e0]; exact this
    · rw [hr]; exact hF.isClosed_range
    · have := hc.1.finite_coker
      change (LinearMap.range ((T.comp S.toScOperator) 0 : E 0 →ₗ[ℝ] F 0)).CoFG
      rw [e0]; exact this
  refine ⟨isScFredholm_of_isRegularizing hF' fun m e he => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hreg m (S 0 e) he
    refine ⟨(S m).symm y, ?_⟩
    rw [ScIso.symm_toBase_comm, hy]
    exact (S 0).symm_apply_apply e
  · change linIndex ((T.comp S.toScOperator) 0 : E 0 →ₗ[ℝ] F 0) = linIndex (T 0 : E 0 →ₗ[ℝ] F 0)
    rw [e0, hc.2, linIndex_equiv, zero_add]

end CompIso

/-! ## 2. The index of `D₀` -/

section Index

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The constant sections on level `0`. -/
def cstSc0 : E →ₗ[ℝ] (secSc A δ h0 hmono) 0 where
  toFun e := ⟨constBlocks A δ h0 hmono e, constBlocks_mem_sectionSpace δ h0 hmono e⟩
  map_add' e e' := Subtype.ext (constBlocks_add δ h0 hmono e e')
  map_smul' c e := Subtype.ext (constBlocks_smul δ h0 hmono c e)

lemma crSc_cstSc0 (e : E) : crSc J G δ h0 hmono 0 (cstSc0 δ h0 hmono e) = 0 := by
  rw [crSc_zero]
  apply Subtype.ext
  rw [crBase_apply]
  exact (linCR_ker_sphere3 J G δ h0 hmono (constBlocks_mem_sectionSpace δ h0 hmono e)).2 ⟨e, rfl⟩

/-- The kernel of `D₀` on level `0` is a copy of `E`. -/
def kerCrScEquiv :
    E ≃ₗ[ℝ] LinearMap.ker ((crSc J G δ h0 hmono 0 :
      (secSc A δ h0 hmono) 0 →ₗ[ℝ] (fibSc J A δ h0 hmono) 0)) :=
  LinearEquiv.ofBijective
    { toFun := fun e => ⟨cstSc0 δ h0 hmono e, crSc_cstSc0 J G δ h0 hmono e⟩
      map_add' := fun e e' => Subtype.ext (map_add _ e e')
      map_smul' := fun c e => Subtype.ext (map_smul _ c e) }
    ⟨fun e e' h => constBlocks_injective δ h0 hmono
        (congrArg (fun x : LinearMap.ker ((crSc J G δ h0 hmono 0 :
          (secSc A δ h0 hmono) 0 →ₗ[ℝ] (fibSc J A δ h0 hmono) 0)) => x.1.1) h),
      fun x => by
        obtain ⟨e, he⟩ := crSc_ker J G δ h0 hmono 0 x.1 x.2
        exact ⟨e, Subtype.ext (Subtype.ext he.symm)⟩⟩

/-- **The index of `D₀` is `dim E`** (`0 < δ₀`): the kernel is the constants and `D₀` is onto. -/
theorem scIndex_crSc (hδ : 0 < δ 0) : scIndex (crSc J G δ h0 hmono) = Module.finrank ℝ E := by
  have hs : LinearMap.range ((crSc J G δ h0 hmono 0 :
      (secSc A δ h0 hmono) 0 →ₗ[ℝ] (fibSc J A δ h0 hmono) 0)) = ⊤ :=
    LinearMap.range_eq_top.2 (crSc_surjective J G δ h0 hmono hδ 0)
  unfold scIndex
  rw [← (kerCrScEquiv J G δ h0 hmono).finrank_eq, hs]
  have : Subsingleton ((fibSc J A δ h0 hmono) 0 ⧸
      (⊤ : Submodule ℝ ((fibSc J A δ h0 hmono) 0))) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [Module.finrank_zero_of_subsingleton (R := ℝ)
    (M := (fibSc J A δ h0 hmono) 0 ⧸ (⊤ : Submodule ℝ ((fibSc J A δ h0 hmono) 0)))]
  simp

end Index

/-! ## 3. Multiplication by `C` as an sc-isomorphism, and `K_Z` as an sc⁺-operator -/

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma secSc_coe_toBase (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    ((secSc A δ h0 hmono).toBase m x).1 = (blocks A δ h0 hmono).toBase m x.1 :=
  (blocks A δ h0 hmono).ofSubspaceScale_coe_toBase (isClosed_sectionSpace A δ h0 hmono) m x

lemma fibSc_coe_toBase (m : ℕ) (x : (fibSc J A δ h0 hmono) m) :
    ((fibSc J A δ h0 hmono).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  (fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase (isClosed_fibreSpace J A δ h0 hmono) m x

lemma secSc_ext {m : ℕ} {x y : (secSc A δ h0 hmono) m}
    (h : (blocks A δ h0 hmono).toBase m x.1 = (blocks A δ h0 hmono).toBase m y.1) : x = y :=
  (secSc A δ h0 hmono).toBase_injective m
    (Subtype.ext (by rw [secSc_coe_toBase, secSc_coe_toBase]; exact h))

lemma fibSc_ext {m : ℕ} {x y : (fibSc J A δ h0 hmono) m}
    (h : (fibreBlocks A δ h0 hmono).toBase m x.1 = (fibreBlocks A δ h0 hmono).toBase m y.1) :
    x = y :=
  (fibSc J A δ h0 hmono).toBase_injective m
    (Subtype.ext (by rw [fibSc_coe_toBase, fibSc_coe_toBase]; exact h))

lemma secSc_toBase_mem (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    (blocks A δ h0 hmono).toBase m x.1 ∈ sectionSpace A δ h0 hmono := x.2

variable {C C' : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C) (hC' : IsSmoothMat C')

/-- `M_C` on level `m` of the section space. -/
def mulLvl (m : ℕ) : (secSc A δ h0 hmono) m →L[ℝ] (secSc A δ h0 hmono) m :=
  ((mulSecL A δ h0 hmono hC m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks A δ h0 hmono).toBase m (mulSecL A δ h0 hmono hC m x.1) ∈
        sectionSpace A δ h0 hmono
      rw [toBase_mulSecL]
      exact mulSec_mem A δ h0 hmono hC x.2

lemma mulLvl_val (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    (mulLvl A δ h0 hmono hC m x).1 = mulSecL A δ h0 hmono hC m x.1 := rfl

lemma toBase_mulLvl (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    (blocks A δ h0 hmono).toBase m (mulLvl A δ h0 hmono hC m x).1 =
      mulSecL A δ h0 hmono hC 0 ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_mulSecL A δ h0 hmono hC m x.1

lemma blocks_toBase_incl (m : ℕ) (x : (blocks A δ h0 hmono) (m + 1)) :
    (blocks A δ h0 hmono).toBase m ((blocks A δ h0 hmono).incl m x) =
      (blocks A δ h0 hmono).toBase (m + 1) x := rfl

include hC hC' in
lemma mulLvl_mulLvl (h : ∀ y, (C' y).comp (C y) = ContinuousLinearMap.id ℝ E) (m : ℕ)
    (x : (secSc A δ h0 hmono) m) : mulLvl A δ h0 hmono hC' m (mulLvl A δ h0 hmono hC m x) = x :=
  secSc_ext A δ h0 hmono (by
    rw [toBase_mulLvl, mulLvl_val, toBase_mulSecL]
    exact mulSec_mulSec A δ h0 hmono hC hC' h x.2)

/-- **Multiplication by `C` is an sc-isomorphism of `H^{3,δ₀}_c(S², u*TQ)`**, with inverse
multiplication by `C'`, for `C' C = C C' = 1`. -/
def mulSc (h : ∀ y, (C' y).comp (C y) = ContinuousLinearMap.id ℝ E)
    (h' : ∀ y, (C y).comp (C' y) = ContinuousLinearMap.id ℝ E) :
    ScIso (secSc A δ h0 hmono) (secSc A δ h0 hmono) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (mulLvl A δ h0 hmono hC m)
    (mulLvl A δ h0 hmono hC' m) (mulLvl_mulLvl A δ h0 hmono hC hC' h m)
    (mulLvl_mulLvl A δ h0 hmono hC' hC h' m)
  incl_comm m x := secSc_ext A δ h0 hmono (by
    change (blocks A δ h0 hmono).toBase m ((blocks A δ h0 hmono).incl m
      (mulLvl A δ h0 hmono hC (m + 1) x).1) =
        (blocks A δ h0 hmono).toBase m (mulLvl A δ h0 hmono hC m ((secSc A δ h0 hmono).incl m x)).1
    rw [blocks_toBase_incl, toBase_mulLvl, toBase_mulLvl]
    rfl)

lemma mulSc_zero_val (h : ∀ y, (C' y).comp (C y) = ContinuousLinearMap.id ℝ E)
    (h' : ∀ y, (C y).comp (C' y) = ContinuousLinearMap.id ℝ E) (x : (secSc A δ h0 hmono) 0) :
    (mulSc A δ h0 hmono hC hC' h h' 0 x).1 = mulSecL A δ h0 hmono hC 0 x.1 := rfl

variable {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (J.J q) Z)

include hZa in
/-- `K_Z` on level `m`, into level `m + 1` of the fibre. -/
def zerLvl (m : ℕ) : (secSc A δ h0 hmono) m →L[ℝ] (fibSc J A δ h0 hmono) (m + 1) :=
  ((zerOpL A δ h0 hmono hZ m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (zerOpL A δ h0 hmono hZ m x.1) ∈
        fibreSpace J A δ h0 hmono
      rw [toBase_zerOpL]
      exact zerOp_mem A δ h0 hmono hZ J hZa x.2

lemma toBase_zerLvl (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1) (zerLvl J A δ h0 hmono hZ hZa m x).1 =
      zerOpB A δ h0 hmono hZ ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_zerOpL A δ h0 hmono hZ m x.1

/-- **`K_Z` is an sc⁺-operator** `H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}`: it maps level `m` of the
sections to level `m + 1` of the fibre. -/
def zerSc : ScPlus (secSc A δ h0 hmono) (fibSc J A δ h0 hmono) where
  lvl m := zerLvl J A δ h0 hmono hZ hZa m
  incl_comm m x := fibSc_ext J A δ h0 hmono (m := m + 1) (by
    change (fibreBlocks A δ h0 hmono).toBase (m + 1) ((fibreBlocks A δ h0 hmono).incl (m + 1)
      (zerLvl J A δ h0 hmono hZ hZa (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase (m + 1)
          (zerLvl J A δ h0 hmono hZ hZa m ((secSc A δ h0 hmono).incl m x)).1
    rw [show (fibreBlocks A δ h0 hmono).toBase (m + 1) ((fibreBlocks A δ h0 hmono).incl (m + 1)
      (zerLvl J A δ h0 hmono hZ hZa (m + 1) x).1) = (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
        (zerLvl J A δ h0 hmono hZ hZa (m + 1) x).1 from rfl, toBase_zerLvl, toBase_zerLvl]
    rfl)

lemma zerSc_zero_val (x : (secSc A δ h0 hmono) 0) :
    ((zerSc J A δ h0 hmono hZ hZa).toScOperator 0 x).1 = zerOpB A δ h0 hmono hZ x.1 := rfl

end Sc

/-! ## 4. The operator `D = D₀ ∘ M_C + K_Z` is sc-Fredholm of index `dim E` -/

section Fredholm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {C C' : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C) (hC' : IsSmoothMat C')
  (h : ∀ y, (C' y).comp (C y) = ContinuousLinearMap.id ℝ E)
  (h' : ∀ y, (C y).comp (C' y) = ContinuousLinearMap.id ℝ E)
  {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (J.J q) Z)

/-- **The Cauchy–Riemann operator with variable coefficients** `D = D₀ ∘ M_C + K_Z` as an
sc-operator `H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}` on `sphere3`, `u ≡ q`.  On the sections it is
`ξ ↦ ∂̄_{J₀}(Cξ) + Zξ` (`isFormRep_varCR`), that is `C ∂̄_J ξ + Aξ` for `J = C⁻¹ J₀ C` and
`Z = A - Z_C` (`isFormRep_varCR_dbar`). -/
def varCR : ScOperator (secSc A δ h0 hmono) (fibSc J A δ h0 hmono) :=
  (crSc J G δ h0 hmono).comp (mulSc A δ h0 hmono hC hC' h h').toScOperator +
    (zerSc J A δ h0 hmono hZ hZa).toScOperator

/-- **`D` is sc-Fredholm of index `dim E`** (Memoir Proposition 4.23 (1), p. 118, for these
operators; `0 < δ₀`), and every level map `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of index
`dim E`. -/
theorem varCR_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (varCR J G δ h0 hmono hC hC' h h' hZ hZa) ∧
      scIndex (varCR J G δ h0 hmono hC hC' h h' hZ hZa) = Module.finrank ℝ E ∧
      ∀ m, (varCR J G δ h0 hmono hC hC' h h' hZ hZa m).IsFredholm ∧
        fredholmIndex (varCR J G δ h0 hmono hC hC' h h' hZ hZa m) = Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := isScFredholm_comp_scIso (crSc_isScFredholm_uncond J G δ h0 hmono hδ)
    (mulSc A δ h0 hmono hC hC' h h')
  have h3 := proposition_1_1_11_preprint h1 (zerSc J A δ h0 hmono hZ hZa)
  have h4 := proposition_1_1_11_index h1 (zerSc J A δ h0 hmono hZ hZa)
  have h5 := proposition_1_1_11_index_lvl h1 (zerSc J A δ h0 hmono hZ hZa)
  have hind : scIndex (varCR J G δ h0 hmono hC hC' h h' hZ hZa) = Module.finrank ℝ E := by
    rw [varCR, h4, h2, scIndex_crSc J G δ h0 hmono hδ]
  exact ⟨h3, hind, fun m => ⟨(h5 m).1, (h5 m).2.trans (h2.trans (scIndex_crSc J G δ h0 hmono hδ))⟩⟩

/-- **Regularity from one level to the next** (Memoir Proposition 4.23 (3), p. 118, for these
operators): a section of class `(3+m, δ_m)` whose image is of class `(2+m', δ_{m'})` is of class
`(3+m', δ_{m'})`, for all `m'`. -/
theorem varCR_isRegularizing (hδ : 0 < δ 0) :
    (varCR J G δ h0 hmono hC hC' h h' hZ hZa).IsRegularizing :=
  (isScFredholm_iff.1 (varCR_isScFredholm J G δ h0 hmono hC hC' h h' hZ hZa hδ).1).2

lemma varCR_zero_val (x : (secSc A δ h0 hmono) 0) :
    (varCR J G δ h0 hmono hC hC' h h' hZ hZa 0 x).1 =
      linOp sphere3_chartsOnto G δ h0 hmono (J.J q) (mulSecL A δ h0 hmono hC 0 x.1) +
        zerOpB A δ h0 hmono hZ x.1 := by
  change (crSc J G δ h0 hmono 0 _).1 + _ = _
  rw [crSc_zero, crBase_apply]
  rfl

/-- **`D` represents `ξ ↦ ½ (d(Cξ) + J₀ d(Cξ) j) + Zξ`** on the continuous sections with
representatives in the section space. -/
theorem isFormRep_varCR {η : Section E sphere3} (hc : IsContSection (fun _ => q) η)
    (x : (secSc A δ h0 hmono) 0) (hr : IsRep η x.1) :
    IsFormRep (projF (J.J q) (dForm (X := sphere3) fun y => C y (η y)) + zerForm Z η)
      (varCR J G δ h0 hmono hC hC' h h' hZ hZa 0 x).1 := by
  rw [varCR_zero_val]
  exact (isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G (isContSection_mul hC hc)
    (isRep_mulSec A δ h0 hmono hC hr) (J.J q)).add (isFormRep_zerOp A δ h0 hmono hZ hr)

end Fredholm

/-! ## 5. A variable complex structure in the derivative part -/

section Dbar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {C C' : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C) (hC' : IsSmoothMat C')
  (h : ∀ y, (C' y).comp (C y) = ContinuousLinearMap.id ℝ E)
  (h' : ∀ y, (C y).comp (C' y) = ContinuousLinearMap.id ℝ E)
  {Az : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (hA : IsDiscSmooth Az) (hAa : IsAntiZ (J.J q) Az)

include hC hA in
lemma isDiscSmooth_sub_zConj : IsDiscSmooth (Az + -zConj (J.J q) C) :=
  isDiscSmooth_add hA (isDiscSmooth_neg (isDiscSmooth_zConj (J.J q) hC))

include hC hA hAa in
lemma isAntiZ_sub_zConj : IsAntiZ (J.J q) (Az + -zConj (J.J q) C) :=
  isAntiZ_add hAa (isAntiZ_neg (isAntiZ_zConj (J.J q) hC (acs_sq J q)))

/-- **The operator `ξ ↦ C ∂̄_J ξ + Aξ`**, `J = C⁻¹ J₀ C`, as the sc-operator
`D₀ ∘ M_C + K_{A - Z_C}`. -/
def dbarCR : ScOperator (secSc A δ h0 hmono) (fibSc J A δ h0 hmono) :=
  varCR J G δ h0 hmono hC hC' h h' (Z := Az + -zConj (J.J q) C) (isDiscSmooth_sub_zConj J hC hA)
    (isAntiZ_sub_zConj J hC hA hAa)

/-- **`D` represents `ξ ↦ C ∂̄_J ξ + Aξ`** on the smooth sections, for a complex structure
`J(y)` with `J₀ C(y) = C(y) J(y)`. -/
theorem isFormRep_varCR_dbar {Jv : sphere3.S → E →L[ℝ] E}
    (hJ : ∀ y, (J.J q).comp (C y) = (C y).comp (Jv y)) {ξ : sphere3.S → E}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) :
    IsFormRep (fun y => (C y).comp (dbarVar Jv ξ y) + Az y (ξ y))
      (dbarCR J G δ h0 hmono hC hC' h h' hA hAa 0
        ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩).1 := by
  have hc : IsContSection (X := sphere3) (fun _ => q) ξ := fun x => by
    simp only [tangentCoordChange_self (mem_extChartAt_source q)]
    exact hξ.continuous.continuousAt
  have h1 := isFormRep_varCR J G δ h0 hmono hC hC' h h' (isDiscSmooth_sub_zConj J hC hA)
    (isAntiZ_sub_zConj J hC hA hAa) hc
    ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩
    (isRep_smoothBlocks A δ h0 hmono hξ)
  have he : (projF (J.J q) (dForm (X := sphere3) fun y => C y (ξ y)) +
      zerForm (Az + -zConj (J.J q) C) ξ) =
      fun y => (C y).comp (dbarVar Jv ξ y) + Az y (ξ y) := by
    funext y
    rw [Pi.add_apply, projF_dForm_mul hC hξ hJ y]
    ext v
    simp only [zerForm, add_apply, Pi.add_apply, Pi.neg_apply, neg_apply]
    abel
  rw [← he]
  exact h1

/-- **`ξ ↦ C ∂̄_J ξ + Aξ` is sc-Fredholm of index `dim E`**, every level map is Fredholm of index
`dim E`, and it is regularizing (`0 < δ₀`). -/
theorem dbarCR_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (dbarCR J G δ h0 hmono hC hC' h h' hA hAa) ∧
      scIndex (dbarCR J G δ h0 hmono hC hC' h h' hA hAa) = Module.finrank ℝ E ∧
      (∀ m, (dbarCR J G δ h0 hmono hC hC' h h' hA hAa m).IsFredholm ∧
        fredholmIndex (dbarCR J G δ h0 hmono hC hC' h h' hA hAa m) = Module.finrank ℝ E) ∧
      (dbarCR J G δ h0 hmono hC hC' h h' hA hAa).IsRegularizing :=
  ⟨(varCR_isScFredholm J G δ h0 hmono hC hC' h h' _ _ hδ).1,
    (varCR_isScFredholm J G δ h0 hmono hC hC' h h' _ _ hδ).2.1,
    (varCR_isScFredholm J G δ h0 hmono hC hC' h h' _ _ hδ).2.2,
    varCR_isRegularizing J G δ h0 hmono hC hC' h h' _ _ hδ⟩

end Dbar

/-! ## 6. Witness: `ℝ⁴` with the non-integrable `jR4` along a nonconstant map -/

section Witness

/-- The first coordinate `g(y) = y₀` of `y ∈ S² ⊂ ℝ³`, a smooth nonconstant function. -/
def vcG (y : sphere3.S) : ℝ := (show S2 from y).1 0

theorem contMDiff_vcG : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ vcG :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contMDiff.comp
    (contMDiff_coe_sphere (m := ∞) (n := 2))

/-- The map `w = g e₂ : S² → ℝ⁴`. -/
def vcW (y : sphere3.S) : Euc4 := EuclideanSpace.single 2 (vcG y)

/-- `N(v) = (0, 0, v₁, v₀)`, with `N ∘ N = 0`. -/
def vcN : Euc4 →L[ℝ] Euc4 := mk4 0 0 (pr4 1) (pr4 0)

/-- `C(y) = Φ(w(y))⁻¹ = 1 - g(y) N`. -/
def vcC (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 - vcG y • vcN

/-- `C(y)⁻¹ = 1 + g(y) N`. -/
def vcC' (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ContinuousLinearMap.id ℝ Euc4 + vcG y • vcN

/-- The complex structure `J(y) = jR4(w(y))` along `w`. -/
def vcJ (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := jR4.J (vcW y)

theorem vcJ_eq (y : sphere3.S) : vcJ y = jmat (vcG y) := by
  simp [vcJ, jR4, jR4fun, vcW]

theorem isSmoothMat_vcC : IsSmoothMat vcC :=
  contMDiff_const.sub (contMDiff_vcG.smul contMDiff_const)

theorem isSmoothMat_vcC' : IsSmoothMat vcC' :=
  contMDiff_const.add (contMDiff_vcG.smul contMDiff_const)

theorem vcN_apply (v : Euc4) (i : Fin 4) : vcN v i = ![0, 0, v 1, v 0] i := by
  rw [vcN, mk4_apply]; fin_cases i <;> simp

theorem vcC'_vcC (y : sphere3.S) : (vcC' y).comp (vcC y) = ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp only [vcC', vcC, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    vcN_apply, map_sub, map_smul]
  fin_cases i <;> simp

theorem vcC_vcC' (y : sphere3.S) : (vcC y).comp (vcC' y) = ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp only [vcC', vcC, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    vcN_apply, map_add, map_smul]
  fin_cases i <;> simp

/-- **`J₀ C(y) = C(y) J(y)`**, `J₀ = jR4(0)`: `C` conjugates `J` to the constant structure. -/
theorem vcC_conj (y : sphere3.S) : (jR4.J 0).comp (vcC y) = (vcC y).comp (vcJ y) := by
  have h0 : jR4.J 0 = jmat 0 := by simp [jR4, jR4fun]
  rw [h0, vcJ_eq]
  ext v i
  simp only [vcC, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vcN_apply,
    jmat_apply]
  fin_cases i <;> simp <;> ring

theorem vcJ_apply_single (y : sphere3.S) : vcJ y (EuclideanSpace.single 1 1) 0 = vcG y := by
  rw [vcJ_eq, jmat_apply]; simp

/-- **`J(y)` is not constant**: `J(e₀) ≠ J(e₁)`. -/
theorem vcJ_nonconst : ∃ y₁ y₂ : sphere3.S, vcJ y₁ ≠ vcJ y₂ := by
  refine ⟨show sphere3.S from pt 0, show sphere3.S from pt 1, fun he => ?_⟩
  have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (EuclideanSpace.single 1 1) 0) he
  have h := (vcJ_apply_single _).symm.trans (h.trans (vcJ_apply_single _))
  change (pt 0 : E3) 0 = (pt 1 : E3) 0 at h
  simp [pt] at h

theorem isDiscSmooth_zero_E4 : IsDiscSmooth (0 : sphere3.S → Euc4 →L[ℝ] E2 →L[ℝ] Euc4) :=
  fun _ _ _ _ _ => by simpa using contDiff_const

theorem isAntiZ_zero_E4 : IsAntiZ (jR4.J 0) (0 : sphere3.S → Euc4 →L[ℝ] E2 →L[ℝ] Euc4) :=
  fun _ _ _ => by simp

/-- **Witness for `dbarCR_isScFredholm`** (Memoir Proposition 4.23 (1), (3), p. 118) with a
variable complex structure: `Q = ℝ⁴` with the non-integrable `jR4`, `u ≡ 0`,
`J(y) = jR4(w(y))` along the nonconstant map `w = g e₂`, `C = Φ(w)⁻¹`, `A = 0`, weights
`δ_n = n + 1`.  An atlas and gluing data exist; `J₀ C = C J`, `J` is not constant, and the operator
`ξ ↦ C ∂̄_J ξ` is sc-Fredholm of index `4`, every level map is Fredholm of index `4`, and it is
regularizing. -/
theorem varCR_jR4 :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      (∀ y, (jR4.J 0).comp (vcC y) = (vcC y).comp (vcJ y)) ∧
      (∃ y₁ y₂ : sphere3.S, vcJ y₁ ≠ vcJ y₂) ∧
      IsScFredholm (dbarCR jR4 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) isSmoothMat_vcC isSmoothMat_vcC' vcC'_vcC vcC_vcC'
        isDiscSmooth_zero_E4 isAntiZ_zero_E4) ∧
      scIndex (dbarCR jR4 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) isSmoothMat_vcC isSmoothMat_vcC' vcC'_vcC vcC_vcC'
        isDiscSmooth_zero_E4 isAntiZ_zero_E4) = 4 ∧
      (dbarCR jR4 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) isSmoothMat_vcC isSmoothMat_vcC' vcC'_vcC vcC_vcC'
        isDiscSmooth_zero_E4 isAntiZ_zero_E4).IsRegularizing := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hF := dbarCR_isScFredholm jR4 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
    (fun a b h => by simpa using h) isSmoothMat_vcC isSmoothMat_vcC' vcC'_vcC vcC_vcC'
    isDiscSmooth_zero_E4 isAntiZ_zero_E4 (by norm_num)
  refine ⟨A, G, vcC_conj, vcJ_nonconst, hF.1, ?_, hF.2.2.2⟩
  rw [hF.2.1]
  simp

end Witness

end GWMemoir
