import GWMemoir.IndexOkSphere

/-!
# Real Cauchy–Riemann operators on `O(k)`: zeroth-order terms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Proposition 4.23 (p. 118): a real Cauchy–Riemann operator on a bundle is `∂̄` plus a term of order
zero, and its index is that of `∂̄`.

For a holomorphic projection field `P` (`GWMemoir.IsHoloProj`) and a smooth anti-linear
zeroth-order term `Z` on `S² × E`, `(1 − P) K_Z` restricted to the sections of `ker P` is an
sc⁺-operator `iokPert` from the sections of `ker P` to the forms with values in `ker P`; the
operator

  `D_Q + (1 − P) K_Z = (1 − P)(∂̄ + Z)`  on sections of `ker P`

is a real Cauchy–Riemann operator on the quotient bundle.  A zeroth-order term `B` of the
quotient bundle is of this form for `Z = B (1 − P)` (a remark, not used below).

* `iokPert`: the sc⁺-operator `(1 − P) K_Z`;
* `iokPert_zero_val`: on level `0` it is `(1 − M_P) K_Z`;
* **`iokOp_pert_isScFredholm`**: `D_Q + (1 − P) K_Z` is sc-Fredholm with the index of `D_Q`
  (Proposition 1.1.11 of the book, 2021 p. 9);
* **`okOp_pert_index`**: on `O(k)`, every such operator has index `2 + 2k`;
* `okOp_pert_witness`: the hypotheses hold for the term `Z = −Z_P` of `GWMemoir.IndexOkProj`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section Pert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : sphere3.S → E →L[ℝ] E} (hP : IsHoloProj (J.J q) P)
  {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (J.J q) Z)

/-- The level map of `(1 − P) K_Z`, from level `m` of the sections to level `m + 1` of the
forms with values in `ker P`. -/
def iokPertLvl (m : ℕ) :
    (iokSec J A δ h0 hmono hP) m →L[ℝ] (iokFib J A δ h0 hmono hP).shift m :=
  ((ContinuousLinearMap.id ℝ _ - iokMulF J A δ h0 hmono hP (m + 1)).comp
    (((zerSc J A δ h0 hmono hZ hZa) m).comp
      ((secSc A δ h0 hmono).levelSub (iokSec0 J A δ h0 hmono hP) m).subtypeL)).codRestrict _
    fun x => by
      change (fibSc J A δ h0 hmono).toBase (m + 1) (zerSc J A δ h0 hmono hZ hZa m x.1 -
        iokMulF J A δ h0 hmono hP (m + 1) (zerSc J A δ h0 hmono hZ hZa m x.1)) ∈
          iokFib0 J A δ h0 hmono hP
      rw [map_sub, iok_toBase_mulF]
      exact iok_sub_mem_fib0 J A δ h0 hmono hP _

/-- **The zeroth-order term `(1 − P) K_Z` on the sections of `ker P`**, an sc⁺-operator. -/
def iokPert : ScPlus (iokSec J A δ h0 hmono hP) (iokFib J A δ h0 hmono hP) where
  lvl m := iokPertLvl J A δ h0 hmono hP hZ hZa m
  incl_comm m x := by
    apply Subtype.ext
    change (fibSc J A δ h0 hmono).incl (m + 1)
        (zerSc J A δ h0 hmono hZ hZa (m + 1) x.1 -
          iokMulF J A δ h0 hmono hP (m + 1 + 1) (zerSc J A δ h0 hmono hZ hZa (m + 1) x.1)) =
      zerSc J A δ h0 hmono hZ hZa m ((secSc A δ h0 hmono).incl m x.1) -
        iokMulF J A δ h0 hmono hP (m + 1)
          (zerSc J A δ h0 hmono hZ hZa m ((secSc A δ h0 hmono).incl m x.1))
    rw [map_sub, iok_incl_mulF,
      show (fibSc J A δ h0 hmono).incl (m + 1) (zerSc J A δ h0 hmono hZ hZa (m + 1) x.1) =
        zerSc J A δ h0 hmono hZ hZa m ((secSc A δ h0 hmono).incl m x.1) from
      (zerSc J A δ h0 hmono hZ hZa).incl_comm m x.1]

/-- On level `0`, `(1 − P) K_Z` is `(1 − M_P) K_Z`. -/
lemma iokPert_zero_val (x : (iokSec J A δ h0 hmono hP) 0) :
    ((iokPert J A δ h0 hmono hP hZ hZa).toScOperator 0 x).1 =
      (zerSc J A δ h0 hmono hZ hZa).toScOperator 0 x.1 -
        iokMulF J A δ h0 hmono hP 0 ((zerSc J A δ h0 hmono hZ hZa).toScOperator 0 x.1) := by
  change (fibSc J A δ h0 hmono).incl 0 (zerSc J A δ h0 hmono hZ hZa 0 x.1 -
      iokMulF J A δ h0 hmono hP (0 + 1) (zerSc J A δ h0 hmono hZ hZa 0 x.1)) =
    (fibSc J A δ h0 hmono).incl 0 (zerSc J A δ h0 hmono hZ hZa 0 x.1) -
      iokMulF J A δ h0 hmono hP 0
        ((fibSc J A δ h0 hmono).incl 0 (zerSc J A δ h0 hmono hZ hZa 0 x.1))
  rw [map_sub, iok_incl_mulF]

/-- **`D_Q + (1 − P) K_Z` is sc-Fredholm with the index of `D_Q`** (`0 < δ₀`, finite-dimensional
kernel of `D_Q`), and every level map is Fredholm of this index. -/
theorem iokOp_pert_isScFredholm (hδ : 0 < δ 0)
    [FiniteDimensional ℝ (LinearMap.ker (iokOp J A G δ h0 hmono hP 0).toLinearMap)] :
    IsScFredholm (iokOp J A G δ h0 hmono hP + (iokPert J A δ h0 hmono hP hZ hZa).toScOperator) ∧
      scIndex (iokOp J A G δ h0 hmono hP + (iokPert J A δ h0 hmono hP hZ hZa).toScOperator) =
        scIndex (iokOp J A G δ h0 hmono hP) ∧
      ∀ m, ((iokOp J A G δ h0 hmono hP +
          (iokPert J A δ h0 hmono hP hZ hZa).toScOperator) m).IsFredholm ∧
        fredholmIndex ((iokOp J A G δ h0 hmono hP +
          (iokPert J A δ h0 hmono hP hZ hZa).toScOperator) m) =
            scIndex (iokOp J A G δ h0 hmono hP) := by
  have hT := (iokOp_isScFredholm J A G δ h0 hmono hP hδ).1
  exact ⟨proposition_1_1_11_preprint hT _, proposition_1_1_11_index hT _,
    proposition_1_1_11_index_lvl hT _⟩

end Pert

section Line

variable (k : ℕ) (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- **Every real Cauchy–Riemann operator `(1 − P)(∂̄ + Z)` on `O(k)` has index `2 + 2k`**
(Memoir Theorem 4.6, p. 101, `n = 1`, `g = 0`, `c₁ = k`), `0 < δ₀`. -/
theorem okOp_pert_index (hδ : 0 < δ 0) :
    IsScFredholm (okOp k A G δ h0 hmono +
        (iokPert jC2 A δ h0 hmono (isHoloProj_projK k) hZ hZa).toScOperator) ∧
      scIndex (okOp k A G δ h0 hmono +
        (iokPert jC2 A δ h0 hmono (isHoloProj_projK k) hZ hZa).toScOperator) = 2 + 2 * k := by
  have : FiniteDimensional ℝ (LinearMap.ker (okOp k A G δ h0 hmono 0).toLinearMap) :=
    (kerOkEquiv k A G δ h0 hmono).finiteDimensional
  obtain ⟨h1, h2, -⟩ := iokOp_pert_isScFredholm jC2 A G δ h0 hmono (isHoloProj_projK k) hZ hZa hδ
  exact ⟨h1, h2.trans (okOp_index k A G δ h0 hmono hδ).2.1⟩

/-- **The hypotheses are satisfiable**, for the term `Z = −Z_P`, `P = projK k`. -/
theorem okOp_pert_witness (hδ : 0 < δ 0) :
    scIndex (okOp k A G δ h0 hmono +
        (iokPert jC2 A δ h0 hmono (isHoloProj_projK k)
          (iok_isDiscSmooth_Z jC2 (isHoloProj_projK k))
          (iok_isAntiZ_Z jC2 (isHoloProj_projK k))).toScOperator) = 2 + 2 * k :=
  (okOp_pert_index k A G δ h0 hmono _ _ hδ).2

end Line

end GWMemoir
