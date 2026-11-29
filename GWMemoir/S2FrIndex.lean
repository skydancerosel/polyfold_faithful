import GWMemoir.S2FrFibIso
import Polyfold.Chapter3.ScIsoConjugation

/-!
# Real Cauchy–Riemann operators on `TS²` at `u = id`: index `6`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1), (3)
(p. 118) and Theorem 4.6 (p. 101) at `u = id` on `sphere3`, for the standard complex structure
`J = jStd` of `S²`.  Through the sc-isomorphisms `GWMemoir.s2SecIso` (`η ↦ Ψ η`) and
`GWMemoir.s2FibIso` (`ξ ↦ Ψ ∘ ξ`), every real Cauchy–Riemann operator
`(1 − P₂)(∂̄ + Z)` on `O(2) = ker P₂` (`GWMemoir.okOp`, `GWMemoir.iokPert`) becomes an operator

  `D_Z ξ = Ψ⁻¹ ∘ (1 − P₂)(∂̄(Ψ ξ) + Z Ψ ξ)`

from the section space at `u = id`, `H^{3,δ₀}_c(S², TS²)`, to the fibre of `W` over `u = id`,
both with the sc-structures used for `GWMemoir.s2F`.

* `s2GlueC G`: the glue data of `A` for the atlas `s2AtlasC A` (same discs);
* `s2CR hZ hZa`: the operator `D_Z` (for `Z` smooth in the disc charts and anti-linear);
* **`s2CR_index`**: `D_Z` is sc-Fredholm of index `6 = 2 + 2 c₁(TS²)`, `0 < δ₀`;
* **`s2CR_rep`**: `D_Z` maps the representatives of `η` to those of `Ψ⁻¹ ∘ D(Ψ η)` whenever the
  operator on `O(2)` maps the representatives of `Ψ η` to those of `D(Ψ η)`;
* **`s2CR_witness`**: an atlas, glue data and `Z` exist, so the statement is not vacuous.

The identification of the linearization `D s2F(0)` with one of the `D_Z` is not made here: it
needs the derivative at `0` of the block map `GWMemoir.s2BlkL` and the first-order coefficients of
`f_u` at `η = 0` in the disc charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- The glue data of `A`, for the atlas `s2AtlasC A` with the same discs. -/
def s2GlueC : GlueData (s2AtlasC A) := ⟨G.ρ, G.hρ, G.D, G.hDK, G.hDψ⟩

/-- **The real Cauchy–Riemann operator `D_Z ξ = Ψ⁻¹ (1 − P₂)(∂̄(Ψ ξ) + Z Ψ ξ)`** from the
section space at `u = id` to the fibre over `u = id` (for `jStd`). -/
def s2CR : ScOperator (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  ((s2FibIso hA δ h0 hmono).symm.toScOperator.comp
    (okOp 2 (s2AtlasC A) (s2GlueC G) δ h0 hmono +
      (iokPert jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) hZ hZa).toScOperator)).comp
    (s2SecIso hA δ h0 hmono).toScOperator

/-- **`D_Z` is sc-Fredholm of index `6`** (`0 < δ₀`): Theorem 4.6 for `TS² ≅ O(2)`,
`c₁ = 2`, `n = 1`, `g = 0`. -/
theorem s2CR_index (hδ : 0 < δ 0) :
    IsScFredholm (s2CR hA G δ h0 hmono hZ hZa) ∧ scIndex (s2CR hA G δ h0 hmono hZ hZa) = 6 := by
  obtain ⟨h1, h2⟩ := okOp_pert_index 2 (s2AtlasC A) (s2GlueC G) δ h0 hmono hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_of_conj (s2SecIso hA δ h0 hmono).symm
    (s2FibIso hA δ h0 hmono).symm (L' := s2CR hA G δ h0 hmono hZ hZa) (fun v => rfl) h1
  exact ⟨h3, h4.trans (by rw [h2]; norm_num)⟩

/-- **`D_Z` on representatives**: `s2SecIso` maps the representatives of `η` to those of
`Ψ η`, and whenever the operator on `O(2)` maps these to the representatives of a form `ζ`, `D_Z`
maps the representatives of `η` to those of `Ψ⁻¹ ∘ ζ`. -/
theorem s2CR_rep {η : Section E2 sphere3} {v : (s2SecSc hA δ h0 hmono) 0}
    (hr : IsRep η v.1) :
    IsRep (A := s2AtlasC A) (fun y => s2Psi y (η y)) (s2SecIso hA δ h0 hmono 0 v).1.1 ∧
      ∀ ζ : Form C2 sphere3, IsFormRep ζ ((okOp 2 (s2AtlasC A) (s2GlueC G) δ h0 hmono +
        (iokPert jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) hZ hZa).toScOperator) 0
          (s2SecIso hA δ h0 hmono 0 v)).1.1 →
      IsFormRep (fun y => (s2PsiInv y).comp (ζ y)) (s2CR hA G δ h0 hmono hZ hZa 0 v).1 :=
  ⟨s2SecIso_isRep hA δ h0 hmono hr, fun _ hD => s2L_isFormRep A δ h0 hmono hD⟩

/-- **The hypotheses are satisfiable**: there are an atlas at `u = id` with discs in the charts,
glue data and a zeroth-order term `Z` (`Z = −Z_P`), and with `δ_n = n + 1` the operator `D_Z` is
sc-Fredholm of index `6`. -/
theorem s2CR_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A),
      IsScFredholm (s2CR hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) (iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2))
        (iok_isAntiZ_Z jC2 (isHoloProj_projK 2))) ∧
      scIndex (s2CR hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) (iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2))
        (iok_isAntiZ_Z jC2 (isHoloProj_projK 2))) = 6 := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, G, s2CR_index hA G _ _ _ _ _ (by norm_num)⟩

end GWMemoir
