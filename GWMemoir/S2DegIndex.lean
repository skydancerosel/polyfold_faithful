import GWMemoir.S2DegFib
import Polyfold.Chapter3.ScIsoConjugation

/-!
# Real Cauchy–Riemann operators on `u*TS²` at a smooth centre: index `2 + 2k`; at `u_d`, `2 + 4d`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1), (3)
(p. 118) and Theorem 4.6 (p. 101) on `sphere3`, `Q = S²`, `J = jStd`, at a smooth centre `u`
with `P_k = P₂ ∘ u`, in particular at `u_d(z) = z^d` with `k = 2d`.  Through the
sc-isomorphisms `GWMemoir.S2Deg.degSecIso` (`η ↦ Ψ_u η`) and `GWMemoir.S2Deg.degFibIso`
(`ξ ↦ Ψ_u ∘ ξ`), every real Cauchy–Riemann operator `(1 − P_k)(∂̄ + Z)` on `O(k) = ker P_k`
(`GWMemoir.okOp`, `GWMemoir.iokPert`) becomes an operator

  `D_Z ξ = Ψ_u⁻¹ ∘ (1 − P_k)(∂̄(Ψ_u ξ) + Z Ψ_u ξ)`

from the section space at `u`, `H^{3,δ₀}_c(S², u*TS²)`, to the fibre of `W` over `u`.

* `degGlueC G`: the glue data of `A` for the atlas `cAtlas A` (same discs);
* `degCR hu hA G … hk hZ hZa`: the operator `D_Z`;
* **`degCR_index`**: `D_Z` is sc-Fredholm of index `2 + 2k` (`0 < δ₀`);
* **`powCR_index`**: at `u_d`, index `2 + 4d = 2 + 2 c₁(u_d*TS²)` (`c₁ = 2d`);
* **`degCR_rep`**: `D_Z` on representatives;
* **`powCR_witness`**: for every `d ≥ 1` an atlas of `u_d`, glue data and `Z` exist, so the
  statement is not vacuous.

The identification of the linearization of `f_{u_d}` at `0` with one of the `D_Z` is not made
here (see the report): it needs the block map and its derivative at a general centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2Deg

section CR

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- The glue data of `A`, for the atlas `cAtlas A` with the same discs. -/
def degGlueC : GlueData (cAtlas A) := ⟨G.ρ, G.hρ, G.D, G.hDK, G.hDψ⟩

/-- **The real Cauchy–Riemann operator `D_Z ξ = Ψ_u⁻¹ (1 − P_k)(∂̄(Ψ_u ξ) + Z Ψ_u ξ)`** from
the section space at `u` to the fibre over `u` (for `jStd`). -/
def degCR : ScOperator (degSecSc hu hA δ h0 hmono) (degFibSc hu hA δ h0 hmono) :=
  ((degFibIso hu hA δ h0 hmono hk).symm.toScOperator.comp
    (okOp k (cAtlas A) (degGlueC G) δ h0 hmono +
      (iokPert jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k) hZ hZa).toScOperator)).comp
    (degSecIso hu hA δ h0 hmono hk).toScOperator

/-- **`D_Z` is sc-Fredholm of index `2 + 2k`** (`0 < δ₀`). -/
theorem degCR_index (hδ : 0 < δ 0) :
    IsScFredholm (degCR hu hA G δ h0 hmono hk hZ hZa) ∧
      scIndex (degCR hu hA G δ h0 hmono hk hZ hZa) = 2 + 2 * k := by
  obtain ⟨h1, h2⟩ := okOp_pert_index k (cAtlas A) (degGlueC G) δ h0 hmono hZ hZa hδ
  obtain ⟨h3, h4⟩ := isScFredholm_of_conj (degSecIso hu hA δ h0 hmono hk).symm
    (degFibIso hu hA δ h0 hmono hk).symm (L' := degCR hu hA G δ h0 hmono hk hZ hZa)
    (fun v => rfl) h1
  exact ⟨h3, h4.trans h2⟩

/-- **`D_Z` on representatives**: `degSecIso` maps the representatives of `η` to those of
`Ψ_u η`, and whenever the operator on `O(k)` maps these to the representatives of a form `ζ`,
`D_Z` maps the representatives of `η` to those of `Ψ_u⁻¹ ∘ ζ`. -/
theorem degCR_rep {η : Section E2 sphere3} {v : (degSecSc hu hA δ h0 hmono) 0}
    (hr : IsRep η v.1) :
    IsRep (A := cAtlas A) (fun y => s2Psi (u y) (η y))
        (degSecIso hu hA δ h0 hmono hk 0 v).1.1 ∧
      ∀ ζ : Form C2 sphere3, IsFormRep ζ ((okOp k (cAtlas A) (degGlueC G) δ h0 hmono +
        (iokPert jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k) hZ hZa).toScOperator) 0
          (degSecIso hu hA δ h0 hmono hk 0 v)).1.1 →
      IsFormRep (fun y => (s2PsiInv (u y)).comp (ζ y))
        (degCR hu hA G δ h0 hmono hk hZ hZa 0 v).1 :=
  ⟨degSecIso_isRep hu hA δ h0 hmono hk hr, fun _ hD => degL_isFormRep hu A hA δ h0 hmono hD⟩

end CR

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (powS d)}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- **`D_Z` at the degree-`d` centre `u_d(z) = z^d`**, on `O(2d) = u_d*TS²`. -/
abbrev powCR : ScOperator (degSecSc (contMDiff_powS d hd) hA δ h0 hmono)
    (degFibSc (contMDiff_powS d hd) hA δ h0 hmono) :=
  degCR (contMDiff_powS d hd) hA G δ h0 hmono (projK_powS d hd) hZ hZa

/-- **`D_Z` at `u_d` is sc-Fredholm of index `2 + 4d`** (`0 < δ₀`): Theorem 4.6 for
`u_d*TS² ≅ O(2d)`, `c₁ = 2d`, `n = 1`, `g = 0`. -/
theorem powCR_index (hδ : 0 < δ 0) :
    IsScFredholm (powCR hd hA G δ h0 hmono hZ hZa) ∧
      scIndex (powCR hd hA G δ h0 hmono hZ hZa) = 2 + 4 * d := by
  obtain ⟨h1, h2⟩ := degCR_index (contMDiff_powS d hd) hA G δ h0 hmono (projK_powS d hd)
    hZ hZa hδ
  refine ⟨h1, h2.trans ?_⟩
  push_cast
  ring

/-- **The hypotheses are satisfiable**: for every `d ≥ 1` there are an atlas of `u_d` with discs
in the charts, glue data and a zeroth-order term `Z` (`Z = −Z_P`), and with `δ_n = n + 1` the
operator `D_Z` at `u_d` is sc-Fredholm of index `2 + 4d`. -/
theorem powCR_witness (d : ℕ) (hd : d ≠ 0) :
    ∃ (A : SectionAtlas (E := E2) sphere3 (powS d)) (hA : DiscsInCharts A) (G : GlueData A),
      IsScFredholm (powCR hd hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) (iok_isDiscSmooth_Z jC2 (isHoloProj_projK (2 * d)))
        (iok_isAntiZ_Z jC2 (isHoloProj_projK (2 * d)))) ∧
      scIndex (powCR hd hA G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
        (fun a b h => by simpa using h) (iok_isDiscSmooth_Z jC2 (isHoloProj_projK (2 * d)))
        (iok_isAntiZ_Z jC2 (isHoloProj_projK (2 * d)))) = 2 + 4 * d := by
  obtain ⟨A, hA⟩ := exists_powAtlas hd
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, hA, G, powCR_index hd hA G _ _ _ _ _ (by norm_num)⟩

end Pow

end S2Deg

end GWMemoir
