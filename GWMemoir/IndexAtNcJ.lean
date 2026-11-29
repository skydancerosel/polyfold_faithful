import GWMemoir.IndexAtLocal
import GWMemoir.IndexLinkLocal
import GWMemoir.NcJWitness

/-!
# The index of Definition 6.2.1 for `f_u` on `H^{3,δ₀}_c(S², u*TQ)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101) and
Propositions 4.7 (p. 102), 4.23 (p. 118); HWZ, *Polyfold and Fredholm Theory* (Springer 2021),
Definition 6.2.1 (p. 201).

For the class `NcJData` (`Q = E` a finite-dimensional real inner-product space of dimension `2n`,
`J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹`, `GWMemoir.NcJBase`) and a smooth centre `u : S² → Q` on the
three-pointed sphere, take the local strong bundle `O ◁ F → O` with `O = H^{3,δ₀}_c(S², u*TQ)`
(the whole section space, one chart) and the section `η ↦ (η, f_u(η))`, where
`f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)` (`NcJData.uF`, `NcJData.uF_rep`).

* **`indexAt_uF_isScFredholmSection2021`**: the section is sc-Fredholm (Definition 3.1.16).
* **`indexAt_uF_isIndexAt`**: at every smooth point of `O` the section has index
  `memoirIndex n 0 0 3 = 2n(1 − g) + 2c₁ + 6g − 6 + 2k` with `g = 0`, `c₁(u*TQ) = 0`, `k = 3`,
  in the sense of `StrongBundle.IsIndexAt` (Definition 6.2.1): this is the predicate of
  `GWMemoir.Index_4_6`, on this model.
* **`indexAt_ncJ_witness`**: for `Q = ℝ²` with a nonconstant `J` (`ncJ_hyp`) and a nonconstant
  centre `u` along which `J` varies (`ncJ_witU`), `δ_n = n + 1`, the hypotheses are met and the
  index is `2 = memoirIndex 1 0 0 3` at every smooth point.

The model is the local strong bundle over the section space at one centre `u`; its
identification with the charts of the Gromov–Witten polyfold of `GWMemoir.Index_4_6` is a
separate step and is not part of this file.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)
  {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The section `η ↦ (η, f_u(η))` of `O ◁ F → O` is sc-Fredholm** (Definition 3.1.16 of the
book), `O = H^{3,δ₀}_c(S², u*TQ)`, `0 < δ₀`. -/
theorem indexAt_uF_isScFredholmSection2021 (hδ : 0 < δ 0) :
    (iaBundle (secSc A δ h0 hmono) (D.fibScU hus A δ h0 hmono)).IsScFredholmSection2021
      (LocalBundle.sec (D.uF G δ h0 hmono hus)) :=
  indexAt_isScFredholmSection2021 (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus) (D.prop_4_7_uF G δ h0 hmono hus)
    (D.prop_4_23_uF G δ h0 hmono hus hδ)

/-- **Theorem 4.6 of the memoir, the index, in the local model at `u`** (`g = 0`, `k = 3`,
`c₁(u*TQ) = 0`, `dim Q = 2n`, `0 < δ₀`): at every smooth point of `O = H^{3,δ₀}_c(S², u*TQ)` the
section `η ↦ (η, f_u(η))` has index `2n(1 − g) + 2c₁ + 6g − 6 + 2k = 2n` in the sense of
Definition 6.2.1 (`StrongBundle.IsIndexAt`), the predicate of `GWMemoir.Index_4_6`. -/
theorem indexAt_uF_isIndexAt (hδ : 0 < δ 0) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    ∀ x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := secSc A δ h0 hmono) isOpen_univ)
      lmPt).smoothSet,
      (iaBundle (secSc A δ h0 hmono) (D.fibScU hus A δ h0 hmono)).IsIndexAt
        (LocalBundle.sec (D.uF G δ h0 hmono hus)) x (memoirIndex n 0 0 3) := by
  refine indexAt_isIndexAt (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus) (D.prop_4_7_uF G δ h0 hmono hus)
    (D.prop_4_23_uF G δ h0 hmono hus hδ) (fun x hx hs => ?_)
  have h := (D.derivOpAt_uF_isScFredholm G δ h0 hmono hus hδ hx hs).2.1
  refine h.trans ?_
  rw [hn, memoirIndex_sphere3]
  push_cast
  ring

end NcJData

/-- **A witness**: for `Q = ℝ²` (`n = 1`) with the nonconstant `J` of `ncJ_hyp`, the nonconstant
centre `ncJ_witU` along which `J` varies, and `δ_n = n + 1`, an atlas and gluing data exist, the
section `η ↦ (η, f_u(η))` is sc-Fredholm, and it has index `2 = memoirIndex 1 0 0 3` at every
smooth point (Definition 6.2.1). -/
theorem indexAt_ncJ_witness :
    ∃ (A : SectionAtlas (E := NcJR2) sphere3 (fun _ => (0 : NcJR2))) (G : GlueData A),
      ncJ_hyp.acs.J (ncJ_witU (show sphere3.S from pt 0)) ≠
        ncJ_hyp.acs.J (ncJ_witU (show sphere3.S from pt 1)) ∧
      (iaBundle (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
        (ncJ_hyp.fibScU contMDiff_ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
        ).IsScFredholmSection2021 (LocalBundle.sec
          (ncJ_hyp.uF G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)) ∧
      ∀ x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen
        (E := secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) isOpen_univ) lmPt).smoothSet,
        (iaBundle (secSc A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)
          (ncJ_hyp.fibScU contMDiff_ncJ_witU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono)).IsIndexAt
          (LocalBundle.sec
            (ncJ_hyp.uF G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncJ_witU)) x
          (memoirIndex 1 0 0 3) ∧ memoirIndex 1 0 0 3 = 2 := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := NcJR2) (0 : NcJR2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, G, ncJ_hyp_J_witU_ne,
    ncJ_hyp.indexAt_uF_isScFredholmSection2021 G _ _ _ contMDiff_ncJ_witU ncFull_δ_pos,
    fun x hx => ⟨ncJ_hyp.indexAt_uF_isIndexAt G _ _ _ contMDiff_ncJ_witU ncFull_δ_pos
      (n := 1) ncJ_finrank_R2 x hx, by rw [memoirIndex_sphere3]; norm_num⟩⟩

end GWMemoir
