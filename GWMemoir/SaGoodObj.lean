import GWMemoir.SaGoodRep
import GWMemoir.AreaQGlued
import GWMemoir.SaSpliceCore

/-!
# The objects of the uniformizing family over `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4 and 3.9
and the space `H^{3,δ₀}_c(S, u*TQ)` (p. 66), at the constant map `u ≡ q` from two spheres
joined at a node, `Q = E`.

For `|a| < 1/2` and a section `η` the object `α_{(a,η)}` is the glued map `⊕_a exp_u(η)` on the
glued surface `S_a` (`S` itself for `a = 0`); `nodeSa_IsFam` says that a stable map represents
it.

* **`saGood_stableMap_sob`**: for `η` of class `(3, δ₀)` with matching values at the node,
  `0 < δ₀ ≤ 2π` and `|a| < 1/2`, there is a stable map of class `(3, δ₀)` representing
  `α_{(a,η)}`; its area vanishes on every component.  No condition linking `a` and `η` is used.
* **`saGood_stableMap`**: every point `v` of `H^{3,δ₀}_c` (`sectionSpace`), for the standard
  neck charts, is represented by a section `η` (`IsRep η v`) of class `(3, δ₀)`, and for every
  `|a| < 1/2` there is a stable map of class `(3, δ₀)` representing `α_{(a,η)}`.
* **`saGood_stableMap_core`**: the same for every point `(a, v)` of the core of the splicing
  `saSplicing` of Theorem 2.49 on `H^{3,δ₀}_c`.
* **`saGood_stableMap_uncond`** (witness): for every `q`, with the weights `δ_m = π - 1/(m+2)`
  and the standard cut-off, there are an atlas and an sc-smooth splicing of `H^{3,δ₀}_c` over
  `{|a| < a₁}`, `0 < a₁ ≤ 1/2`, such that every point of its core carries such a stable map.

The glued map of `nodeSa_IsFam` uses the standard disks `nodeU_stdDisks` (the neck coordinate
`s + 1`), while the necks of the atlas use the shifts `s₀ⱼ` of the atlas.  The objects here do
not depend on this; it enters the injectivity of `(a, v) ↦ α_{(a,η_v)}` (Proposition 3.12), which
is not formalized on the core of `saSplicing` (see the notes of this file's report).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Obj

variable (om : SymplecticForm E E) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ

/-- **The objects `α_{(a,η)}` for a section of class `(3, δ₀)`** (Memoir Definitions 1.4, 3.9,
at `u ≡ q`, target `(E, ω)`): for `η` of class `(3, δ₀)` with matching values at the node,
`0 < δ₀ ≤ 2π` and `|a| < 1/2`, there is a stable map of class `(3, δ₀)` representing
`α_{(a,η)}`; its area vanishes on every component. -/
theorem saGood_stableMap_sob (q : E) {η : twoSpheres.S → E} {d : ℝ} (hη : SobInvSec 3 d η)
    (hm : IsMatchingSection twoSpheres η) (hd : 0 < d) (hd' : d ≤ 2 * Real.pi) {a : ℂ}
    (ha : ‖a‖ < 1 / 2) :
    ∃ α : StableMap om 4 3 d, nodeSa_IsFam (Equiv.refl E) q β α a ha η ∧
      ∀ x, α.dom.area om α.u x = 0 := by
  have hm' : η nodeU_x = η nodeU_y := hm _ _ (Set.mem_singleton _)
  by_cases h0 : a = 0
  · refine ⟨areaQGlued0 3 om le_rfl q hη hd hd' hm', ?_,
      areaQ_glued0_area 3 om le_rfl q hη hd hd'⟩
    unfold nodeSa_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · refine ⟨areaHGluedSa 3 om hβ le_rfl a h0 ha q hη, ?_,
      (nodeSa_surf a h0 ha).area_eq_zero_of_C1 om (areaH_contMDiff_u hβ le_rfl h0 ha q hη)⟩
    unfold nodeSa_IsFam
    rw [dif_neg h0]
    exact ⟨rfl, fun z => nodeSec_u_Psi hβ h0 ha q η z⟩

variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The objects over `H^{3,δ₀}_c`**: for the standard neck charts, every point `v` of
`H^{3,δ₀}_c` is represented by a continuous section `η` with matching values at the node, of
class `(3, δ₀)`, and for `0 < δ₀ ≤ 2π` and every `|a| < 1/2` there is a stable map of class
`(3, δ₀)` representing `α_{(a,η)}`, of area zero on every component. -/
theorem saGood_stableMap (hA : IsStdNeck A) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) (hd : 0 < δ 0) (hd' : δ 0 ≤ 2 * Real.pi) :
    ∃ η : Section E twoSpheres, IsContSection (fun _ => q) η ∧ IsMatchingSection twoSpheres η ∧
      IsRep η v ∧ SobInvSec 3 (δ 0) η ∧
      ∀ a (ha : ‖a‖ < 1 / 2), ∃ α : StableMap om 4 3 (δ 0),
        nodeSa_IsFam (Equiv.refl E) q β α a ha η ∧ ∀ x, α.dom.area om α.u x = 0 := by
  obtain ⟨η, hc, hm, hr, hs⟩ := saGood_of_mem A δ h0 hmono hA hv
  exact ⟨η, hc, hm, hr, hs, fun a ha => saGood_stableMap_sob om hβ q hs hm hd hd' ha⟩

end Obj

section Core

variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E) {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The objects over the core of `saSplicing`** (Theorem 2.49 on `H^{3,δ₀}_c`, Definition
3.9): every point `(a, v)` of the splicing core has `|a| < 1/2`, and `v` is represented by a
section `η` of class `(3, δ₀)` with matching values at the node for which there is a stable map
of class `(3, δ₀)` representing `α_{(a,η)}`, of area zero on every component. -/
theorem saGood_stableMap_core
    (p : ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0)
    (hp : p ∈ (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core) :
    ∃ (ha : ‖p.1‖ < 1 / 2) (η : Section E twoSpheres), IsContSection (fun _ => q) η ∧
      IsMatchingSection twoSpheres η ∧ IsRep η p.2.1 ∧ SobInvSec 3 (δ 0) η ∧
      ∃ α : StableMap om 4 3 (δ 0), nodeSa_IsFam (Equiv.refl E) q β α p.1 ha η ∧
        ∀ x, α.dom.area om α.u x = 0 := by
  have ha : ‖p.1‖ < 1 / 2 := saA1_half hG hp.1
  have hv : p.2.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 p.2.2
  obtain ⟨η, hc, hm, hr, hs, hα⟩ :=
    saGood_stableMap om hβ hA hv hδ0 (hδ 0).le
  exact ⟨ha, η, hc, hm, hr, hs, hα p.1 ha⟩

end Core

section Witness

/-- **Witness for the objects over the core** (Theorem 2.49 on `H^{3,δ₀}_c`, Definitions 1.4,
3.9): for every symplectic form `ω` and almost complex structure `J` on `E` and every `q`, with
the weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas with the standard
neck charts, gluing data and an sc-smooth splicing `S` of `H^{3,δ₀}_c` over `{|a| < a₁}`,
`0 < a₁ ≤ 1/2`, whose core is an sc-smooth retract, such that every point `(a, v)` of the core
is represented by a section `η` of class `(3, δ₀)` and carries a stable map of class `(3, δ₀)`
representing `α_{(a,η)}`, of area zero on every component. -/
theorem saGood_stableMap_uncond (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
    (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (a₁ : ℝ), 0 < a₁ ∧ a₁ ≤ 1 / 2 ∧
      ∃ S : ScSplicing (ScBanach.const ℂ) (secScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) univ,
        S.V = {a | ‖a‖ < a₁} ∧
        IsScRetract ((ScBanach.const ℂ).prod (secScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) (univ ×ˢ univ)
          S.core ∧
        ∀ p ∈ S.core, ∃ (ha : ‖p.1‖ < 1 / 2) (η : Section E twoSpheres),
          IsRep η p.2.1 ∧ SobInvSec 3 (nodeWeights 0) η ∧
          ∃ α : StableMap om 4 3 (nodeWeights 0),
            nodeSa_IsFam (Equiv.refl E) q Neck.stdCutoff α p.1 ha η ∧
            ∀ x, α.dom.area om α.u x = 0 := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  let S := saSplicing J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
    nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff
  refine ⟨A, hsm, G, hA, hG, saA1 hG, saA1_pos hG, saA1_le_half hG, S, rfl,
    S.isScRetract_core, fun p hp => ?_⟩
  obtain ⟨ha, η, -, -, hr, hs, hα⟩ := saGood_stableMap_core om J hsm G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
    Neck.isCutoff_stdCutoff p hp
  exact ⟨ha, η, hr, hs, hα⟩

end Witness

end GWMemoir
