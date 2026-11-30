import GWMemoir.AreaQDecay

/-!
# The glued maps over `a = 0` for sections of class `H^{k,δ₀}`

The statements of `GWMemoir.AreaPGlued` with the class `(3, δ₀)` at the nodal points taken
from `SobInvSec` itself, that is, from the library's `IsClassNear` in any holomorphic chart at
the nodal points; the separate condition `AreaPClassStd` (the standard charts `σ₋₁`) is not
needed.

* **`areaQ_adm_glued0`**: for `η` of class `H^{k,δ}`, `k ≥ 3`, `0 < δ ≤ 2π`, the glued map
  `q + η` over `a = 0` is of the class `AreaPAdm` of Stokes with punctures.
* **`areaQ_glued0_area`**: its area vanishes on every component, for every symplectic form.
* **`areaQGlued0`**: the glued map over `a = 0` as a `StableMap`.
* **`areaQ_glued_stableMap_node_sob`**: for every `(a, η)` in the splicing core with `η` of class
  `H^{k,δ₀}`, there is a stable map of class `(k, δ₀)` representing `α_{(a,η)}`; its area
  vanishes on every component.

Since `AreaPClassStd` gives `IsClassNear` at the nodal points (`AreaPClassStd.isClassNear`), the
statements here contain those of `GWMemoir.AreaPGlued`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {δ : ℝ} {η : twoSpheres.S → E}

/-- **The glued map over `a = 0` is of the class of Stokes with punctures**: continuous, `C¹`
off the two nodal points and of power decay at them, for `η` of class `H^{k,δ}`, `k ≥ 3`,
`0 < δ ≤ 2π`. -/
theorem areaQ_adm_glued0 (hk : 3 ≤ k) (q : E) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) :
    twoSpheres.AreaPAdm areaPNodes (nodeU_glued0 (Equiv.refl E) q η) := by
  have e : nodeU_glued0 (Equiv.refl E) q η = fun z => q + η z := rfl
  obtain ⟨hc, -, hH⟩ := sobInv_regular_zero hη q
  refine ⟨hc, fun x hx => ?_, fun p hp => ?_⟩
  · have hx' : ∀ p ∈ twoSpheres.nodes, x ∉ p := by
      intro p hp hxp
      obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
      exact hx (mem_areaPNodes.2 (Sym2.mem_iff.1 hxp))
    exact twoSpheres.contMDiffAt_of_isHlocNear twoSpheres_target hk hc (hH x hx')
  · rw [e]
    rcases mem_areaPNodes.1 hp with rfl | rfl
    · exact (areaQ_decayAt_inl hk hη hδ hδ').const_add q
    · exact (areaQ_decayAt_inr hk hη hδ hδ').const_add q

variable (om : SymplecticForm E E) (k)

/-- **The area of the glued map over `a = 0` vanishes on every component**, for every symplectic
form `ω` on `E` and `η` of class `H^{k,δ}` (`k ≥ 3`), `0 < δ ≤ 2π`; `η` is not assumed `C¹` at
the nodal points. -/
theorem areaQ_glued0_area (hk : 3 ≤ k) (q : E) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (x : twoSpheres.S) :
    twoSpheres.area om (nodeU_glued0 (Equiv.refl E) q η) x = 0 :=
  twoSpheres.area_eq_zero_of_punct om (areaQ_adm_glued0 hk q hη hδ hδ') x

/-- **The glued map over `a = 0`** for a section of class `H^{k,δ}` matching at the node, as a
stable map on `twoSpheres` into `(E, ω)`, `ω` any symplectic form. -/
def areaQGlued0 (hk : 3 ≤ k) (q : E) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hm : η nodeU_x = η nodeU_y) : StableMap om 4 k δ where
  dom := twoSpheres
  u := nodeU_glued0 (Equiv.refl E) q η
  continuous := (sobInv_regular_zero hη q).1
  nodal := (sobInv_regular_zero hη q).2.1
  regular := (sobInv_regular_zero hη q).2.2
  matching z z' hz := by
    have hz : s(z, z') = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hz
    rw [nodeSec_glued0_eq]
    have hm' : η (Sum.inl (pt 2)) = η (Sum.inr (pt 2)) := hm
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hm']
    · simp [hm']
  area_nonneg z := (areaQ_glued0_area k om hk q hη hδ hδ' z).symm.le
  stable z h := absurd h (twoSpheres_not_unstable z)

/-- **The glued maps of the sections of class `H^{k,δ₀}` are stable maps** (Memoir Definitions
1.4, 3.9, at the nodal constant map `u ≡ q`, target `(E, ω)` with `ω` any symplectic form): for a
cut-off `β`, `k ≥ 3`, `0 < δ₀ ≤ 2π` and every `(a, η)` in the splicing core `K` with `η` of class
`H^{k,δ₀}` (the class `(k, δ₀)` at the nodal points read in any holomorphic chart, `η` not
assumed `C¹` there), there is a stable map of class `(k, δ₀)` representing `α_{(a,η)}`; its area
vanishes on every component. -/
theorem areaQ_glued_stableMap_node_sob {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 3 ≤ k) (q : E)
    {a : ℂ} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β) (hη : SobInvSec k δ η) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) :
    ∃ α : StableMap om 4 k δ, nodeSa_IsFam (Equiv.refl E) q β α a hK.1 η ∧
      ∀ x, α.dom.area om α.u x = 0 := by
  have hm : η nodeU_x = η nodeU_y := hK.2.1.2.2.2.2
  by_cases h0 : a = 0
  · refine ⟨areaQGlued0 k om hk q hη hδ hδ' hm, ?_, areaQ_glued0_area k om hk q hη hδ hδ'⟩
    unfold nodeSa_IsFam
    rw [dif_pos h0]
    exact ⟨rfl, fun _ => rfl⟩
  · exact areaP_glued_stableMap_node_sob k om hβ hk q hK hη hδ hδ' fun h => absurd h h0

end GWMemoir
