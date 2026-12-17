import GWMemoir.NTObjCoreClose
import GWMemoir.NTChartEx

/-!
# The object analysis at `a = 0` on a tree: summary and two instances

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3) and
§3.1, for the nodal charts on a tree of round spheres at a standard centre.

* **`ntoc_exists_obj`**: for a chart `C` at a standard centre with `0 < δ₀ < 2π` and a Möbius map
  `M_κ`, there is `r > 0` such that for every continuous matching section `η` along `c.fold`
  represented by `v` with `‖v‖ < r`, the map `M_κ ∘ exp_{c.fold}(η)` satisfies `NTOCReg δ₀`, has
  area `0` on the ghost components and area `> 0` on the main components with a nodal point;
* **`ntoc_exists_obj_sphTree2`**, **`ntoc_exists_obj_chain3`**: the instances on `sphTree2`
  (centre `p1NFold`) and on the chain of three spheres, with the local addition `p1NLoc` and the
  weights `nodeWeights`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

section Gen

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  (hstd : NTOCStd c)

include hstd in
/-- **The object analysis at `a = 0` on a tree**: regularity, ghost area `0`, main area `> 0`
for the sections of small norm; standard centre, `0 < δ₀ < 2π`, a Möbius map `M_κ`. -/
theorem ntoc_exists_obj (κ : p1Conf3) (hδpos : 0 < C.δ 0) (hδ : C.δ 0 < 2 * Real.pi) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η → IsMatchingSection T.X η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      NTOCReg (C.δ 0) (fun x => p1Mob κ (ntExp c L η x)) ∧
      (∀ w ∉ c.main, ∀ z : S2,
        T.X.area omS2 (fun x => p1Mob κ (ntExp c L η x)) (NTSph.comp T.k w z) = 0) ∧
      (∀ w ∈ c.main, T.endPt (w, true) ∈ T.X.nodalPts → ∀ z : S2,
        0 < T.X.area omS2 (fun x => p1Mob κ (ntExp c L η x)) (NTSph.comp T.k w z)) := by
  obtain ⟨r₁, hr₁, h1⟩ := ntoc_exists_reg C L hstd hδ
  obtain ⟨r₂, hr₂, h2⟩ := ntoc_exists_area_ghost C L hstd hδpos hδ
  obtain ⟨r₃, hr₃, h3⟩ := ntoc_exists_area_main C L hstd κ hδpos hδ
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun η v hc hm hrep hv => ⟨?_, ?_, ?_⟩⟩
  · exact h1 _ (contMDiff_p1Mob_left κ) η v hc hm hrep (hv.trans_le (min_le_left _ _))
  · exact h2 _ (contMDiff_p1Mob_left κ) (p1Mob_injective κ) η v hc hrep
      (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · exact h3 η v hc hrep (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

end Gen

/-! ## Two instances -/

theorem ntoc_sphTree2_nodal : sphTree2.endPt ((0 : Fin 2), true) ∈ sphTree2.X.nodalPts :=
  (nt_endPt_nodal_iff sphTree2 ((0 : Fin 2), true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩

theorem ntoc_chain3_nodal : chain3.endPt ((0 : Fin 3), true) ∈ chain3.X.nodalPts :=
  (nt_endPt_nodal_iff chain3 ((0 : Fin 3), true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩

/-- **The instance on `sphTree2`**, centre `ntCentre2 = p1NFold`: a chart with the local addition
`p1NLoc` and the weights `nodeWeights`, and `r > 0` such that for the small sections the map
`M_κ ∘ exp_{c.fold}(η)` satisfies `NTOCReg`, has area `0` on the ghost sphere and area `> 0` on
the main sphere. -/
theorem ntoc_exists_obj_sphTree2 (κ : p1Conf3) :
    ∃ C : NTChart sphTree2 ntCentre2, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∃ r > 0, ∀ (η : Section E2 sphTree2.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
        IsContSection ntCentre2.fold η → IsMatchingSection sphTree2.X η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
        NTOCReg (C.δ 0) (fun x => p1Mob κ (ntExp ntCentre2 p1NLoc η x)) ∧
        (∀ z : S2, sphTree2.X.area omS2 (fun x => p1Mob κ (ntExp ntCentre2 p1NLoc η x))
          (NTSph.comp sphTree2.k 1 z) = 0) ∧
        (∀ z : S2, 0 < sphTree2.X.area omS2 (fun x => p1Mob κ (ntExp ntCentre2 p1NLoc η x))
          (NTSph.comp sphTree2.k 0 z)) := by
  obtain ⟨C, -, hL, -, hδ, -⟩ := nt_exists_chart_sphTree2
  obtain ⟨hw0, -, hw⟩ := nodeWeights_spec
  obtain ⟨r, hr, h⟩ := ntoc_exists_obj C p1NLoc ntocStd_ntCentre2 κ (by rw [hδ]; exact hw0)
    (by rw [hδ]; exact hw 0)
  refine ⟨C, hL, hδ, r, hr, fun η v hc hm hrep hv => ?_⟩
  obtain ⟨a, b, d⟩ := h η v hc hm hrep hv
  exact ⟨a, b 1 (by decide), d 0 (by decide) ntoc_sphTree2_nodal⟩

/-- **The instance on the chain of three spheres**, centre `ntCentre3` (the identity on the first
sphere): a chart with the local addition `p1NLoc` and the weights `nodeWeights`, and `r > 0` such
that for the small sections the map `M_κ ∘ exp_{c.fold}(η)` satisfies `NTOCReg`, has area `0` on
the two ghost spheres and area `> 0` on the first sphere. -/
theorem ntoc_exists_obj_chain3 (κ : p1Conf3) :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∃ r > 0, ∀ (η : Section E2 chain3.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
        IsContSection ntCentre3.fold η → IsMatchingSection chain3.X η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
        NTOCReg (C.δ 0) (fun x => p1Mob κ (ntExp ntCentre3 p1NLoc η x)) ∧
        (∀ z : S2, chain3.X.area omS2 (fun x => p1Mob κ (ntExp ntCentre3 p1NLoc η x))
          (NTSph.comp chain3.k 1 z) = 0) ∧
        (∀ z : S2, chain3.X.area omS2 (fun x => p1Mob κ (ntExp ntCentre3 p1NLoc η x))
          (NTSph.comp chain3.k 2 z) = 0) ∧
        (∀ z : S2, 0 < chain3.X.area omS2 (fun x => p1Mob κ (ntExp ntCentre3 p1NLoc η x))
          (NTSph.comp chain3.k 0 z)) := by
  obtain ⟨C, -, hL, -, hδ, -⟩ := nt_exists_chart_chain3
  obtain ⟨hw0, -, hw⟩ := nodeWeights_spec
  obtain ⟨r, hr, h⟩ := ntoc_exists_obj C p1NLoc ntocStd_ntCentre3 κ (by rw [hδ]; exact hw0)
    (by rw [hδ]; exact hw 0)
  refine ⟨C, hL, hδ, r, hr, fun η v hc hm hrep hv => ?_⟩
  obtain ⟨a, b, d⟩ := h η v hc hm hrep hv
  exact ⟨a, b 1 (by decide), b 2 (by decide), d 0 (by decide) ntoc_chain3_nodal⟩

end GWMemoir
