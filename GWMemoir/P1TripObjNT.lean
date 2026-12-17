import GWMemoir.P1TripObj
import GWMemoir.P1NBridgeOne

/-!
# The objects of the tree charts at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70) and Proposition 3.12 (p. 69), for the charts of `M̄₀,₃(ℙ¹, 1)` at the stratum `D₁₂₃`.
A tree chart `C : NTChart sphTree2 ntCentre2` with the stabilization points `σ = (inl e₀, inl e₁)`
(`GWMemoir.p1nb_D123`) has `E_c ⊆ E_{u₀}` for the atlas `ntA2 C` of `twoSpheres`; a point
`(a, η)` of its set `O` with `|a| < a₁` is a point of the set `O` of the ghost-bubble chart
(`GWMemoir.p1nb_mem_p1NO`), and its object is the object `p1TripObj` of `GWMemoir.P1TripObj`.

## What is formalized

* `p1toPt C hle x ha`: the point `(a, η)` of `ntO C β r` read in `p1NO` of `ntA2 C`;
* **`p1TripObjNT C hle h hR x ha`**: the object of `(κ, a, η)`, `κ ∈ Λ_λ`, for the radius
  `hR : P1NFRad c r` of the ghost-bubble chart of `ntA2 C`; `p1TripObjNTF`: the stabilization
  points forgotten, a stable map with three marked points;
* `P1TripObjE0 C`: `E_c ⊆ {η(inl e₀) = 0}` (part of the conclusion of `p1nb_D123`);
  `p1to_eta_zero`; **`p1TripObjNT_marked_zero`**, **`p1TripObjNT_marked_one`**: the object takes
  the values `c₀, c₁` at `σ₁, σ₂`, for every point of `O`;
* **`p1TripObjNT_centre`**: the object of `(κ, 0, 0)` is `p1TripCentre λ κ c`; its area on the
  ghost sphere is `0` (`GWMemoir.p1TripCentre_area_ghost`);
* **`p1toNT_witness`**: a chart at `D₁₂₃` with `s₀ = 1` and, for every centre `c`, a radius
  `P1TripObjRad`; at `λ = 1`, `κ = -1` the object of `(0, 0)` is `p1TripCentre_negOne c`, and
  every object takes the values `c₀, c₁` at `σ₁, σ₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l κ : ℂ}

section Bridge

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The point `(a, η)` of `O` of the tree chart read in `O` of `twoSpheres`**, for
`|a| < a₁`. -/
def p1toPt {r : ℝ} (x : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) :
    p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ r :=
  ⟨(x.1.1 p1nbJ, p1nbIncl C hle x.1.2), p1nb_mem_p1NO C hβ hle x.2 ha⟩

lemma p1toPt_fst {r : ℝ} (x : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) :
    (p1toPt C hle hβ x ha).1.1 = x.1.1 p1nbJ := rfl

lemma p1toPt_snd {r : ℝ} (x : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) :
    (p1toPt C hle hβ x ha).1.2 = p1nbIncl C hle x.1.2 := rfl

/-- **The object of `(κ, a, η)` at `D₁₂₃`**, for `κ ∈ Λ_λ`, a point `(a, η)` of `O` of the tree
chart with `|a| < a₁`, and the radius `r` of the ghost-bubble chart of `ntA2 C` at `c`. -/
def p1TripObjNT (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r) (x : ntO C hβ r)
    (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) : StableMap omS2 5 3 (C.δ 0) :=
  p1TripObj h hR (p1toPt C hle hβ x ha)

/-- **The object of `(κ, a, η)` with the stabilization points forgotten**, an object of
`M̄₀,₃(ℙ¹)`. -/
def p1TripObjNTF (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r) (x : ntO C hβ r)
    (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) : StableMap omS2 3 3 (C.δ 0) :=
  p1TripObjF h hR (p1toPt C hle hβ x ha)

/-- **The sections of `E_c` vanish at `inl e₀`**, read on `twoSpheres`. -/
def P1TripObjE0 : Prop :=
  ∀ v, v ∈ ntEu C → ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
    IsRep (A := p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) η v ∧ η (Sum.inl (pt 0)) = 0

/-- **`η_v(inl e₀) = 0`** for `v ∈ E_c`, read in `E_{u₀}`. -/
theorem p1to_eta_zero (hE : P1TripObjE0 C) (v : (ntEuSc C) 0) :
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle v)
      (Sum.inl (pt 0)) = 0 := by
  obtain ⟨η, hc, hr, hη⟩ := hE v.1 v.2
  rw [p1NEta_eq _ _ _ _ _ hc (by rw [p1nbIncl_val]; exact hr)]
  exact hη

variable {hβ} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r) (x : ntO C hβ r)
  (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))

/-- **The object takes the value `c₁` at `σ₂`.** -/
theorem p1TripObjNT_marked_one :
    (p1TripObjNT C hle hβ h hR x ha).u ((p1TripObjNT C hle hβ h hR x ha).dom.marked 1) =
      p1Pt c 1 :=
  p1TripObj_marked_one h hR _

/-- **The object takes the value `c₀` at `σ₁`**, the sections of `E_c` vanishing at
`inl e₀`. -/
theorem p1TripObjNT_marked_zero (hE : P1TripObjE0 C) :
    (p1TripObjNT C hle hβ h hR x ha).u ((p1TripObjNT C hle hβ h hR x ha).dom.marked 0) =
      p1Pt c 0 :=
  p1TripObj_marked_zero h hR _ (p1to_eta_zero C hle hE x.1.2)

/-- The domain and the map over `a = 0`. -/
theorem p1TripObjNT_zero_dom_u (ha0 : x.1.1 p1nbJ = 0) :
    (p1TripObjNT C hle hβ h hR x ha).dom = p1TripDom0 l κ h ∧
      HEq (p1TripObjNT C hle hβ h hR x ha).u
        (p1NMap0 p1NLoc c (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
          (p1nbIncl C hle x.1.2))) :=
  p1TripObj_zero_dom_u h hR _ ha0

/-- The domain and the map over `a ≠ 0`. -/
theorem p1TripObjNT_ne_dom_u (ha0 : x.1.1 p1nbJ ≠ 0) :
    (p1TripObjNT C hle hβ h hR x ha).dom = p1TripDomSa (x.1.1 p1nbJ) l κ ha0
        (p1to_half (p1toPt C hle hβ x ha)) h ∧
      HEq (p1TripObjNT C hle hβ h hR x ha).u
        (p1NMapSa p1NLoc c β (x.1.1 p1nbJ) (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono
          (p1nb_dense C) (p1nbIncl C hle x.1.2))) :=
  p1TripObj_ne_dom_u h hR _ ha0

/-- `η_0 = 0` for the point `0` of `E_c` read in `E_{u₀}`. -/
lemma p1to_eta_incl_zero :
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle 0) = 0 := by
  refine p1NEta_eq _ _ _ _ _ (isContSection_zero (X := twoSpheres) (u := p1NFold)) ?_
  rw [p1nbIncl_val]
  exact isRep_zero

omit hR x ha in
/-- The centre of `O` of the tree chart has `|a| = 0 < a₁`. -/
lemma p1to_centre_lt {r : ℝ} (hr : 0 < r) :
    ‖(ntO0 C hβ hr).1.1‖ < saA1 (p1nb_glueCharts C) := by
  change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
  rw [norm_zero]
  exact saA1_pos _

/-- **The object of `(κ, 0, 0)` is the centre `p1TripCentre λ κ c`.** -/
theorem p1TripObjNT_centre (hd : C.δ 0 < 2 * Real.pi) :
    p1TripObjNT C hle hβ h hR (ntO0 C hβ hR.pos) (p1to_centre_lt C hR.pos) =
      p1TripCentre l κ h c hd := by
  unfold p1TripObjNT
  rw [p1TripObj_of_zero h hR _ rfl]
  refine p1to_obj0_eq_centre h c hd ?_ _ _
  change p1NMap0 p1NLoc c (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (p1nbIncl C hle 0)) = _
  rw [p1to_eta_incl_zero C hle, p1NMap0_zero]

end Bridge

/-! ## Witnesses -/

/-- **Witness at `λ = 1`, `κ = -1`**: a tree chart at `D₁₂₃` with `s₀ = 1` and `E_c ⊆ E_{u₀}`,
whose sections vanish at `inl e₀`; for every centre `c` and cut-off `β` a radius
`P1TripObjRad`; the object of `(-1, 0, 0)` is `p1TripCentre_negOne c`, and the objects take the
values `c₀, c₁` at `σ₁, σ₂`. -/
theorem p1toNT_witness :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C), (∀ j, (ntA2 C).s0 j = 1) ∧
      P1TripObjE0 C ∧ ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r,
        ∃ hR : P1TripObjRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r,
          p1TripObjNT C hle hβ p1tco_lam_one_neg_one hR.rad (ntO0 C hβ hR.pos)
              (p1to_centre_lt C hR.pos) = p1TripCentre_negOne c (C.hδ 0) ∧
          ∀ (x : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)),
            (p1TripObjNT C hle hβ p1tco_lam_one_neg_one hR.rad x ha).u
                ((p1TripObjNT C hle hβ p1tco_lam_one_neg_one hR.rad x ha).dom.marked 0) =
              p1Pt c 0 ∧
            (p1TripObjNT C hle hβ p1tco_lam_one_neg_one hR.rad x ha).u
                ((p1TripObjNT C hle hβ p1tco_lam_one_neg_one hR.rad x ha).dom.marked 1) =
              p1Pt c 1 := by
  obtain ⟨C, h1, -, -, -, -, -, hle, hiff, -⟩ := p1nb_D123
  have hE : P1TripObjE0 C := fun v hv => ((hiff v).1 hv).2
  refine ⟨C, hle, h1, hE, fun c β hβ => ?_⟩
  obtain ⟨r, hR⟩ := p1to_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) c
  exact ⟨r, hR, p1TripObjNT_centre C hle p1tco_lam_one_neg_one hR.rad (C.hδ 0),
    fun x ha => ⟨p1TripObjNT_marked_zero C hle p1tco_lam_one_neg_one hR.rad x ha hE,
      p1TripObjNT_marked_one C hle p1tco_lam_one_neg_one hR.rad x ha⟩⟩

end GWMemoir
