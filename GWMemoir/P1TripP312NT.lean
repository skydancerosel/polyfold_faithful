import GWMemoir.P1TripP312

/-!
# Proposition 3.12 for the tree charts at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69)
and Definition 3.9 (p. 70), for the objects `p1TripObjNT` of the tree charts
`C : NTChart sphTree2 ntCentre2` at `D₁₂₃` (`GWMemoir.P1TripObjNT`).  A point `(a, η)` of the
set `O` of the tree chart with `|a| < a₁` is read as the point `p1toPt C hle x ha` of the set
`O` of the ghost-bubble chart of `ntA2 C`; this reading is injective, so the statements of
`GWMemoir.P1TripP312` carry over.  The sections of `E_c` vanish at `inl e₀`
(`P1TripObjE0 C`), so the stabilization points of the forgetful objects are detected by the
values `c₀, c₁`.

## What is formalized

* `p1tp_toPt_inj`: `p1toPt C hle x ha = p1toPt C hle x' ha'` implies `x = x'`;
* **`p1tripNT_aut`**, **`p1tripNT_inj`**, `p1tripNT_iso_eq`: Proposition 3.12 for the
  five-pointed objects `p1TripObjNT`;
* **`p1tripNT_autF`**, **`p1tripNT_injF`**, `p1tripNT_iso_eqF`: the same for the forgetful
  objects `p1TripObjNTF` of `M̄₀,₃(ℙ¹)`, for a radius with `P1NSGSig p1nsgD r` and
  `P1TripObjE0 C`;
* **`p1tripNT_witness`**: the tree chart of `p1toNT_witness` at `λ = 1`, `κ = -1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l κ κ' : ℂ}

section Bridge

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} {hβ : IsCutoff β}
  {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)

/-- **The reading of the points of `O` of the tree chart in `O` of `twoSpheres` is
injective.** -/
lemma p1tp_toPt_inj {x x' : ntO C hβ r} {ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)}
    {ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C)}
    (e : p1toPt C hle hβ x ha = p1toPt C hle hβ x' ha') : x = x' := by
  have e1 : x.1.1 p1nbJ = x'.1.1 p1nbJ := congrArg (fun y => y.1.1) e
  have e2 : (p1nbIncl C hle x.1.2).1 = (p1nbIncl C hle x'.1.2).1 :=
    congrArg (fun y => y.1.2.1) e
  rw [p1nbIncl_val, p1nbIncl_val] at e2
  exact Subtype.ext (Prod.ext (funext fun j => by rw [p1nb_fin_eq j]; exact e1)
    (Subtype.ext e2))

/-- **Every automorphism of an object of the tree chart at `D₁₂₃` is the identity.** -/
theorem p1tripNT_aut (h : P1TripLam l κ) (x : ntO C hβ r)
    (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (g : (p1TripObjNT C hle hβ h hR x ha).Iso (p1TripObjNT C hle hβ h hR x ha)) :
    g = StableMap.Iso.refl _ :=
  p1trip_aut hR h _ g

/-- **Proposition 3.12 for the tree chart at `D₁₂₃`, injectivity**:
`p1TripObjNT h x ≅ p1TripObjNT h' x'` forces `κ = κ'` and `x = x'`, for `s₀ⱼ = 1`. -/
theorem p1tripNT_inj (h1 : ∀ j, (ntA2 C).s0 j = 1) (h : P1TripLam l κ) (h' : P1TripLam l κ')
    (x x' : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C))
    (f : (p1TripObjNT C hle hβ h hR x ha).Iso (p1TripObjNT C hle hβ h' hR x' ha')) :
    κ = κ' ∧ x = x' := by
  obtain ⟨hk, e⟩ := p1trip_inj hR h1 h h' _ _ f
  exact ⟨hk, p1tp_toPt_inj C hle e⟩

/-- There is at most one isomorphism between two objects of the tree chart at `D₁₂₃`. -/
theorem p1tripNT_iso_eq (h1 : ∀ j, (ntA2 C).s0 j = 1) (h : P1TripLam l κ)
    (h' : P1TripLam l κ') (x x' : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C))
    (f g : (p1TripObjNT C hle hβ h hR x ha).Iso (p1TripObjNT C hle hβ h' hR x' ha')) :
    f = g :=
  p1trip_iso_eq hR h1 h h' _ _ f g

variable (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C)

include hS hE in
/-- **Every automorphism of a forgetful object of the tree chart at `D₁₂₃` is the identity**,
for a radius with `P1NSGSig p1nsgD r`. -/
theorem p1tripNT_autF (h : P1TripLam l κ) (x : ntO C hβ r)
    (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (g : (p1TripObjNTF C hle hβ h hR x ha).Iso (p1TripObjNTF C hle hβ h hR x ha)) :
    g = StableMap.Iso.refl _ :=
  p1trip_autF hR hS h (p1toPt C hle hβ x ha) (p1to_eta_zero C hle hE x.1.2) g

include hS hE in
/-- **Proposition 3.12 for the forgetful objects of the tree chart at `D₁₂₃`, injectivity**:
`p1TripObjNTF h x ≅ p1TripObjNTF h' x'` forces `κ = κ'` and `x = x'`, for `s₀ⱼ = 1` and a
radius with `P1NSGSig p1nsgD r`. -/
theorem p1tripNT_injF (h1 : ∀ j, (ntA2 C).s0 j = 1) (h : P1TripLam l κ)
    (h' : P1TripLam l κ') (x x' : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C))
    (f : (p1TripObjNTF C hle hβ h hR x ha).Iso (p1TripObjNTF C hle hβ h' hR x' ha')) :
    κ = κ' ∧ x = x' := by
  obtain ⟨hk, e⟩ := p1trip_injF hR hS h1 h h' (p1toPt C hle hβ x ha) (p1toPt C hle hβ x' ha')
    (p1to_eta_zero C hle hE x.1.2)
    (p1to_eta_zero C hle hE x'.1.2) f
  exact ⟨hk, p1tp_toPt_inj C hle e⟩

include hS hE in
/-- There is at most one isomorphism between two forgetful objects of the tree chart at
`D₁₂₃`. -/
theorem p1tripNT_iso_eqF (h1 : ∀ j, (ntA2 C).s0 j = 1) (h : P1TripLam l κ)
    (h' : P1TripLam l κ') (x x' : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
    (ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C))
    (f g : (p1TripObjNTF C hle hβ h hR x ha).Iso (p1TripObjNTF C hle hβ h' hR x' ha')) :
    f = g :=
  p1trip_iso_eqF hR hS h1 h h' (p1toPt C hle hβ x ha) (p1toPt C hle hβ x' ha')
    (p1to_eta_zero C hle hE x.1.2)
    (p1to_eta_zero C hle hE x'.1.2) f g

end Bridge

/-- **Witness at `λ = 1`, `κ = -1`**: a tree chart at `D₁₂₃` with `s₀ = 1` and
`E_c ⊆ E_{u₀} ∩ {η(inl e₀) = 0}`; for every centre `c` and cut-off `β` a radius with
`P1TripObjRad` and `P1NSGSig p1nsgD`; every automorphism of a forgetful object
`p1TripObjNTF` is the identity, and an isomorphism of the forgetful object of `(-1, x)` to the
forgetful object of `(κ', x')` forces `κ' = -1`, `x' = x`. -/
theorem p1tripNT_witness :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C), (∀ j, (ntA2 C).s0 j = 1) ∧
      P1TripObjE0 C ∧ ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r,
        ∃ hR : P1TripObjRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r,
          P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r ∧
          (∀ (x : ntO C hβ r) (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
            (g : (p1TripObjNTF C hle hβ p1tco_lam_one_neg_one hR.rad x ha).Iso
              (p1TripObjNTF C hle hβ p1tco_lam_one_neg_one hR.rad x ha)),
            g = StableMap.Iso.refl _) ∧
          ∀ {κ' : ℂ} (h' : P1TripLam 1 κ') (x x' : ntO C hβ r)
            (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C))
            (ha' : ‖x'.1.1‖ < saA1 (p1nb_glueCharts C)),
            Nonempty ((p1TripObjNTF C hle hβ p1tco_lam_one_neg_one hR.rad x ha).Iso
              (p1TripObjNTF C hle hβ h' hR.rad x' ha')) → -1 = κ' ∧ x = x' := by
  obtain ⟨C, h1, -, -, -, -, -, hle, hiff, -⟩ := p1nb_D123
  have hE : P1TripObjE0 C := fun v hv => ((hiff v).1 hv).2
  refine ⟨C, hle, h1, hE, fun c β hβ => ?_⟩
  obtain ⟨r, hR, hS⟩ := p1trip_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) c
  exact ⟨r, hR, hS, fun x ha g => p1tripNT_autF C hle hR.rad hS hE _ x ha g,
    fun h' x x' ha ha' ⟨f⟩ => p1tripNT_injF C hle hR.rad hS hE h1 _ h' x x' ha ha' f⟩

end GWMemoir
