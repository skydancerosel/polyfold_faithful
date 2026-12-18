import GWMemoir.P1BunN2Taut

/-!
# A strong bundle over the ghost-bubble chart `N_s` and its sc-Fredholm sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the bundle over a chart
with a gluing parameter, Propositions 4.7, 4.23, 4.25, pp. 101–121), read through the 2021 book,
Definitions 2.6.1–2.6.6, 3.1.16, 3.6.4 and 6.6.16.

`N_s` is the M-polyfold `p1NPoly` of `O = K^S ∩ {‖η‖ < r} ⊂ ℂ ⊕ E_{u₀}`, `S` the splicing
`p1NSplicing` of Theorem 2.49 (`GWMemoir.P1NodeSplice`).

* **`p1bn_isScFredholmSectionTame`**: for a family `Φ` of sc-projections `P_a` of a space of forms
  (`P1FibFam ℂ`) and a retraction `D` of a neighbourhood of `O` onto `O` keeping the parameter
  (`P1BgBase`), the strong bundle `p1bgBundle` over `N_s` with fibre `P_a(X)` over `(a, η)`; a map
  `g` with `P_a g = g` on `O`, Proposition 4.7 on the domain of `D`, and the pointwise hypotheses
  `P1BgPoint` at the smooth points of `O` gives an sc-Fredholm section with tame germs.
* **`p1bn_exists_sectionOr`**: every orientation of the linearization at the centre extends to an
  orientation of that section over `N_s` (`p1on_N_exists_sectionOr`).
* **`p1bn_taut_isScFredholmSectionTame`**, **`p1bn_taut_exists_sectionOr`**: for the family
  `π_a` of the splicing, the retraction `(a, η) ↦ (a, π_a η)` and the section `(a, η) ↦ η`, all
  hypotheses hold: an actual strong bundle over `N_s` with an sc-Fredholm section with tame germs,
  oriented through any orientation at the centre.

For the Cauchy–Riemann section of the memoir (fibre: `(0,1)`-forms along the glued map, through the
projections `ρ_a` of §4; section: the filled version `f′`), the hypotheses `P1BgPoint` at the
smooth points `(a, η)` with `a ≠ 0` are the content of Propositions 4.23 and 4.25 at those points;
`GWMemoir.NTFillG` proves the filled-version conditions at the centre of the tree chart only.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {r : ℝ} (hr : 0 < r)

set_option hygiene false in
local notation "EU" => p1NEuSc hA δ h0 hmono hD
set_option hygiene false in
local notation "ON" => p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r
set_option hygiene false in
local notation "HO" => p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r
set_option hygiene false in
local notation "O0" => p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr
set_option hygiene false in
local notation "SN" => p1NSplicing hA δ h0 hmono hD hG hσ hδ0 hβ

section General

variable {Φ : P1FibFam ℂ} (DB : P1BgBase ON Φ) {g : (parDom ℂ EU) 0 → Φ.X 0}
  (hgK : ∀ x ∈ ON, Φ.P x.1 0 (g x) = g x)

/-- **A strong bundle over `N_s` with an sc-Fredholm section with tame germs**: the section
`(a, η) ↦ ((a, η), g(a, η))` of `p1bgBundle` over `p1NPoly`, from Proposition 4.7 on the domain of
the base retraction and the pointwise hypotheses `P1BgPoint`. -/
theorem p1bn_isScFredholmSectionTame (h47 : Prop_4_7 DB.r.U g)
    (hpt : ∀ e ∈ ON, e ∈ (parDom ℂ EU).smooth → P1BgPoint DB g e) :
    (p1bgBundle HO O0 DB).IsScFredholmSection (p1bgSec hgK) ∧
      (p1bgBundle HO O0 DB).IsScFredholmSectionTame (p1bgSec hgK) :=
  p1bg_isScFredholmSectionTame HO O0 DB hgK h47 hpt

/-- **Orientations over `N_s`** (Definition 6.6.16): every orientation of the linearization of
the section at the centre extends to an orientation of the section. -/
theorem p1bn_exists_sectionOr (h47 : Prop_4_7 DB.r.U g)
    (hpt : ∀ e ∈ ON, e ∈ (parDom ℂ EU).smooth → P1BgPoint DB g e)
    (a : Orx (p1bgSec hgK)
      (p1bn_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ hr DB hgK h47
        hpt).2.toIsScFredholmSection _
      (p1on_N_centre_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hr)) :
    ∃ o : ∀ y (hy : y ∈ (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr).smoothSet),
        Orx (p1bgSec hgK) (p1bn_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ hr DB hgK
          h47 hpt).2.toIsScFredholmSection y hy,
      P1onIsSectionOr (p1bn_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ hr DB hgK h47
          hpt).2 o ∧
        o _ (p1on_N_centre_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hr) = a :=
  p1on_N_exists_sectionOr hA δ h0 hmono hD hG hσ hδ0 hβ hr
    (p1bn_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ hr DB hgK h47 hpt).2 a

end General

section Taut

/-- The projections `π_a` of the splicing of `N_s`, as a `P1FibFam ℂ`. -/
abbrev p1bnFam : P1FibFam ℂ :=
  p1btFam SN (fun _ => Iff.rfl) (saA1_pos hG) (p1NProj_zero hA δ h0 hmono hD hG hσ hβ)

/-- The retraction `(a, η) ↦ (a, π_a η)` of `{‖a‖ < a₁, ‖π_a η‖ < r}` onto `O`. -/
abbrev p1bnBase : P1BgBase ON (p1bnFam hA δ h0 hmono hD hG hσ hδ0 hβ) :=
  p1btBase (S := SN) (ρ := r) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (saA1_pos hG)
    (p1NProj_zero hA δ h0 hmono hD hG hσ hβ)

lemma p1bn_hgK : ∀ x ∈ ON, (p1bnFam hA δ h0 hmono hD hG hσ hδ0 hβ).P x.1 0 x.2 = x.2 :=
  p1bt_hgK (S := SN) (ρ := r) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (saA1_pos hG)
    (p1NProj_zero hA δ h0 hmono hD hG hσ hβ)

/-- **The tautological bundle over `N_s`**: fibre `π_a(E_{u₀})` over `(a, η)`; the section
`(a, η) ↦ η` is sc-Fredholm with tame germs. -/
theorem p1bn_taut_isScFredholmSectionTame :
    (p1bgBundle HO O0 (p1bnBase hA δ h0 hmono hD hG hσ hδ0 hβ)).IsScFredholmSection
        (p1bgSec (p1bn_hgK hA δ h0 hmono hD hG hσ hδ0 hβ)) ∧
      (p1bgBundle HO O0 (p1bnBase hA δ h0 hmono hD hG hσ hδ0 hβ)).IsScFredholmSectionTame
        (p1bgSec (p1bn_hgK hA δ h0 hmono hD hG hσ hδ0 hβ)) :=
  p1bt_isScFredholmSectionTame (S := SN) (ρ := r) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (saA1_pos hG) (p1NProj_zero hA δ h0 hmono hD hG hσ hβ) HO O0

/-- **The tautological section over `N_s` is oriented through any orientation at the centre**
(`p1on_N_exists_sectionOr` applied to an actual bundle and section). -/
theorem p1bn_taut_exists_sectionOr
    (a : Orx (p1bgSec (p1bn_hgK hA δ h0 hmono hD hG hσ hδ0 hβ))
      (p1bn_taut_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ
        hr).2.toIsScFredholmSection _
      (p1on_N_centre_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hr)) :
    ∃ o : ∀ y (hy : y ∈ (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr).smoothSet),
        Orx (p1bgSec (p1bn_hgK hA δ h0 hmono hD hG hσ hδ0 hβ))
          (p1bn_taut_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ
            hr).2.toIsScFredholmSection y hy,
      P1onIsSectionOr (p1bn_taut_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ hr).2 o ∧
        o _ (p1on_N_centre_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hr) = a :=
  p1on_N_exists_sectionOr hA δ h0 hmono hD hG hσ hδ0 hβ hr
    (p1bn_taut_isScFredholmSectionTame hA δ h0 hmono hD hG hσ hδ0 hβ hr).2 a

end Taut

end N

end GWMemoir
