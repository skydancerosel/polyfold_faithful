import GWMemoir.P1Kx6
import GWMemoir.P1Ky18

/-!
# The bundle family of `W` with the memoir's bundle charts of all four types

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.  The domains of the
stable maps are `S²` (type `S`), two spheres with one node and two (type `N`) or three (type `T`)
marked points on the ghost sphere, and the chain of three spheres (type `C`).

* `p1kzAdd`, **`p1kz_bundles_of_over`**: any family of bundle charts which are strongly compatible
  with `W` (`GWMemoir.P1kwOver`) can be added to the bundle family of `W`;
* `P1kzIdx`, `p1kzFam`: the memoir's bundle charts of the four types, for all centres, local
  additions and complex linear trivialisations with the conditions of the index types, with all
  radii up to the bounds `p1kwεS`, `p1kwεN`, `p1kxεT`, `p1kyεC`; these bounds are positive and
  depend on the other data; **`p1kzFam_over`**: every one is strongly compatible with `W`;
* `p1kzTot`, **`p1kzZ_bundles`**: the total family.

The slice points and the modulus of the type `T` are as described in `GWMemoir.P1Kj23`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 1. Adding strongly compatible bundle charts -/

section Add

variable {ι : Type} (Y : ι → Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ)

variable (B Q) in
/-- The bundle data of the family of `W` with the bundle charts `Y` added. -/
def p1kzAdd : ∀ a : P1hiIdx B Q ⊕ ι,
    P1hmBd (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1) a)
  | .inl i => p1keBd i
  | .inr j => (Y j).2

variable {Y} in
/-- **Strongly compatible bundle charts can be added to the bundle family of `W`**: the topology of
`Z` is the same, the enlarged family is strongly compatible, every vector represents a form, which
determines it, and the section represents `∂̄`. -/
theorem p1kz_bundles_of_over (hQ : P1kdEx Q) (hY : ∀ j, P1kwOver B Q (Y j)) :
    (p1hmTop (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1)) = p1kcTop B Q ∧
      (∀ a, Subsingleton (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1) a).G) ∧
      P1hmCount (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1)) ∧
      P1hmLoc (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1)) ∧
      P1hmClosed (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1))) ∧
    (∀ a b, P1zbLoc (p1kzAdd B Q Y a).toB (p1kzAdd B Q Y b).toB) ∧
    (∀ a, (p1kzAdd B Q Y a).toB.Good) ∧
    ∀ a x, (p1kzAdd B Q Y a).Rep ((p1kzAdd B Q Y a).sec x)
      ((Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (Y j).1) a).obj
        ((p1kzAdd B Q Y a).D.p ((p1kzAdd B Q Y a).sec x))|>.1.dbar jStd) := by
  obtain ⟨h1, h2, -, h3, h4, h5, -⟩ := p1kj_enlarge (p1kc_loc hQ.nk) (fun j => (hY j).1)
    (p1hi_hG _ _) (p1hi_hSC _ _) (p1hi_hct _ _) (p1kc_closed hQ.nk)
  refine ⟨⟨h1, h2, h3, h4, h5⟩, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact p1kd18_loc hQ i j
    · exact ((hY j).loc_W hQ i).symm
    · exact (hY i).loc_W hQ j
    · exact (hY i).loc hQ (hY j)
  · rintro (i | j)
    · exact (p1keBd_ok i).good
    · exact (hY j).good
  · rintro (i | j)
    · exact (p1keBd_ok i).rep
    · obtain ⟨-, _, _, -, -, -, h⟩ := hY j
      exact h

end Add

/-! ## 2. The memoir's bundle charts of the four types -/

variable (B Q) in
/-- **The memoir's bundle charts of the four types** `S`, `N`, `T`, `C`, with all radii up to the
bounds `p1kwεS`, `p1kwεN`, `p1kxεT`, `p1kyεC`. -/
inductive P1kzIdx : Type
  | S (L : LocalAddition E2 S2) (T : P1kwTr L) (u : P1hsSm) (r : ℝ) (hr : 0 < r)
      (hle : r ≤ p1kwεS B Q T u)
  | N (j : P1kwNIdx B Q) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ p1kwεN j)
      (hs' : s ≤ p1kwεN j)
  | T (j : P1kxTIdx B Q) (t r s : ℝ) (hρ : P1kxTRad j t r s)
  | C (j : P1kyCIdx B Q) (r s : ℝ) (hρ : P1kyCRad j r s)

/-- **The family of these bundle charts.** -/
def p1kzFam : P1kzIdx B Q → Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ
  | .S L T u r hr hle => p1kwFam (.S L T u r hr hle : P1kwIdx B Q)
  | .N j r s hr hs hr' hs' => p1kwFam (.N j r s hr hs hr' hs' : P1kwIdx B Q)
  | .T j _ _ _ hρ => p1kxFamT j hρ
  | .C j _ _ hρ => p1kyFamC j hρ

variable (B Q) in
/-- **A chart of the family is a memoir's bundle chart for its data**: the chart
`(a, η) ↦ ⊕_a exp_u(Θη)` of Definition 3.9 with the strong bundle whose vectors represent the forms
`Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`. -/
def P1kzIdx.IsMemoir (j : P1kzIdx B Q) (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  match j with
  | .S _ Γ u r _ _ => P1kwChartS Q Γ u r Y
  | .N j r s _ _ _ _ => P1kwChartN Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S r s Y
  | .T j t r s _ => P1kxChartT Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S t r s Y
  | .C j r s _ => P1kyChartC Q j.h j.hc j.X j.L j.u j.Θ j.ψ₁ j.ψ₂ j.y₀ j.S₁ j.S₂ r s Y

theorem p1kzFam_memoir : ∀ j : P1kzIdx B Q, j.IsMemoir B Q (p1kzFam j)
  | .S _ T u _ hr hle => p1kwFam_S T u hr hle
  | .N j _ _ hr hs hr' hs' => p1kwFam_N j hr hs hr' hs'
  | .T j _ _ _ hρ => p1kxFamT_spec j hρ
  | .C j _ _ hρ => p1kyFamC_spec j hρ

/-- **Every bundle chart with the data of an index is strongly compatible with `W`**, not only the
one in the family. -/
theorem P1kzIdx.IsMemoir.over : ∀ {j : P1kzIdx B Q} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ},
    j.IsMemoir B Q Y → P1kwOver B Q Y
  | .S _ Γ u r _ hle, Y, k => ⟨p1kjS_sub (show P1kwChartS Q Γ u r Y from k).chart,
      (p1kwS_loc (B := B) Q Γ u).choose_spec.2 r (hle.trans (min_le_right _ _)) Y k⟩
  | .N j r s _ _ hr' hs', Y, k => ⟨P1kwChartN.sub k, ((p1kwN_loc j.h j.hc j.hq j.hR j.hC
      j.hN).choose_spec.2 r s (hr'.trans (min_le_left _ _)) (hs'.trans (min_le_left _ _))).2 Y k⟩
  | .T j _ _ _ hρ, _, k => p1kxT_over j hρ.ht' hρ.hr' hρ.hs' k
  | .C j _ _ hρ, _, k => p1kyC_over j hρ.hr' hρ.hs' k

/-- **Every chart of the family is strongly compatible with `W`.** -/
theorem p1kzFam_over (j : P1kzIdx B Q) : P1kwOver B Q (p1kzFam j) := (p1kzFam_memoir j).over

/-! ## 3. The total family -/

variable (B Q) in
/-- **The bundle data of the total family**: those of `W` and those of the memoir. -/
abbrev p1kzTot : ∀ a : P1hiIdx B Q ⊕ P1kzIdx B Q,
    P1hmBd (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (p1kzFam j).1) a) :=
  p1kzAdd B Q p1kzFam

/-- **The bundle family of `W` with the memoir's bundle charts of all four types added is strongly
compatible, and its section is `∂̄`.**

* The bases: the topology of `Z` is the same; the groups are trivial, countably many charts cover
  `Z` (the charts of `W` belong to the family), all charts are sc-smoothly compatible, and the
  graphs of the isomorphisms are closed.
* The bundles: at every pair of points with isomorphic objects the bundle charts are related by a
  local strong bundle isomorphism which is the pull-back of the `(0,1)`-forms (`P1zbLoc`).
* The forms: every vector represents a form, which determines it (`Good`).
* The section: over every chart it represents `∂̄` of the object. -/
theorem p1kzZ_bundles (hQ : P1kdEx Q) :
    (p1hmTop (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kzIdx B Q => (p1kzFam j).1)) =
        p1kcTop B Q ∧
      (∀ a, Subsingleton
        (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kzIdx B Q => (p1kzFam j).1) a).G) ∧
      P1hmCount (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kzIdx B Q => (p1kzFam j).1)) ∧
      P1hmLoc (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kzIdx B Q => (p1kzFam j).1)) ∧
      P1hmClosed (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kzIdx B Q => (p1kzFam j).1))) ∧
    (∀ a b, P1zbLoc (p1kzTot B Q a).toB (p1kzTot B Q b).toB) ∧
    (∀ a, (p1kzTot B Q a).toB.Good) ∧
    ∀ a x, (p1kzTot B Q a).Rep ((p1kzTot B Q a).sec x)
      ((Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kzIdx B Q => (p1kzFam j).1) a).obj
        ((p1kzTot B Q a).D.p ((p1kzTot B Q a).sec x))|>.1.dbar jStd) :=
  p1kz_bundles_of_over hQ p1kzFam_over

end GWMemoir
