import GWMemoir.P1Kw18
import GWMemoir.P1Kw3
import GWMemoir.P1Kj22

/-!
# The bundle family of `W` with the memoir's bundle charts of the types `S` and `N`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`, over the stable maps
with domain `S²` (type `S`) and with one node, two marked points on the ghost sphere and one on the
main sphere (type `N`).  The types with three marked points on the ghost sphere and with two nodes
are treated in `GWMemoir.P1Kx6` and `GWMemoir.P1Ky18`.

* `P1kwOver`: a bundle chart is strongly compatible with the bundle family of `W`: it is comparable,
  with forms, at every point with one of its charts, and its section represents `∂̄`;
  `P1kwOver.good`, `P1kwOver.loc`: the conditions on the forms and the comparison of any two such
  charts;
* `P1kwIdx`, `p1kwFam`: the memoir's bundle charts of the types `S` and `N`, for all centres, local
  additions and complex linear trivialisations, with radii up to the bounds `p1kwεS`, `p1kwεN`;
  **`p1kwFam_over`**: every one is strongly compatible with `W`;
* **`p1kwZ_bundles`**: the total family of `W` with these charts added.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 1. Strongly compatible bundle charts -/

variable (B Q) in
/-- **A bundle chart is strongly compatible with the bundle family of `W`.** -/
def P1kwOver (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  P1kjSub (p1hiFam (B := B) (Q := Q)) Y.1 ∧
  ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
    (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
    (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
    ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd)

/-- **The conditions on the forms.** -/
theorem P1kwOver.good {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ} (h : P1kwOver B Q Y) :
    Y.2.toB.Good := by
  obtain ⟨-, i, τ, hτ, ho, hl, -⟩ := h
  exact p1kw_good_of_emb (p1keBd_ok i).good hτ (fun q => congrArg Subtype.val (ho q)) hl

/-- **A strongly compatible chart and a chart of `W` are comparable, with forms.** -/
theorem P1kwOver.loc_W (hQ : P1kdEx Q) {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (h : P1kwOver B Q Y) (j : P1hiIdx B Q) : P1zbLoc Y.2.toB (p1keBd j).toB := by
  obtain ⟨-, i, τ, -, ho, hl, -⟩ := h
  refine fun q q' hi => (hl q).trans (p1kd18_loc hQ i j (τ q) q' ?_)
  have e : (p1keBd i).toB.ob (τ q) = Y.2.toB.ob q := congrArg Subtype.val (ho q).symm
  rw [e]; exact hi

/-- **Two strongly compatible charts are comparable, with forms.** -/
theorem P1kwOver.loc (hQ : P1kdEx Q) {Y Y' : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (h : P1kwOver B Q Y) (h' : P1kwOver B Q Y') : P1zbLoc Y.2.toB Y'.2.toB := by
  obtain ⟨-, i, τ, -, ho, hl, -⟩ := h'
  refine fun q q' hi => (h.loc_W hQ i q (τ q') ?_).of_mid (hl q')
  have e : (p1keBd i).toB.ob (τ q') = Y'.2.toB.ob q' := congrArg Subtype.val (ho q').symm
  rw [e]; exact hi

/-! ## 2. The memoir's bundle charts of the types `S` and `N` -/

theorem P1kwChartN.sub {D : P1hfDat} {h : P1hiNok B D} {hc : P1hiNc B D.r} {X : P1kwG}
    {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {ψ : OpenPartialHomeomorph S2 E2}
    {y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0} {S : ℝ}
    {r s : ℝ} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kwChartN Q h hc X L u Θ ψ y₀ S r s Y) : P1kjSub (p1hiFam (B := B) (Q := Q)) Y.1 :=
  p1kjN_sub k.chart

variable (B Q) in
/-- **A bound of the radii** of the memoir's bundle charts at a smooth map on `S²`. -/
def p1kwεS {L : LocalAddition E2 S2} (T : P1kwTr L) (u : P1hsSm) : ℝ :=
  min (p1kwS_exists (B := B) Q T u).choose (p1kwS_loc (B := B) Q T u).choose

/-- **The data of a memoir's bundle chart at a smooth map with one node.**  The condition `P1kwNd`
says that `u` lies in the chart `D` over `W`; every normalized smooth centre is in one of these
charts (`GWMemoir.p1kwN_all`). -/
structure P1kwNIdx (B : P1hiBase) (Q : P1hiExt B) : Type where
  D : P1hfDat
  h : P1hiNok B D
  hc : P1hiNc B D.r
  hq : Q.QN D
  hR : P1kaNb B D.r
  X : P1kwG
  L : LocalAddition E2 S2
  u : twoSpheres.S → S2
  Θ : twoSpheres.S → E2 →L[ℝ] E2
  ψ : OpenPartialHomeomorph S2 E2
  hC : P1kjCen L u Θ ψ
  y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0
  S : ℝ
  hN : P1kwNd (B := B) X u ψ y₀ S D

/-- **A bound of the radii** of the memoir's bundle charts at a smooth map with one node. -/
def p1kwεN (j : P1kwNIdx B Q) : ℝ := min (p1kwN_loc j.h j.hc j.hq j.hR j.hC j.hN).choose (1 / 2)

variable (B Q) in
/-- **The memoir's bundle charts of the types `S` and `N`**, with all radii up to the bounds
`p1kwεS`, `p1kwεN`. -/
inductive P1kwIdx : Type
  | S (L : LocalAddition E2 S2) (T : P1kwTr L) (u : P1hsSm) (r : ℝ) (hr : 0 < r)
      (hle : r ≤ p1kwεS B Q T u)
  | N (j : P1kwNIdx B Q) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ p1kwεN j)
      (hs' : s ≤ p1kwεN j)

/-- **The charts exist.** -/
theorem p1kwIdx_ex : ∀ j : P1kwIdx B Q, ∃ Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ, match j with
    | .S _ T u r _ _ => P1kwChartS Q T u r Y
    | .N j r s _ _ _ _ => P1kwChartN Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S r s Y
  | .S _ T u r hr hle =>
    (p1kwS_exists (B := B) Q T u).choose_spec.2 r hr (hle.trans (min_le_left _ _))
  | .N j r s hr hs hr' hs' =>
    ((p1kwN_loc j.h j.hc j.hq j.hR j.hC j.hN).choose_spec.2 r s (hr'.trans (min_le_left _ _))
      (hs'.trans (min_le_left _ _))).1 hr hs

/-- The family of these bundle charts: for each index a chart with the property of `p1kwIdx_ex`. -/
def p1kwFam (j : P1kwIdx B Q) : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ := (p1kwIdx_ex j).choose

theorem p1kwFam_S {L : LocalAddition E2 S2} (T : P1kwTr L) (u : P1hsSm) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ p1kwεS B Q T u) : P1kwChartS Q T u r (p1kwFam (.S _ T u r hr hle : P1kwIdx B Q)) :=
  (p1kwIdx_ex (.S _ T u r hr hle : P1kwIdx B Q)).choose_spec

theorem p1kwFam_N (j : P1kwNIdx B Q) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ p1kwεN j)
    (hs' : s ≤ p1kwεN j) : P1kwChartN Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S r s
      (p1kwFam (.N j r s hr hs hr' hs' : P1kwIdx B Q)) :=
  (p1kwIdx_ex (.N j r s hr hs hr' hs' : P1kwIdx B Q)).choose_spec

/-- **Every one of these bundle charts is strongly compatible with `W`.** -/
theorem p1kwFam_over : ∀ j : P1kwIdx B Q, P1kwOver B Q (p1kwFam j)
  | .S _ T u r hr hle => by
    have k := p1kwFam_S (B := B) (Q := Q) T u hr hle
    exact ⟨p1kjS_sub k.chart, (p1kwS_loc (B := B) Q T u).choose_spec.2 r
      (hle.trans (min_le_right _ _)) _ k⟩
  | .N j r s hr hs hr' hs' => by
    have k := p1kwFam_N j hr hs hr' hs'
    exact ⟨k.sub, ((p1kwN_loc j.h j.hc j.hq j.hR j.hC j.hN).choose_spec.2 r s (hr'.trans (min_le_left _ _))
      (hs'.trans (min_le_left _ _))).2 _ k⟩

/-- The bounds of the radii are positive. -/
theorem p1kwεS_pos {L : LocalAddition E2 S2} (T : P1kwTr L) (u : P1hsSm) : 0 < p1kwεS B Q T u :=
  lt_min (p1kwS_exists (B := B) Q T u).choose_spec.1 (p1kwS_loc (B := B) Q T u).choose_spec.1

theorem p1kwεN_pos (j : P1kwNIdx B Q) : 0 < p1kwεN j :=
  lt_min (p1kwN_loc j.h j.hc j.hq j.hR j.hC j.hN).choose_spec.1 one_half_pos

/-- **Every normalized smooth map with one node is the centre of charts of the family**, for every
local addition, chart at the nodal value and frame with `P1kjCen`, and every `Γ`. -/
theorem p1kwNIdx_exists (hQ : P1kdEx Q) (X : P1kwG) {L : LocalAddition E2 S2}
    {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCen L u Θ ψ) (hcu : Continuous u) (lab : Fin 3) {w : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodN (B.CN.δ 0) w) :
    ∃ j : P1kwNIdx B Q, j.D.lab = lab ∧ j.X = X ∧ j.L = L ∧ j.u = u ∧ j.Θ = Θ ∧ j.ψ = ψ := by
  obtain ⟨D, h, hc, hq, y₀, S, hl, N⟩ := p1kwNd_exists B Q X hC hcu lab hu
  exact ⟨⟨D, h, hc, hq, hQ.eN D hq, X, L, u, Θ, ψ, hC, y₀, S, N⟩, hl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. The total family -/

variable (B Q) in
/-- The bundle data of the total family. -/
def p1kwTot : ∀ a : P1hiIdx B Q ⊕ P1kwIdx B Q,
    P1hmBd (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j => (p1kwFam j).1) a)
  | .inl i => p1keBd i
  | .inr j => (p1kwFam j).2

/-- **The bundle family of `W` with the memoir's bundle charts of the types `S` and `N` added is
strongly compatible, and its section is `∂̄`.**

* The bases: the topology of `Z` is the same; the groups are trivial, the charts are sc-smoothly
  compatible, countably many cover `Z`, and the graphs of the isomorphisms are closed.
* The bundles: at every pair of points with isomorphic objects the bundle charts are related by a
  local strong bundle isomorphism which is the pull-back of the `(0,1)`-forms (`P1zbLoc`).
* The forms: every vector represents a form, which determines it (`Good`).
* The section: over every chart it represents `∂̄` of the object. -/
theorem p1kwZ_bundles (hQ : P1kdEx Q) :
    (p1hmTop (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kwIdx B Q => (p1kwFam j).1)) =
        p1kcTop B Q ∧
      (∀ a, Subsingleton
        (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kwIdx B Q => (p1kwFam j).1) a).G) ∧
      P1hmCount (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kwIdx B Q => (p1kwFam j).1)) ∧
      P1hmLoc (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kwIdx B Q => (p1kwFam j).1)) ∧
      P1hmClosed (Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kwIdx B Q => (p1kwFam j).1))) ∧
    (∀ a b, P1zbLoc (p1kwTot B Q a).toB (p1kwTot B Q b).toB) ∧
    (∀ a, (p1kwTot B Q a).toB.Good) ∧
    ∀ a x, (p1kwTot B Q a).Rep ((p1kwTot B Q a).sec x)
      ((Sum.elim (p1hiFam (B := B) (Q := Q)) (fun j : P1kwIdx B Q => (p1kwFam j).1) a).obj
        ((p1kwTot B Q a).D.p ((p1kwTot B Q a).sec x))|>.1.dbar jStd) := by
  obtain ⟨h1, h2, -, h3, h4, h5, -⟩ := p1kj_enlarge (p1kc_loc hQ.nk)
    (fun j => (p1kwFam_over (B := B) (Q := Q) j).1)
    (p1hi_hG _ _) (p1hi_hSC _ _) (p1hi_hct _ _) (p1kc_closed hQ.nk)
  refine ⟨⟨h1, h2, h3, h4, h5⟩, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact p1kd18_loc hQ i j
    · exact ((p1kwFam_over j).loc_W hQ i).symm
    · exact (p1kwFam_over i).loc_W hQ j
    · exact (p1kwFam_over i).loc hQ (p1kwFam_over j)
  · rintro (i | j)
    · exact (p1keBd_ok i).good
    · exact (p1kwFam_over j).good
  · rintro (i | j)
    · exact (p1keBd_ok i).rep
    · obtain ⟨-, _, _, -, -, -, h⟩ := p1kwFam_over j
      exact h

end GWMemoir
