import GWMemoir.P1GlGl2
import GWMemoir.P1Off2Glob

/-!
# The fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC` at the glued points, through the large
smooth models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75): transitions between gluing charts at glued
points, for the family `P1GData2` (`GWMemoir.P1Glob2Data`) and its transition inputs
`P1G2TransIn` (`GWMemoir.P1Glob2Trans`).

Each field `off*` of `P1G2TransIn` asks the local form of `τ = p1nstTau Ψ_i Ψ_{i'}` at the
overlap points of `Ψ_i` with `Ψ_{i'}` outside the overlap `V_i` of `Ψ_i` with the smooth chart.
The glued points (`a ≠ 0`) among them do not reach `Ψ_sm`: their glued maps read on `S²` are
`M_p ∘ ex_id(ξ)` with `ξ` beyond the radius of `Ψ_sm`.  They are read instead in the **large
smooth models** `O_R` of `GWMemoir.P1GlGl2` (no area condition, any radius).

## The reduction

A point `q` of `Ψ_i` is **represented** (`P1g2Rep D i q`) if its object is represented at a point
of some large smooth model, i.e. its domain is `sphere3` up to isomorphism and its map is
`M_p ∘ ex_id(ξ)` for some `ξ ∈ H₀`.  The per-chart condition is

* `P1g2SmChartsOff D i`: at every represented point of `Ψ_i` outside `V_i`, `Ψ_i` has a local
  chart into a large smooth model (`P1ggSmChartAt`).

This is Lemma 3.17 (the reading of a gluing chart on `S²` is a local sc-diffeomorphism at the
points with smooth domain) at the points where the smooth chart `Ψ_sm` is too small.  On `V_i`
it holds for `N_{s,j}` and `T_j` with no input, from the chart maps into `Ψ_sm`
(**`p1g2_smChartAt_of_V`**).  For `Ψ_sm` it holds at every point (**`p1g2_sm_smChartAt`**).

* **`p1g2_locAt_of_rep`**: at an overlap point `q ∉ V_i` which is represented, the local form of
  `τ` holds given `P1g2SmChartsOff D i` and `P1g2SmChartsOff D i'` (the partner `τ q` is
  represented and lies outside `V_{i'}`: `p1g2_tau_rep`, `p1g2_tau_not_V`);
* **`p1g2_scLocOff_of_smCharts`**: `P1gScLocOff Ψ_i Ψ_{i'} V_i` from the two per-chart conditions
  and the local form at the overlap points off `V_i` which are not represented
  (`P1g2NonRepPart`; for the nodal charts these are the points with a node, `a = 0`);
* **`p1g2_transIn_of_smCharts`**: `P1G2TransIn D` from `csmInv`, the per-chart conditions of all
  charts, and the parts `P1g2NonRepPart` of the five fields.

## The glued parts

For a set `S` of points (the glued points of a chart, `a ≠ 0`), `P1g2RepOn D i S`: every point
of `S` outside `V_i` is represented.

* **`p1g2_NNGl_of_smCharts`**: the glued part `P1g2NNGl` of `offNN` (overlap points off `V` with
  `a ≠ 0`) from `P1g2RepOn` on `{a ≠ 0}` and the per-chart conditions of `N_{s,j}`, `N_{s,j'}`;
  `p1g2_offNN_iff`: `offNN` is the part over `a = 0` and the glued part;
* **`p1g2_TTGl_of_smCharts`**, **`p1g2_TCGl_of_smCharts`**: the glued parts `P1g2TTGl`,
  `P1g2TCGl` of `GWMemoir.P1Off2Glob` in the same way;
* `p1g2_glPart_of_smCharts`: the same for every pair of charts and every set `S`.

## Witnesses

`p1g2_sm_smChartAt` (the smooth chart in the large model of its own radius, by the identity),
`p1g2_smChartAt_of_V` (every point of `V_{N_{s,j}}`, `V_{T_j}`), `p1g2_smChartsOff_sm`,
`p1g2_nonRepPart_self` (a chart with itself), `p1g2_repOn_empty`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Representation in the large models -/

section Rep

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {d : ℝ}

/-- **The representation is invariant under isomorphism**: `α ≅ β` and `β` represented at `z`
give `α` represented at `z`. -/
theorem p1gg_smRep_of_iso {R : ℝ} {α β : StableMap omS2 3 3 d} (F : StableMap.Iso α β)
    {z : p1SmO hAs δs h0s hmonos R} (h : p1ggSmRep hAs δs h0s hmonos R β z) :
    p1ggSmRep hAs δs h0s hmonos R α z := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨F.φ.trans φ, fun x => by
    change p1SmU hAs δs h0s hmonos _ _ (φ.φ (F.φ.φ x)) = _
    rw [hφ, F.comm]⟩

/-- **A represented stable map takes the values `pᵢ` at its marked points**, `z = (p, ξ)`. -/
theorem p1gg_smRep_ev {R : ℝ} {α : StableMap omS2 3 3 d} {z : p1SmO hAs δs h0s hmonos R}
    (h : p1ggSmRep hAs δs h0s hmonos R α z) (i : Fin 3) :
    α.u (α.dom.marked i) = p1Pt z.1 i := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ, φ.marked i]
  exact p1SmU_eval hAs δs h0s hmonos z.1 _ i

/-- **A stable map with two equal values at marked points is represented in no large smooth
model**: the values `pᵢ` of a point of `Conf₃` are distinct. -/
theorem p1gg_not_smRep_of_ev_eq {α : StableMap omS2 3 3 d} {i j : Fin 3} (hij : i ≠ j)
    (he : α.u (α.dom.marked i) = α.u (α.dom.marked j)) (R : ℝ)
    (z : p1SmO hAs δs h0s hmonos R) : ¬ p1ggSmRep hAs δs h0s hmonos R α z := fun h =>
  hij (p1Pt_injective z.1 ((p1gg_smRep_ev h i).symm.trans (he.trans (p1gg_smRep_ev h j))))

end Rep

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-! ## 2. The per-chart condition -/

/-- `Ψ_i` has a local chart at `q` into a large smooth model (with the atlas of `Ψ_sm`). -/
abbrev P1g2SmChartAt (i : P1GIdx nN nT nC) (q : (p1g2Psi D i).O) : Prop :=
  P1ggSmChartAt (hAs := D.hAs) (δs := D.δs) (h0s := D.h0s) (hmonos := D.hmonos) (p1g2Psi D i) q

/-- **The point `q` of `Ψ_i` is represented** in a large smooth model. -/
def P1g2Rep (i : P1GIdx nN nT nC) (q : (p1g2Psi D i).O) : Prop :=
  ∃ (R : ℝ) (z : p1SmO D.hAs D.δs D.h0s D.hmonos R),
    p1ggSmRep D.hAs D.δs D.h0s D.hmonos R ((p1g2Psi D i).obj q).1 z

/-- **The per-chart condition**: at every represented point of `Ψ_i` outside `V_i`, `Ψ_i` has a
local chart into a large smooth model. -/
def P1g2SmChartsOff (i : P1GIdx nN nT nC) : Prop :=
  ∀ q, q ∉ p1g2V D i → P1g2Rep D i q → P1g2SmChartAt D i q

/-- **The part of a field at the points that are not represented**: the local form of `τ` at
the overlap points off `V_i` whose objects are not represented in any large smooth model. -/
def P1g2NonRepPart (i i' : P1GIdx nN nT nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i'), q ∉ p1g2V D i → ¬ P1g2Rep D i q →
    P1g2LocAt D i i' q

/-- A chart has a local chart at `q` into a large model iff it represents `q` there (the value
of the local chart at `q`). -/
lemma p1g2_rep_of_smChartAt {i : P1GIdx nN nT nC} {q : (p1g2Psi D i).O}
    (h : P1g2SmChartAt D i q) : P1g2Rep D i q := by
  obtain ⟨R, hR, W, τ₀, g₀, hq, -, hr⟩ := h
  exact ⟨R, τ₀ q, hr q hq⟩

/-- **The partner of a represented point is represented.** -/
theorem p1g2_tau_rep {i i' : P1GIdx nN nT nC} {q : (p1g2Psi D i).O}
    (hq : q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i')) (h : P1g2Rep D i q) :
    P1g2Rep D i' (p1nstTau (p1g2Psi D i) (p1g2Psi D i') q) := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  obtain ⟨R, z, hz⟩ := h
  exact ⟨R, z, p1gg_smRep_of_iso f.symm hz⟩

/-- **The partner of an overlap point off `V_i` is off `V_{i'}`.** -/
theorem p1g2_tau_not_V {i i' : P1GIdx nN nT nC} {q : (p1g2Psi D i).O}
    (hq : q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i')) (hV : q ∉ p1g2V D i) :
    p1nstTau (p1g2Psi D i) (p1g2Psi D i') q ∉ p1g2V D i' := by
  rintro ⟨z, ⟨g⟩⟩
  obtain ⟨f⟩ := p1nstTau_iso hq
  exact hV ⟨z, ⟨f.trans g⟩⟩

/-- **A point of `Ψ_i` whose object takes equal values at two marked points is not
represented.**  Such points occur among the glued points of the ghost-bubble charts: on the
ghost sphere the map is the node value moved by the section, and it carries two of the marked
points. -/
theorem p1g2_not_rep_of_ev_eq {i : P1GIdx nN nT nC} {q : (p1g2Psi D i).O} {k l : Fin 3}
    (hkl : k ≠ l)
    (he : ((p1g2Psi D i).obj q).1.u (((p1g2Psi D i).obj q).1.dom.marked k) =
      ((p1g2Psi D i).obj q).1.u (((p1g2Psi D i).obj q).1.dom.marked l)) :
    ¬ P1g2Rep D i q := fun ⟨R, z, h⟩ => p1gg_not_smRep_of_ev_eq hkl he R z h

/-! ## 3. The reduction -/

/-- **The local form at a represented overlap point off `V_i`** from the per-chart conditions of
`Ψ_i` and `Ψ_{i'}`. -/
theorem p1g2_locAt_of_rep {i i' : P1GIdx nN nT nC} (H : P1g2SmChartsOff D i)
    (H' : P1g2SmChartsOff D i') {q : (p1g2Psi D i).O}
    (hq : q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i')) (hV : q ∉ p1g2V D i) (hr : P1g2Rep D i q) :
    P1g2LocAt D i i' q :=
  p1gg_locAt_of_smCharts (hAs := D.hAs) hq (H q hV hr)
    (H' _ (p1g2_tau_not_V D hq hV) (p1g2_tau_rep D hq hr))

/-- **`P1gScLocOff Ψ_i Ψ_{i'} V_i` from the per-chart conditions and the part at the points
which are not represented.** -/
theorem p1g2_scLocOff_of_smCharts {i i' : P1GIdx nN nT nC} (H : P1g2SmChartsOff D i)
    (H' : P1g2SmChartsOff D i') (H0 : P1g2NonRepPart D i i') :
    P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i) := fun q hq hV => by
  by_cases hr : P1g2Rep D i q
  · exact p1g2_locAt_of_rep D H H' hq hV hr
  · exact H0 q hq hV hr

/-- **`P1G2TransIn D` through the large smooth models**: from `csmInv`, the per-chart condition
of every chart, and the local form of the five fields at the points which are not
represented. -/
theorem p1g2_transIn_of_smCharts
    (csmInv : ∀ s j, P1CSmInvLoc D.CC D.hC1 D.hL Neck.isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s) (p1g2Sub D (.C s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) (haut := p1g2_haut D))
    (H : ∀ i, P1g2SmChartsOff D i)
    (hNN : ∀ s j j', j < j' → P1g2NonRepPart D (.N s j) (.N s j'))
    (hNC : ∀ s j s' j', P1g2NonRepPart D (.N s j) (.C s' j'))
    (hTT : ∀ j j', j < j' → P1g2NonRepPart D (.T j) (.T j'))
    (hTC : ∀ j s j', P1g2NonRepPart D (.T j) (.C s j'))
    (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g2NonRepPart D (.C s j) (.C s' j')) :
    P1G2TransIn D where
  csmInv := csmInv
  offNN s j j' h := p1g2_scLocOff_of_smCharts D (H _) (H _) (hNN s j j' h)
  offNC s j s' j' := p1g2_scLocOff_of_smCharts D (H _) (H _) (hNC s j s' j')
  offTT j j' h := p1g2_scLocOff_of_smCharts D (H _) (H _) (hTT j j' h)
  offTC j s j' := p1g2_scLocOff_of_smCharts D (H _) (H _) (hTC j s j')
  offCC s j s' j' h := p1g2_scLocOff_of_smCharts D (H _) (H _) (hCC s j s' j' h)

/-! ## 4. The glued parts -/

/-- **Every point of `S` outside `V_i` is represented** in a large smooth model. -/
def P1g2RepOn (i : P1GIdx nN nT nC) (S : Set (p1g2Psi D i).O) : Prop :=
  ∀ q ∈ S, q ∉ p1g2V D i → P1g2Rep D i q

/-- **The glued part of a field from the per-chart conditions**: the local form at the overlap
points of `S` off `V_i`, for `S` a set of represented points. -/
theorem p1g2_glPart_of_smCharts {i i' : P1GIdx nN nT nC} {S : Set (p1g2Psi D i).O}
    (hS : P1g2RepOn D i S) (H : P1g2SmChartsOff D i) (H' : P1g2SmChartsOff D i') :
    ∀ q ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i'), q ∈ S → q ∉ p1g2V D i → P1g2LocAt D i i' q :=
  fun _ hq hS' hV => p1g2_locAt_of_rep D H H' hq hV (hS _ hS' hV)

/-- The gluing parameter of a point of the ghost-bubble chart `N_{s,j}`. -/
abbrev p1g2NA (s : Fin 3) (j : Fin nN) (q : (p1g2Psi D (.N s j)).O) : ℂ := q.down.1.1

/-- The part of `offNN s j j'` over `a = 0`. -/
def P1g2NNZero (s : Fin 3) (j j' : Fin nN) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')), q ∉ p1g2V D (.N s j) →
    p1g2NA D s j q = 0 → P1g2LocAt D (.N s j) (.N s j') q

/-- **The glued part of `offNN s j j'`**: over `a ≠ 0`, off the overlap with `Ψ_sm`. -/
def P1g2NNGl (s : Fin 3) (j j' : Fin nN) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')), p1g2NA D s j q ≠ 0 →
    q ∉ p1g2V D (.N s j) → P1g2LocAt D (.N s j) (.N s j') q

/-- **`offNN s j j'` is its part over `a = 0` and its glued part.** -/
theorem p1g2_offNN_iff (s : Fin 3) (j j' : Fin nN) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) ↔
      P1g2NNZero D s j j' ∧ P1g2NNGl D s j j' := by
  constructor
  · intro H
    exact ⟨fun q hq hV _ => H q hq hV, fun q hq _ hV => H q hq hV⟩
  · rintro ⟨H0, H1⟩ q hq hV
    by_cases ha : p1g2NA D s j q = 0
    · exact H0 q hq hV ha
    · exact H1 q hq ha hV

/-- **The glued part of `offNN` through the large smooth models (N–N)**: if the glued points of
`N_{s,j}` off `V` are represented, and `N_{s,j}`, `N_{s,j'}` satisfy the per-chart condition,
`P1g2NNGl` holds. -/
theorem p1g2_NNGl_of_smCharts {s : Fin 3} {j j' : Fin nN}
    (hS : P1g2RepOn D (.N s j) {q | p1g2NA D s j q ≠ 0})
    (H : P1g2SmChartsOff D (.N s j)) (H' : P1g2SmChartsOff D (.N s j')) :
    P1g2NNGl D s j j' := fun q hq ha hV =>
  p1g2_glPart_of_smCharts D hS H H' q hq ha hV

/-- **`offNN` from its part over `a = 0` and the large smooth models.** -/
theorem p1g2_offNN_of_smCharts {s : Fin 3} {j j' : Fin nN} (H0 : P1g2NNZero D s j j')
    (hS : P1g2RepOn D (.N s j) {q | p1g2NA D s j q ≠ 0})
    (H : P1g2SmChartsOff D (.N s j)) (H' : P1g2SmChartsOff D (.N s j')) :
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)) :=
  (p1g2_offNN_iff D s j j').2 ⟨H0, p1g2_NNGl_of_smCharts D hS H H'⟩

/-- **The glued part of `offTT` through the large smooth models.** -/
theorem p1g2_TTGl_of_smCharts {j j' : Fin nT}
    (hS : P1g2RepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2SmChartsOff D (.T j)) (H' : P1g2SmChartsOff D (.T j')) :
    P1g2TTGl D j j' := fun q hq ha hV =>
  p1g2_glPart_of_smCharts D hS H H' q hq ha hV

/-- **The glued part of `offTC` through the large smooth models.** -/
theorem p1g2_TCGl_of_smCharts {j : Fin nT} {s : Fin 3} {j' : Fin nC}
    (hS : P1g2RepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2SmChartsOff D (.T j)) (H' : P1g2SmChartsOff D (.C s j')) :
    P1g2TCGl D j s j' := fun q hq ha hV =>
  p1g2_glPart_of_smCharts D hS H H' q hq ha hV

/-- **`offTT` from its part over `a = 0` and the large smooth models.** -/
theorem p1g2_offTT_of_smCharts {j j' : Fin nT} (H0 : P1g2TTZero D j j')
    (hS : P1g2RepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2SmChartsOff D (.T j)) (H' : P1g2SmChartsOff D (.T j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)) :=
  (p1g2_offTT_iff D j j').2 ⟨H0, p1g2_TTGl_of_smCharts D hS H H'⟩

/-- **`offTC` from its part over `a = 0` and the large smooth models.** -/
theorem p1g2_offTC_of_smCharts {j : Fin nT} {s : Fin 3} {j' : Fin nC} (H0 : P1g2TCZero D j s j')
    (hS : P1g2RepOn D (.T j) {q | p1g2A D j q ≠ 0})
    (H : P1g2SmChartsOff D (.T j)) (H' : P1g2SmChartsOff D (.C s j')) :
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)) :=
  (p1g2_offTC_iff D j s j').2 ⟨H0, p1g2_TCGl_of_smCharts D hS H H'⟩

/-! ## 5. Witnesses -/

/-- **The smooth chart has a local chart into the large model of its own radius at every point**
(the identity). -/
theorem p1g2_sm_smChartAt (z : (p1g2Psi D .sm).O) : P1g2SmChartAt D .sm z := by
  have := p1SmO_paracompact D.hAs D.δs D.h0s D.hmonos D.rSm_pos
  refine ⟨D.rSm, D.rSm_pos, univ, id, id, mem_univ z, ?_, fun z' _ =>
    ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩⟩
  have h : (p1g2Psi D .sm).P.IsScDiffeoOn (p1g2Psi D .sm).P id id univ (id '' univ) := by
    rw [image_id]
    exact MPolyfold.isScDiffeoOn_id isOpen_univ
  exact h

/-- **The per-chart condition for `Ψ_sm`** (every point of `Ψ_sm` lies in `V_sm`, and the local
chart exists everywhere by `p1g2_sm_smChartAt`). -/
theorem p1g2_smChartsOff_sm : P1g2SmChartsOff D .sm := fun z _ _ => p1g2_sm_smChartAt D z

/-- **On `V_i` the local chart into a large model exists** whenever `Ψ_i` has a chart map into
`Ψ_sm`: the chart map itself, read in `O_{r_sm}`. -/
theorem p1g2_smChartAt_of_V {i : P1GIdx nN nT nC} (hc : P1g2ChartTo D i) {q : (p1g2Psi D i).O}
    (hq : q ∈ p1g2V D i) : P1g2SmChartAt D i q := by
  obtain ⟨g, H⟩ := hc
  have := p1SmO_paracompact D.hAs D.δs D.h0s D.hmonos D.rSm_pos
  refine ⟨D.rSm, D.rSm_pos, p1g2V D i, p1nstTau (p1g2Psi D i) (p1g2Psi D .sm), g, hq,
    H.diffeo, fun q' hq' => ?_⟩
  obtain ⟨f⟩ := H.iso q' hq'
  exact ⟨f.φ, fun x => f.comm x⟩

/-- **On `V_{N_{s,j}}`** (no input). -/
theorem p1g2_smChartAt_of_V_N (s : Fin 3) (j : Fin nN) {q : (p1g2Psi D (.N s j)).O}
    (hq : q ∈ p1g2V D (.N s j)) : P1g2SmChartAt D (.N s j) q :=
  p1g2_smChartAt_of_V D (p1g2_chartTo_N D s j) hq

/-- **On `V_{T_j}`** (no input). -/
theorem p1g2_smChartAt_of_V_T (j : Fin nT) {q : (p1g2Psi D (.T j)).O}
    (hq : q ∈ p1g2V D (.T j)) : P1g2SmChartAt D (.T j) q :=
  p1g2_smChartAt_of_V D (p1g2_chartTo_T D j) hq

/-- **Witness for `P1g2NonRepPart`**: a chart with itself (`τ = id`). -/
theorem p1g2_nonRepPart_self (i : P1GIdx nN nT nC) : P1g2NonRepPart D i i :=
  fun q hq hV _ => p1g_scLocOff_self (p1g2V D i) q hq hV

/-- **Witness for `P1g2RepOn`**: the empty set. -/
theorem p1g2_repOn_empty (i : P1GIdx nN nT nC) : P1g2RepOn D i ∅ := fun _ h => absurd h id

/-- **Witness for `P1g2RepOn`**: every point of `Ψ_sm` is represented. -/
theorem p1g2_repOn_sm (S : Set (p1g2Psi D .sm).O) : P1g2RepOn D .sm S :=
  fun z _ _ => p1g2_rep_of_smChartAt D (p1g2_sm_smChartAt D z)

end Glob

end GWMemoir
