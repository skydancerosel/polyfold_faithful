import GWMemoir.NTCut
import GWMemoir.NTGlueTree

/-!
# The data of a nodal chart on a tree of spheres, and the sections along its centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`H^{3,δ₀}_c(u*TQ)` and `E_u`, the sections vanishing at the stabilization points), for genus `0`
and `Q = ℙ¹ = S²`, at a normalized centre `c : NTCentre T` on a tree of round spheres
(`SphTree`); the generalization of `GWMemoir.P1NodeSec` from `twoSpheres` to trees.

## The data

`NTChart T c` bundles: an atlas `A` of the constant map `e₂` of `T.X` with the standard neck
charts and `s₀ ≥ 1`, satisfying `NTGlueCharts`; gluing data `G : GlueDataN A` with
`P1NCZDdNear G`; a local addition `L` with `P1NAffine L ρ`; weights `δ`; stabilization points
`σ : Fin s → T.X.S`, distinct, on main components, in discs of `A` and off the caps of height
`19/25` at the nodal points; and two conditions linking `c` and `A`: the discs `r² ≤ 3/16` of
`A` are mapped by `c.fold` into the chart of `S²` at the image of their centres (`hdisc`), and
the caps of height `3/4` at the nodal points are mapped into the chart at `e₂` (`hcap`).

## The atlas at the centre and the transfer

* `ntAtlas C : SectionAtlas T.X c.fold`: the discs and necks of `A`, read at `c.fold`; the
  block spaces are the same (`ntAtlas_blocks`).
* `ntGam c y : T_{e₂}S² → T_{c(y)}S²`, the change of the charts of `S²` from `e₂` to `c(y)`
  (the identity where `c(y) = e₂`, so on the ghost components and at the nodal points);
  `ntLift c ζ = Γ ζ`.
* **`nt_transfer`**: a continuous section `ζ` along the constant map, with matching values and
  vanishing disc blocks, gives the continuous section `Γ ζ` along `c.fold` with matching values,
  the same blocks, and vanishing on the discs.

## `E_u`

`ntCon C`: the constraints `η(σ_l) = 0`; `ntFu C`, `ntEu C`: `H^{3,δ₀}_c(c*TS²)` and `E_c`,
closed subspaces of the block space, equal to the sets of representatives (`mem_ntFu_iff`,
`mem_ntEu_iff`); **`nt_mem_ntEu`**: the tuples of `H^{3,δ₀}_c` of the constant map with vanishing
disc blocks lie in `E_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The data of a chart -/

/-- **The data of a nodal chart on a tree of spheres** at the normalized centre `c`. -/
structure NTChart {m : ℕ} (T : SphTree m) (c : NTCentre T) where
  /-- The atlas of the constant map `e₂`. -/
  A : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2))
  hA : T.IsStdNeck A
  hG : NTGlueCharts A
  hs0 : ∀ j, 1 ≤ A.s0 j
  /-- Gluing data with necks. -/
  G : GlueDataN A
  hK : P1NCZDdNear G
  /-- The local addition, affine on the chart at `e₂` on `|φ| < ρ`. -/
  L : LocalAddition E2 S2
  ρ : ℝ
  hL : P1NAffine L ρ
  /-- The weights. -/
  δ : ℕ → ℝ
  hδ0 : 0 < δ 0
  hmono : StrictMono δ
  hδ : ∀ m, δ m < 2 * Real.pi
  /-- The stabilization points. -/
  s : ℕ
  σ : Fin s → T.X.S
  hσinj : Injective σ
  hσmain : ∀ l, (NTSph.proj T.k (σ l)).1 ∈ c.main
  hσdisc : ∀ l, ∃ i, σ l ∈ discSet (A.center i) (A.ε i)
  hσcap : ∀ l vb, σ l ∉ ntCap T (19 / 25) vb
  /-- The discs `r² ≤ 3/16` of `A` are mapped into the charts of `S²` at the images of their
  centres. -/
  hdisc : ∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 →
    c.fold (T.X.discPt (A.center i) (A.ε i) p) ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (A.center i))).source
  /-- The caps of height `3/4` at the nodal points are mapped into the chart of `S²` at `e₂`. -/
  hcap : ∀ vb : Fin (T.k + 1) × Bool, T.endPt vb ∈ T.X.nodalPts → ∀ z : S2,
    3 / 4 ≤ ntHt vb.2 z → c.u vb.1 z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source

namespace NTChart

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma h0 : 0 ≤ C.δ 0 := C.hδ0.le

lemma node_nodal (j : Fin C.A.nn) : C.A.node j ∈ T.X.nodalPts := by
  obtain ⟨q, hq, hj⟩ := C.A.node_nodal j
  exact ⟨q, hq, hj⟩

lemma fold_node (j : Fin C.A.nn) : c.fold (C.A.node j) = pt 2 := c.fold_nodal (C.node_nodal j)

include C in
/-- **The caps of height `a ≥ 3/4` at the nodal points are mapped into the chart at `e₂`.** -/
theorem fold_cap {a : ℝ} (ha : 3 / 4 ≤ a) {vb : Fin (T.k + 1) × Bool}
    (hn : T.endPt vb ∈ T.X.nodalPts) {y : T.X.S} (hy : y ∈ ntCap T a vb) :
    c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [c.fold_comp_apply]
  exact C.hcap vb hn z (ha.trans hz)

/-- **The necks are mapped into the chart at `e₂`.** -/
theorem fold_polar (j : Fin C.A.nn) (p : ℝ × ℝ) (hp : C.A.s0 j ≤ p.1) :
    c.fold (T.X.polar (C.A.hol j) p) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
  obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p hp
  rw [hz, c.fold_comp_apply]
  exact C.hcap vb (hvb ▸ C.node_nodal j) z (le_trans (by norm_num) hh)

/-- **The atlas of semi-norms at `c.fold`**: the discs and necks of `A`, read at `c.fold`. -/
def ntAtlas : SectionAtlas (E := E2) T.X c.fold where
  nd := C.A.nd
  center := C.A.center
  ε := C.A.ε
  ε_pos := C.A.ε_pos
  disc_chart i p hp := ⟨(C.A.disc_chart i p hp).1, C.hdisc i p (by linarith)⟩
  disc_avoid := C.A.disc_avoid
  nn := C.A.nn
  node := C.A.node
  hol := C.A.hol
  s0 := C.A.s0
  isHol := C.A.isHol
  neck_chart j p hp := ⟨(C.A.neck_chart j p hp).1, by
    rw [C.fold_node j]; exact C.fold_polar j p hp⟩
  node_nodal := C.A.node_nodal
  nodal_node := C.A.nodal_node
  cover := C.A.cover

/-- The block spaces of `A` and of the atlas at `c.fold` are the same. -/
lemma ntAtlas_blocks :
    blocks C.ntAtlas C.δ C.h0 C.hmono = blocks C.A C.δ C.h0 C.hmono := rfl

end NTChart

/-! ## 2. The transfer from the constant map -/

section Transfer

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- `Γ(y) : T_{e₂}S² → T_{c(y)}S²`, the change of the charts of `S²` from `e₂` to `c(y)`. -/
def ntGam (y : T.X.S) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y)

lemma ntGam_of_eq {y : T.X.S} (h : c.fold y = pt 2) (v : E2) : ntGam c y v = v := by
  rw [ntGam, h]
  exact tangentCoordChange_self (mem_extChartAt_source _)

/-- The section `Γ ζ` along `c.fold`. -/
def ntLift (ζ : Section E2 T.X) : Section E2 T.X := fun y => ntGam c y (ζ y)

variable {c}

lemma nt_tcc_gam {x : S2} {y : T.X.S}
    (h2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (hx : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) x).source) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (c.fold y) x (c.fold y) (ntGam c y v) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x (c.fold y) v :=
  tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source _⟩, hx⟩

/-- A continuous section along a constant map is continuous. -/
lemma nt_cont_of_const {ζ : Section E2 T.X}
    (hc : IsContSection (fun _ : T.X.S => (pt 2 : S2)) ζ) : Continuous ζ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have e : (fun y : T.X.S => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
      (pt 2 : S2) (ζ y)) = ζ :=
    funext fun y => tangentCoordChange_self (mem_extChartAt_source _)
  have h := hc x
  change ContinuousAt (fun y : T.X.S => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (pt 2 : S2) (pt 2 : S2) (ζ y)) x at h
  rwa [e] at h

/-- Every point of the disc of `(z, ε)` in `S` is a disc point. -/
lemma nt_discSet_eq {z : T.X.S} {ε : ℝ} (hε : ε ≠ 0) {y : T.X.S}
    (hy : y ∈ discSet z ε) : ∃ p ∈ discD, y = T.X.discPt z ε p := by
  refine ⟨placeInv z ε (extChartAt 𝓘(ℝ, E2) z y), hy.2, ?_⟩
  rw [NodalSurface.discPt, place_placeInv z hε, (extChartAt 𝓘(ℝ, E2) z).left_inv hy.1]

/-- The disc points of the core of a disc lie in the disc. -/
lemma nt_discPt_mem_discSet {A : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2))}
    (i : Fin A.nd) {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    T.X.discPt (A.center i) (A.ε i) p ∈ discSet (A.center i) (A.ε i) := by
  refine ⟨discPt_mem_source T.chartsOnto _ _ p, ?_⟩
  change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (T.X.discPt _ _ p)) ∈ discD
  rw [extChartAt_discPt T.chartsOnto, placeInv_place _ (A.ε_pos i).ne']
  exact mem_discD_of_core hp

variable (C : NTChart T c)

/-- A section along the constant map whose disc blocks vanish, vanishes on the discs. -/
lemma nt_zero_on_disc {ζ : Section E2 T.X} {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection (fun _ : T.X.S => (pt 2 : S2)) ζ) (hr : IsRep (A := C.A) ζ w)
    (hw : w.1 = 0) (i : Fin C.A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ζ (T.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
  have hk : ∀ k, crd k (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)) = 0 := fun k => by
    have h1 := abs_le_of_ae_eq_three (discBlock w i k) isOpen_discD discD_sub
      (continuousOn_discRep C.A continuous_const hc i k) (hr.1 i k) p hp
    have e0 : discBlock w i k = 0 := by
      change w.1 (i, k) = 0
      rw [hw]; rfl
    rw [e0, norm_zero, mul_zero] at h1
    have h2 : discRep C.A i k ζ p = 0 := abs_nonpos_iff.1 h1
    have h3 : discRep C.A i k ζ p =
        discCut p * crd k (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)) := by
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p))) = _
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
    rw [h3] at h2
    exact (mul_eq_zero.1 h2).resolve_left (discCut_pos hp).ne'
  rw [← crd_basis_sum (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p))]
  simp only [hk, zero_smul, Finset.sum_const_zero]

/-- **The transfer**: a continuous section `ζ` along the constant map `e₂`, with matching values
and vanishing disc blocks, gives the continuous section `Γ ζ` along `c.fold` with matching
values and the same blocks; `Γ ζ` vanishes on the discs. -/
theorem nt_transfer {ζ : Section E2 T.X} {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection (fun _ : T.X.S => (pt 2 : S2)) ζ)
    (hm : IsMatchingSection T.X ζ) (hr : IsRep (A := C.A) ζ w) (hw : w.1 = 0) :
    IsContSection c.fold (ntLift c ζ) ∧ IsMatchingSection T.X (ntLift c ζ) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntLift c ζ) w ∧
      ∀ i, ∀ y ∈ discSet (C.A.center i) (C.A.ε i), ntLift c ζ y = 0 := by
  have hz := nt_zero_on_disc C hc hr hw
  have hzero : ∀ i, ∀ y ∈ discSet (C.A.center i) (C.A.ε i), ntLift c ζ y = 0 := fun i y hy => by
    obtain ⟨p, hp, rfl⟩ := nt_discSet_eq (C.A.ε_pos i).ne' hy
    rw [ntLift, hz i hp, map_zero]
  have hζ := nt_cont_of_const hc
  refine ⟨fun x => ?_, fun x y hxy => ?_, ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩, hzero⟩
  · -- continuity
    by_cases hx : c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
    · have hev : ∀ᶠ y in 𝓝 x, c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
          (extChartAt 𝓘(ℝ, E2) (c.fold x)).source :=
        c.contMDiff_fold.continuous.continuousAt.preimage_mem_nhds
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hx, mem_extChartAt_source _⟩)
      have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold x)
          (c.fold y)) x :=
        ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (pt 2 : S2) (c.fold x)).continuousAt
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hx, mem_extChartAt_source _⟩)).comp c.contMDiff_fold.continuous.continuousAt
      refine (hM.clm_apply hζ.continuousAt).congr ?_
      filter_upwards [hev] with y hy
      exact (nt_tcc_gam hy.1 hy.2 _).symm
    · have hD : ∃ i, x ∈ discSet (C.A.center i) (C.A.ε i) := by
        rcases C.A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
        · exact ⟨i, nt_discPt_mem_discSet i hp⟩
        · exact absurd (by rw [C.fold_node j]; exact mem_extChartAt_source _) hx
        · exact absurd (C.fold_polar j p (by linarith)) hx
      obtain ⟨i, hi⟩ := hD
      refine (continuousAt_const (y := (0 : E2))).congr ?_
      filter_upwards [(isOpen_discSet _ _).mem_nhds hi] with y hy
      rw [hzero i y hy, map_zero]
  · -- matching
    have hx : x ∈ T.X.nodalPts := ⟨_, hxy, Sym2.mem_mk_left x y⟩
    have hy : y ∈ T.X.nodalPts := ⟨_, hxy, Sym2.mem_mk_right x y⟩
    change ntGam c x (ζ x) = ntGam c y (ζ y)
    rw [ntGam_of_eq c (c.fold_nodal hx), ntGam_of_eq c (c.fold_nodal hy)]
    exact hm x y hxy
  · -- the disc blocks
    have e : discRep C.ntAtlas i k (ntLift c ζ) = fun _ => 0 := by
      funext p
      by_cases hp : p ∈ discD
      · change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
          (ntLift c ζ (T.X.discPt (C.A.center i) (C.A.ε i) p))) = 0
        rw [ntLift, hz i hp, map_zero, map_zero, map_zero, mul_zero]
      · change discCut p * _ = 0
        rw [show discCut p = 0 from by_contra fun h => hp (discD_of_discCut_ne h), zero_mul]
    rw [e]
    have e0 : discBlock (A := C.ntAtlas) w i k = 0 := by
      change w.1 (i, k) = 0
      rw [hw]; rfl
    rw [e0]
    exact val_zero_ae
  · -- the constants
    change (neckBlock (A := C.A) w j k).1 = crd k (ntGam c (C.A.node j) (ζ (C.A.node j)))
    rw [ntGam_of_eq c (C.fold_node j)]
    exact (hr.2 j k).1
  · -- the neck blocks
    refine (hr.2 j k).2.trans (EventuallyEq.of_eq (funext fun p => ?_))
    set y := T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2) with hy
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (ζ y)) - crd k (ζ (C.A.node j))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold y) (c.fold (C.A.node j)) (c.fold y) (ntGam c y (ζ y))) -
        crd k (ntGam c (C.A.node j) (ζ (C.A.node j))))
    by_cases hp : 0 ≤ p.1
    · have hy2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        C.fold_polar j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith)
      rw [ntGam_of_eq c (C.fold_node j), C.fold_node j, nt_tcc_gam hy2 hy2,
        tangentCoordChange_self (mem_extChartAt_source _), tangentCoordChange_self hy2]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

end Transfer

/-! ## 3. `H^{3,δ₀}_c(c*TS²)` and `E_c` -/

section Spaces

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The linear constraints at the stabilization points**: `η(σ_l) = 0`. -/
def ntCon : LinearConstraints T.X E2 where
  ns := C.s
  pt := C.σ
  H := fun _ => ⊥

/-- **`H^{3,δ₀}_c(c*TS²)`**, a closed subspace of the block space. -/
def ntFu : Submodule ℝ ((blocks C.A C.δ C.h0 C.hmono) 0) :=
  sectionSpace C.ntAtlas C.δ C.h0 C.hmono

/-- **`E_c = {η ∈ H^{3,δ₀}_c(c*TS²) | η(σ_l) = 0}`** (Memoir p. 68), a closed subspace of the
block space. -/
def ntEu : Submodule ℝ ((blocks C.A C.δ C.h0 C.hmono) 0) :=
  uSpace C.ntAtlas C.δ C.h0 C.hmono (ntCon C)

lemma isClosed_ntFu : IsClosed (ntFu C : Set ((blocks C.A C.δ C.h0 C.hmono) 0)) :=
  isClosed_sectionSpace C.ntAtlas C.δ C.h0 C.hmono

lemma isClosed_ntEu : IsClosed (ntEu C : Set ((blocks C.A C.δ C.h0 C.hmono) 0)) :=
  Submodule.isClosed_topologicalClosure (constraintsSub C.ntAtlas C.δ C.h0 C.hmono (ntCon C))

lemma ntEu_le : ntEu C ≤ ntFu C := uSpace_le C.ntAtlas C.δ C.h0 C.hmono (ntCon C)

/-- `H^{3,δ₀}_c(c*TS²)` is the set of the representatives of the continuous sections along
`c.fold` with matching values at the nodes. -/
theorem mem_ntFu_iff {v : (blocks C.A C.δ C.h0 C.hmono) 0} :
    v ∈ ntFu C ↔ ∃ η : Section E2 T.X, IsContSection c.fold η ∧ IsMatchingSection T.X η ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v := by
  have e : ntFu C = sectionsSub C.ntAtlas C.δ C.h0 C.hmono :=
    sectionSpace_eq_sectionsSub c.contMDiff_fold.continuous C.ntAtlas C.δ C.h0 C.hmono
  rw [e]; rfl

/-- `E_c` is the set of the representatives of the continuous sections along `c.fold` with
matching values at the nodes and the value `0` at the stabilization points. -/
theorem mem_ntEu_iff {v : (blocks C.A C.δ C.h0 C.hmono) 0} :
    v ∈ ntEu C ↔ ∃ η : Section E2 T.X, IsContSection c.fold η ∧ IsMatchingSection T.X η ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v ∧
      ∀ l, η (C.σ l) = 0 := by
  have e : ntEu C = constraintsSub C.ntAtlas C.δ C.h0 C.hmono (ntCon C) :=
    uSpace_eq_constraintsSub c.contMDiff_fold.continuous C.ntAtlas C.δ C.h0 C.hmono (ntCon C)
  rw [e]
  constructor
  · rintro ⟨η, hc, hm, hr, hH⟩
    exact ⟨η, hc, hm, hr, fun l => (Submodule.mem_bot ℝ).1 (hH l)⟩
  · rintro ⟨η, hc, hm, hr, hH⟩
    exact ⟨η, hc, hm, hr, fun l => (Submodule.mem_bot ℝ).2 (hH l)⟩

/-- **The tuples of `H^{3,δ₀}_c` of the constant map with vanishing disc blocks lie in
`E_c`.** -/
theorem nt_mem_ntEu {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ sectionSpace C.A C.δ C.h0 C.hmono) (hw0 : w.1 = 0) : w ∈ ntEu C := by
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := nt_transfer C hc hm hr hw0
  refine (mem_ntEu_iff C).2 ⟨ntLift c ζ, h1, h2, h3, fun l => ?_⟩
  obtain ⟨i, hi⟩ := C.hσdisc l
  exact h4 i _ hi

/-- They lie in `H^{3,δ₀}_c(c*TS²)`. -/
theorem nt_mem_ntFu {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ sectionSpace C.A C.δ C.h0 C.hmono) (hw0 : w.1 = 0) : w ∈ ntFu C :=
  ntEu_le C (nt_mem_ntEu C hw hw0)

end Spaces

end GWMemoir
