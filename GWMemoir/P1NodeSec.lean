import GWMemoir.P1NodeCentre
import GWMemoir.SaQFam
import GWMemoir.CompletenessNodes
import GWMemoir.P1H0

/-!
# The sections along the centre of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`H^{3,δ₀}_c(u*TQ)` and `E_u`, the sections with prescribed values at the stabilization points),
for Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`, at the map
`u₀ = (id, e₂)` of `twoSpheres` (`p1NFold`, `GWMemoir.P1NodeCentre`).

## The atlas

Let `A` be an atlas of semi-norms of the constant map `e₂` of `twoSpheres` with the standard
neck charts (`IsStdNeck`).  The same discs and necks form an atlas of semi-norms of `u₀`
(`p1NAtlas`): a disc of the main sphere lies in the chart of `S²` at its centre, which is the
chart of the target at `u₀` of the centre, and a neck of the main sphere lies in the chart of
`S²` at `e₂`.  The block spaces of the two atlases are the same sc-Banach space.

## The transfer from the constant map

Let `Γ(y) : T_{e₂}S² → T_{u₀(y)}S²` be the change of the charts of `S²` from `e₂` to `u₀(y)`
(`p1NGam`; the identity over the ghost sphere and at the nodal points).  If `ζ` is a continuous
section along the constant map `e₂`, with matching values at the node, whose disc blocks all
vanish, then `ζ` vanishes on the discs, `Γ ζ` is a continuous section along `u₀` with matching
values, and it has the same blocks (**`p1n_transfer`**).  So the tuples of `H^{3,δ₀}_c` of the
constant map with vanishing disc blocks lie in `H^{3,δ₀}_c(u₀*TS²)`, and in `E_{u₀}` when the
stabilization point lies in a disc (**`p1n_mem_uSpace`**).  The images of the reinsertions `L_k`
of the splicing (`saIns`) are of this kind.

## `E_{u₀}`

`p1NCon`: the linear constraint `η(σ) = 0` at the stabilization point `σ = e₁` of the main
sphere; `p1NFu`, `p1NEu`: the spaces `H^{3,δ₀}_c(u₀*TS²)` and `E_{u₀}`, closed subspaces of the
block space, equal to the sets of representatives (`p1NFu_eq`, `p1NEu_eq`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The atlas at `u₀` -/

/-- The domain of `σ₋₁` lies in the chart of `S²` at `e₂`. -/
lemma p1n_mem_source_pt2 {y : S2} (hy : y ∈ nodeU_chart.source) :
    y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  rw [extChartAt_source]
  change y ∈ (stereographic' 2 (-(pt 2 : S2))).source
  rw [stereographic'_source]
  intro h
  have h' : y = -(pt 2 : S2) := h
  apply hy
  change (-1 : ℝ) * (y : E3) 2 = 1
  rw [h']
  simp [pt]

lemma p1NFold_nodal {x : twoSpheres.S} (hx : x ∈ twoSpheres.nodalPts) : p1NFold x = pt 2 := by
  rcases twoSpheres_nodal_cases hx with rfl | rfl <;> rfl

/-- `u₀` maps the chart domain of `twoSpheres` at `x` into the chart domain of `S²` at
`u₀(x)`. -/
lemma p1NFold_mem_source {x y : twoSpheres.S} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).source) :
    p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source := by
  rcases x with x | x
  · have h := (extChartAt 𝓘(ℝ, E2) (Sum.inl x : S22)).left_inv hy
    have e := congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) x)
      (extChartAt 𝓘(ℝ, E2) (Sum.inl x : S22) y)
    rw [e] at h
    rw [← h]
    exact (extChartAt 𝓘(ℝ, E2) x).map_target (by rw [S2_target]; exact mem_univ _)
  · have h := (extChartAt 𝓘(ℝ, E2) (Sum.inr x : S22)).left_inv hy
    have e := congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) x)
      (extChartAt 𝓘(ℝ, E2) (Sum.inr x : S22) y)
    rw [e] at h
    rw [← h]
    exact mem_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

lemma p1n_node_nodal (j : Fin A.nn) : A.node j ∈ twoSpheres.nodalPts := by
  obtain ⟨q, hq, hj⟩ := A.node_nodal j
  exact ⟨q, hq, hj⟩

lemma p1NFold_node (j : Fin A.nn) : p1NFold (A.node j) = pt 2 :=
  p1NFold_nodal (p1n_node_nodal j)

/-- `u₀` maps the necks into the chart of `S²` at `e₂`. -/
lemma p1NFold_polar (hA : IsStdNeck A) (j : Fin A.nn) (p : ℝ × ℝ) :
    p1NFold (twoSpheres.polar (A.hol j) p) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  rw [NodalSurface.polar_eq, hA j]
  rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
  · rw [h]
    change p1NFold (holChartInl.symm _) ∈ _
    rw [nodeSec_holChartInl_symm]
    exact p1n_mem_source_pt2 (nodeU_chart.map_target (mem_univ _))
  · rw [h]
    change p1NFold (holChartInr.symm _) ∈ _
    rw [nodeSec_holChartInr_symm]
    exact mem_extChartAt_source _

variable (A) in
/-- **The atlas of semi-norms at `u₀`**: the discs and necks of `A`, read at `u₀`. -/
def p1NAtlas (hA : IsStdNeck A) : SectionAtlas (E := E2) twoSpheres p1NFold where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1,
    p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ _)⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, by
    rw [p1NFold_node j]; exact p1NFold_polar hA j p⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The block spaces of `A` and of the atlas at `u₀` are the same. -/
lemma p1NAtlas_blocks : blocks (p1NAtlas A hA) δ h0 hmono = blocks A δ h0 hmono := rfl

/-! ## 2. The transfer from the constant map -/

/-- `Γ(y) : T_{e₂}S² → T_{u₀(y)}S²`, the change of the charts of `S²` from `e₂` to `u₀(y)`. -/
def p1NGam (y : twoSpheres.S) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold y) (p1NFold y)

lemma p1NGam_of_eq {y : twoSpheres.S} (h : p1NFold y = pt 2) (v : E2) : p1NGam y v = v := by
  rw [p1NGam, h]
  exact tangentCoordChange_self (mem_extChartAt_source _)

/-- The section `Γ ζ` along `u₀`. -/
def p1NLift (ζ : Section E2 twoSpheres) : Section E2 twoSpheres := fun y => p1NGam y (ζ y)

lemma p1n_tcc_gam {x : S2} {y : twoSpheres.S}
    (h2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (hx : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) x).source) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) x (p1NFold y) (p1NGam y v) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x (p1NFold y) v :=
  tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source _⟩, hx⟩

lemma p1n_cont_of_const {ζ : Section E2 twoSpheres}
    (hc : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) ζ) : Continuous ζ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have e : (fun y : twoSpheres.S => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
      (pt 2 : S2) (ζ y)) = ζ :=
    funext fun y => tangentCoordChange_self (mem_extChartAt_source _)
  have h := hc x
  change ContinuousAt (fun y : twoSpheres.S => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (pt 2 : S2) (pt 2 : S2) (ζ y)) x at h
  rwa [e] at h

/-- A section along the constant map whose disc blocks vanish, vanishes on the discs. -/
lemma p1n_zero_on_disc {ζ : Section E2 twoSpheres} {w : (blocks A δ h0 hmono) 0}
    (hc : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) ζ) (hr : IsRep (A := A) ζ w)
    (hw : w.1 = 0) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ discD) :
    ζ (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
  have hk : ∀ k, crd k (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)) = 0 := fun k => by
    have h1 := abs_le_of_ae_eq_three (discBlock w i k) isOpen_discD discD_sub
      (continuousOn_discRep A continuous_const hc i k) (hr.1 i k) p hp
    have e0 : discBlock w i k = 0 := by
      change w.1 (i, k) = 0
      rw [hw]; rfl
    rw [e0, norm_zero, mul_zero] at h1
    have h2 : discRep A i k ζ p = 0 := abs_nonpos_iff.1 h1
    have h3 : discRep A i k ζ p =
        discCut p * crd k (ζ (twoSpheres.discPt (A.center i) (A.ε i) p)) := by
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (ζ (twoSpheres.discPt (A.center i) (A.ε i) p))) = _
      rw [tangentCoordChange_self (mem_extChartAt_source _)]
    rw [h3] at h2
    exact (mul_eq_zero.1 h2).resolve_left (discCut_pos hp).ne'
  rw [← crd_basis_sum (ζ (twoSpheres.discPt (A.center i) (A.ε i) p))]
  simp only [hk, zero_smul, Finset.sum_const_zero]

/-- Every point of the disc of `(z, ε)` in `S` is a disc point. -/
lemma p1n_discSet_eq {z : twoSpheres.S} {ε : ℝ} (hε : ε ≠ 0) {y : twoSpheres.S}
    (hy : y ∈ discSet z ε) : ∃ p ∈ discD, y = twoSpheres.discPt z ε p := by
  refine ⟨placeInv z ε (extChartAt 𝓘(ℝ, E2) z y), hy.2, ?_⟩
  rw [NodalSurface.discPt, place_placeInv z hε, (extChartAt 𝓘(ℝ, E2) z).left_inv hy.1]

/-- **The transfer**: a continuous section `ζ` along the constant map `e₂`, with matching values
and vanishing disc blocks, gives the continuous section `Γ ζ` along `u₀` with matching values
and the same blocks. -/
theorem p1n_transfer {ζ : Section E2 twoSpheres} {w : (blocks A δ h0 hmono) 0}
    (hc : IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) ζ)
    (hm : IsMatchingSection twoSpheres ζ) (hr : IsRep (A := A) ζ w) (hw : w.1 = 0) :
    IsContSection p1NFold (p1NLift ζ) ∧ IsMatchingSection twoSpheres (p1NLift ζ) ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1NLift ζ) w ∧
      ∀ i, ∀ y ∈ discSet (A.center i) (A.ε i), p1NLift ζ y = 0 := by
  have hz := p1n_zero_on_disc δ h0 hmono hc hr hw
  have hzero : ∀ i, ∀ y ∈ discSet (A.center i) (A.ε i), p1NLift ζ y = 0 := fun i y hy => by
    obtain ⟨p, hp, rfl⟩ := p1n_discSet_eq (A.ε_pos i).ne' hy
    rw [p1NLift, hz i hp, map_zero]
  have hζ := p1n_cont_of_const hc
  have hneck : ∀ (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)),
      (H.val (neckBlock (A := A) w j k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
        neckRep (p1NAtlas A hA) j k (p1NLift ζ) := fun j k => by
    refine (hr.2 j k).2.trans (EventuallyEq.of_eq (funext fun p => ?_))
    set y := twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2) with hy
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
        (pt 2 : S2) (ζ y)) - crd k (ζ (A.node j))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold y) (p1NFold (A.node j)) (p1NFold y) (p1NGam y (ζ y))) -
        crd k (p1NGam (A.node j) (ζ (A.node j))))
    have hy2 : p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1NFold_polar hA j _
    rw [p1NGam_of_eq (p1NFold_node j), p1NFold_node j, p1n_tcc_gam hy2 hy2,
      tangentCoordChange_self (mem_extChartAt_source _), tangentCoordChange_self hy2]
  refine ⟨fun x => ?_, fun x y hxy => ?_, ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩, hzero⟩
  · -- continuity
    by_cases hx : p1NFold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
    · have hev : ∀ᶠ y in 𝓝 x, p1NFold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
          (extChartAt 𝓘(ℝ, E2) (p1NFold x)).source :=
        contMDiff_p1NFold.continuous.continuousAt.preimage_mem_nhds
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hx, mem_extChartAt_source _⟩)
      have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold x)
          (p1NFold y)) x :=
        ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (pt 2 : S2) (p1NFold x)).continuousAt
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hx, mem_extChartAt_source _⟩)).comp contMDiff_p1NFold.continuous.continuousAt
      refine (hM.clm_apply hζ.continuousAt).congr ?_
      filter_upwards [hev] with y hy
      exact (p1n_tcc_gam hy.1 hy.2 _).symm
    · have hD : ∃ i, x ∈ discSet (A.center i) (A.ε i) := by
        rcases A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, -, rfl⟩⟩
        · refine ⟨i, discPt_mem_source twoSpheres_target _ _ p, ?_⟩
          change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
          rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
          exact mem_discD_of_core hp
        · exact absurd (by rw [p1NFold_node j]; exact mem_extChartAt_source _) hx
        · exact absurd (p1NFold_polar hA j p) hx
      obtain ⟨i, hi⟩ := hD
      refine (continuousAt_const (y := (0 : E2))).congr ?_
      filter_upwards [(isOpen_discSet _ _).mem_nhds hi] with y hy
      rw [hzero i y hy, map_zero]
  · -- matching
    have hx : x ∈ twoSpheres.nodalPts := ⟨_, hxy, Sym2.mem_mk_left x y⟩
    have hy : y ∈ twoSpheres.nodalPts := ⟨_, hxy, Sym2.mem_mk_right x y⟩
    change p1NGam x (ζ x) = p1NGam y (ζ y)
    rw [p1NGam_of_eq (p1NFold_nodal hx), p1NGam_of_eq (p1NFold_nodal hy)]
    exact hm x y hxy
  · -- the disc blocks
    have e : discRep (p1NAtlas A hA) i k (p1NLift ζ) = fun _ => 0 := by
      funext p
      by_cases hp : p ∈ discD
      · change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
          (p1NLift ζ (twoSpheres.discPt (A.center i) (A.ε i) p))) = 0
        rw [p1NLift, hz i hp, map_zero, map_zero, map_zero, mul_zero]
      · change discCut p * _ = 0
        rw [show discCut p = 0 from by_contra fun h => hp (discD_of_discCut_ne h), zero_mul]
    rw [e]
    have e0 : discBlock (A := p1NAtlas A hA) w i k = 0 := by
      change w.1 (i, k) = 0
      rw [hw]; rfl
    rw [e0]
    exact val_zero_ae
  · -- the constants
    change (neckBlock (A := A) w j k).1 = crd k (p1NGam (A.node j) (ζ (A.node j)))
    rw [p1NGam_of_eq (p1NFold_node j)]
    exact (hr.2 j k).1
  · -- the neck blocks
    exact hneck j k

/-! ## 3. `H^{3,δ₀}_c(u₀*TS²)` and `E_{u₀}` -/

/-- **The linear constraint at the stabilization point**: `η(σ) = 0`, `σ = e₁` on the main
sphere. -/
def p1NCon : LinearConstraints twoSpheres E2 where
  ns := 1
  pt := fun _ => Sum.inl (pt 1)
  H := fun _ => ⊥

/-- **`H^{3,δ₀}_c(u₀*TS²)`**, a closed subspace of the block space. -/
def p1NFu : Submodule ℝ ((blocks A δ h0 hmono) 0) := sectionSpace (p1NAtlas A hA) δ h0 hmono

/-- **`E_{u₀} = {η ∈ H^{3,δ₀}_c(u₀*TS²) | η(σ) = 0}`** (Memoir p. 68), a closed subspace of the
block space. -/
def p1NEu : Submodule ℝ ((blocks A δ h0 hmono) 0) :=
  uSpace (p1NAtlas A hA) δ h0 hmono p1NCon

lemma isClosed_p1NFu : IsClosed (p1NFu hA δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) :=
  isClosed_sectionSpace (p1NAtlas A hA) δ h0 hmono

lemma isClosed_p1NEu : IsClosed (p1NEu hA δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) :=
  Submodule.isClosed_topologicalClosure (constraintsSub (p1NAtlas A hA) δ h0 hmono p1NCon)

lemma p1NEu_le : p1NEu hA δ h0 hmono ≤ p1NFu hA δ h0 hmono :=
  uSpace_le (p1NAtlas A hA) δ h0 hmono p1NCon

/-- `H^{3,δ₀}_c(u₀*TS²)` is the set of the representatives of the continuous sections along `u₀`
with matching values at the node. -/
theorem mem_p1NFu_iff {v : (blocks A δ h0 hmono) 0} :
    v ∈ p1NFu hA δ h0 hmono ↔ ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
      IsMatchingSection twoSpheres η ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v := by
  have e : p1NFu hA δ h0 hmono = sectionsSub (p1NAtlas A hA) δ h0 hmono :=
    sectionSpace_eq_sectionsSub contMDiff_p1NFold.continuous (p1NAtlas A hA) δ h0 hmono
  rw [e]; rfl

/-- `E_{u₀}` is the set of the representatives of the continuous sections along `u₀` with
matching values at the node and the value `0` at the stabilization point. -/
theorem mem_p1NEu_iff {v : (blocks A δ h0 hmono) 0} :
    v ∈ p1NEu hA δ h0 hmono ↔ ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
      IsMatchingSection twoSpheres η ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v ∧
      η (Sum.inl (pt 1)) = 0 := by
  have e : p1NEu hA δ h0 hmono = constraintsSub (p1NAtlas A hA) δ h0 hmono p1NCon :=
    uSpace_eq_constraintsSub contMDiff_p1NFold.continuous (p1NAtlas A hA) δ h0 hmono p1NCon
  rw [e]
  constructor
  · rintro ⟨η, hc, hm, hr, hH⟩
    exact ⟨η, hc, hm, hr, (Submodule.mem_bot ℝ).1 (hH (0 : Fin 1))⟩
  · rintro ⟨η, hc, hm, hr, hH⟩
    exact ⟨η, hc, hm, hr, fun _ => (Submodule.mem_bot ℝ).2 hH⟩

/-- **The continuous representative is unique**, for every continuous map and every atlas,
nodes included. -/
theorem p1n_rep_unique {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (hu : Continuous u)
    (B : SectionAtlas (E := E2) X u) {η η' : Section E2 X} {v : (blocks B δ h0 hmono) 0}
    (hc : IsContSection u η) (hr : IsRep η v) (hc' : IsContSection u η') (hr' : IsRep η' v) :
    η = η' := by
  funext y
  obtain ⟨η'', -, -, hlim⟩ := exists_limit_section_nodal B hu (v := fun _ => v) (w := v)
    tendsto_const_nhds (η := fun n => if Even n then η else η')
    (fun n => by split_ifs <;> assumption) (fun n => by split_ifs <;> assumption)
  have h1 : Tendsto (fun _ : ℕ => η y) atTop (𝓝 (η'' y)) := by
    have h := (hlim y).comp (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id)
    refine h.congr fun n => ?_
    simp
  have h2 : Tendsto (fun _ : ℕ => η' y) atTop (𝓝 (η'' y)) := by
    have h := (hlim y).comp
      (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + 1)) tendsto_id)
    refine h.congr fun n => ?_
    simp
  exact (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- **The stabilization point lies in a disc of the atlas** (not only in a neck). -/
def P1NSigDisc (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) : Prop :=
  ∃ i, (Sum.inl (pt 1) : twoSpheres.S) ∈ discSet (A.center i) (A.ε i)

/-- **The stabilization point lies in a disc when the necks start at `s₀ = 1`**: it has
`|σ₋₁(e₁)| = 1`, and the necks cover `|σ₋₁| ≤ e^{-4π}` only. -/
theorem p1n_sigDisc_of_one (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) : P1NSigDisc A := by
  rcases A.cover (Sum.inl (pt 1)) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
  · refine ⟨i, ?_⟩
    rw [hx]
    refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · exact inl_pt_ne (by decide : (1 : Fin 3) ≠ 2) (hj.trans h)
    · exact Sum.inl_ne_inr (hj.trans h)
  · exfalso
    rw [NodalSurface.polar_eq, hA j] at hx
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h] at hx
      change (Sum.inl (pt 1) : S22) = holChartInl.symm _ at hx
      rw [nodeSec_holChartInl_symm] at hx
      have e : nodeU_chart (pt 1) = expPolar p := by
        rw [Sum.inl_injective hx]
        exact nodeU_chart.right_inv (mem_univ _)
      have hn : ‖nodeU_chart (pt 1)‖ = 1 := by
        change ‖stereoC (-1) (pt 1)‖ = 1
        simp [stereoC, pt]
      rw [e, norm_expPolar] at hn
      have hp1 : (0 : ℝ) < p.1 := by rw [h1 j] at hp; linarith
      have : Real.exp (-2 * Real.pi * p.1) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      linarith
    · rw [h] at hx
      change (Sum.inl (pt 1) : S22) = holChartInr.symm _ at hx
      rw [nodeSec_holChartInr_symm] at hx
      exact Sum.inl_ne_inr hx

/-- **Witness**: an atlas of the constant map `e₂` with the standard neck charts and gluing
data, in a disc of which the stabilization point lies. -/
theorem p1n_exists_atlas :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), IsStdNeck A ∧
      (∀ j, A.s0 j = 1) ∧ GlueCharts A ∧ NeckSmooth A ∧ Nonempty (GlueDataN A) ∧
      P1NSigDisc A := by
  obtain ⟨A, hA, h1, hG, hsm, hGl, -⟩ := saU_exists_glueAtlas_one (E := E2) (pt 2 : S2)
  exact ⟨A, hA, h1, hG, hsm, hGl, p1n_sigDisc_of_one hA h1⟩

/-- **The tuples of `H^{3,δ₀}_c` of the constant map with vanishing disc blocks lie in
`E_{u₀}`**, when the stabilization point lies in a disc. -/
theorem p1n_mem_p1NEu (hσ : P1NSigDisc A) {w : (blocks A δ h0 hmono) 0}
    (hw : w ∈ sectionSpace A δ h0 hmono) (hw0 : w.1 = 0) : w ∈ p1NEu hA δ h0 hmono := by
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := p1n_transfer hA δ h0 hmono hc hm hr hw0
  obtain ⟨i, hi⟩ := hσ
  exact (mem_p1NEu_iff hA δ h0 hmono).2 ⟨p1NLift ζ, h1, h2, h3, h4 i _ hi⟩

/-- They lie in `H^{3,δ₀}_c(u₀*TS²)` without the condition on the stabilization point. -/
theorem p1n_mem_p1NFu {w : (blocks A δ h0 hmono) 0}
    (hw : w ∈ sectionSpace A δ h0 hmono) (hw0 : w.1 = 0) : w ∈ p1NFu hA δ h0 hmono := by
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  obtain ⟨h1, h2, h3, -⟩ := p1n_transfer hA δ h0 hmono hc hm hr hw0
  exact (mem_p1NFu_iff hA δ h0 hmono).2 ⟨p1NLift ζ, h1, h2, h3⟩

/-- **The reinsertions `L_k x` lie in `E_{u₀}`.** -/
theorem p1n_saIns_mem (hG : GlueCharts A) (hσ : P1NSigDisc A)
    (k : Fin (Module.finrank ℝ E2)) (x : (Neck.scPair δ h0 hmono) 0) :
    saIns A δ h0 hmono (saSig_nonneg hG) 0 k x ∈ p1NEu hA δ h0 hmono :=
  p1n_mem_p1NEu hA δ h0 hmono hσ
    (saIns_mem_sectionSpace (saSig_nonneg hG) k hG (glSigma_spec hG) (saSig_far hG)
      (saSig_one hG) x) (saIns_fst δ h0 hmono (saSig_nonneg hG) 0 k x)

end GWMemoir
