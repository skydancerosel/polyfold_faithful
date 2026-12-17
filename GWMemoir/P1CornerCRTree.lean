import GWMemoir.NTChartEx
import GWMemoir.NTNodeMod

/-!
# The corner configuration on the chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68) and
Definition 1.2 (p. 3), for `M̄₀,₃(ℙ¹, 1)`: the nodal domain of the corner charts is the chain
`chain3` of three round spheres (components `0`, `1`, `2`):

* the **main** sphere `0` (the centre `ntCentre3` is the identity on it) carries the
  stabilization points `σ₁ = e₀`, `σ₂ = e₁` (`ntSig3`) and the nodal point `e₂`;
* the **ghost** `gA = 1` (constant `e₂`) carries the nodal points `e₂` (to the main sphere) and
  `-e₂` (to `gB`), and the marked point `z_k = e₀`;
* the **ghost** `gB = 2` (constant `e₂`) carries the nodal point `e₂` and the marked points
  `z_i = e₀`, `z_j = e₁`.

The marked points are part of the tree (`SphTree.marked`): `chain3` has the five points
`e₀, e₁ ∈ 0`, `e₀ ∈ 1`, `e₀, e₁ ∈ 2`; the points `σ₁, σ₂` are the first two, and the labels
`z₁, z₂, z₃` of `chain3Dom τ` are the last three (`chain3Lab = (3, 4, 2)`), relabelled by `τ`.
All of them lie on the equators `x₂ = 0`, off the nodal points and off every cap `ntCap a`,
`a > 0`.  The section space does not see the marked points.

The node `0` joins `e₂ ∈ 0` with `e₂ ∈ 1` (main–ghost), the node `1` joins `-e₂ ∈ 1` with
`e₂ ∈ 2` (ghost–ghost), as in `GWMemoir.NodeTwoSurf`.  The neck charts are `σ₋₁` (centred at
`e₂`) at the three points `e₂`, and `σ₁ = σ₋₁ ∘ r` at `-e₂ ∈ gA`, `r = ntFlip` the half-turn
about the first axis (`r(-e₂) = e₂`): the ghost–ghost node is the node of `twoSpheres`, its
`gA` side moved by `r`.

## Main results

* `p1ccr_main_eq`, `p1ccr_u_main`, `p1ccr_u_gA`, `p1ccr_u_gB`: the centre;
* `p1ccr_sig_eq`, `p1ccr_marked_gA`, `p1ccr_marked_gB`, `p1ccr_marked_not_nodal`,
  `p1ccr_marked_not_cap`, `p1ccr_dom_marked`, `p1ccr_dom_marked_comp`: the marked points;
* **`p1ccr_nodeX_zero`**, **`p1ccr_nodeY_zero`**, **`p1ccr_nodeX_one`**, **`p1ccr_nodeY_one`**:
  the necks `ntNodeX`, `ntNodeY` of the two nodes; `p1ccr_node_zero_main`,
  `p1ccr_node_one_ghost`: the node `0` is the main–ghost node, the node `1` the ghost–ghost node;
* **`p1ccr_hol_nodeX_one`** (the rotation `r` on `gA`), `p1ccr_hol_nodeX_zero`,
  `p1ccr_hol_nodeY_zero`, `p1ccr_hol_nodeY_one`: the neck charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. The centre -/

/-- The main components of the corner centre: the sphere `0`. -/
theorem p1ccr_main_eq : ntCentre3.main = {0} := rfl

/-- The centre is the identity on the main sphere. -/
theorem p1ccr_u_main : ntCentre3.u 0 = id :=
  NTCentre.std_u_main (Finset.mem_singleton_self 0)

/-- The centre is the constant `e₂` on the ghost `gA`. -/
theorem p1ccr_u_gA : ntCentre3.u 1 = fun _ => pt 2 :=
  ntCentre3.u_ghost (by decide)

/-- The centre is the constant `e₂` on the ghost `gB`. -/
theorem p1ccr_u_gB : ntCentre3.u 2 = fun _ => pt 2 :=
  ntCentre3.u_ghost (by decide)

/-! ## 2. The stabilization points and the marked points -/

/-- **The stabilization points are the marked points `e₀, e₁` of the main sphere.** -/
theorem p1ccr_sig_eq (l : Fin 2) :
    ntSig3 l = chain3.X.marked (Fin.castLE (by decide) l) ∧
      ntSig3 l = NTSph.comp 2 0 (pt (Fin.castSucc l)) := by
  fin_cases l <;> exact ⟨rfl, rfl⟩

/-- **The marked point `z_k` of the ghost `gA`**: `e₀ ∈ 1`. -/
theorem p1ccr_marked_gA : chain3.X.marked 2 = NTSph.comp 2 1 (pt 0) := rfl

/-- **The marked points `z_i, z_j` of the ghost `gB`**: `e₀, e₁ ∈ 2`. -/
theorem p1ccr_marked_gB :
    chain3.X.marked 3 = NTSph.comp 2 2 (pt 0) ∧ chain3.X.marked 4 = NTSph.comp 2 2 (pt 1) :=
  ⟨rfl, rfl⟩

/-- The marked points of `chain3` are not nodal. -/
theorem p1ccr_marked_not_nodal (i : Fin 5) : chain3.X.marked i ∉ chain3.X.nodalPts :=
  fun ⟨p, hp, hx⟩ => chain3.X.marked_not_nodal i p hp hx

/-- **The marked points of `chain3` lie off every cap of positive height.** -/
theorem p1ccr_marked_not_cap (i : Fin 5) {a : ℝ} (ha : 0 < a) (vb : Fin 3 × Bool) :
    chain3.X.marked i ∉ ntCap chain3 a vb :=
  nt_comp_not_mem_ntCap (T := chain3) (v := chain3V i)
    (by rw [nt_pt_coe2 (chain3Z_ne i), abs_zero]; exact ha) vb

/-- The marked point `l` of `chain3Dom τ` is the marked point `chain3Lab (τ l)` of `chain3`. -/
theorem p1ccr_dom_marked (τ : Equiv.Perm (Fin 3)) (l : Fin 3) :
    (chain3Dom τ).marked l = chain3.X.marked (chain3Lab (τ l)) := rfl

/-- **The labels of the corner**: in `chain3Dom τ` the marked point `l` lies on the ghost `gA`
(as `e₀`) if `τ l = 2`, and on the ghost `gB` (as `e₀` or `e₁`) otherwise. -/
theorem p1ccr_dom_marked_comp (τ : Equiv.Perm (Fin 3)) (l : Fin 3) :
    (τ l = 2 → (chain3Dom τ).marked l = NTSph.comp 2 1 (pt 0)) ∧
      (τ l = 0 → (chain3Dom τ).marked l = NTSph.comp 2 2 (pt 0)) ∧
      (τ l = 1 → (chain3Dom τ).marked l = NTSph.comp 2 2 (pt 1)) := by
  rw [p1ccr_dom_marked]
  refine ⟨fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/-! ## 3. The two nodes -/

/-- **The main–ghost node** `0` of `chain3`. -/
abbrev p1ccrMG : Fin chain3.k := (0 : Fin 2)

/-- **The ghost–ghost node** `1` of `chain3`. -/
abbrev p1ccrGG : Fin chain3.k := (1 : Fin 2)

section Nodes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} (A : SectionAtlas (E := E) chain3.X (fun _ => q))

/-- The ends of the node `0`: `e₂ ∈ 0` and `e₂ ∈ 1`. -/
theorem p1ccr_ends_zero : chain3.ends p1ccrMG = ((0, true), (1, true)) := rfl

/-- The ends of the node `1`: `-e₂ ∈ 1` and `e₂ ∈ 2`. -/
theorem p1ccr_ends_one : chain3.ends p1ccrGG = ((1, false), (2, true)) := rfl

/-- **The first neck of the node `0` is at `e₂` of the main sphere.** -/
theorem p1ccr_nodeX_zero : A.node (ntNodeX A p1ccrMG) = NTSph.comp chain3.k 0 (pt 2) :=
  ntNodeX_spec A p1ccrMG

/-- **The second neck of the node `0` is at `e₂` of the ghost `gA`.** -/
theorem p1ccr_nodeY_zero : A.node (ntNodeY A p1ccrMG) = NTSph.comp chain3.k 1 (pt 2) :=
  ntNodeY_spec A p1ccrMG

/-- **The first neck of the node `1` is at `-e₂` of the ghost `gA`.** -/
theorem p1ccr_nodeX_one : A.node (ntNodeX A p1ccrGG) = NTSph.comp chain3.k 1 (-pt 2) :=
  ntNodeX_spec A p1ccrGG

/-- **The second neck of the node `1` is at `e₂` of the ghost `gB`.** -/
theorem p1ccr_nodeY_one : A.node (ntNodeY A p1ccrGG) = NTSph.comp chain3.k 2 (pt 2) :=
  ntNodeY_spec A p1ccrGG

/-- **The node `0` is the main–ghost node**: its first end lies on the main sphere, its second
on a ghost. -/
theorem p1ccr_node_zero_main :
    (NTSph.proj chain3.k (A.node (ntNodeX A p1ccrMG))).1 ∈ ntCentre3.main ∧
      (NTSph.proj chain3.k (A.node (ntNodeY A p1ccrMG))).1 ∉ ntCentre3.main := by
  rw [p1ccr_nodeX_zero, p1ccr_nodeY_zero, NTSph.proj_comp, NTSph.proj_comp]
  exact ⟨Finset.mem_singleton_self 0, by rw [p1ccr_main_eq, Finset.mem_singleton]; decide⟩

/-- **The node `1` is the ghost–ghost node**: both ends lie on ghosts. -/
theorem p1ccr_node_one_ghost :
    (NTSph.proj chain3.k (A.node (ntNodeX A p1ccrGG))).1 ∉ ntCentre3.main ∧
      (NTSph.proj chain3.k (A.node (ntNodeY A p1ccrGG))).1 ∉ ntCentre3.main := by
  rw [p1ccr_nodeX_one, p1ccr_nodeY_one, NTSph.proj_comp, NTSph.proj_comp]
  exact ⟨by rw [p1ccr_main_eq, Finset.mem_singleton]; decide,
    by rw [p1ccr_main_eq, Finset.mem_singleton]; decide⟩

/-! ### The neck charts -/

variable {A} (hA : chain3.IsStdNeck A)
include hA

/-- The neck chart at `ntNodeX A p1ccrMG` is `σ₋₁` on the main sphere. -/
theorem p1ccr_hol_nodeX_zero (z : S2) :
    A.hol (ntNodeX A p1ccrMG) (NTSph.comp chain3.k 0 z) = holChart (-1) (by norm_num) z := by
  rw [hA, ntNodeX_spec, SphTree.nodeChart_endPt]
  exact NTSph.liftChart_apply (k := chain3.k) (v := 0) (φ := ntSgnHol true) z

/-- The neck chart at `ntNodeY A p1ccrMG` is `σ₋₁` on the ghost `gA`. -/
theorem p1ccr_hol_nodeY_zero (z : S2) :
    A.hol (ntNodeY A p1ccrMG) (NTSph.comp chain3.k 1 z) = holChart (-1) (by norm_num) z := by
  rw [hA, ntNodeY_spec, SphTree.nodeChart_endPt]
  exact NTSph.liftChart_apply (k := chain3.k) (v := 1) (φ := ntSgnHol true) z

/-- **The rotation `r` on the ghost `gA`**: the neck chart at `ntNodeX A p1ccrGG` (at `-e₂` of
`gA`) is `σ₋₁ ∘ r`, `r = ntFlip` the half-turn about the first axis, with `r(-e₂) = e₂`. -/
theorem p1ccr_hol_nodeX_one (z : S2) :
    A.hol (ntNodeX A p1ccrGG) (NTSph.comp chain3.k 1 z) =
        holChart (-1) (by norm_num) (rotS ntFlip z) ∧
      rotS ntFlip (-pt 2) = pt 2 := by
  refine ⟨?_, ntFlip_rotS_neg_pt2⟩
  rw [hA, ntNodeX_spec, SphTree.nodeChart_endPt]
  exact (NTSph.liftChart_apply (k := chain3.k) (v := 1) (φ := ntSgnHol false) z).trans
    (nt_holChart_one_eq_rot z)

/-- The neck chart at `ntNodeY A p1ccrGG` is `σ₋₁` on the ghost `gB`. -/
theorem p1ccr_hol_nodeY_one (z : S2) :
    A.hol (ntNodeY A p1ccrGG) (NTSph.comp chain3.k 2 z) = holChart (-1) (by norm_num) z := by
  rw [hA, ntNodeY_spec, SphTree.nodeChart_endPt]
  exact NTSph.liftChart_apply (k := chain3.k) (v := 2) (φ := ntSgnHol true) z

end Nodes

end GWMemoir
