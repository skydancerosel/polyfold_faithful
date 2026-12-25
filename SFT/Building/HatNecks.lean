import SFT.Building.HatRetraction
import SFT.Building.BuildingGlue

/-!
# The necks of the glued building and the hat retraction over the gluing domain

Compare Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 11.2 and 13.

`BuildingGlue.lean` glues a building with the discs `𝔅` of `BuildingDisks`, the gluing parameters `glPar x p` and the map `glueMap`. Here the same discs and parameters are used for
the forms.

* **`BuildingDisks.necks`**: the necks at all nodal pairs, with the discs of `𝔅` (`necks_φ`); at an interface pair `(z, z')` the first point is `z`, in the lower floor
  (`necks_iface`), and at a nodal pair inside a floor the points are not punctures (`necks_node`).
* **`hatDom`**: the points of `glueDom` with `|a_e| < 1/4` at the nodal pairs inside the floors; `isRelOpen_hatDom`. At the interface pairs `|a_z| < 1/4` holds on `glueDom`.
* **`hatPar x`**: the parameters `p ↦ glPar x p`; `isScSmooth_hatPar`, `hatPar_mem`, `hatPar_iface_eq_zero_iff`.
* **`isStrongBundleRetraction_hatPar`**: `(x, ξ) ↦ (r(x), ρ_{a(r(x))} ξ)` is a strong bundle retraction for every sc-smooth retraction `r` with domain in `hatDom`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc IsCutoff)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The necks -/

section Necks

variable (hB : B.IsBuilding 3 (δ.δ 0).δ)

include hB in
/-- The order of the two points of a nodal pair: at an interface pair the point of the lower floor comes first. -/
theorem exists_ordered_pair (p : (NodedSurface.sigma Y).nodes) : ∃ z : (NodedSurface.sigma Y).S × (NodedSurface.sigma Y).S,
    p.1 = s(z.1, z.2) ∧ (B.IsIface z.1 z.2 ∨ z.1 ∉ B.punct ∧ z.2 ∉ B.punct) := by
  obtain ⟨p, hp⟩ := p
  induction p using Sym2.ind with
  | _ x y =>
    have hsw : s(y, x) ∈ (NodedSurface.sigma Y).nodes := Sym2.eq_swap ▸ hp
    rcases hB.floor_node x y hp with h | h | h
    · refine ⟨(x, y), rfl, Or.inr ?_⟩
      have hx : x ∉ B.punct := by
        rintro ((h4 | ⟨w, h4⟩) | (h4 | ⟨w, h4⟩))
        · exact Set.disjoint_left.1 hB.free_nodal (Or.inr h4) ⟨_, hp, Sym2.mem_mk_left _ _⟩
        · have h8 := nodes_unique hp h4.1
          have := h4.2
          rw [← h8] at this; omega
        · exact Set.disjoint_left.1 hB.free_nodal (Or.inl (Or.inl h4)) ⟨_, hp, Sym2.mem_mk_left _ _⟩
        · have h8 := nodes_unique hp (Sym2.eq_swap ▸ h4.1)
          have := h4.2
          rw [← h8] at this; omega
      exact ⟨hx, (notMem_punct_of_node hB hp hx).1⟩
    · exact ⟨(x, y), rfl, Or.inl h⟩
    · exact ⟨(y, x), Sym2.eq_swap, Or.inl h⟩

/-- The two points of a nodal pair; at an interface pair the point of the lower floor comes first. -/
def nodePair (p : (NodedSurface.sigma Y).nodes) : (NodedSurface.sigma Y).S × (NodedSurface.sigma Y).S := (exists_ordered_pair hB p).choose

theorem nodePair_eq (p : (NodedSurface.sigma Y).nodes) : p.1 = s((nodePair hB p).1, (nodePair hB p).2) := (exists_ordered_pair hB p).choose_spec.1

theorem nodePair_cases (p : (NodedSurface.sigma Y).nodes) :
    B.IsIface (nodePair hB p).1 (nodePair hB p).2 ∨ (nodePair hB p).1 ∉ B.punct ∧ (nodePair hB p).2 ∉ B.punct := (exists_ordered_pair hB p).choose_spec.2

/-- The point `(p, true)` is the first, `(p, false)` the second one of the pair `p`. -/
def nodePt (q : (NodedSurface.sigma Y).nodes × Bool) : (NodedSurface.sigma Y).S := if q.2 then (nodePair hB q.1).1 else (nodePair hB q.1).2

theorem nodePt_mem (q : (NodedSurface.sigma Y).nodes × Bool) : nodePt hB q ∈ q.1.1 := by
  obtain ⟨p, b⟩ := q
  have h2 := nodePair_eq hB p
  cases b
  · exact h2 ▸ Sym2.mem_mk_right _ _
  · exact h2 ▸ Sym2.mem_mk_left _ _

theorem nodePt_injective : Injective (nodePt hB) := by
  have hne : ∀ p, (nodePair hB p).1 ≠ (nodePair hB p).2 := fun p h =>
    (NodedSurface.sigma Y).not_diag p.1 p.2 (by rw [nodePair_eq hB p]; exact Sym2.mk_isDiag_iff.2 h)
  rintro ⟨p, b⟩ ⟨p', b'⟩ h
  obtain rfl : p = p' := Subtype.ext ((NodedSurface.sigma Y).disjoint p.1 p.2 p'.1 p'.2 _ (nodePt_mem hB (p, b)) (h ▸ nodePt_mem hB (p', b')))
  cases b <;> cases b'
  · rfl
  · exact absurd h.symm (hne p)
  · exact absurd h (hne p)
  · rfl

theorem nodePt_nodal (q : (NodedSurface.sigma Y).nodes × Bool) : nodePt hB q ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, q.1.2, nodePt_mem hB q⟩

/-- **The necks of the glued building**: all nodal pairs, with the discs of `𝔅`. -/
def BuildingDisks.necks (𝔅 : BuildingDisks B) : (endSystem δ hB).Necks (NodedSurface.sigma Y).nodes where
  pt := nodePt hB
  φ q := 𝔅.chart (nodePt hB q)
  mem q := (mem_pts_iff hB).2 (Or.inr (nodePt_nodal hB q))
  disk q := 𝔅.isDisk hB ((mem_pts_iff hB).2 (Or.inr (nodePt_nodal hB q)))
  weight p m := by
    change (δ.δ m).δ (B.orbit (nodePair hB p).2) = (δ.δ m).δ (B.orbit (nodePair hB p).1)
    rcases nodePair_cases hB p with h | h
    · rw [hB.orbit_iface _ _ h]
    · rw [(hB.orbit_none _).2 h.1, (hB.orbit_none _).2 h.2]
  disj q q' h := 𝔅.disjoint_disc (Or.inr (nodePt_nodal hB q)) (Or.inr (nodePt_nodal hB q')) ((nodePt_injective hB).ne h)

variable (𝔅 : BuildingDisks B)

/-- The discs are those of `𝔅`. -/
theorem necks_φ (q : (NodedSurface.sigma Y).nodes × Bool) : (𝔅.necks hB).φ q = 𝔅.chart ((𝔅.necks hB).pt q) := rfl

theorem necks_pair (p : (NodedSurface.sigma Y).nodes) : p.1 = s((𝔅.necks hB).pt (p, true), (𝔅.necks hB).pt (p, false)) := nodePair_eq hB p

/-- **At an interface pair the first point is the one of the lower floor.** -/
theorem necks_iface (z : IfacePair B) : (𝔅.necks hB).pt (⟨s(z.1.1, z.1.2), z.2.1⟩, true) = z.1.1 ∧
    (𝔅.necks hB).pt (⟨s(z.1.1, z.1.2), z.2.1⟩, false) = z.1.2 := by
  set p : (NodedSurface.sigma Y).nodes := ⟨s(z.1.1, z.1.2), z.2.1⟩ with hp
  have h1 : s(z.1.1, z.1.2) = s((nodePair hB p).1, (nodePair hB p).2) := nodePair_eq hB p
  change (nodePair hB p).1 = z.1.1 ∧ (nodePair hB p).2 = z.1.2
  rcases Sym2.eq_iff.1 h1 with h | h
  · exact ⟨h.1.symm, h.2.symm⟩
  · exfalso
    rcases nodePair_cases hB p with h2 | h2
    · have h3 := h2.2
      have h4 := z.2.2
      rw [h.1, h.2] at h4; omega
    · exact h2.2 (h.1 ▸ Or.inl (Or.inr ⟨_, z.2⟩))

/-- **At a nodal pair inside a floor the two points are not punctures.** -/
theorem necks_node (e : FloorNode B) (b : Bool) : (𝔅.necks hB).pt (⟨e.1, e.2.1⟩, b) ∉ B.punct := e.2.2 _ (nodePt_mem hB (⟨e.1, e.2.1⟩, b))

include hB in
/-- Every nodal pair is an interface pair or a nodal pair inside a floor. -/
theorem nodes_cases (p : (NodedSurface.sigma Y).nodes) : (∃ z : IfacePair B, p = ⟨s(z.1.1, z.1.2), z.2.1⟩) ∨ ∃ e : FloorNode B, p = ⟨e.1, e.2.1⟩ := by
  rcases nodePair_cases hB p with h | h
  · exact Or.inl ⟨⟨nodePair hB p, h⟩, Subtype.ext (nodePair_eq hB p)⟩
  · refine Or.inr ⟨⟨p.1, p.2, fun y hy => ?_⟩, rfl⟩
    rw [nodePair_eq hB p] at hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [h.1, h.2]

end Necks

/-! ## 2. The gluing parameters -/

section Params

instance : Fintype (NodedSurface.sigma Y).nodes := (NodedSurface.sigma Y).finite_nodes.fintype

variable (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The domain for the forms**: the points of `glueDom` with `|a_e| < 1/4` at the nodal pairs inside the floors. -/
def hatDom : Set ((GSp δ hB N) 0) := glueDom hB ∩ {x | ∀ e, ‖x.2.1 e‖ < 1 / 4}

theorem hatDom_subset : hatDom (N := N) hB ⊆ glueDom hB := inter_subset_left

/-- **It is relatively open in the partial quadrant `{r ≥ 0}`.** -/
theorem isRelOpen_hatDom : IsRelOpenInQuadrant (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} (hatDom hB) := by
  have h1 : Continuous fun x : (GSp δ hB N) 0 => x.2.1 := continuous_fst.comp continuous_snd
  have h2 : {x : (GSp δ hB N) 0 | ∀ e, ‖x.2.1 e‖ < 1 / 4} = ⋂ e, {x | ‖x.2.1 e‖ < 1 / 4} := by ext; simp
  have h3 : IsOpen {x : (GSp δ hB N) 0 | ∀ e, ‖x.2.1 e‖ < 1 / 4} :=
    h2.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun e => isOpen_lt ((continuous_apply e).comp h1).norm continuous_const)
  refine ⟨(isRelOpen_glueDom hB).isPartialQuadrant, glueOpen hB ∩ {x | ∀ e, ‖x.2.1 e‖ < 1 / 4}, (isOpen_glueOpen hB).inter h3, ?_⟩
  rw [hatDom, glueDom, inter_right_comm]

variable {hB}

/-- The domain contains the points with `r = 0`, `a = 0`. -/
theorem mem_hatDom_zero (v : (ZSp δ hB N) 0) : (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0) ∈ hatDom hB :=
  ⟨mem_glueDom_zero (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v, fun e => by
    change ‖(0 : FloorNode B → ℂ) e‖ < _
    rw [Pi.zero_apply, norm_zero]; norm_num⟩

/-- **The gluing parameters** `a(x) = (glPar x p)_p` at all nodal pairs. -/
def hatPar (x : (GSp δ hB N) 0) (p : (NodedSurface.sigma Y).nodes) : ℂ := glPar x p.1

theorem hatPar_iface (x : (GSp δ hB N) 0) (z : IfacePair B) :
    hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩ = parGl (perOf B z.1.1) (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) := glPar_iface x z

theorem hatPar_node (x : (GSp δ hB N) 0) (e : FloorNode B) : hatPar x ⟨e.1, e.2.1⟩ = x.2.1 e := glPar_node x e

/-- At an interface pair the parameter is zero if and only if `r_m = 0`. -/
theorem hatPar_iface_eq_zero_iff {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (z : IfacePair B) :
    hatPar x ⟨s(z.1.1, z.1.2), z.2.1⟩ = 0 ↔ x.1 (ifaceIdx hB z) = 0 := glPar_iface_eq_zero_iff hx z

/-- **On `hatDom` all gluing parameters satisfy `|a_p| < 1/4`.** -/
theorem hatPar_mem {x : (GSp δ hB N) 0} (hx : x ∈ hatDom hB) : hatPar x ∈ EndSystem.polydisc (NodedSurface.sigma Y).nodes := fun p => by
  rcases nodes_cases hB p with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · rw [hatPar_iface]
    exact norm_orbitGluing_lt (perOf_pos _) (lengthDomain_of_mem hx.1 z) _
  · rw [hatPar_node]; exact hx.2 e

/-- **The gluing parameters are sc-smooth**, also at `r = 0`. -/
theorem isScSmooth_hatPar : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ((NodedSurface.sigma Y).nodes → ℂ)) (glueOpen hB) hatPar := by
  have hd : IsScDomain (GSp δ hB N) (glueOpen hB) := isScDomain_open (isOpen_glueOpen hB)
  classical
  let S : (NodedSurface.sigma Y).nodes → ℂ →L[ℝ] ((NodedSurface.sigma Y).nodes → ℂ) := fun p => ContinuousLinearMap.single ℝ (fun _ => ℂ) p
  have h1 : hatPar (hB := hB) (N := N) = fun x => ∑ p, S p (glPar x p.1) := by
    funext x p
    simp only [S, Finset.sum_apply, ContinuousLinearMap.single_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  rw [h1]
  exact IsScSmooth.finsetSum (F := ScBanach.const ((NodedSurface.sigma Y).nodes → ℂ)) hd Finset.univ fun p _ =>
    isScSmooth_contDiffOn_comp hd (isScSmooth_glPar p.1) isOpen_univ (S p).contDiff.contDiffOn fun _ _ => mem_univ _

variable (𝔅 : BuildingDisks B) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {β : ℝ → ℝ} (hβ : IsCutoff β)
  {ι : Type} [Fintype ι] (e : Cx V ≃L[ℝ] (ι → ℝ))

/-- **The hat retraction over the gluing domain**: `(x, ξ) ↦ (r(x), ρ_{a(r(x))} ξ)`, with the discs and the gluing parameters of the glued building, is a strong bundle retraction for
every sc-smooth retraction `r` with domain in `hatDom`. -/
theorem isStrongBundleRetraction_hatPar {C : Set ((GSp δ hB N) 0)} (r : ScRetraction (GSp δ hB N) C) (hr : r.U ⊆ hatDom hB) :
    IsStrongBundleRetraction (E := GSp δ hB N) (F := ((endSystem δ hB).cxBundle V).sp 2 le_rfl) r.U
      fun y => (r y.1, (𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle V) le_rfl e hβ (hatPar (r y.1)) 0 y.2) :=
  (𝔅.necks hB).isStrongBundleRetraction_hat le_rfl e hβ (fun _ _ _ => rfl) r
    (IsScSmooth.of_subset r.isScDomain (hr.trans fun _ hx => hx.1.1) isScSmooth_hatPar) fun _ hx => hatPar_mem (hr hx)

end Params

end SFT
