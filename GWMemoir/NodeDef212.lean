import GWMemoir.NodeDef212Coord

/-!
# Definition 2.12, first two conditions, for the nodal family `a ↦ α_a`

Definition 2.12 of the Memoir asks, for a family `a ↦ α_a` over a `G`-invariant open
neighbourhood `O` of `0`, that

1. the set `U = {[α_a] | a ∈ O}` is open in the Deligne–Mumford space `N`;
2. `a ↦ [α_a]` induces a homeomorphism `G\O → U`;
3. every isomorphism `α_a → α_{a'}` comes from `G` (`memoir_definition_2_12_three_node`);
4. the partial Kodaira differentials are isomorphisms.

This file treats conditions 1 and 2 (and restates 3) for the family `a ↦ α_a`, `|a| < 1/2`, at
the node of `twoSpheres` (`nodeSa_family`), where `G = {1}`.

**The topology of `N` used here.**  The Deligne–Mumford topology of the Memoir (Theorem 2.2, the
basis `V(α, U, D, ε)` of Proposition 2.4) is not in the library.  We work on the part `N'` of the
set `N` of isomorphism classes of noded Riemann surfaces with four marked points made of

* the classes of the spheres `S(κ) = (S², j, (e₀, -e₂, e₂, χ⁻¹(κ)), ∅)`, `κ ∉ {0, 1}`, and
* the class of the nodal surface `twoSpheres` (the point `κ = 0`),

and give `N'` the topology of its cross-ratio coordinate `κ ∈ ℂ \ {1}` (`nodeDef212_chart`): this
is the classical identification of this part of `M̄_{0,4}` with `ℂ \ {1} ⊂ ℂP¹`.  That `κ` is a
coordinate (different `κ` give non-isomorphic surfaces) is `nodeDef212_cls_injective`.  The
comparison of this topology with the Memoir's basis `V(α, U, D, ε)` is not formalized here.

**Results.**  `[α_a] = [S(κ(c(a)))]` for `a ≠ 0` and `[α_0] = [twoSpheres]`
(`nodeDef212_family_eq`), so `p : a ↦ [α_a]` is the coordinate map `q(a) = κ(c(a))` of
`NodeDef212Coord`, read in `N'`; it is an open embedding (`nodeDef212_p_isOpenEmbedding`), which
gives conditions 1 and 2 (`memoir_definition_2_12_nodal_cr`).  Condition 4 is not treated here.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The set `N` of isomorphism classes -/

/-- Isomorphism of noded Riemann surfaces with four marked points, as a setoid. -/
def nodeDef212_setoid : Setoid (NodalSurface 4) where
  r α β := Nonempty (α.Iso β)
  iseqv := ⟨fun α => ⟨NodalSurface.Iso.refl α⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- **The set `N` of isomorphism classes** of noded Riemann surfaces with four marked points (the
underlying set of the Deligne–Mumford space). -/
def nodeDef212_N : Type 1 := Quotient nodeDef212_setoid

/-- The class `[α] ∈ N`. -/
def nodeDef212_class (α : NodalSurface 4) : nodeDef212_N := Quotient.mk _ α

lemma nodeDef212_class_eq_iff {α β : NodalSurface 4} :
    nodeDef212_class α = nodeDef212_class β ↔ Nonempty (α.Iso β) :=
  Quotient.eq (r := nodeDef212_setoid)

/-! ## 2. The normal forms `S(κ)` -/

/-- The marked points `e₀, -e₂, e₂, χ⁻¹(κ)`: in the coordinate `χ`, `1, ∞, 0, κ`. -/
def nodeDef212_pts (κ : ℂ) : Fin 4 → S2 := ![pt 0, -pt 2, pt 2, nodeU_chart.symm κ]

lemma nodeDef212_pts_injective {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    Injective (nodeDef212_pts κ) := by
  have d01 : pt 0 ≠ -pt 2 := pt_ne_neg 0
  have d02 : pt 0 ≠ pt 2 := pt0_ne_pt2
  have d12 : -pt 2 ≠ pt 2 := nodeSa_pt2_ne_neg.symm
  have d03 : pt 0 ≠ nodeU_chart.symm κ := by
    intro h; rw [← nodeSa_chi_symm_one] at h; exact h1 (nodeU_chart_symm_injective h).symm
  have d13 : -pt 2 ≠ nodeU_chart.symm κ := (nodeSa_chi_symm_ne κ).symm
  have d23 : pt 2 ≠ nodeU_chart.symm κ := by
    intro h; rw [← nodeSa_chi_symm_zero] at h; exact h0 (nodeU_chart_symm_injective h).symm
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h d01 | exact absurd h.symm d01
    | exact absurd h d02 | exact absurd h.symm d02
    | exact absurd h d12 | exact absurd h.symm d12
    | exact absurd h d03 | exact absurd h.symm d03
    | exact absurd h d13 | exact absurd h.symm d13
    | exact absurd h d23 | exact absurd h.symm d23

/-- **The normal form `S(κ) = (S², j, (e₀, -e₂, e₂, χ⁻¹(κ)), ∅)`**, `κ ∉ {0, 1}`: the Riemann
sphere with four marked points of cross-ratio `κ`. -/
def nodeDef212_sph (κ : ℂ) (h0 : κ ≠ 0) (h1 : κ ≠ 1) : NodalSurface 4 where
  S := S2
  j := jStd
  marked := ⟨nodeDef212_pts κ, nodeDef212_pts_injective h0 h1⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

/-- The normal form at a point `κ` of the coordinate line `ℂ \ {1}`: `S(κ)` for `κ ≠ 0`, and the
nodal surface `twoSpheres` at `κ = 0`. -/
def nodeDef212_std (κ : nodeDef212_K) : NodalSurface 4 :=
  if h : (κ : ℂ) = 0 then twoSpheres else nodeDef212_sph κ h κ.2

/-- `S_a` is the normal form `S(κ(c(a)))`. -/
lemma nodeDef212_surf_eq {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_surf a ha0 ha = nodeDef212_sph (nodeSa_kappa (nodeSa_c a))
      (nodeSa_kappa_ne_zero (nodeSa_c_ne_zero a) (by linarith [nodeSa_norm_c_lt ha0 ha]))
      (nodeSa_kappa_ne_one (nodeSa_norm_c_lt ha0 ha)) :=
  rfl

/-- **`α_a` is the normal form at its coordinate `q(a) = κ(c(a))`.** -/
theorem nodeDef212_family_eq (a : ball (0 : ℂ) (1 / 2)) :
    nodeSa_family a.1 (mem_ball_zero_iff.1 a.2) = nodeDef212_std (nodeDef212_q a) := by
  have ha := mem_ball_zero_iff.1 a.2
  by_cases h0 : a.1 = 0
  · have hq : (nodeDef212_q a : ℂ) = 0 := by
      rw [nodeDef212_q_apply, h0, nodeDef212_cc_zero, nodeDef212_kappa_zero]
    rw [nodeSa_family, dif_pos h0, nodeDef212_std, dif_pos hq]
  · have hq : (nodeDef212_q a : ℂ) ≠ 0 := by
      rw [nodeDef212_q_apply, nodeDef212_cc_of_ne h0]
      exact nodeSa_kappa_ne_zero (nodeSa_c_ne_zero _) (by linarith [nodeSa_norm_c_lt h0 ha])
    rw [nodeSa_family, dif_neg h0, nodeDef212_std, dif_neg hq, nodeDef212_surf_eq h0 ha]
    congr 1
    rw [nodeDef212_q_apply, nodeDef212_cc_of_ne h0]

/-! ## 3. The cross-ratio is a coordinate on the classes of the normal forms -/

/-- A sphere `S(κ)` is not isomorphic to the nodal surface `twoSpheres`. -/
theorem nodeDef212_sph_not_iso_twoSpheres {κ : ℂ} {h0 : κ ≠ 0} {h1 : κ ≠ 1}
    (f : (nodeDef212_sph κ h0 h1).Iso twoSpheres) : False := by
  have hmem : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  rw [← f.nodes] at hmem
  obtain ⟨p, hp, -⟩ := hmem
  exact hp

/-- **Isomorphic normal forms `S(κ) ≅ S(κ')` have `κ = κ'`**: an isomorphism keeps
`e₀, -e₂, e₂` in place, so it is the identity (`nodeSa_eq_id_of_fix`), and it maps `χ⁻¹(κ)` to
`χ⁻¹(κ')`. -/
theorem nodeDef212_sph_iso_eq {κ κ' : ℂ} {h0 : κ ≠ 0} {h1 : κ ≠ 1} {h0' : κ' ≠ 0} {h1' : κ' ≠ 1}
    (f : (nodeDef212_sph κ h0 h1).Iso (nodeDef212_sph κ' h0' h1')) : κ = κ' := by
  have hid : ∀ x, f.φ x = x :=
    nodeSa_eq_id_of_fix (ψ := f.φ) (f.marked 0) (f.marked 1) (f.marked 2) f.holo
  have h3 : f.φ (nodeU_chart.symm κ) = nodeU_chart.symm κ' := f.marked 3
  exact nodeU_chart_symm_injective ((hid _).symm.trans h3)

/-- The class of the normal form at `κ`. -/
def nodeDef212_cls (κ : nodeDef212_K) : nodeDef212_N := nodeDef212_class (nodeDef212_std κ)

/-- **Different points of the coordinate line give non-isomorphic surfaces.** -/
theorem nodeDef212_cls_injective : Injective nodeDef212_cls := by
  intro κ κ' h
  obtain ⟨f⟩ := nodeDef212_class_eq_iff.1 h
  unfold nodeDef212_std at f
  apply Subtype.ext
  by_cases h0 : (κ : ℂ) = 0 <;> by_cases h0' : (κ' : ℂ) = 0
  · rw [h0, h0']
  · rw [dif_pos h0, dif_neg h0'] at f
    exact (nodeDef212_sph_not_iso_twoSpheres f.symm).elim
  · rw [dif_neg h0, dif_pos h0'] at f
    exact (nodeDef212_sph_not_iso_twoSpheres f).elim
  · rw [dif_neg h0, dif_neg h0'] at f
    exact nodeDef212_sph_iso_eq f

/-- **The part `N' ⊂ N`**: the classes of the normal forms `S(κ)`, `κ ∉ {0, 1}`, and of
`twoSpheres`. -/
def nodeDef212_N' : Set nodeDef212_N := range nodeDef212_cls

/-- The cross-ratio identification `ℂ \ {1} ≃ N'`. -/
def nodeDef212_coord : nodeDef212_K ≃ nodeDef212_N' := Equiv.ofInjective _ nodeDef212_cls_injective

/-- **The topology of `N'`**: that of its cross-ratio coordinate `κ ∈ ℂ \ {1}` (see the module
docstring). -/
instance : TopologicalSpace nodeDef212_N' :=
  TopologicalSpace.induced nodeDef212_coord.symm inferInstance

/-- The cross-ratio chart `N' ≃ₜ ℂ \ {1}`. -/
def nodeDef212_chart : nodeDef212_N' ≃ₜ nodeDef212_K where
  toEquiv := nodeDef212_coord.symm
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    change Continuous nodeDef212_coord.symm.symm
    refine continuous_induced_rng.2 ?_
    rw [Equiv.self_comp_symm]
    exact continuous_id

lemma nodeDef212_chart_symm_apply (κ : nodeDef212_K) :
    ((nodeDef212_chart.symm κ : nodeDef212_N') : nodeDef212_N) = nodeDef212_cls κ := rfl

/-! ## 4. Conditions 1 and 2 of Definition 2.12 -/

/-- **The map `p : B_{1/2} → N'`, `a ↦ [α_a]`.** -/
def nodeDef212_p (a : ball (0 : ℂ) (1 / 2)) : nodeDef212_N' :=
  ⟨nodeDef212_class (nodeSa_family a.1 (mem_ball_zero_iff.1 a.2)), nodeDef212_q a,
    by rw [nodeDef212_family_eq]; rfl⟩

lemma nodeDef212_p_val (a : ball (0 : ℂ) (1 / 2)) :
    (nodeDef212_p a : nodeDef212_N) =
      nodeDef212_class (nodeSa_family a.1 (mem_ball_zero_iff.1 a.2)) :=
  rfl

/-- **`p` is the coordinate map `q(a) = κ(c(a))` read through the chart.** -/
theorem nodeDef212_p_eq : nodeDef212_p = nodeDef212_chart.symm ∘ nodeDef212_q := by
  funext a
  apply Subtype.ext
  rw [comp_apply, nodeDef212_chart_symm_apply, nodeDef212_p_val, nodeDef212_family_eq]
  rfl

/-- **`p : B_{1/2} → N'` is an open embedding.** -/
theorem nodeDef212_p_isOpenEmbedding : Topology.IsOpenEmbedding nodeDef212_p := by
  rw [nodeDef212_p_eq]
  exact nodeDef212_chart.symm.isOpenEmbedding.comp nodeDef212_q_isOpenEmbedding

/-- **The set `U = {[α_a] | |a| < 1/2}`.** -/
def nodeDef212_U : Set nodeDef212_N' := range nodeDef212_p

/-- **Definition 2.12, second condition**: `p` induces a homeomorphism `B_{1/2} → U` (`G = {1}`,
so `G\O = O = B_{1/2}`). -/
def nodeDef212_homeo : ball (0 : ℂ) (1 / 2) ≃ₜ nodeDef212_U :=
  nodeDef212_p_isOpenEmbedding.isEmbedding.toHomeomorph

lemma nodeDef212_homeo_apply (a : ball (0 : ℂ) (1 / 2)) :
    (nodeDef212_homeo a : nodeDef212_N') = nodeDef212_p a := rfl

/-- **The automorphism group `G` of `α_0 = twoSpheres` is trivial**, so `O = B_{1/2}` is
`G`-invariant and the family is `G`-equivariant for the trivial action. -/
theorem nodeDef212_G_trivial (g : twoSpheres.Iso twoSpheres) : g = NodalSurface.Iso.refl _ :=
  Subsingleton.elim _ _

/-- **Definition 2.12, conditions 1–3, for the family `a ↦ α_a` at the node of `twoSpheres`**
(with `N'` carrying the cross-ratio topology, see the module docstring; `G = {1}`):

1. `U = {[α_a] | |a| < 1/2}` is open in `N'`;
2. `a ↦ [α_a]` is a homeomorphism of `B_{1/2}` onto `U` (a topological embedding);
3. an isomorphism `α_a ≅ α_{a'}` forces `a = a'`, and every automorphism of `α_a` is the identity.

Condition 4 (the partial Kodaira differentials) is not treated here. -/
theorem memoir_definition_2_12_nodal_cr :
    (∀ g : twoSpheres.Iso twoSpheres, g = NodalSurface.Iso.refl _) ∧
    IsOpen nodeDef212_U ∧ Topology.IsEmbedding nodeDef212_p ∧
    ∀ {a a' : ℂ} (ha : ‖a‖ < 1 / 2) (ha' : ‖a'‖ < 1 / 2),
      (Nonempty ((nodeSa_family a ha).Iso (nodeSa_family a' ha')) → a = a') ∧
        ∀ f : (nodeSa_family a ha).Iso (nodeSa_family a ha), f = NodalSurface.Iso.refl _ :=
  ⟨nodeDef212_G_trivial, nodeDef212_p_isOpenEmbedding.isOpen_range,
    nodeDef212_p_isOpenEmbedding.isEmbedding,
    fun ha ha' => memoir_definition_2_12_three_node ha ha'⟩

/-- **The image `U` in the cross-ratio coordinate is `κ(B_{r₀})`**, `r₀ = e^{-2π(e² - e + 2)}`:
the classes `[S(κ)]` with `κ = -2ic/(1 - c²)`, `0 < |c| < r₀`, together with `[twoSpheres]`. -/
theorem nodeDef212_U_coord :
    ((↑) '' (nodeDef212_chart '' nodeDef212_U) : Set ℂ) = nodeSa_kappa '' ball 0 nodeDef212_r0 := by
  have h : nodeDef212_chart '' nodeDef212_U = range nodeDef212_q := by
    rw [nodeDef212_U, nodeDef212_p_eq, range_comp, ← image_comp, Homeomorph.self_comp_symm,
      image_id]
  rw [h, nodeDef212_range_q]

end GWMemoir
