import GWMemoir.P1OffStrata
import GWMemoir.P1CornerAutDom

/-!
# Isomorphisms of the nodal domains at `D₁₂₃`: a Möbius map on the main sphere and a fixed scaling
on the ghost

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.15 and
Theorem 3.13 (pp. 70–72), for the charts `T` at `D₁₂₃` (`p1t1Unif`, ghost labels at `χ⁻¹(λ)`,
`-e₂`, `χ⁻¹(λκ)`, node at `e₂`, i.e. `χ = 0`) and the corner charts (`p1CornerUnif`) of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

## Two nodal domains at `D₁₂₃`

An isomorphism `f : p1TripDom0F λ κ ≅ p1TripDom0F λ' κ'` (the forgetful nodal domains of two
charts `T`, `T'` over `a = 0`) has `κ = κ'` (`p1off_coreT0_T0`), and:

* on the ghost it is the scaling `S_μ : χ ↦ μχ`, `μ = λ'/λ` (**`p1off2_T0_ghost`**): `f ∘ S_μ⁻¹`
  read on the ghost fixes `χ⁻¹(λ')`, `χ⁻¹(λ'κ)` and `χ⁻¹(0)`, so it is the identity
  (`p1ca_id_of_fix3`).  The factor `μ` depends only on the two charts; for `λ' = λ` the
  isomorphism is the identity on the ghost (**`p1off2_T0_ghost_same`**);
* on the main sphere it is a `j`-holomorphic diffeomorphism fixing the nodal point `e₂`
  (**`p1off2_T0_main`**, `p1off2RestrL`).

## A nodal domain at `D₁₂₃` against the corner type `01`

An isomorphism `p1TripDom0F λ κ ≅ p1CDom01 a` (labelling `τ_{s'}`) relates the ghost
cross-ratios: `κ/(κ - 1) = K_{s'}(c(a), 0)` (**`p1off2_T0_C01_cr`**).  So the transition between
a chart `T` and a corner chart over `a = 0` matches the parameter `κ₀ + λ` of `T` with the
gluing parameter `a₂` of the corner chart through this equation.

## The region condition `P1crsGhostFar` and the corner regions

The values `K_{s'}(c, 0)`, `|c| ≤ 1/32`, of the corner charts lie in the three regions
`p1crsReg s'` (`p1crsK_reg`), and the ghost cross-ratios of charts `T` with `P1crsGhostFar` lie
outside the `1/12`-neighbourhoods of them.  For `κ = -3/7` the ghost cross-ratio is
`κ/(κ - 1) = 3/10`: neither `P1crsGhostFar κ` nor `p1crsReg s' (3/10)` holds
(**`p1off2_gap`**).  The object of `D₁₂₃` with this ghost cross-ratio is the object of no chart
`T` with `P1crsGhostFar` on its parameter region and of no corner chart over `a₁ = 0`
(**`p1off2_gap_not_C01`**), so a family whose charts reach all of `D₁₂₃` has charts `T` without
`P1crsGhostFar`, and then the overlap of `T` with the corner charts can contain points over
`a = 0`.

## Main results

* `p1off2ScIso μ`: the scaling `χ ↦ μχ` as an automorphism of the sphere, `p1off2Sc_chi`,
  `p1off2Sc_neg`;
* `p1off2_mapsTo_inl`, `p1off2RestrL`, `p1off2RestrL_holo`: a diffeomorphism of `S² ⊔ S²`
  read on the first sphere;
* **`p1off2_T0_ghost`**, **`p1off2_T0_ghost_same`**, **`p1off2_T0_main`**;
* **`p1off2_T0_C01_cr`**; **`p1off2_gap`**, **`p1off2_gap_not_C01`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The scaling `χ ↦ μχ` -/

section Sc

variable {μ : ℂ} (hμ : μ ≠ 0)

lemma p1off2_hd1 (hμ : μ ≠ 0) : (0 : ℂ) * 0 - 1 * μ ≠ 0 := by
  rw [zero_mul, one_mul, zero_sub]; exact neg_ne_zero.2 hμ

lemma p1off2_hd2 : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num

/-- The Möbius map `χ ↦ 1/(μχ)`. -/
def p1off2InvSc : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p := 0) (q := 1) (r := μ) (t := 0) hμ (p1off2_hd1 hμ)

/-- The Möbius map `χ ↦ 1/χ`. -/
def p1off2Inv : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p := 0) (q := 1) (r := 1) (t := 0) one_ne_zero p1off2_hd2

/-- **The scaling `S_μ : χ ↦ μχ`** as an automorphism of the sphere: `χ ↦ 1/(μχ)` followed by
`χ ↦ 1/χ`. -/
def p1off2ScIso : p1crsSph0.Iso p1crsSph0 :=
  (p1crsIso0 (p1off2InvSc hμ) fun y => (nodeSaMfd_mob_smooth hμ (p1off2_hd1 hμ) y).2).trans
    (p1crsIso0 p1off2Inv fun y => (nodeSaMfd_mob_smooth one_ne_zero p1off2_hd2 y).2)

lemma p1off2ScIso_apply (y : S2) :
    (p1off2ScIso hμ).φ y = nodeSaMfd_mob 0 1 1 0 (nodeSaMfd_mob 0 1 μ 0 y) := rfl

/-- `S_μ(χ⁻¹ z) = χ⁻¹(μ z)`. -/
theorem p1off2Sc_chi (z : ℂ) :
    (p1off2ScIso hμ).φ (nodeU_chart.symm z) = nodeU_chart.symm (μ * z) := by
  rw [p1off2ScIso_apply]
  by_cases hz : z = 0
  · subst hz
    rw [nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _) (by rw [nodeSa_chi_chi_symm]; simp),
      nodeSaMfd_mob_neg, mul_zero, zero_div]
  · have h1 : nodeU_chart (nodeU_chart.symm z) ≠ -0 / μ := by
      rw [nodeSa_chi_chi_symm, neg_zero, zero_div]; exact hz
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) h1, nodeSaMfd_F, nodeSa_chi_chi_symm]
    have h2 : nodeU_chart (nodeU_chart.symm ((0 * z + 1) / (μ * z + 0))) ≠ -0 / 1 := by
      rw [nodeSa_chi_chi_symm, neg_zero, zero_div, zero_mul, zero_add, add_zero]
      exact one_div_ne_zero (mul_ne_zero hμ hz)
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) h2, nodeSaMfd_F, nodeSa_chi_chi_symm]
    congr 1
    field_simp
    ring

/-- `S_μ(-e₂) = -e₂`. -/
theorem p1off2Sc_neg : (p1off2ScIso hμ).φ (-pt 2) = -pt 2 := by
  rw [p1off2ScIso_apply, nodeSaMfd_mob_neg, zero_div]
  exact nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _) (by rw [nodeSa_chi_chi_symm]; simp)

/-- `S_μ⁻¹(χ⁻¹(μ z)) = χ⁻¹ z`. -/
theorem p1off2Sc_symm_chi (z : ℂ) :
    (p1off2ScIso hμ).φ.symm (nodeU_chart.symm (μ * z)) = nodeU_chart.symm z := by
  rw [← p1off2Sc_chi hμ z]
  exact (p1off2ScIso hμ).φ.symm_apply_apply _

/-- `S_1` is the identity. -/
theorem p1off2Sc_one (y : S2) : (p1off2ScIso one_ne_zero).φ y = y := by
  by_cases hy : y = -pt 2
  · rw [hy]; exact p1off2Sc_neg one_ne_zero
  · rw [← nodeSa_chi_symm_chi hy, p1off2Sc_chi, one_mul]

end Sc

/-! ## 2. A diffeomorphism of `S² ⊔ S²` read on the first sphere -/

section RestrL

variable (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S22 S22 ∞) {p p' : S2}
  (h : g (Sum.inl p) = Sum.inl p')

/-- A continuous map of `S² ⊔ S²` sending one point of the first sphere into the first sphere
maps the first sphere into itself. -/
lemma p1off2_mapsTo_inl {f : S22 → S22} (hf : Continuous f) {p p' : S2}
    (h : f (Sum.inl p) = Sum.inl p') (x : S2) : ∃ y, f (Sum.inl x) = Sum.inl y := by
  have hc : IsPreconnected (f '' range (Sum.inl : S2 → S22)) :=
    (isConnected_range continuous_inl).isPreconnected.image _ hf.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inl p') ⟨_, ⟨p, rfl⟩, h⟩
  rw [connectedComponent_inl] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy.symm⟩

include h

lemma p1off2_g_inl (x : S2) : g (Sum.inl x) = Sum.inl (nodeU_prL (g (Sum.inl x))) := by
  obtain ⟨y, hy⟩ := p1off2_mapsTo_inl g.continuous h x
  rw [hy]; rfl

lemma p1off2_symm_inl : g.symm (Sum.inl p') = Sum.inl p := by
  rw [← h]; exact g.symm_apply_apply _

/-- **The diffeomorphism `g` of `S² ⊔ S²`, with `g(inl p) = inl p'`, read on the first
sphere.** -/
def p1off2RestrL : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prL (g (Sum.inl x))
  invFun x := nodeU_prL (g.symm (Sum.inl x))
  left_inv x := by
    simp only
    rw [← p1off2_g_inl g h x]
    exact congrArg nodeU_prL (g.symm_apply_apply (Sum.inl x))
  right_inv x := by
    simp only
    rw [← p1off2_g_inl g.symm (p1off2_symm_inl g h) x]
    exact congrArg nodeU_prL (g.apply_symm_apply (Sum.inl x))
  contMDiff_toFun := nodeU_contMDiff_prL.comp (g.contMDiff.comp ContMDiff.inl)
  contMDiff_invFun := nodeU_contMDiff_prL.comp (g.symm.contMDiff.comp ContMDiff.inl)

lemma p1off2RestrL_apply (x : S2) : p1off2RestrL g h x = nodeU_prL (g (Sum.inl x)) := rfl

/-- `g(inl x) = inl (g_L x)`. -/
lemma p1off2RestrL_spec (x : S2) : g (Sum.inl x) = Sum.inl (p1off2RestrL g h x) :=
  p1off2_g_inl g h x

variable (hg : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x).comp (twoSpheres.j.J x) =
  (twoSpheres.j.J (g x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x))
include hg

/-- **The restriction to the first sphere is `j`-holomorphic.** -/
theorem p1off2RestrL_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1off2RestrL g h) x).comp (jStdMap x) =
      (jStdMap (p1off2RestrL g h x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1off2RestrL g h) x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (g (Sum.inl x)) :=
    (nodeU_contMDiff_prL _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => g (Sum.inl y)) x :=
    ((g.contMDiff.comp ContMDiff.inl) x).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1off2RestrL g h) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inl x) := by
    have e : (p1off2RestrL g h : S2 → S2) = nodeU_prL ∘ fun y : S2 => g (Sum.inl y) := rfl
    rw [e]
    erw [mfderiv_comp x hd1 hd2]
    have e2 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) (g : S22 → S22) x
    have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (g (Sum.inl x)) =
        ContinuousLinearMap.id ℝ E2 := by
      rw [p1off2_g_inl g h x]; exact nodeU_mfderiv_prL _
    erw [e3, ContinuousLinearMap.id_comp]
    exact e2.symm
  have h' := hg (Sum.inl x)
  rw [p1off2_g_inl g h x] at h'
  rw [hD]
  exact h'

end RestrL

/-! ## 3. Two nodal domains at `D₁₂₃` -/

section T0

variable {l κ l' κ' : ℂ} (hl : P1TripLam l κ) (hl' : P1TripLam l' κ')

/-- The factor `μ = λ'/λ` is not zero. -/
lemma p1off2_ratio_ne {l κ l' κ' : ℂ} (hl : P1TripLam l κ) (hl' : P1TripLam l' κ') :
    l' / l ≠ 0 :=
  div_ne_zero (p1tco_lam_ne_zero hl') (p1tco_lam_ne_zero hl)

/-- The three labels on the ghost of `p1TripDom0F` and their images. -/
lemma p1off2_T0_marked (f : (p1TripDom0F l κ hl).Iso (p1TripDom0F l' κ' hl')) (i : Fin 3) :
    f.φ (Sum.inr (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i)) =
      Sum.inr (![nodeU_chart.symm l', -pt 2, nodeU_chart.symm (l' * κ')] i) := by
  rw [← p1TripMarked_lab (l := l) (κ := κ) i, ← p1TripMarked_lab (l := l') (κ := κ') i]
  exact f.marked i

/-- **On the ghost an isomorphism of the nodal domains at `D₁₂₃` is the scaling
`S_{λ'/λ}`**, and `κ = κ'`. -/
theorem p1off2_T0_ghost (f : (p1TripDom0F l κ hl).Iso (p1TripDom0F l' κ' hl')) :
    κ = κ' ∧ ∀ y : S2,
      f.φ (Sum.inr y) = Sum.inr ((p1off2ScIso (p1off2_ratio_ne hl hl')).φ y) := by
  have hκ := p1off_coreT0_T0 hl hl' f
  subst hκ
  refine ⟨rfl, ?_⟩
  have hl0 := p1tco_lam_ne_zero hl
  have hl0' := p1tco_lam_ne_zero hl'
  have hκ0 := hl.1
  have hκ1 := hl.2.1
  have hm := p1off2_T0_marked hl hl' f
  have hR := hm 0
  have hnode : f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr f.φ hR f.nodes
  have hol := p1crsRestrR_holo f.φ hR f.holo
  set ψ := p1crsRestrR f.φ hR with hψ
  have hli : ∀ i, ψ (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i) =
      ![nodeU_chart.symm l', -pt 2, nodeU_chart.symm (l' * κ)] i := fun i =>
    p1crsRestrR_of f.φ hR (hm i)
  have hd : ψ (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    rw [← p1cd_pt2_eq]; exact p1crsRestrR_of f.φ hR hnode
  set hμ := p1off2_ratio_ne hl hl'
  set S := p1off2ScIso hμ
  set G := (p1crsIso0 ψ hol).trans S.symm with hG
  have hGap : ∀ x, G.φ x = S.φ.symm (ψ x) := fun _ => rfl
  have e1 : l' / l * l = l' := by field_simp
  have e2 : l' / l * (l * κ) = l' * κ := by field_simp
  have fixl : G.φ (nodeU_chart.symm l) = nodeU_chart.symm l := by
    change S.φ.symm (ψ _) = _
    have := hli 0
    simp only [Matrix.cons_val_zero] at this
    rw [this, ← e1]
    exact p1off2Sc_symm_chi hμ l
  have fixlk : G.φ (nodeU_chart.symm (l * κ)) = nodeU_chart.symm (l * κ) := by
    change S.φ.symm (ψ _) = _
    have := hli 2
    simp only [Matrix.cons_val] at this
    rw [this, ← e2]
    exact p1off2Sc_symm_chi hμ (l * κ)
  have fix0 : G.φ (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    change S.φ.symm (ψ _) = _
    rw [hd]
    have := p1off2Sc_symm_chi hμ 0
    rwa [mul_zero] at this
  have hab : l ≠ l * κ := fun e => hκ1 (by
    have : l * (κ - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hl0
    · exact sub_eq_zero.1 h)
  have hid := p1ca_id_of_fix3 G.holo hab hl0 (mul_ne_zero hl0 hκ0) fixl fixlk fix0
  intro y
  refine (p1crs_g_inr f.φ hR y).trans ?_
  congr 1
  have : S.φ.symm (ψ y) = y := hid y
  change ψ y = S.φ y
  have e2 := S.φ.apply_symm_apply (ψ y)
  rw [this] at e2
  exact e2.symm

/-- **For `λ' = λ` an isomorphism of the nodal domains at `D₁₂₃` is the identity on the
ghost.** -/
theorem p1off2_T0_ghost_same {κ' : ℂ} (hl' : P1TripLam l κ')
    (f : (p1TripDom0F l κ hl).Iso (p1TripDom0F l κ' hl')) :
    κ = κ' ∧ ∀ y : S2, f.φ (Sum.inr y) = Sum.inr y := by
  obtain ⟨hκ, hy⟩ := p1off2_T0_ghost hl hl' f
  refine ⟨hκ, fun y => ?_⟩
  rw [hy y]
  have e : l / l = 1 := div_self (p1tco_lam_ne_zero hl)
  congr 1
  have key : ∀ (μ : ℂ) (hμ : μ ≠ 0), μ = 1 → (p1off2ScIso hμ).φ y = y := by
    rintro μ hμ rfl; exact p1off2Sc_one y
  exact key _ _ e

/-- **On the main sphere an isomorphism of the nodal domains at `D₁₂₃` is a `j`-holomorphic
diffeomorphism fixing the nodal point `e₂`.** -/
theorem p1off2_T0_main (f : (p1TripDom0F l κ hl).Iso (p1TripDom0F l' κ' hl')) :
    ∃ (μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞),
      (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x).comp (jStdMap x) =
        (jStdMap (μ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x)) ∧
      μ (pt 2) = pt 2 ∧ ∀ x, f.φ (Sum.inl x) = Sum.inl (μ x) := by
  have hm := p1off2_T0_marked hl hl' f
  have hR := hm 0
  have hnode : f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr f.φ hR f.nodes
  have hL : f.φ (Sum.inl (pt 2)) = Sum.inl (pt 2) := by
    have hmem : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) ∈
        (p1TripDom0F l' κ' hl').nodes := by
      rw [← f.nodes]
      exact ⟨_, rfl, rfl⟩
    have hpair : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) =
        s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
    rcases Sym2.eq_iff.1 hpair with e | e
    · exact e.1
    · exact absurd (e.2.symm.trans hnode) Sum.inl_ne_inr
  refine ⟨p1off2RestrL f.φ hL, p1off2RestrL_holo f.φ hL f.holo, ?_,
    p1off2RestrL_spec f.φ hL⟩
  change nodeU_prL (f.φ (Sum.inl (pt 2))) = pt 2
  rw [hL]; rfl

end T0

/-! ## 4. A nodal domain at `D₁₂₃` against the corner type `01` -/

/-- **The ghost cross-ratios of `T` over `a = 0` and of a corner object of type `01` agree**:
an isomorphism `p1TripDom0F λ κ ≅ p1CDom01 a` (labelling `τ_{s'}`) maps the ghost onto the
second sphere and keeps the node, so `κ/(κ - 1) = K_{s'}(c(a), 0)`. -/
theorem p1off2_T0_C01_cr {l κ : ℂ} (hl : P1TripLam l κ) {s' : Fin 3} {a : ℂ} {h0 : a ≠ 0}
    {h : ‖a‖ < 1 / 2}
    (f : (p1TripDom0F l κ hl).Iso ((p1CDom01 a h0 h).forgetMarked (p1cdLab (p1cdTau s')))) :
    κ / (κ - 1) = p1crsK s' (nodeSa_c a) 0 := by
  have hc := p1cdPar_c h0 h
  have hl0 := p1tco_lam_ne_zero hl
  have hκ1 := hl.2.1
  have hlt : l - p1offT ≠ 0 := sub_ne_zero.2 (p1offT_ne_of_lt hl.2.2.1)
  have hlκt : l * κ - p1offT ≠ 0 := sub_ne_zero.2 (p1offT_ne_of_lt hl.2.2.2)
  have hm : ∀ i : Fin 3,
      f.φ (Sum.inr (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i)) =
        Sum.inr (nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s' i))) := fun i => by
    rw [← p1TripMarked_lab (l := l) (κ := κ) i, ← p1crs_z01 _ (p1crsLab_mem s' i)]
    exact f.marked i
  have hR := hm 0
  have hnode : f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr f.φ hR f.nodes
  have hol := p1crsRestrR_holo f.φ hR f.holo
  have hli : ∀ i, p1crsRestrR f.φ hR
      (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i) =
        nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s' i)) := fun i =>
    p1crsRestrR_of f.φ hR (hm i)
  have hd : p1crsRestrR f.φ hR (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    rw [← p1cd_pt2_eq]; exact p1crsRestrR_of f.φ hR hnode
  have ha : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm (l / (l - p1offT)))) =
      (NodalSurface.Iso.refl p1crsSph0).φ.symm
        (nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s' 0))) := by
    rw [p1offWIso_symm (sub_ne_zero.1 hlt)]
    exact hli 0
  have hb : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm 1)) =
      (NodalSurface.Iso.refl p1crsSph0).φ.symm
        (nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s' 1))) := by
    rw [p1offWIso_symm_neg]
    exact hli 1
  have hc' : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm (l * κ / (l * κ - p1offT)))) =
      (NodalSurface.Iso.refl p1crsSph0).φ.symm
        (nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s' 2))) := by
    rw [p1offWIso_symm (sub_ne_zero.1 hlκt)]
    exact hli 2
  have hd' : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm 0)) =
      (NodalSurface.Iso.refl p1crsSph0).φ.symm (nodeU_chart.symm 0) := by
    rw [p1offWIso_symm_zero]
    exact hd
  obtain ⟨n01, n02, n12, -, -⟩ := p1off_T0_ne hl
  have hX := p1crs_cr_eq_conj p1offWIso (NodalSurface.Iso.refl p1crsSph0)
    (ψ := p1crsRestrR f.φ hR) hol n01 n02 n12 (by norm_num)
    (p1crsPos_lab_ne hc s' (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc s' (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc s' (by decide : (1 : Fin 3) ≠ 2)) (p1crsPos_lab_ne_zero hc s' 1).symm
    ha hb hc' hd'
  rw [p1off_cr_T0 hl0 hκ1 p1offT_ne_zero hlt hlκt] at hX
  exact hX

/-! ## 5. The ghost cross-ratio `3/10` -/

/-- **`κ = -3/7`**: `κ/(κ - 1) = 3/10`, `P1TripLam 1 κ`, `P1crsGhostFar κ` does not hold, and
`3/10` lies in none of the corner regions. -/
theorem p1off2_gap :
    P1TripLam 1 (-3 / 7) ∧ (-3 / 7 : ℂ) / (-3 / 7 - 1) = 3 / 10 ∧
      ¬ P1crsGhostFar (-3 / 7) ∧ ∀ s : Fin 3, ¬ p1crsReg s (3 / 10) := by
  have hK : (-3 / 7 : ℂ) / (-3 / 7 - 1) = 3 / 10 := by norm_num
  have hn : ‖(3 / 10 : ℂ)‖ = 3 / 10 := by
    rw [show (3 / 10 : ℂ) = ((3 / 10 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hn1 : ‖(3 / 10 : ℂ) - 1‖ = 7 / 10 := by
    rw [show (3 / 10 : ℂ) - 1 = ((-7 / 10 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by norm_num)]
    norm_num
  have he : Real.exp (-2 * Real.pi) < 3 / 7 := by
    have h1 : Real.exp (-2 * Real.pi) < Real.exp (-1) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp (-1) < 3 / 7 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_⟩, hK, ?_, ?_⟩
  · rw [norm_one]
    have : Real.exp (-2 * Real.pi) < Real.exp 0 :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
    rwa [Real.exp_zero] at this
  · rw [one_mul, show (-3 / 7 : ℂ) = ((-3 / 7 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by norm_num)]
    linarith
  · rintro ⟨h1, -, -⟩
    rw [hK, hn] at h1
    norm_num at h1
  · intro s ⟨r0, r1, r2⟩
    fin_cases s
    · have := r0 rfl; rw [hn1] at this; norm_num at this
    · have := r1 rfl; rw [hn] at this; norm_num at this
    · have := r2 rfl; rw [hn] at this; norm_num at this

/-- **The nodal domain at `D₁₂₃` with `λ = 1`, `κ = -3/7` is isomorphic to no corner domain of
type `01`**, for any labelling `τ_{s'}` and any `a`. -/
theorem p1off2_gap_not_C01 {s' : Fin 3} {a : ℂ} {h0 : a ≠ 0} {h : ‖a‖ < 1 / 2}
    (f : (p1TripDom0F 1 (-3 / 7) p1off2_gap.1).Iso
      ((p1CDom01 a h0 h).forgetMarked (p1cdLab (p1cdTau s')))) : False := by
  have hX := p1off2_T0_C01_cr p1off2_gap.1 f
  rw [p1off2_gap.2.1] at hX
  have hc := p1cdPar_c h0 h
  have h00 : ‖(0 : ℂ)‖ ≤ 1 / 8 := by rw [norm_zero]; norm_num
  have r := p1crsK_reg hc.ne0 (p1crs_norm_c_le h0 h) h00 s'
  rw [← hX] at r
  exact p1off2_gap.2.2.2 s' r

end GWMemoir
