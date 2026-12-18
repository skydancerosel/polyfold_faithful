import GWMemoir.P1OffTC

/-!
# The strata met by the overlaps of two nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for the nodal charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`:
the ghost-bubble charts `N_s`, the charts `T` at `D₁₂₃` and the corner charts `C_{s'}`, at any
centres.  An isomorphism of objects keeps the number of nodal pairs (`p1cd_nodes_ncard`) and the
components on which the labels lie (`P1crsSame.iso`); for two charts at `D₁₂₃` it also keeps the
cross-ratio of the three labels and the node on the ghost (`p1off_cr_T0`).  So:

* `(N_s, C_m)`, `m = p1NMain s` (**`p1off_N_C_obj_type`**): the partner of a point of `N_s` has
  `a₁ ≠ 0`, and `a₂ = 0` iff `a = 0`: the overlap over `a = 0` is the one-node stratum of type
  `10` of the corner chart, the overlap over `a ≠ 0` lies in type `11`;
* `(T, T')` (**`p1off_T_T_obj_type`**): `a = 0` iff `a' = 0`, and over `a = 0` the ghost
  cross-ratios agree, `κ = κ'` (**`p1off_coreT0_T0`**);
* `(C_s, C'_s)`, one labelling (**`p1off_C_C_obj_type`**): `a₁ = 0` iff `a₁' = 0` and `a₂ = 0` iff
  `a₂' = 0`: the transition keeps each of the four types `00, 10, 01, 11`.

The points over a nodal stratum are not in the overlap with the smooth chart (`p1nst_V_ne_zero`,
`p1tst_V_ne_zero`, `p1cst_V_ne_zero`), so the local form `P1gScLocOff` off the overlap with
`Ψ_sm` asks, for these pairs, the local form at all overlap points over the strata above, and at
the glued overlap points (`a ≠ 0`, type `11`) outside the overlap with `Ψ_sm`.

## Main results

* `P1crsSame.symm`; **`p1off_C_ncard`**: `#nodes = [a₁ = 0] + [a₂ = 0]` on the corner objects;
  `p1off_N_ncard`, `p1off_T_ncard`;
* **`p1off_N_C_obj_type`**, **`p1off_T_T_obj_type`**, **`p1off_C_C_obj_type`**;
* on the uniformizers: **`p1off_N_C_overlap`**, **`p1off_T_T_overlap`**, **`p1off_C_C_overlap`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Components and nodal pairs -/

/-- `P1crsSame` is symmetric. -/
theorem P1crsSame.symm {m : ℕ} {X : NodalSurface m} {i j : Fin m} (h : P1crsSame X i j) :
    P1crsSame X j i := by
  unfold P1crsSame at *
  rw [← connectedComponent_eq h]
  exact mem_connectedComponent

section CObj

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r) {β : ℝ → ℝ}
  (hβ : IsCutoff β) (q : p1coO C r)

/-- **The number of nodal pairs of a corner object**: `[a₁ = 0] + [a₂ = 0]`. -/
theorem p1off_C_ncard :
    (p1CObj hR hβ q).dom.nodes.ncard =
      (if q.1.1.1 = 0 then 1 else 0) + (if q.1.1.2 = 0 then 1 else 0) := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_dom_00 hR hβ q h₁ h₂, if_pos h₁, if_pos h₂]; exact p1cd00_nodes_ncard
    · rw [p1CObj_dom_01 hR hβ q h₁ h₂, if_pos h₁, if_neg h₂]; exact p1cd01c_nodes_ncard _
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_dom_10 hR hβ q h₁ h₂, if_neg h₁, if_pos h₂]; exact p1cd10c_nodes_ncard _
    · rw [p1CObj_dom_11 hR hβ q h₁ h₂, if_neg h₁, if_neg h₂]; exact p1cd11c_nodes_ncard _ _

/-- **The label `s'` and a second label `v` at a corner object labelled by `τ_{s'}`**: on one
component iff `a₂ ≠ 0`. -/
theorem p1off_C_same_iff {s' v : Fin 3} (hv : v ≠ s') :
    P1crsSame ((p1CObj hR hβ q).dom.forgetMarked (p1cdLab (p1cdTau s'))) v s' ↔
      q.1.1.2 ≠ 0 := by
  refine ⟨fun h h₂ => p1crs_C_not_same (p1crs_objN2 hR hβ q h₂) hv h.symm, fun h₂ => ?_⟩
  exact p1crs_C_same (p1crs_objConn hR hβ q h₂) hv

end CObj

/-! ## 2. `N_s` and `C_{p1NMain s}` -/

section NC

variable (C : NTChart chain3 ntCentre3) {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ' : p1Conf3}
  {r' : ℝ} (hR : P1coRad C κ' r')
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}
  {hδ0 : 0 < C.δ 0} {β : ℝ → ℝ} (hβ : IsCutoff β) (s : Fin 3) {c : p1Conf3} {r : ℝ}
  (h : P1NFRad hA C.δ C.h0 C.hmono hD c r)

/-- The number of nodal pairs of an object of `N_s`: `[a = 0]`. -/
theorem p1off_N_ncard (x : p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ r) :
    (p1nfObj s h x).dom.nodes.ncard = if x.1.1 = 0 then 1 else 0 := by
  by_cases ha : x.1.1 = 0
  · rw [(p1nfObj_zero_dom_u s h x ha).1, if_pos ha]; exact Set.ncard_singleton _
  · rw [(p1nfObj_ne_dom_u s h x ha).1, if_neg ha]; exact Set.ncard_empty _

/-- **The strata of the overlap of `N_s` and `C_m`, `m = p1NMain s`**: an isomorphism of an
object of `N_s` with a corner object labelled by `τ_m` forces `a₁ ≠ 0`, and `a₂ = 0` iff
`a = 0` (type `10` over `a = 0`, type `11` over `a ≠ 0`). -/
theorem p1off_N_C_obj_type (x : p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ r) (q : p1coO C r')
    (f : (p1nfObj s h x).Iso (p1CObjF hR hβ' q (p1cdTau (p1NMain s)))) :
    q.1.1.1 ≠ 0 ∧ (x.1.1 = 0 ↔ q.1.1.2 = 0) := by
  have hv := p1es_ghost0_ne_main s
  have e := p1cd_nodes_ncard f.φ
  change (p1nfObj s h x).dom.nodes.ncard = (p1CObj hR hβ' q).dom.nodes.ncard at e
  rw [p1off_N_ncard C hβ s h x, p1off_C_ncard hR hβ' q] at e
  have h₂ : x.1.1 = 0 ↔ q.1.1.2 = 0 := by
    constructor
    · intro ha
      by_contra h₂
      have hC := (p1off_C_same_iff hR hβ' q hv).2 h₂
      have hN := P1crsSame.iso f.φ.symm hC
      rw [(p1nfObj_zero_dom_u s h x ha).1] at hN
      exact p1crs_N0_not_same s hv hN.symm
    · intro h₂
      by_contra ha
      have hN : P1crsSame (p1nfObj s h x).dom (p1NGhost s 0) (p1NMain s) := by
        rw [(p1nfObj_ne_dom_u s h x ha).1]; exact p1crs_NSa_same s _ ha _ _ _
      exact (p1off_C_same_iff hR hβ' q hv).1 (P1crsSame.iso f.φ hN) h₂
  refine ⟨fun h₁ => ?_, h₂⟩
  rw [if_pos h₁] at e
  by_cases ha : x.1.1 = 0
  · rw [if_pos ha, if_pos (h₂.1 ha)] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_neg (fun h' => ha (h₂.2 h'))] at e
    exact absurd e (by decide)

variable (hC1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (hDC : P1csgRad C r')
  (h1 : ∀ j, A.s0 j = 1) (hS : P1NPSig hA C.δ C.h0 C.hmono hD r)

/-- **The overlap of `N_s` and `C_m` on the uniformizers**, `m = p1NMain s`, any centres. -/
theorem p1off_N_C_overlap (z : (p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (z' : (p1CornerUnif C hC1 hL hβ' hR hDC (p1cdTau (p1NMain s))).O)
    (f : StableMap.Iso ((p1npUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1
      ((p1CornerUnif C hC1 hL hβ' hR hDC (p1cdTau (p1NMain s))).obj z').1) :
    (p1cuPt z'.down).1.1.1 ≠ 0 ∧ (z.down.1.1 = 0 ↔ (p1cuPt z'.down).1.1.2 = 0) :=
  p1off_N_C_obj_type C hβ' hR hβ s h z.down (p1cuPt z'.down) f

end NC

/-! ## 3. Two charts at `D₁₂₃` -/

/-- The positions of the labels and the node on the ghost at `D₁₂₃` in `w` are distinct. -/
lemma p1off_T0_ne {l κ : ℂ} (hl : P1TripLam l κ) :
    l / (l - p1offT) ≠ 1 ∧ l / (l - p1offT) ≠ l * κ / (l * κ - p1offT) ∧
      (1 : ℂ) ≠ l * κ / (l * κ - p1offT) ∧ l - p1offT ≠ 0 ∧ l * κ - p1offT ≠ 0 := by
  have hl0 := p1tco_lam_ne_zero hl
  have hlt : l - p1offT ≠ 0 := sub_ne_zero.2 (p1offT_ne_of_lt hl.2.2.1)
  have hlκt : l * κ - p1offT ≠ 0 := sub_ne_zero.2 (p1offT_ne_of_lt hl.2.2.2)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, hlt, hlκt⟩
  · rw [div_eq_one_iff_eq hlt] at e
    exact p1offT_ne_zero (by linear_combination e)
  · rw [div_eq_div_iff hlt hlκt] at e
    have e2 : l * p1offT * (κ - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact mul_ne_zero hl0 p1offT_ne_zero e3
    · exact sub_ne_zero.2 hl.2.1 e3
  · rw [eq_comm, div_eq_one_iff_eq hlκt] at e
    exact p1offT_ne_zero (by linear_combination e)

/-- **Two nodal domains at `D₁₂₃` are isomorphic only for equal ghost cross-ratios**: the
isomorphism maps the ghost onto the ghost and keeps the node, so
`κ/(κ - 1) = κ'/(κ' - 1)` (`p1off_cr_T0`), and `κ = κ'`. -/
theorem p1off_coreT0_T0 {l κ l' κ' : ℂ} (hl : P1TripLam l κ) (hl' : P1TripLam l' κ')
    (f : (p1TripDom0F l κ hl).Iso (p1TripDom0F l' κ' hl')) : κ = κ' := by
  obtain ⟨n01, n02, n12, hlt, hlκt⟩ := p1off_T0_ne hl
  obtain ⟨n01', n02', n12', hlt', hlκt'⟩ := p1off_T0_ne hl'
  have hm : ∀ i : Fin 3,
      f.φ (Sum.inr (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i)) =
        Sum.inr (![nodeU_chart.symm l', -pt 2, nodeU_chart.symm (l' * κ')] i) := fun i => by
    rw [← p1TripMarked_lab (l := l) (κ := κ) i, ← p1TripMarked_lab (l := l') (κ := κ') i]
    exact f.marked i
  have hR := hm 0
  have hnode : f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr f.φ hR f.nodes
  have hol := p1crsRestrR_holo f.φ hR f.holo
  have hli : ∀ i, p1crsRestrR f.φ hR
      (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i) =
        ![nodeU_chart.symm l', -pt 2, nodeU_chart.symm (l' * κ')] i := fun i =>
    p1crsRestrR_of f.φ hR (hm i)
  have hd : p1crsRestrR f.φ hR (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    rw [← p1cd_pt2_eq]; exact p1crsRestrR_of f.φ hR hnode
  have ha : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm (l / (l - p1offT)))) =
      p1offWIso.φ.symm (nodeU_chart.symm (l' / (l' - p1offT))) := by
    rw [p1offWIso_symm (sub_ne_zero.1 hlt), p1offWIso_symm (sub_ne_zero.1 hlt')]
    exact hli 0
  have hb : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm 1)) =
      p1offWIso.φ.symm (nodeU_chart.symm 1) := by
    rw [p1offWIso_symm_neg]
    exact hli 1
  have hc : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm (l * κ / (l * κ - p1offT)))) =
      p1offWIso.φ.symm (nodeU_chart.symm (l' * κ' / (l' * κ' - p1offT))) := by
    rw [p1offWIso_symm (sub_ne_zero.1 hlκt), p1offWIso_symm (sub_ne_zero.1 hlκt')]
    exact hli 2
  have hd' : p1crsRestrR f.φ hR (p1offWIso.φ.symm (nodeU_chart.symm 0)) =
      p1offWIso.φ.symm (nodeU_chart.symm 0) := by
    rw [p1offWIso_symm_zero]
    exact hd
  have hX := p1crs_cr_eq_conj p1offWIso p1offWIso (ψ := p1crsRestrR f.φ hR) hol n01 n02 n12
    (by norm_num) n01' n02' n12' (by norm_num) ha hb hc hd'
  rw [p1off_cr_T0 (p1tco_lam_ne_zero hl) hl.2.1 p1offT_ne_zero hlt hlκt,
    p1off_cr_T0 (p1tco_lam_ne_zero hl') hl'.2.1 p1offT_ne_zero hlt' hlκt'] at hX
  have h1 : κ - 1 ≠ 0 := sub_ne_zero.2 hl.2.1
  have h1' : κ' - 1 ≠ 0 := sub_ne_zero.2 hl'.2.1
  rw [div_eq_div_iff h1 h1'] at hX
  linear_combination -hX

section TT

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA' : IsStdNeck A'}
  {hD' : P1NDense hA' δ h0 hmono} {hG' : GlueCharts A'} {hσ' : P1NSigDisc A'}
  {hδ0' : 0 < δ 0} {β' : ℝ → ℝ} (hβ' : IsCutoff β')
  {c c' : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (h' : P1NFRad hA' δ h0 hmono hD' c' r') {l κ l' κ' : ℂ} (hl : P1TripLam l κ)
  (hl' : P1TripLam l' κ')

/-- The number of nodal pairs of an object at `D₁₂₃`: `[a = 0]`. -/
theorem p1off_T_ncard (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :
    (p1TripObjF hl h x).dom.nodes.ncard = if x.1.1 = 0 then 1 else 0 := by
  by_cases ha : x.1.1 = 0
  · rw [p1TripObjF_dom_zero hl h x ha, if_pos ha]; exact Set.ncard_singleton _
  · rw [p1TripObjF_dom_ne hl h x ha, if_neg ha]; exact Set.ncard_empty _

/-- **The strata of the overlap of two charts at `D₁₂₃`**: an isomorphism of objects keeps
`a = 0`, and over `a = 0` the ghost cross-ratios agree. -/
theorem p1off_T_T_obj_type (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (x' : p1NO hA' δ h0 hmono hD' hG' hσ' hδ0' hβ' r')
    (f : (p1TripObjF hl h x).Iso (p1TripObjF hl' h' x')) :
    (x.1.1 = 0 ↔ x'.1.1 = 0) ∧ (x.1.1 = 0 → κ = κ') := by
  have e := p1cd_nodes_ncard f.φ
  rw [p1off_T_ncard hβ h hl x, p1off_T_ncard hβ' h' hl' x'] at e
  have hiff : x.1.1 = 0 ↔ x'.1.1 = 0 := by
    by_cases ha : x.1.1 = 0 <;> by_cases ha' : x'.1.1 = 0 <;>
      simp only [ha, ha', if_true, if_false] at e ⊢ <;> simp_all
  refine ⟨hiff, fun ha => ?_⟩
  have eT := p1TripObjF_dom_zero hl h x ha
  have eT' := p1TripObjF_dom_zero hl' h' x' (hiff.1 ha)
  have key : ∀ X Y : NodalSurface 3, X = p1TripDom0F l κ hl → Y = p1TripDom0F l' κ' hl' →
      X.Iso Y → κ = κ' := by
    intro X Y eX eY g
    subst eX eY
    exact p1off_coreT0_T0 hl hl' g
  exact key _ _ eT eT' f.φ

end TT

section TTUnif

variable (CT : NTChart sphTree2 ntCentre2) (hle : P1NBLe CT) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hE : P1TripObjE0 CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  (hRT : P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) c r)
  (hS : P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r)
  (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀) (hρ : 0 < ρ)
  {l' : ℂ} {Λ₁ : Set ℂ} (hΛ' : Λ₁ ⊆ {κ | P1TripLam l' κ}) {κ₁ : ℂ} {c' : p1Conf3} {r' ρ' : ℝ}
  (hRT' : P1NFRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) c' r')
  (hS' : P1NSGSig (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) p1nsgD r')
  (hΛo' : IsOpen Λ₁) (hκ' : κ₁ ∈ Λ₁) (hρ' : 0 < ρ')

/-- **The overlap of two charts at `D₁₂₃` on the uniformizers** (any centres, parameter regions
and radii, the same chart `CT`): `a = 0` iff `a' = 0`, and over `a = 0` the ghost cross-ratios
`κ₀ + λ` and `κ₁ + λ'` agree. -/
theorem p1off_T_T_overlap (z : (p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).O)
    (z' : (p1t1Unif CT hle hβ hΛ' hRT' hS' hE hT1 hΛo' hκ' hρ').O)
    (f : StableMap.Iso ((p1t1Unif CT hle hβ hΛ hRT hS hE hT1 hΛo hκ hρ).obj z).1
      ((p1t1Unif CT hle hβ hΛ' hRT' hS' hE hT1 hΛo' hκ' hρ').obj z').1) :
    ((p1toPt CT hle hβ (p1tuPt (p1t1In z.down)) (p1tuPt_lt (p1t1In z.down))).1.1 = 0 ↔
        (p1toPt CT hle hβ (p1tuPt (p1t1In z'.down)) (p1tuPt_lt (p1t1In z'.down))).1.1 = 0) ∧
      ((p1toPt CT hle hβ (p1tuPt (p1t1In z.down)) (p1tuPt_lt (p1t1In z.down))).1.1 = 0 →
        κ₀ + z.down.1.1.1 = κ₁ + z'.down.1.1.1) :=
  p1off_T_T_obj_type hβ hβ hRT hRT' (p1tuLam hΛ (p1t1In z.down)) (p1tuLam hΛ' (p1t1In z'.down))
    _ _ f

end TTUnif

/-! ## 4. Two corner charts with one labelling -/

section CC

variable {C : NTChart chain3 ntCentre3} {κ κ' : p1Conf3} {r r' : ℝ} (hR : P1coRad C κ r)
  (hR' : P1coRad C κ' r') {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **The strata of the overlap of two corner charts with the labelling `τ_s`**: an isomorphism
of objects keeps `a₁ = 0` and `a₂ = 0`, so each of the types `00, 10, 01, 11`. -/
theorem p1off_C_C_obj_type {s : Fin 3} (q : p1coO C r) (q' : p1coO C r')
    (f : (p1CObjF hR hβ q (p1cdTau s)).Iso (p1CObjF hR' hβ' q' (p1cdTau s))) :
    (q.1.1.1 = 0 ↔ q'.1.1.1 = 0) ∧ (q.1.1.2 = 0 ↔ q'.1.1.2 = 0) := by
  obtain ⟨v, -, hv⟩ := p1crs_exists_third (show s + 1 ≠ s by fin_cases s <;> decide)
  have h₂ : q.1.1.2 = 0 ↔ q'.1.1.2 = 0 := by
    have e1 := p1off_C_same_iff hR hβ q hv
    have e2 := p1off_C_same_iff hR' hβ' q' hv
    have t : P1crsSame ((p1CObj hR hβ q).dom.forgetMarked (p1cdLab (p1cdTau s))) v s ↔
        P1crsSame ((p1CObj hR' hβ' q').dom.forgetMarked (p1cdLab (p1cdTau s))) v s :=
      ⟨fun h => P1crsSame.iso f.φ h, fun h => P1crsSame.iso f.φ.symm h⟩
    rw [e1, e2] at t
    exact not_iff_not.1 t
  have e := p1cd_nodes_ncard f.φ
  change (p1CObj hR hβ q).dom.nodes.ncard = (p1CObj hR' hβ' q').dom.nodes.ncard at e
  rw [p1off_C_ncard hR hβ q, p1off_C_ncard hR' hβ' q'] at e
  refine ⟨?_, h₂⟩
  by_cases b : q.1.1.2 = 0
  · have b' := h₂.1 b
    rw [if_pos b, if_pos b'] at e
    by_cases a : q.1.1.1 = 0 <;> by_cases a' : q'.1.1.1 = 0 <;>
      simp only [a, a', if_true, if_false] at e ⊢ <;> simp_all
  · have b' : ¬ q'.1.1.2 = 0 := fun h => b (h₂.2 h)
    rw [if_neg b, if_neg b'] at e
    by_cases a : q.1.1.1 = 0 <;> by_cases a' : q'.1.1.1 = 0 <;>
      simp only [a, a', if_true, if_false] at e ⊢ <;> simp_all

variable (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (hD : P1csgRad C r) (hD' : P1csgRad C r')

/-- **The overlap of two corner charts with the labelling `τ_s` on the uniformizers** (one chart
`C`, any Möbius maps and radii): the transition keeps each type. -/
theorem p1off_C_C_overlap {s : Fin 3} (z : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).O)
    (z' : (p1CornerUnif C h1 hL hβ' hR' hD' (p1cdTau s)).O)
    (f : StableMap.Iso ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).obj z).1
      ((p1CornerUnif C h1 hL hβ' hR' hD' (p1cdTau s)).obj z').1) :
    ((p1cuPt z.down).1.1.1 = 0 ↔ (p1cuPt z'.down).1.1.1 = 0) ∧
      ((p1cuPt z.down).1.1.2 = 0 ↔ (p1cuPt z'.down).1.1.2 = 0) :=
  p1off_C_C_obj_type hR hR' hβ hβ' (p1cuPt z.down) (p1cuPt z'.down) f

end CC

end GWMemoir
