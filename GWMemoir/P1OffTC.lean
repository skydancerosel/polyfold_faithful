import GWMemoir.P1CrSepN
import GWMemoir.P1CrSepNT

/-!
# A chart at the triple point and a corner chart: the overlap lies over glued objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Proposition 3.12
(p. 69) and Theorem 3.13 (p. 70: the transition sets), for the charts `T` at `D₁₂₃`
(`p1t1Unif`, ghost cross-ratio `κ = κ₀ + λ ∈ Λ₀`) and the corner charts `C_{s'}`
(`p1CornerUnif … (p1cdTau s')`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, at any centres.  On `T` the three labels
lie on one component and, over `a = 0`, their cross-ratio with the node is the ghost cross-ratio
`κ/(κ - 1)`; at the corner it is near `0`, `1` or `∞`.  Under `P1crsGhostFar κ` (which holds on
the region `p1trcLam`), an object of `T` isomorphic to an object of `C_{s'}` lies over `a ≠ 0`
and the corner object is of type `11` (**`p1off_T_C_obj_type`**):

* `T` (either type) against `C_{s'}` over `a₂ = 0` (types `00`, `10`): the label `s'` is alone on
  the middle ghost at the corner, not on `T`;
* `T` over `a = 0` against type `11`, and `T` over `a ≠ 0` against type `01`: one and zero nodal
  pairs;
* `T` over `a = 0` against type `01`: the isomorphism maps the ghost of `T` onto the second sphere
  of type `01` and keeps the node.  In the coordinate `w = χ/(χ - t)`, `t = e^{-2π}`
  (`p1offWIso`), the labels `χ⁻¹(λ), -e₂, χ⁻¹(λκ)` and the node `e₂` of the ghost sit at
  `λ/(λ - t), 1, λκ/(λκ - t), 0`, with cross-ratio `κ/(κ - 1)` (**`p1off_cr_T0`**); at the corner
  the cross-ratio `K_{s'}(c, 0)` lies in the region of `s'` (`p1crsK_reg`), and
  `P1crsGhostFar κ` keeps `κ/(κ - 1)` out of all three regions (`p1crs_not_reg`).

The remaining pairs, `T` over `a ≠ 0` against type `11`, have smooth domains.  On the domains,
**`p1off_coreT11`** excludes an isomorphism which maps the stabilization point `σ = -e₂` of `T`
(at `z = i` before the normalization `M_{c(a)}`, in `v = 8z/(8z - 1)` at `v(i)`, `|v(i)| ≥ 2/3`)
to `-e₂` or to a point with `‖χ‖ > 8`: the cross-ratio of the labels and `σ` is within `1/12` of
`κ/(κ - 1)` on `T` (`p1crs_crT_close`), in the region of `s'` at the corner.  Whether the image of
`σ` lies there depends on the two maps, and is not decided here.

## Main results

* `p1offT`, `p1offW`, `p1offWIso`, `p1offWIso_symm`, `p1offWIso_symm_neg`,
  `p1offWIso_symm_zero`: the coordinate `w = χ/(χ - t)`;
* **`p1off_cr_T0`**: the cross-ratio of the labels and the node on the ghost at `D₁₂₃`;
* **`p1off_coreT0_01`**, **`p1off_coreT11`**: the two cross-ratio arguments on the domains;
* **`p1off_T_C_obj_type`**: an isomorphism `p1TripObjF ≅ p1CObjF … τ_{s'}` forces `a ≠ 0`,
  `a₁ ≠ 0`, `a₂ ≠ 0`, for the objects at `D₁₂₃` of an atlas with the weights `C.δ` of the corner
  chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The coordinate `w = χ/(χ - t)`, `t = e^{-2π}` -/

/-- The pole `t = e^{-2π}` of the coordinate `w`. -/
def p1offT : ℂ := (Real.exp (-2 * Real.pi) : ℂ)

lemma p1offT_norm : ‖p1offT‖ = Real.exp (-2 * Real.pi) := by
  rw [p1offT, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma p1offT_ne_zero : p1offT ≠ 0 := fun h => by
  have := p1offT_norm
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne this

/-- A point with `|z| > e^{-2π}` is not the pole. -/
lemma p1offT_ne_of_lt {z : ℂ} (hz : Real.exp (-2 * Real.pi) < ‖z‖) : z ≠ p1offT := fun h => by
  rw [h, p1offT_norm] at hz
  exact lt_irrefl _ hz

lemma p1offW_hr : (1 : ℂ) ≠ 0 := one_ne_zero

lemma p1offW_hd : (1 : ℂ) * -p1offT - 0 * 1 ≠ 0 := by
  rw [one_mul, zero_mul, sub_zero]; exact neg_ne_zero.2 p1offT_ne_zero

/-- **The Möbius map `χ ↦ χ/(χ - t)`** of `S²`: `-e₂ ↦ 1`, `e₂ ↦ 0`, the pole at `χ = t`. -/
def p1offW : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := nodeSaMfd_mobD p1offW_hr p1offW_hd

/-- `p1offW` as an automorphism of the sphere. -/
def p1offWIso : p1crsSph0.Iso p1crsSph0 :=
  p1crsIso0 p1offW fun y => (nodeSaMfd_mob_smooth p1offW_hr p1offW_hd y).2

lemma p1offW_chi {z : ℂ} (hz : z ≠ p1offT) :
    p1offW (nodeU_chart.symm z) = nodeU_chart.symm (z / (z - p1offT)) := by
  have h : nodeU_chart (nodeU_chart.symm z) ≠ -(-p1offT) / 1 := by
    rw [nodeSa_chi_chi_symm, neg_neg, div_one]; exact hz
  rw [p1offW, nodeSaMfd_mobD_apply, nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) h, nodeSaMfd_F,
    nodeSa_chi_chi_symm]
  congr 1
  ring

lemma p1offWIso_symm {z : ℂ} (hz : z ≠ p1offT) :
    p1offWIso.φ.symm (nodeU_chart.symm (z / (z - p1offT))) = nodeU_chart.symm z := by
  rw [← p1offW_chi hz]
  exact p1offWIso.φ.symm_apply_apply _

lemma p1offWIso_symm_neg : p1offWIso.φ.symm (nodeU_chart.symm 1) = -pt 2 := by
  have e : p1offW (-pt 2) = nodeU_chart.symm 1 := by
    rw [p1offW, nodeSaMfd_mobD_apply, nodeSaMfd_mob_neg, div_one]
  rw [← e]
  exact p1offWIso.φ.symm_apply_apply _

lemma p1offWIso_symm_zero : p1offWIso.φ.symm (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
  have e := p1offWIso_symm (z := 0) (Ne.symm p1offT_ne_zero)
  rwa [zero_div] at e

/-! ## 2. The cross-ratio on the ghost at `D₁₂₃` -/

/-- **The cross-ratio of the labels and the node on the ghost at `D₁₂₃`**: in `w`, the labels
`χ⁻¹(λ), -e₂, χ⁻¹(λκ)` and the node `e₂` sit at `λ/(λ - t), 1, λκ/(λκ - t), 0`, and
`(λ/(λ - t), 1, λκ/(λκ - t); 0) = κ/(κ - 1)`. -/
theorem p1off_cr_T0 {l κ t : ℂ} (hl : l ≠ 0) (hκ1 : κ ≠ 1) (ht : t ≠ 0) (hlt : l - t ≠ 0)
    (hlκt : l * κ - t ≠ 0) :
    p1cco_cr (l / (l - t)) 1 (l * κ / (l * κ - t)) 0 = κ / (κ - 1) := by
  have hk1 : κ - 1 ≠ 0 := sub_ne_zero.2 hκ1
  have e1 : (0 - l * κ / (l * κ - t)) * (l / (l - t) - 1) =
      -(l * κ * t) / ((l * κ - t) * (l - t)) := by
    field_simp
    ring
  have e2 : (0 - 1) * (l / (l - t) - l * κ / (l * κ - t)) =
      -(l * t * (κ - 1)) / ((l - t) * (l * κ - t)) := by
    field_simp
    ring
  have hne : -(l * t * (κ - 1)) / ((l - t) * (l * κ - t)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hl ht) hk1)) (mul_ne_zero hlt hlκt)
  unfold p1cco_cr
  rw [e1, e2, div_eq_div_iff hne hk1]
  field_simp

/-! ## 3. Type `01` against the nodal domain at `D₁₂₃` -/

/-- **The nodal domain at `D₁₂₃` is not isomorphic to type `01`** at the corner `τ_{s'}`, for
`P1crsGhostFar κ`: the isomorphism maps the ghost onto the second sphere and keeps the node, so
`κ/(κ - 1) = K_{s'}(c, 0)`, a point of the region of `s'`. -/
theorem p1off_coreT0_01 {l κ : ℂ} (hl : P1TripLam l κ) (hK : P1crsGhostFar κ) {s' : Fin 3}
    {a : ℂ} {h0 : a ≠ 0} {h : ‖a‖ < 1 / 2}
    (f : (p1TripDom0F l κ hl).Iso ((p1CDom01 a h0 h).forgetMarked (p1cdLab (p1cdTau s')))) :
    False := by
  have hc := p1cdPar_c h0 h
  have hl0 := p1tco_lam_ne_zero hl
  have hκ0 := hl.1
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
  have n01 : l / (l - p1offT) ≠ 1 := fun e => by
    rw [div_eq_one_iff_eq hlt] at e
    exact p1offT_ne_zero (by linear_combination e)
  have n12 : (1 : ℂ) ≠ l * κ / (l * κ - p1offT) := fun e => by
    rw [eq_comm, div_eq_one_iff_eq hlκt] at e
    exact p1offT_ne_zero (by linear_combination e)
  have n02 : l / (l - p1offT) ≠ l * κ / (l * κ - p1offT) := fun e => by
    rw [div_eq_div_iff hlt hlκt] at e
    have e2 : l * p1offT * (κ - 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact mul_ne_zero hl0 p1offT_ne_zero e3
    · exact sub_ne_zero.2 hκ1 e3
  have hX := p1crs_cr_eq_conj p1offWIso (NodalSurface.Iso.refl p1crsSph0)
    (ψ := p1crsRestrR f.φ hR) hol n01 n02 n12 (by norm_num)
    (p1crsPos_lab_ne hc s' (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc s' (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc s' (by decide : (1 : Fin 3) ≠ 2)) (p1crsPos_lab_ne_zero hc s' 1).symm
    ha hb hc' hd'
  rw [p1off_cr_T0 hl0 hκ1 p1offT_ne_zero hlt hlκt] at hX
  change κ / (κ - 1) = p1crsK s' (nodeSa_c a) 0 at hX
  have h00 : ‖(0 : ℂ)‖ ≤ 1 / 8 := by rw [norm_zero]; norm_num
  have r := p1crsK_reg hc.ne0 (p1crs_norm_c_le h0 h) h00 s'
  rw [← hX] at r
  exact p1crs_not_reg hK (by rw [sub_self, norm_zero]; norm_num) s' r

/-! ## 4. Type `11` against the glued domain at `D₁₂₃` -/

/-- `|v(i)| ≥ 2/3` for `v = 8z/(8z - 1)`. -/
lemma p1off_norm_F_I : 2 / 3 ≤ ‖p1crsF Complex.I‖ ∧ p1crsF Complex.I ≠ 0 := by
  have h8 : ‖(8 : ℂ) * Complex.I‖ = 8 := by
    rw [norm_mul, Complex.norm_I, mul_one]; simp
  have hden : ‖8 * Complex.I - 1‖ ≤ 9 := by
    have := norm_sub_le (8 * Complex.I) 1
    rw [norm_one, h8] at this; linarith
  have hne : 8 * Complex.I - 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp at this
  have hpos : 0 < ‖8 * Complex.I - 1‖ := norm_pos_iff.2 hne
  refine ⟨?_, ?_⟩
  · rw [p1crsF_eq, norm_div, h8, le_div_iff₀ hpos]
    linarith
  · rw [p1crsF_eq]
    exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hne

/-- **The glued domain at `D₁₂₃` is not isomorphic to type `11`** at the corner `τ_{s'}`, if the
isomorphism maps `σ = -e₂` to `-e₂` or to a point with `‖χ‖ > 8`: the cross-ratio of the labels
and `σ` on `T` (in `v`, `σ` at `v(i)`) is within `1/12` of `κ/(κ - 1)`, at the corner it is
`K_{s'}(c₂, σ(Q))` with `|σ(Q)| ≤ 1/8`, in the region of `s'`. -/
theorem p1off_coreT11 {a l κ : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {h : P1TripLam l κ}
    (hK : P1crsGhostFar κ) {s' : Fin 3} {a₁' a₂' : ℂ} {k01 : a₁' ≠ 0} {k1 : ‖a₁'‖ < 1 / 2}
    {k02 : a₂' ≠ 0} {k2 : ‖a₂'‖ < 1 / 2}
    (f : (p1TripDomSaF a l κ ha0 ha h).Iso
      ((p1CDom11 a₁' a₂' k01 k1 k02 k2).forgetMarked (p1cdLab (p1cdTau s'))))
    (hQ : (f.φ (-pt 2) : S2) = -pt 2 ∨ 8 < ‖nodeU_chart (f.φ (-pt 2) : S2)‖) : False := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hc₂' := p1cdPar_c k02 k2
  set T₁ := p1crsVIso hc1 hcI with hT₁
  have hl0 := p1tco_lam_ne_zero h
  have hκ0 := h.1
  have hκ1 := h.2.1
  have hcm := p1crs_norm_c_mul ha0 ha
  set g := nodeSa_c a / (l * κ) with hgdef
  have hg : ‖g‖ ≤ 1 / 1000 := p1crs_norm_div_small hcm h.2.2.2
  have hg0' : ‖nodeSa_c a / l‖ ≤ 1 / 1000 := p1crs_norm_div_small hcm h.2.2.1
  have hgκ : nodeSa_c a / l = κ * g := by
    rw [hgdef]; field_simp
  have hg0 : g ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a) (mul_ne_zero hl0 hκ0)
  have h8 : 8 * g - 1 ≠ 0 := p1crs_eight_sub_ne hg
  have h8' : 8 * (κ * g) - 1 ≠ 0 := by rw [← hgκ]; exact p1crs_eight_sub_ne hg0'
  have hpole : ∀ {w : ℂ}, 8 * w - 1 ≠ 0 → w ≠ 1 / 8 := fun hw e => hw (by rw [e]; ring)
  -- the labels of `T`
  have hT : ∀ i : Fin 3, (p1TripDomSaF a l κ ha0 ha h).marked i =
      T₁.φ.symm (nodeU_chart.symm (p1crsF (p1crsGPos (nodeSa_c a) l κ i))) := by
    intro i
    have hp : 8 * p1crsGPos (nodeSa_c a) l κ i - 1 ≠ 0 := by
      fin_cases i
      · exact p1crs_eight_sub_ne hg0'
      · change (8 : ℂ) * 0 - 1 ≠ 0; norm_num
      · exact h8
    rw [p1crs_tripF_marked ha0 ha h i, hT₁, p1crsVIso_symm_chi hc1 hcI (hpole hp)]
  -- `σ = -e₂` of `T` at `v(i)`
  have hI8 : Complex.I ≠ 1 / 8 := fun e => by
    have := congrArg Complex.im e
    simp at this
  have hσ0 : T₁.φ.symm (nodeU_chart.symm (p1crsF Complex.I)) = -pt 2 := by
    rw [← p1crsV_chi hI8, ← p1cd_pt1_eq, hT₁, p1crsVIso_symm]
    exact nodeSa_Psi_marked ha0 ha 1
  -- the image `Q` of `σ` at the corner
  set Q : S2 := f.φ (-pt 2) with hQdef
  obtain ⟨d, hd, hQd⟩ : ∃ d : ℂ, ‖d‖ ≤ 1 / 8 ∧ Q = p1crsPt d := by
    by_cases hQn : Q = -pt 2
    · exact ⟨0, by rw [norm_zero]; norm_num, by rw [hQn, p1crsPt_zero]⟩
    · have e := hQ.resolve_left hQn
      have h0 : nodeU_chart Q ≠ 0 := fun h => by rw [h, norm_zero] at e; linarith
      refine ⟨(nodeU_chart Q)⁻¹, ?_, p1crs_eq_pt hQn h0⟩
      rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
  have hm' : ∀ i : Fin 3,
      f.φ (T₁.φ.symm (nodeU_chart.symm (p1crsF (p1crsGPos (nodeSa_c a) l κ i)))) =
        p1crsRIso.φ.symm (nodeU_chart.symm (p1crsPos (nodeSa_c a₂') (p1crsLab s' i))) :=
    fun i => by
      rw [← hT i, p1crsRIso_symm,
        ← p1crs_w11 (nodeSa_c a₁') hc₂'.ne0 (p1crsLab_mem s' i)]
      exact f.marked i
  have hσ : f.φ (T₁.φ.symm (nodeU_chart.symm (p1crsF Complex.I))) =
      p1crsRIso.φ.symm (nodeU_chart.symm d) := by
    rw [hσ0, p1crsRIso_symm, ← hQd]
  -- distinct positions on `T`
  have hG0 : p1crsGPos (nodeSa_c a) l κ 0 = κ * g := hgκ
  have hG1 : p1crsGPos (nodeSa_c a) l κ 1 = 0 := rfl
  have hG2 : p1crsGPos (nodeSa_c a) l κ 2 = g := rfl
  have hκg0 : κ * g ≠ 0 := mul_ne_zero hκ0 hg0
  have hF0 : p1crsF (κ * g) ≠ p1crsF 0 := fun e =>
    hκg0 (p1crsF_inj h8' (by norm_num) e)
  have hF1 : p1crsF (κ * g) ≠ p1crsF g := fun e => by
    have := p1crsF_inj h8' h8 e
    apply hκ1
    have h2 : (κ - 1) * g = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hg0
  have hF2 : p1crsF 0 ≠ p1crsF g := fun e => hg0 (p1crsF_inj (by norm_num) h8 e).symm
  obtain ⟨hdI, hdI0⟩ := p1off_norm_F_I
  have hdb : p1crsF Complex.I ≠ p1crsF 0 := by rw [p1crsF_zero]; exact hdI0
  have hm0 := hm' 0
  have hm1 := hm' 1
  have hm2 := hm' 2
  rw [hG0] at hm0
  rw [hG1] at hm1
  rw [hG2] at hm2
  have hX := p1crs_cr_eq_conj T₁ p1crsRIso (ψ := f.φ) f.holo hF0 hF1 hF2 hdb
    (p1crsPos_lab_ne hc₂' s' (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc₂' s' (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc₂' s' (by decide : (1 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne_small hc₂' (p1crs_norm_c_le k02 k2) s' 1 hd)
    hm0 hm1 hm2 hσ
  change p1cco_cr (p1crsF (κ * g)) (p1crsF 0) (p1crsF g) (p1crsF Complex.I) =
    p1crsK s' (nodeSa_c a₂') d at hX
  rw [p1crs_crT_eq hg0 hκ0 hκ1 h8 h8' hdI0] at hX
  have r2 := p1crsK_reg hc₂'.ne0 (p1crs_norm_c_le k02 k2) hd s'
  rw [← hX] at r2
  exact p1crs_not_reg hK (p1crs_crT_close hg hdI hK.2.1) s' r2

/-! ## 5. The objects -/

section TC

variable (C : NTChart chain3 ntCentre3) {β' : ℝ → ℝ} (hβ' : IsCutoff β') {κ' : p1Conf3}
  {r' : ℝ} (hR : P1coRad C κ' r')
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}
  {hδ0 : 0 < C.δ 0} {β : ℝ → ℝ} (hβ : IsCutoff β) {c : p1Conf3} {r : ℝ}
  (h : P1NFRad hA C.δ C.h0 C.hmono hD c r) {l κ : ℂ} (hl : P1TripLam l κ)
  (hK : P1crsGhostFar κ)

include hK

/-- **An object at `D₁₂₃` isomorphic to a corner object is glued, and the corner object is of
type `11`**: for the objects `p1TripObjF` of a ghost-bubble atlas with the weights `C.δ` of the
corner chart (ghost cross-ratio `κ` with `P1crsGhostFar κ`) and the corner objects labelled by any
`τ_{s'}`, an isomorphism forces `a ≠ 0`, `a₁ ≠ 0`, `a₂ ≠ 0`. -/
theorem p1off_T_C_obj_type {s' : Fin 3} (x : p1NO hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ r)
    (q : p1coO C r') (f : (p1TripObjF hl h x).Iso (p1CObjF hR hβ' q (p1cdTau s'))) :
    x.1.1 ≠ 0 ∧ q.1.1.1 ≠ 0 ∧ q.1.1.2 ≠ 0 := by
  have h₂ : q.1.1.2 ≠ 0 := by
    intro h₂
    -- the label `s'` is alone on the middle ghost at the corner
    obtain ⟨v, -, hv⟩ := p1crs_exists_third (show s' + 1 ≠ s' by fin_cases s' <;> decide)
    have hT : P1crsSame (p1TripObjF hl h x).dom s' v := by
      by_cases ha : x.1.1 = 0
      · rw [p1TripObjF_dom_zero hl h x ha]; exact p1crs_T0_same hl _ _
      · rw [p1TripObjF_dom_ne hl h x ha]; exact p1crs_TSa_same _ _ hl _ _
    exact p1crs_C_not_same (p1crs_objN2 hR hβ' q h₂) hv (P1crsSame.iso f.φ hT)
  have e := p1cd_nodes_ncard f.φ
  change (p1TripObjF hl h x).dom.nodes.ncard = (p1CObj hR hβ' q).dom.nodes.ncard at e
  have ha : x.1.1 ≠ 0 := by
    intro ha
    have eT := p1TripObjF_dom_zero hl h x ha
    by_cases h₁ : q.1.1.1 = 0
    · -- the ghost cross-ratio against type `01`
      have eC := p1CObj_dom_01 hR hβ' q h₁ h₂
      have key : ∀ (X : NodalSurface 3) (Y : NodalSurface 5), X = p1TripDom0F l κ hl →
          Y = p1CDom01 _ h₂ (p1co_half₂ q) →
          X.Iso (Y.forgetMarked (p1cdLab (p1cdTau s'))) → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1off_coreT0_01 hl hK g
      exact key _ _ eT eC f.φ
    · -- one nodal pair against none
      rw [eT, p1CObj_dom_11 hR hβ' q h₁ h₂] at e
      have a1 : (p1TripDom0F l κ hl).nodes.ncard = 1 := Set.ncard_singleton _
      have b : (p1CDom11 _ _ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)).nodes.ncard = 0 :=
        p1cd11c_nodes_ncard _ _
      rw [a1, b] at e
      exact absurd e (by decide)
  refine ⟨ha, fun h₁ => ?_, h₂⟩
  -- no nodal pair against one
  rw [p1TripObjF_dom_ne hl h x ha, p1CObj_dom_01 hR hβ' q h₁ h₂] at e
  have a1 : (p1TripDomSaF x.1.1 l κ ha (p1to_half x) hl).nodes.ncard = 0 := Set.ncard_empty _
  have b : (p1CDom01 _ h₂ (p1co_half₂ q)).nodes.ncard = 1 := p1cd01c_nodes_ncard _
  rw [a1, b] at e
  exact absurd e (by decide)

end TC

end GWMemoir
