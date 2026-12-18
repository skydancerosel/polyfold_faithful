import GWMemoir.P1CrSepCr
import GWMemoir.P1CrSepLoc
import GWMemoir.P1EvSep

/-!
# The corner charts at different corners have no isomorphic objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Proposition 3.12
(p. 69) and Theorem 3.13 (p. 70: the transition sets), for the corner charts `C_s`
(`p1CornerUnif … (p1cdTau s)`) of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  At the corner `τ_s` the label `s` is the
point `z_k` of the middle ghost and the two other labels are `z_i, z_j` on the far ghost.  For
`s ≠ s'` no object of `C_s` is isomorphic to an object of `C_{s'}`
(**`p1crs_C_C_isEmpty`**).  The objects over `a₂ = 0` (types `00`, `10`) have `z_k` on another
component than `z_i, z_j`; those over `a₂ ≠ 0` (types `01`, `11`) have the three on one
component.  An isomorphism keeps the labels and maps components into components
(`P1crsSame.iso`), so with the third label `v`:

* `C_s ∋ α`, `C_{s'} ∋ α'` with `a₂' = 0`: `s', v` lie on one component of `α` and not of `α'`;
  symmetrically for `a₂ = 0`;
* types `01` and `11`: one and zero nodal pairs;
* types `01` and `01`: the isomorphism, read on the second sphere, keeps the node, and the
  cross-ratio `K_s(c₂, 0)` of the three labels and the node (in `χ`) is near `1`, `∞`, `0` for
  `s = 0, 1, 2` (`p1crsK_reg`);
* types `11` and `11`: the point `σ₁ = χ⁻¹(1/c₁)` of `α` (in `σ = 1/χ`: `c₁`) has the value
  `M_κ(e₀)`, so it is mapped to a point `Q` of `α'` with the value `M_κ(e₀)`; under
  `P1crsFar κ κ'` this point is `-e₂` or has `‖χ(Q)‖ > 8` (`p1crs_map11_loc`), so `|σ(Q)| < 1/8`,
  and `K_s(c₂, c₁) = K_{s'}(c₂', σ(Q))` lies in two disjoint regions.

## Main results

* `P1crsSame X i j`, **`P1crsSame.iso`**;
* `p1crs_obj34`, `p1crs_objN2`: the components on the objects of a corner chart;
* **`p1crs_core01`**, **`p1crs_core11`**: the two cross-ratio arguments on the domains;
* **`p1crs_C_C_obj`**: no isomorphism `p1CObjF hR hβ q τ_s ≅ p1CObjF hR' hβ' q' τ_{s'}`, `s ≠ s'`,
  for the same chart `C`, radii of detection (`P1csgRad`) and `P1crsFar κ κ'`;
* **`p1crs_C_C_isEmpty`**, **`p1crs_C_C_localTrans`**: on the uniformizers, and the local
  transition property `T4gLocalTrans` for `(C_s, C_{s'})` and `(C_{s'}, C_s)`;
* **`p1crs_C_C_witness`**: the chart of `p1corner_exists_chart` at `κ = κ' = p1Std`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Marked points on one component -/

/-- **The marked points `i` and `j` lie on one connected component.** -/
def P1crsSame {m : ℕ} (X : NodalSurface m) (i j : Fin m) : Prop :=
  X.marked i ∈ connectedComponent (X.marked j)

/-- **Isomorphisms keep `P1crsSame`**: a homeomorphism maps a connected component into a
connected component, and keeps the labels. -/
theorem P1crsSame.iso {m : ℕ} {X Y : NodalSurface m} (f : X.Iso Y) {i j : Fin m}
    (h : P1crsSame X i j) : P1crsSame Y i j := by
  unfold P1crsSame at *
  rw [← f.marked i, ← f.marked j]
  exact f.φ.continuous.image_connectedComponent_subset _ ⟨_, h, rfl⟩

/-- `z_i, z_j` (indices `3, 4`) lie on one component. -/
def P1crs34 (X : NodalSurface 5) : Prop := P1crsSame X 3 4 ∧ P1crsSame X 4 3

/-- `z_k` (index `2`) lies on another component than `z_i` and `z_j`. -/
def P1crsN2 (X : NodalSurface 5) : Prop := ¬ P1crsSame X 2 3 ∧ ¬ P1crsSame X 2 4

/-- Types `00`. -/
lemma p1crs_34_00 : P1crs34 p1CDom00 :=
  ⟨p1cd_comp_mem_cc 2 (pt 1) (pt 0), p1cd_comp_mem_cc 2 (pt 0) (pt 1)⟩

lemma p1crs_N2_00 : P1crsN2 p1CDom00 := by
  have key : ∀ z z' : S2, (NTSph.comp 2 1 z : chain3.X.S) ∉
      connectedComponent (NTSph.comp 2 2 z' : chain3.X.S) := fun z z' h => by
    have e : connectedComponent (NTSph.comp 2 2 z' : chain3.X.S) = range (NTSph.comp 2 2) :=
      ntoc_connectedComponent_eq (T := chain3) 2 z'
    rw [e] at h
    obtain ⟨w, hw⟩ := h
    exact absurd (NTSph.comp_inj.1 hw).1 (by decide)
  exact ⟨key _ _, key _ _⟩

/-- Type `10`. -/
lemma p1crs_34_10 {c : ℂ} (hc : P1cdPar c) : P1crs34 (p1CDom10c c hc) := by
  refine ⟨?_, ?_⟩ <;>
  · change (Sum.inr _ : S22) ∈ connectedComponent (Sum.inr _ : S22)
    rw [connectedComponent_inr]
    exact ⟨_, rfl⟩

lemma p1crs_N2_10 {c : ℂ} (hc : P1cdPar c) : P1crsN2 (p1CDom10c c hc) := by
  refine ⟨?_, ?_⟩ <;>
  · change (Sum.inl (pt 0) : S22) ∉ connectedComponent (Sum.inr _ : S22)
    rw [connectedComponent_inr]
    rintro ⟨y, hy⟩
    exact Sum.inr_ne_inl hy

/-- Type `01`. -/
lemma p1crs_34_01 {c : ℂ} (hc : P1cdPar c) : P1crs34 (p1CDom01c c hc) := by
  refine ⟨?_, ?_⟩ <;>
  · change (Sum.inr _ : S22) ∈ connectedComponent (Sum.inr _ : S22)
    rw [connectedComponent_inr]
    exact ⟨_, rfl⟩

/-- Type `11`: the sphere is connected. -/
lemma p1crs_34_11 {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂) :
    P1crs34 (p1CDom11c c₁ c₂ h₁ h₂) := by
  exact ⟨isPreconnected_univ.subset_connectedComponent (x := (p1cdW c₁ c₂ 4 : S2)) (mem_univ _)
    (mem_univ (p1cdW c₁ c₂ 3 : S2)),
    isPreconnected_univ.subset_connectedComponent (x := (p1cdW c₁ c₂ 3 : S2)) (mem_univ _)
    (mem_univ (p1cdW c₁ c₂ 4 : S2))⟩

/-! ## 2. The components on the objects of a corner chart -/

section Obj

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r)

/-- **On every object of the corner chart, `z_i, z_j` lie on one component.** -/
theorem p1crs_obj34 : P1crs34 (p1CObj hR hβ q).dom := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_dom_00 hR hβ q h₁ h₂]; exact p1crs_34_00
    · rw [p1CObj_dom_01 hR hβ q h₁ h₂]; exact p1crs_34_01 _
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_dom_10 hR hβ q h₁ h₂]; exact p1crs_34_10 _
    · rw [p1CObj_dom_11 hR hβ q h₁ h₂]; exact p1crs_34_11 _ _

/-- **Over `a₂ = 0` (types `00`, `10`), `z_k` lies on another component than `z_i, z_j`.** -/
theorem p1crs_objN2 (h₂ : q.1.1.2 = 0) : P1crsN2 (p1CObj hR hβ q).dom := by
  by_cases h₁ : q.1.1.1 = 0
  · rw [p1CObj_dom_00 hR hβ q h₁ h₂]; exact p1crs_N2_00
  · rw [p1CObj_dom_10 hR hβ q h₁ h₂]; exact p1crs_N2_10 _

end Obj

/-! ## 3. The argument by components -/

lemma p1crsLab_34 {s l : Fin 3} (h : l ≠ s) : p1crsLab s l = 3 ∨ p1crsLab s l = 4 := by
  rcases p1crsLab_mem s l with e | e | e
  · exact absurd ((p1crsLab_eq_two_iff s l).1 e) h
  · exact Or.inl e
  · exact Or.inr e

/-- **Components at two different corners**: if `z_i, z_j` lie on one component of `X` and `z_k`
on another component than `z_i, z_j` in `Y`, the labellings `τ_s` of `X` and `τ_{s'}` of `Y`,
`s ≠ s'`, give non-isomorphic surfaces: with the third label `v`, the labels `s', v` are on one
component of the first and not of the second. -/
theorem p1crs_comp_false {s s' : Fin 3} (hss : s ≠ s') {X Y : NodalSurface 5} (hX : P1crs34 X)
    (hY : P1crsN2 Y)
    (f : (X.forgetMarked (p1cdLab (p1cdTau s))).Iso (Y.forgetMarked (p1cdLab (p1cdTau s')))) :
    False := by
  obtain ⟨v, hvs, hvs'⟩ := p1crs_exists_third hss
  have h1 : P1crsSame (X.forgetMarked (p1cdLab (p1cdTau s))) s' v := by
    change P1crsSame X (p1crsLab s s') (p1crsLab s v)
    have hne : p1crsLab s s' ≠ p1crsLab s v := (p1crsLab_injective s).ne (Ne.symm hvs')
    rcases p1crsLab_34 (Ne.symm hss) with a | a <;> rcases p1crsLab_34 hvs with b | b <;>
      rw [a, b] at hne ⊢
    · exact absurd rfl hne
    · exact hX.1
    · exact hX.2
    · exact absurd rfl hne
  have h2 := P1crsSame.iso f h1
  change P1crsSame Y (p1crsLab s' s') (p1crsLab s' v) at h2
  rw [(p1crsLab_eq_two_iff s' s').2 rfl] at h2
  rcases p1crsLab_34 hvs' with b | b <;> rw [b] at h2
  · exact hY.1 h2
  · exact hY.2 h2

/-! ## 4. Types `01` and `01` -/

/-- The points `z_k, z_i, z_j` of type `01` are `inr χ⁻¹(1), inr χ⁻¹(1/c), inr χ⁻¹(i/c)`. -/
lemma p1crs_z01 (c : ℂ) {j : Fin 5} (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    p1cdZ01 c j = Sum.inr (nodeU_chart.symm (p1crsPos c j)) := by
  rcases hj with rfl | rfl | rfl
  · change Sum.inr (pt 0) = _
    rw [p1cd_pt0_eq]; rfl
  · rfl
  · rfl

/-- **Types `01` at two different corners are not isomorphic**: the isomorphism maps the second
sphere into itself (it carries the labels), maps the node `inr e₂` to itself, and is
holomorphic there; so `K_s(c, 0) = K_{s'}(c', 0)`, but these lie in disjoint regions
(`p1crsK_reg`). -/
theorem p1crs_core01 {s s' : Fin 3} (hss : s ≠ s') {a a' : ℂ} {h0 : a ≠ 0} {h : ‖a‖ < 1 / 2}
    {h0' : a' ≠ 0} {h' : ‖a'‖ < 1 / 2}
    (f : ((p1CDom01 a h0 h).forgetMarked (p1cdLab (p1cdTau s))).Iso
      ((p1CDom01 a' h0' h').forgetMarked (p1cdLab (p1cdTau s')))) : False := by
  have hc := p1cdPar_c h0 h
  have hc' := p1cdPar_c h0' h'
  have hm : ∀ l : Fin 3, f.φ (Sum.inr (nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s l)))) =
      Sum.inr (nodeU_chart.symm (p1crsPos (nodeSa_c a') (p1crsLab s' l))) := fun l => by
    rw [← p1crs_z01 _ (p1crsLab_mem s l), ← p1crs_z01 _ (p1crsLab_mem s' l)]
    exact f.marked l
  have hR := hm 0
  have hnode : f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr f.φ hR f.nodes
  have hol := p1crsRestrR_holo f.φ hR f.holo
  have hl : ∀ l, p1crsRestrR f.φ hR (nodeU_chart.symm (p1crsPos (nodeSa_c a) (p1crsLab s l))) =
      nodeU_chart.symm (p1crsPos (nodeSa_c a') (p1crsLab s' l)) := fun l =>
    p1crsRestrR_of f.φ hR (hm l)
  have hd : p1crsRestrR f.φ hR (nodeU_chart.symm 0) = nodeU_chart.symm 0 := by
    rw [← p1cd_pt2_eq]; exact p1crsRestrR_of f.φ hR hnode
  have hX := p1cd_cr_eq_of_holo hol (p1crsPos_lab_ne hc s (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc s (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc s (by decide : (1 : Fin 3) ≠ 2)) (p1crsPos_lab_ne_zero hc s 1).symm
    (p1crsPos_lab_ne hc' s' (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc' s' (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc' s' (by decide : (1 : Fin 3) ≠ 2)) (p1crsPos_lab_ne_zero hc' s' 1).symm
    (hl 0) (hl 1) (hl 2) hd
  change p1crsK s (nodeSa_c a) 0 = p1crsK s' (nodeSa_c a') 0 at hX
  have h00 : ‖(0 : ℂ)‖ ≤ 1 / 8 := by rw [norm_zero]; norm_num
  have r1 := p1crsK_reg hc.ne0 (p1crs_norm_c_le h0 h) h00 s
  have r2 := p1crsK_reg hc'.ne0 (p1crs_norm_c_le h0' h') h00 s'
  rw [hX] at r1
  exact p1crsReg_disjoint hss r1 r2

/-! ## 5. Types `11` and `11` -/

lemma p1crs_inv_neg_I_mul {c : ℂ} (hc : c ≠ 0) : (-Complex.I * c)⁻¹ = Complex.I / c := by
  refine inv_eq_of_mul_eq_one_right ?_
  have e : (-Complex.I * c) * (Complex.I / c) = -(Complex.I * Complex.I) * (c / c) := by ring
  rw [e, Complex.I_mul_I, div_self hc]
  ring

/-- The points `z_k, z_j, z_i` of type `11` are `R χ⁻¹(1), R χ⁻¹(1/c₂), R χ⁻¹(i/c₂)`, read in
`σ = 1/χ`. -/
lemma p1crs_w11 (c₁ : ℂ) {c₂ : ℂ} (hc₂ : c₂ ≠ 0) {j : Fin 5} (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    nodeU_chart.symm (p1cdV c₁ c₂ j) = p1crsPt (p1crsPos c₂ j) := by
  rcases hj with rfl | rfl | rfl
  · change nodeU_chart.symm 1 = p1crsPt 1
    rw [p1crs_chi_symm_eq one_ne_zero, inv_one]
  · change nodeU_chart.symm c₂ = p1crsPt (1 / c₂)
    rw [p1crs_chi_symm_eq hc₂, one_div]
  · change nodeU_chart.symm (-Complex.I * c₂) = p1crsPt (Complex.I / c₂)
    rw [p1crs_chi_symm_eq (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hc₂),
      p1crs_inv_neg_I_mul hc₂]

/-- `σ₁ = χ⁻¹(1/c₁)` is `R χ⁻¹(c₁)`. -/
lemma p1crs_P_eq {c : ℂ} (hc : c ≠ 0) : p1cdP c = p1crsPt c := by
  rw [p1cdP, p1crs_chi_symm_eq (one_div_ne_zero hc), one_div, inv_inv]

/-- **Types `11` at two different corners, with the image of `σ₁` near `-e₂`, are not
isomorphic**: if the isomorphism maps `σ₁` (at `σ = c₁`) to `-e₂` or to a point with
`‖χ‖ > 8` (so `|σ| < 1/8`), then `K_s(c₂, c₁) = K_{s'}(c₂', σ(Q))`, two points of disjoint
regions. -/
theorem p1crs_core11 {s s' : Fin 3} (hss : s ≠ s') {a₁ a₂ a₁' a₂' : ℂ} {h01 : a₁ ≠ 0}
    {h1 : ‖a₁‖ < 1 / 2} {h02 : a₂ ≠ 0} {h2 : ‖a₂‖ < 1 / 2} {k01 : a₁' ≠ 0} {k1 : ‖a₁'‖ < 1 / 2}
    {k02 : a₂' ≠ 0} {k2 : ‖a₂'‖ < 1 / 2}
    (f : ((p1CDom11 a₁ a₂ h01 h1 h02 h2).forgetMarked (p1cdLab (p1cdTau s))).Iso
      ((p1CDom11 a₁' a₂' k01 k1 k02 k2).forgetMarked (p1cdLab (p1cdTau s'))))
    (hQ : (f.φ (p1cdP (nodeSa_c a₁)) : S2) = -pt 2 ∨
      8 < ‖nodeU_chart (f.φ (p1cdP (nodeSa_c a₁)) : S2)‖) : False := by
  have hc₁ := p1cdPar_c h01 h1
  have hc₂ := p1cdPar_c h02 h2
  have hc₂' := p1cdPar_c k02 k2
  set Q : S2 := f.φ (p1cdP (nodeSa_c a₁)) with hQdef
  -- the coordinate of `Q` in `σ`
  obtain ⟨d, hd, hQd⟩ : ∃ d : ℂ, ‖d‖ ≤ 1 / 8 ∧ Q = p1crsPt d := by
    by_cases hQn : Q = -pt 2
    · exact ⟨0, by rw [norm_zero]; norm_num, by rw [hQn, p1crsPt_zero]⟩
    · have e := hQ.resolve_left hQn
      have h0 : nodeU_chart Q ≠ 0 := fun h => by rw [h, norm_zero] at e; linarith
      refine ⟨(nodeU_chart Q)⁻¹, ?_, p1crs_eq_pt hQn h0⟩
      rw [norm_inv]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
  have hm : ∀ l : Fin 3, f.φ (p1crsPt (p1crsPos (nodeSa_c a₂) (p1crsLab s l))) =
      p1crsPt (p1crsPos (nodeSa_c a₂') (p1crsLab s' l)) := fun l => by
    rw [← p1crs_w11 (nodeSa_c a₁) hc₂.ne0 (p1crsLab_mem s l),
      ← p1crs_w11 (nodeSa_c a₁') hc₂'.ne0 (p1crsLab_mem s' l)]
    exact f.marked l
  have hP : f.φ (p1crsPt (nodeSa_c a₁)) = p1crsPt d := by
    rw [← p1crs_P_eq hc₁.ne0]; exact hQd
  have hc₁le := p1crs_norm_c_le h01 h1
  have hc₁8 : ‖nodeSa_c a₁‖ ≤ 1 / 8 := by linarith
  have hX := p1crs_cr_eq_of_holo_R (ψ := f.φ) f.holo
    (p1crsPos_lab_ne hc₂ s (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc₂ s (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc₂ s (by decide : (1 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne_small hc₂ (p1crs_norm_c_le h02 h2) s 1 hc₁8)
    (p1crsPos_lab_ne hc₂' s' (by decide : (0 : Fin 3) ≠ 1))
    (p1crsPos_lab_ne hc₂' s' (by decide : (0 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne hc₂' s' (by decide : (1 : Fin 3) ≠ 2))
    (p1crsPos_lab_ne_small hc₂' (p1crs_norm_c_le k02 k2) s' 1 hd)
    (hm 0) (hm 1) (hm 2) hP
  change p1crsK s (nodeSa_c a₂) (nodeSa_c a₁) = p1crsK s' (nodeSa_c a₂') d at hX
  have r1 := p1crsK_reg hc₂.ne0 (p1crs_norm_c_le h02 h2) hc₁8 s
  have r2 := p1crsK_reg hc₂'.ne0 (p1crs_norm_c_le k02 k2) hd s'
  rw [hX] at r1
  exact p1crsReg_disjoint hss r1 r2

/-! ## 6. The objects of two corner charts -/

section CC

variable {C : NTChart chain3 ntCentre3} {κ κ' : p1Conf3} {r r' : ℝ} (hR : P1coRad C κ r)
  (hR' : P1coRad C κ' r') (hD : P1csgRad C r) (hD' : P1csgRad C r') {β β' : ℝ → ℝ}
  (hβ : IsCutoff β) (hβ' : IsCutoff β') (hF : P1crsFar κ κ')

include hD hD' hF

/-- **Types `11` and `11`, on the objects**: `σ₁` of the first object has the value `M_κ(e₀)`
(`p1csg_sig`); its image has the same value, so it is `-e₂` or at `‖χ‖ > 1/(4|c₁'|) ≥ 8`
(`p1crs_map11_loc`). -/
theorem p1crs_obj11 {s s' : Fin 3} (hss : s ≠ s') (q : p1coO C r) (q' : p1coO C r')
    (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (h₁' : q'.1.1.1 ≠ 0) (h₂' : q'.1.1.2 ≠ 0)
    (f : (p1CObjF hR hβ q (p1cdTau s)).Iso (p1CObjF hR' hβ' q' (p1cdTau s'))) : False := by
  have hsig := p1csg_sig hD hR le_rfl hβ q
  have hi' := hD'.2 _ (p1co_lt q')
  have hread' := (hR'.adm _ (p1co_lt q')).small.read
  have hc' := p1crs_norm_c_le h₁' (p1co_half₁ q')
  have hloc : ∀ y, p1CMap11 C.L κ' β' q'.1.1.1 q'.1.1.2 (ntocEta C q'.1.2) y = p1Mob κ (pt 0) →
      y = -pt 2 ∨ 8 < ‖nodeU_chart y‖ := fun y hy => by
    rcases p1crs_map11_loc hread' hi' hβ' hF h₁' (p1co_half₁ q') h₂' (p1co_half₂ q') hy with
      e | e
    · exact Or.inl e
    · right
      nlinarith [norm_nonneg (nodeU_chart y), norm_nonneg (nodeSa_c q'.1.1.1)]
  revert f hsig
  unfold p1CObjF
  generalize p1CObj_forget hR hβ q (p1cdTau s) = hα
  generalize p1CObj_forget hR' hβ' q' (p1cdTau s') = hα'
  revert hα hα'
  rw [p1CObj_of_11 hR hβ q h₁ h₂, p1CObj_of_11 hR' hβ' q' h₁' h₂']
  intro hα hα' f hsig
  have e0 := (hsig.1 (p1cdP (nodeSa_c q.1.1.1))).2 rfl
  have hc := f.comm (p1cdP (nodeSa_c q.1.1.1))
  exact p1crs_core11 hss (h01 := h₁) (h1 := p1co_half₁ q) (h02 := h₂) (h2 := p1co_half₂ q)
    (k01 := h₁') (k1 := p1co_half₁ q') (k02 := h₂') (k2 := p1co_half₂ q') f.φ
    (hloc _ (hc.trans e0))

/-- **No object of the corner chart `C_s` is isomorphic to an object of `C_{s'}`**, `s ≠ s'`: for
the same chart `C`, Möbius maps `κ, κ'` with `P1crsFar κ κ'`, radii `r, r'` of the corner
charts (`P1coRad`) which are radii of detection (`P1csgRad`), and any cut-offs. -/
theorem p1crs_C_C_obj {s s' : Fin 3} (hss : s ≠ s') (q : p1coO C r) (q' : p1coO C r')
    (f : (p1CObjF hR hβ q (p1cdTau s)).Iso (p1CObjF hR' hβ' q' (p1cdTau s'))) : False := by
  by_cases h₂' : q'.1.1.2 = 0
  · exact p1crs_comp_false hss (p1crs_obj34 hR hβ q) (p1crs_objN2 hR' hβ' q' h₂') f.φ
  by_cases h₂ : q.1.1.2 = 0
  · exact p1crs_comp_false (Ne.symm hss) (p1crs_obj34 hR' hβ' q') (p1crs_objN2 hR hβ q h₂)
      f.φ.symm
  have e := p1cd_nodes_ncard f.φ
  change (p1CObj hR hβ q).dom.nodes.ncard = (p1CObj hR' hβ' q').dom.nodes.ncard at e
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₁' : q'.1.1.1 = 0
    · have hX := p1CObj_dom_01 hR hβ q h₁ h₂
      have hY := p1CObj_dom_01 hR' hβ' q' h₁' h₂'
      have key : ∀ (X Y : NodalSurface 5), X = p1CDom01 _ h₂ (p1co_half₂ q) →
          Y = p1CDom01 _ h₂' (p1co_half₂ q') →
          (X.forgetMarked (p1cdLab (p1cdTau s))).Iso
            (Y.forgetMarked (p1cdLab (p1cdTau s'))) → False := by
        intro X Y eX eY g
        subst eX eY
        exact p1crs_core01 hss g
      exact key _ _ hX hY f.φ
    · rw [p1CObj_dom_01 hR hβ q h₁ h₂, p1CObj_dom_11 hR' hβ' q' h₁' h₂'] at e
      have a : (p1CDom01 _ h₂ (p1co_half₂ q)).nodes.ncard = 1 := p1cd01c_nodes_ncard _
      have b : (p1CDom11 _ _ h₁' (p1co_half₁ q') h₂' (p1co_half₂ q')).nodes.ncard = 0 :=
        p1cd11c_nodes_ncard _ _
      rw [a, b] at e
      exact absurd e (by decide)
  · by_cases h₁' : q'.1.1.1 = 0
    · rw [p1CObj_dom_11 hR hβ q h₁ h₂, p1CObj_dom_01 hR' hβ' q' h₁' h₂'] at e
      have a : (p1CDom11 _ _ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)).nodes.ncard = 0 :=
        p1cd11c_nodes_ncard _ _
      have b : (p1CDom01 _ h₂' (p1co_half₂ q')).nodes.ncard = 1 := p1cd01c_nodes_ncard _
      rw [a, b] at e
      exact absurd e (by decide)
    · exact p1crs_obj11 hR hR' hD hD' hβ hβ' hF hss q q' h₁ h₂ h₁' h₂' f

end CC

/-! ## 7. The uniformizers -/

section Unif

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {κ κ' : p1Conf3} {r r' : ℝ} (hR : P1coRad C κ r) (hR' : P1coRad C κ' r')
  (hD : P1csgRad C r) (hD' : P1csgRad C r') {β β' : ℝ → ℝ} (hβ : IsCutoff β)
  (hβ' : IsCutoff β') (hF : P1crsFar κ κ')

include hF

/-- **`C_s ∩ C_{s'} = ∅`**, `s ≠ s'`: no object of the corner chart with the labelling `τ_s` is
isomorphic to an object of the corner chart with the labelling `τ_{s'}`, for the same chart `C`
and `P1crsFar κ κ'`. -/
theorem p1crs_C_C_isEmpty {s s' : Fin 3} (hss : s ≠ s')
    (z : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).O)
    (z' : (p1CornerUnif C h1 hL hβ' hR' hD' (p1cdTau s')).O) :
    IsEmpty (StableMap.Iso ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).obj z).1
      ((p1CornerUnif C h1 hL hβ' hR' hD' (p1cdTau s')).obj z').1) :=
  ⟨fun f => p1crs_C_C_obj hR hR' hD hD' hβ hβ' hF hss (p1cuPt z.down) (p1cuPt z'.down) f⟩

/-- **The local transition property for `(C_s, C_{s'})` and `(C_{s'}, C_s)`**, `s ≠ s'`, on every
family `t4gCat Ob haut` containing the objects of both charts: the transition sets are empty
(`p1crs_C_C_isEmpty`). -/
theorem p1crs_C_C_localTrans {s s' : Fin 3} (hss : s ≠ s') {ι : Type}
    {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (hin : p1cuOb C hβ hR (p1cdTau s) ⊆ ⋃ i, Ob i)
    (hin' : p1cuOb C hβ' hR' (p1cdTau s') ⊆ ⋃ i, Ob i) :
    T4gLocalTrans Ob haut (t4gLiftU hin (p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)))
        (t4gLiftU hin' (p1CornerUnif C h1 hL hβ' hR' hD' (p1cdTau s'))) ∧
      T4gLocalTrans Ob haut (t4gLiftU hin' (p1CornerUnif C h1 hL hβ' hR' hD' (p1cdTau s')))
        (t4gLiftU hin (p1CornerUnif C h1 hL hβ hR hD (p1cdTau s))) :=
  p1es_localTrans_lift _ _ hin hin' fun z z' =>
    p1crs_C_C_isEmpty C h1 hL hR hR' hD hD' hβ hβ' hF hss z z'

end Unif

/-- **Witness**: the chart of `p1corner_exists_chart` at `κ = κ' = p1Std` with the standard
cut-off and its radius (`P1coRad`, `P1csgRad`); `P1crsFar p1Std p1Std` holds, and for `s ≠ s'`
the corner charts `C_s` and `C_{s'}` have no isomorphic objects. -/
theorem p1crs_C_C_witness :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (r : ℝ)
      (hR : P1coRad C p1Std r) (hD : P1csgRad C r),
      P1crsFar p1Std p1Std ∧
      ∀ (s s' : Fin 3), s ≠ s' → ∀ z z',
        IsEmpty (StableMap.Iso
          ((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD (p1cdTau s)).obj z).1
          ((p1CornerUnif C h1 hL Neck.isCutoff_stdCutoff hR hD (p1cdTau s')).obj z').1) := by
  obtain ⟨C, h1, hL, -, -, -, -, -, -, H⟩ := p1corner_exists_chart
  obtain ⟨r, -, hR, hD, -⟩ := H p1Std Neck.isCutoff_stdCutoff
  exact ⟨C, h1, hL, r, hR, hD, p1crs_far_self p1Std, fun s s' hss z z' =>
    p1crs_C_C_isEmpty C h1 hL hR hR hD hD _ _ (p1crs_far_self p1Std) hss z z'⟩

end GWMemoir
