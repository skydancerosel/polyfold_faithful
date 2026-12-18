import GWMemoir.P1CornerRegCmp

/-!
# Regularity of the glued maps of the corner charts of types `10` and `01`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4), Theorem 2.49 (p. 50) and §3.1 (Definition 3.9, p. 70), for the corner charts of
`M̄₀,₃(ℙ¹, 1)` on the chain `chain3` (`GWMemoir.P1CornerGlue`).  Let `u = exp_{c.fold}(η)`,
`c = ntCentre3`, with `u_A, u_B, u_C` its components.  The maps of types `10` and `01` are maps of
`S² ⊔ S²` with the one node `inl e₂ ∼ inr e₂`; this file proves `P1NReg0 δ₀` for them:
continuous, of class `(3, δ₀)` at the two nodal points, `H³_loc` elsewhere, matching values.

## The input

`P1crSmall C η`: `η` is a continuous matching section along `c.fold`, represented by a block
tuple, small for the atlas of `C` (`P1nzSmall`), and `exp_{c.fold}(η)` read in the chart at `e₂`
is `P1cgRead C.L 1 η`.  For `C.L = p1NLoc` all the points of `E_c` of small norm satisfy it
(**`p1cr_exists_small`**).  No hypothesis on the Sobolev class of the readings at the nodes is
used: the glued map is local in `u`, and every point of the glued sphere sees `u` only at points
off the nodal points of `chain3`, or at the node which is not glued.

## The two types

* Type `10`: the first sphere is `⊕_{a₁}(u_A, u_B) ∘ M_{c₁}`.  At `y ≠ e₂` it has the local form
  (**`p1cr_loc10`**): `p1cr_gl_local` with `u_A` at `M_{c₁} y ≠ e₂` and `u_B` at
  `Θ_{a₁}(M_{c₁} y) ≠ ±e₂`.  On the unit disc it is `u_B ∘ r` (`p1cg10_inner`), and
  `r ∘ χ⁻¹ = σ₁⁻¹`, so at `inl e₂` its class is that of `u_B` at `-e₂`
  (**`p1cr_class10_inl`**).  The second sphere is `u_C`.
* Type `01`: the first sphere is `u_A`.  The second sphere is `⊕_{a₂}(u_B ∘ r, u_C) ∘ R`; at
  `y ≠ e₂` it has the local form (**`p1cr_loc01`**), and on the unit disc it is `u_B`
  (`p1cr_gl01_inner`), so at `inr e₂` its class is that of `u_B` at `e₂` (**`p1cr_class01_inr`**).

## Main statements

* **`p1cr_reg10`**, **`p1cr_reg01`**: `P1NReg0 δ₀ (p1CMap10 C.L κ β a₁ η)` and
  `P1NReg0 δ₀ (p1CMap01 C.L κ β a₂ η)` for `0 < |a_i| < 1/2`, `δ₀ = C.δ 0`;
* **`p1cr_exists_reg`**: for a chart with `C.L = p1NLoc` there is `r > 0` such that these hold
  for the maps `p1CMapE10`, `p1CMapE01` of all points `x` of `E_c` with `‖x‖ < r`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The nodal points of the chain -/

/-- The nodal points of `chain3`: `e₂ ∈ A`, `±e₂ ∈ B`, `e₂ ∈ C`. -/
lemma p1cr_chain3_nodal {v : Fin (chain3.k + 1)} {z : S2}
    (h : NTSph.comp chain3.k v z ∈ chain3.X.nodalPts) :
    (v = 0 ∧ z = pt 2) ∨ (v = 1 ∧ z = pt 2) ∨ (v = 1 ∧ z = -pt 2) ∨ (v = 2 ∧ z = pt 2) := by
  obtain ⟨p, hp, hx⟩ := h
  rw [chain3_nodes] at hp
  rcases hp with rfl | hp
  · rcases Sym2.mem_iff.1 hx with h | h
    · exact Or.inl (NTSph.comp_inj.1 h)
    · exact Or.inr (Or.inl (NTSph.comp_inj.1 h))
  · have hp' : p = s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := hp
    subst hp'
    rcases Sym2.mem_iff.1 hx with h | h
    · exact Or.inr (Or.inr (Or.inl (NTSph.comp_inj.1 h)))
    · exact Or.inr (Or.inr (Or.inr (NTSph.comp_inj.1 h)))

lemma p1cr_nn0 {z : S2} (hz : z ≠ pt 2) :
    NTSph.comp chain3.k 0 z ∉ chain3.X.nodalPts := fun h => by
  rcases p1cr_chain3_nodal h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact hz h
  all_goals exact absurd h (by decide)

lemma p1cr_nn1 {z : S2} (hz : z ≠ pt 2) (hz' : z ≠ -pt 2) :
    NTSph.comp chain3.k 1 z ∉ chain3.X.nodalPts := fun h => by
  rcases p1cr_chain3_nodal h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact hz h
  · exact hz' h
  · exact absurd h (by decide)

lemma p1cr_nn2 {z : S2} (hz : z ≠ pt 2) :
    NTSph.comp chain3.k 2 z ∉ chain3.X.nodalPts := fun h => by
  rcases p1cr_chain3_nodal h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact hz h

lemma p1cr_endPt_A : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
  ⟨_, p1cd00_node0, Sym2.mem_mk_left _ _⟩

lemma p1cr_endPt_B : chain3.endPt (1, true) ∈ chain3.X.nodalPts :=
  ⟨_, p1cd00_node0, Sym2.mem_mk_right _ _⟩

lemma p1cr_endPt_B' : chain3.endPt (1, false) ∈ chain3.X.nodalPts :=
  ⟨_, p1cd00_node1, Sym2.mem_mk_left _ _⟩

lemma p1cr_endPt_C : chain3.endPt (2, true) ∈ chain3.X.nodalPts :=
  ⟨_, p1cd00_node1, Sym2.mem_mk_right _ _⟩

/-! ## 2. The partner map and the inversion -/

lemma p1cr_theta_ne_pt2 (a : ℂ) {y : S2} (hy : y ≠ -pt 2) : p1cgTheta a y ≠ pt 2 := by
  intro h
  have h1 : gwIso_R y = pt 2 := by
    have := congrArg (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm h
    rw [p1cgTheta, Diffeomorph.symm_apply_apply] at this
    rw [this]
    have h2 := (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm_apply_apply (pt 2)
    rw [show sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a) (pt 2) = pt 2 from p1cgSc_pt2 a] at h2
    exact h2
  exact hy (by rw [← gwIso_R_R y, h1, gwIso_R_pt2])

lemma p1cr_R_ne_neg {y : S2} (hy : y ≠ pt 2) : gwIso_R y ≠ -pt 2 := fun h =>
  hy (by rw [← gwIso_R_R y, h, gwIso_R_neg_pt2])

lemma p1cr_R_ne_pt2 {y : S2} (hy : y ≠ -pt 2) : gwIso_R y ≠ pt 2 := fun h =>
  hy (by rw [← gwIso_R_R y, h, gwIso_R_pt2])

lemma p1cr_Sc_ne_pt2 (a : ℂ) {y : S2} (hy : y ≠ pt 2) : p1cgSc a y ≠ pt 2 := fun h =>
  hy ((sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).injective (h.trans (p1cgSc_pt2 a).symm))

/-! ## 3. The input -/

/-- **The input on the section `η` along `c.fold`**: continuous, matching, represented by a
block tuple, small for the atlas, and `exp_{c.fold}(η)` read in the chart at `e₂`. -/
structure P1crSmall (C : NTChart chain3 ntCentre3) (η : Section E2 chain3.X) : Prop where
  cont : IsContSection ntCentre3.fold η
  matching : IsMatchingSection chain3.X η
  rep : ∃ v : (blocks C.A C.δ C.h0 C.hmono) 0,
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v
  small : P1nzSmall C.L C.ntAtlas η
  read : P1cgRead C.L 1 η

/-- **The points of `E_c` of small norm satisfy the input**, for `C.L = p1NLoc`. -/
theorem p1cr_exists_small (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1crSmall C (ntocEta C x) := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_small C C.L
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hc, hm, hrep, -⟩ := ntocEta_spec C x
  exact ⟨hc, hm, ⟨x.1, hrep⟩, h _ x.1 hc hrep hx, by rw [hL]; exact p1cgRead_loc _⟩

section Maps

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)

include hη

lemma P1crSmall.continuous : Continuous (ntExp ntCentre3 C.L η) :=
  ntoc_continuous C C.L (M := id) contMDiff_id hη.cont hη.small

/-- The component `v` of `exp_{c.fold}(η)`, composed with a smooth `M`, has the local form off
the nodal points. -/
lemma P1crSmall.loc {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    (v : Fin (chain3.k + 1)) {z : S2} (hz : NTSph.comp chain3.k v z ∉ chain3.X.nodalPts) :
    P1NGluLocal (fun z' => M (p1cgCmp (ntExp ntCentre3 C.L η) v z')) z := by
  obtain ⟨v₀, hrep⟩ := hη.rep
  exact p1cr_loc_cmp C C.L hM hη.cont hrep hη.small v hz

lemma P1crSmall.loc' (v : Fin (chain3.k + 1)) {z : S2}
    (hz : NTSph.comp chain3.k v z ∉ chain3.X.nodalPts) :
    P1NGluLocal (fun z' => p1cgCmp (ntExp ntCentre3 C.L η) v z') z :=
  hη.loc contMDiff_id v hz

/-- The class `(3, δ₀)` of the component `vb.1` of `M ∘ exp_{c.fold}(η)` at its nodal point. -/
lemma P1crSmall.class {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    {vb : Fin (chain3.k + 1) × Bool} (hn : chain3.endPt vb ∈ chain3.X.nodalPts) :
    ∃ s₁ : ℝ, (∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        M (ntExp ntCentre3 C.L η (NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm (expPolar p)))) ∈
          (extChartAt 𝓘(ℝ, E2) (M (ntExp ntCentre3 C.L η (chain3.endPt vb)))).source) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 (C.δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₁) *
        ℓ (extChartAt 𝓘(ℝ, E2) (M (ntExp ntCentre3 C.L η (chain3.endPt vb)))
            (M (ntExp ntCentre3 C.L η
              (NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm (expPolar p))))) -
          extChartAt 𝓘(ℝ, E2) (M (ntExp ntCentre3 C.L η (chain3.endPt vb)))
            (M (ntExp ntCentre3 C.L η (chain3.endPt vb)))) := by
  obtain ⟨v₀, hrep⟩ := hη.rep
  exact p1cr_class_cmp C C.L hM hη.cont hrep hη.small ntocStd_ntCentre3 (C.hδ 0) hn

/-- **The class `(3, δ₀)` at a nodal point of `S² ⊔ S²` from a nodal point of the chain**: if
near `x` (a nodal point of `S² ⊔ S²`, chart `ψ`) the map `w` is `M ∘ exp_{c.fold}(η)` on the
component `vb.1` read in the coordinate `ntSgnHol vb.2`. -/
lemma P1crSmall.isClassNear {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    {vb : Fin (chain3.k + 1) × Bool} (hn : chain3.endPt vb ∈ chain3.X.nodalPts)
    {ψ : OpenPartialHomeomorph twoSpheres.S ℂ} {x : twoSpheres.S}
    (hψ : twoSpheres.IsHolChart ψ x) (hψt : ψ.target = univ) {w : twoSpheres.S → S2}
    (hw : ∀ z : ℂ, ‖z‖ < 1 → w (ψ.symm z) =
      M (ntExp ntCentre3 C.L η (NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm z)))) :
    twoSpheres.IsClassNear (E := E2) 3 (C.δ 0) w x := by
  obtain ⟨s₁, h1, h2⟩ := hη.class hM hn
  set g : ℂ → S2 := fun z =>
    M (ntExp ntCentre3 C.L η (NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm z))) with hg
  have hg0 : g 0 = M (ntExp ntCentre3 C.L η (chain3.endPt vb)) := by
    simp only [hg, ntoc_sgnHol_symm_zero]
    rfl
  have hgc : Continuous g :=
    (ntoc_continuous C C.L hM hη.cont hη.small).comp
      ((NTSph.continuous_comp _ _).comp (ntSgnHol_contMDiff_symm vb.2).continuous)
  refine p1cr_isClassNear_of hψ hψt hgc one_pos hw C.h0 (s₁ := s₁) ?_ ?_
  · rw [hg0]; exact h1
  · rw [hg0]; exact h2

end Maps

/-! ## 4. Type `10` -/

section Ten

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2)

include hη hβ ha0 ha

/-- **The first sphere of type `10` has the local form at `y ≠ e₂`.** -/
theorem p1cr_loc10 {y : S2} (hy : y ≠ pt 2) :
    P1NGluLocal (fun y => p1cgGl10 (ntExp ntCentre3 C.L η) β a₁ (Sum.inl y)) y := by
  set u := ntExp ntCentre3 C.L η with hu
  have hy' : p1cgSc a₁ y ≠ pt 2 := p1cr_Sc_ne_pt2 a₁ hy
  have key : P1NGluLocal (p1NGl β a₁ (p1cgW1 u)) (p1cgSc a₁ y) :=
    p1cr_gl_local hβ a₁ (p1cg_continuous_W1 hη.continuous) (ρ := 1)
      (by have := p1cg_exp_lt_half ha0 ha; linarith)
      (fun z hz hzρ => (hη.read.main z hz hzρ).1) (fun z => (hη.read.ghost 1 (by decide) z).1)
      (hη.loc' 0 (p1cr_nn0 hy'))
      (fun hy'' => hη.loc' 1 (p1cr_nn1 (p1cr_theta_ne_pt2 a₁ hy'') (p1cr_theta_ne_neg a₁ hy')))
  exact p1cr_loc_comp_diffeo (sdlJ_scale (nodeSa_c a₁) (nodeSa_c_ne_zero a₁)) key

/-- **The class of type `10` at `inl e₂`** is that of `u_B` at `-e₂`. -/
theorem p1cr_class10_inl :
    twoSpheres.IsClassNear (E := E2) 3 (C.δ 0) (p1CMap10 C.L κ β a₁ η) (Sum.inl (pt 2)) := by
  refine hη.isClassNear (contMDiff_p1Mob_left κ) (vb := (1, false)) p1cr_endPt_B' isHolChart_inl
    nodeSec_holChartInl_target fun z hz => ?_
  refine (congrArg (p1CMap10 C.L κ β a₁ η) (nodeSec_holChartInl_symm z)).trans ?_
  change p1Mob κ (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁ (Sum.inl (nodeU_chart.symm z))) = _
  have h1 : ‖nodeU_chart (nodeU_chart.symm z)‖ ≤ 1 := by rw [nodeSa_chi_chi_symm]; exact hz.le
  rw [p1cg10_inner _ hβ ha0 ha (nodeSa_chi_symm_ne z) h1 (hη.read.ghost 1 (by decide) _).1,
    ← p1cr_sgnHol_false_symm]
  rfl

omit hβ ha0 ha in
/-- **The class of type `10` at `inr e₂`** is that of `u_C` at `e₂`. -/
theorem p1cr_class10_inr :
    twoSpheres.IsClassNear (E := E2) 3 (C.δ 0) (p1CMap10 C.L κ β a₁ η) (Sum.inr (pt 2)) := by
  refine hη.isClassNear (contMDiff_p1Mob_left κ) (vb := (2, true)) p1cr_endPt_C isHolChart_inr
    rfl fun z _ => ?_
  exact (congrArg (p1CMap10 C.L κ β a₁ η) (nodeSec_holChartInr_symm z)).trans rfl

/-- **Type `10` satisfies `P1NReg0 δ₀`.** -/
theorem p1cr_reg10 : P1NReg0 (C.δ 0) (p1CMap10 C.L κ β a₁ η) where
  continuous := p1CMap10_continuous hβ C.L κ hη.continuous hη.read.avoid
    (by have := p1cg_exp_lt_half ha0 ha; norm_num at this ⊢; linarith)
  nodal x hx := by
    rcases twoSpheres_nodal_cases hx with rfl | rfl
    · exact p1cr_class10_inl hη hβ κ ha0 ha
    · exact p1cr_class10_inr hη κ
  regular x hx := by
    have hc := p1CMap10_continuous hβ C.L κ (a₁ := a₁) hη.continuous hη.read.avoid
      (by have := p1cg_exp_lt_half ha0 ha; norm_num at this ⊢; linarith)
    rcases x with y | z
    · have hy : y ≠ pt 2 := fun h => hx ⟨_, rfl, by rw [h]; exact Sym2.mem_mk_left _ _⟩
      exact p1cr_isHlocNear_inl hc
        (p1cr_loc_comp_left (contMDiff_p1Mob_left κ) (p1cr_loc10 hη hβ ha0 ha hy))
    · have hz : z ≠ pt 2 := fun h => hx ⟨_, rfl, by rw [h]; exact Sym2.mem_mk_right _ _⟩
      exact p1cr_isHlocNear_inr hc (hη.loc (contMDiff_p1Mob_left κ) 2 (p1cr_nn2 hz))
  matching := p1CMap10_matching C.L κ hβ a₁ hη.matching (hη.read.ghost 1 (by decide) _).1 _ _ rfl

end Ten

/-! ## 5. Type `01` -/

/-- **The second sphere of type `01` on the unit disc is `u_B`.** -/
theorem p1cr_gl01_inner (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₂ : ℂ}
    (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ ≤ 1) :
    p1cgGl01 u β a₂ (Sum.inr y) = p1cgCmp u 1 y := by
  rw [p1cgGl01_inr, p1cg_gl_far hβ a₂ _ ?_]
  · change p1cgCmp u 1 (rotS ntFlip (gwIso_R y)) = _
    rw [p1cg_R_eq_flip, p1cg_flip_flip]
  · by_cases h2 : y = pt 2
    · left; rw [h2, gwIso_R_pt2]
    · right
      have h0 : nodeU_chart y ≠ 0 := fun h => h2 ((nodeSa_chi_eq_zero_iff hy).1 h)
      rw [← nodeSa_chi_symm_chi hy, p1cg_R_chi h0, nodeSa_chi_chi_symm, norm_inv]
      have hpos : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 h0
      have h3 : 1 ≤ ‖nodeU_chart y‖⁻¹ := by rw [le_inv_comm₀ one_pos hpos, inv_one]; exact h1
      exact (p1cg_exp_lt_one ha0 ha).le.trans h3

section One

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₂ : ℂ} (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)

include hη hβ ha0 ha

/-- **The second sphere of type `01` has the local form at `y ≠ e₂`.** -/
theorem p1cr_loc01 {y : S2} (hy : y ≠ pt 2) :
    P1NGluLocal (fun y => p1cgGl01 (ntExp ntCentre3 C.L η) β a₂ (Sum.inr y)) y := by
  set u := ntExp ntCentre3 C.L η with hu
  have hRy : gwIso_R y ≠ -pt 2 := p1cr_R_ne_neg hy
  have hWl : ∀ z : S2, z ≠ pt 2 → z ≠ -pt 2 →
      P1NGluLocal (fun z' => p1cgW2 u (Sum.inl z')) z := fun z hz hz' => by
    have h := p1cr_loc_comp_diffeo gwIso_R
      (hη.loc' 1 (p1cr_nn1 (p1cr_R_ne_pt2 hz') (p1cr_R_ne_neg hz)) (z := gwIso_R z))
    refine p1cr_loc_congr h (Eventually.of_forall fun z' => ?_)
    change p1cgCmp u 1 (gwIso_R z') = p1cgCmp u 1 (rotS ntFlip z')
    rw [p1cg_R_eq_flip]
  have key : P1NGluLocal (p1NGl β a₂ (p1cgW2 u)) (gwIso_R y) := by
    by_cases h2 : gwIso_R y = pt 2
    · rw [h2]
      exact p1cr_gl_local_pt2 hβ a₂ (fun z => (hη.read.ghost 2 (by decide) z).1)
        (hη.loc' 2 (p1cr_nn2 (pt_ne_neg 2).symm))
    · exact p1cr_gl_local hβ a₂ (p1cg_continuous_W2 hη.continuous) (ρ := 1)
        (by have := p1cg_exp_lt_half ha0 ha; linarith)
        (fun z _ _ => (hη.read.ghost 1 (by decide) _).1)
        (fun z => (hη.read.ghost 2 (by decide) z).1) (hWl _ h2 hRy)
        (fun hy'' => hη.loc' 2 (p1cr_nn2 (p1cr_theta_ne_pt2 a₂ hy'')))
  exact p1cr_loc_comp_diffeo gwIso_R key

omit hβ ha0 ha in
/-- **The class of type `01` at `inl e₂`** is that of `u_A` at `e₂`. -/
theorem p1cr_class01_inl :
    twoSpheres.IsClassNear (E := E2) 3 (C.δ 0) (p1CMap01 C.L κ β a₂ η) (Sum.inl (pt 2)) := by
  refine hη.isClassNear (contMDiff_p1Mob_left κ) (vb := (0, true)) p1cr_endPt_A isHolChart_inl
    nodeSec_holChartInl_target fun z _ => ?_
  exact (congrArg (p1CMap01 C.L κ β a₂ η) (nodeSec_holChartInl_symm z)).trans rfl

/-- **The class of type `01` at `inr e₂`** is that of `u_B` at `e₂`. -/
theorem p1cr_class01_inr :
    twoSpheres.IsClassNear (E := E2) 3 (C.δ 0) (p1CMap01 C.L κ β a₂ η) (Sum.inr (pt 2)) := by
  refine hη.isClassNear (contMDiff_p1Mob_left κ) (vb := (1, true)) p1cr_endPt_B isHolChart_inr
    rfl fun z hz => ?_
  refine (congrArg (p1CMap01 C.L κ β a₂ η) (nodeSec_holChartInr_symm z)).trans ?_
  change p1Mob κ (p1cgGl01 (ntExp ntCentre3 C.L η) β a₂ (Sum.inr (nodeU_chart.symm z))) = _
  have h1 : ‖nodeU_chart (nodeU_chart.symm z)‖ ≤ 1 := by rw [nodeSa_chi_chi_symm]; exact hz.le
  rw [p1cr_gl01_inner _ hβ ha0 ha (nodeSa_chi_symm_ne z) h1]
  rfl

/-- **Type `01` satisfies `P1NReg0 δ₀`.** -/
theorem p1cr_reg01 : P1NReg0 (C.δ 0) (p1CMap01 C.L κ β a₂ η) where
  continuous := p1CMap01_continuous hβ C.L κ a₂ hη.continuous hη.read.avoid
  nodal x hx := by
    rcases twoSpheres_nodal_cases hx with rfl | rfl
    · exact p1cr_class01_inl hη κ
    · exact p1cr_class01_inr hη hβ κ ha0 ha
  regular x hx := by
    have hc := p1CMap01_continuous hβ C.L κ a₂ hη.continuous hη.read.avoid
    rcases x with y | z
    · have hy : y ≠ pt 2 := fun h => hx ⟨_, rfl, by rw [h]; exact Sym2.mem_mk_left _ _⟩
      exact p1cr_isHlocNear_inl hc (hη.loc (contMDiff_p1Mob_left κ) 0 (p1cr_nn0 hy))
    · have hz : z ≠ pt 2 := fun h => hx ⟨_, rfl, by rw [h]; exact Sym2.mem_mk_right _ _⟩
      exact p1cr_isHlocNear_inr hc
        (p1cr_loc_comp_left (contMDiff_p1Mob_left κ) (p1cr_loc01 hη hβ ha0 ha hz))
  matching := p1CMap01_matching β C.L κ a₂ hη.matching _ _ rfl

end One

/-! ## 6. The points of `E_c` -/

/-- **The regularity of the maps of types `10` and `01` of the points of `E_c`**: for a chart on
the chain with `C.L = p1NLoc` there is `r > 0` such that for `‖x‖ < r` and `0 < |a_i| < 1/2`
the maps `p1CMapE10` and `p1CMapE01` satisfy `P1NReg0 δ₀`. -/
theorem p1cr_exists_reg (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) (κ : p1Conf3)
    {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → a₂ ≠ 0 →
      ‖a₂‖ < 1 / 2 → P1NReg0 (C.δ 0) (p1CMapE10 C κ β a₁ x) ∧
        P1NReg0 (C.δ 0) (p1CMapE01 C κ β a₂ x) := by
  obtain ⟨r, hr, h⟩ := p1cr_exists_small C hL
  exact ⟨r, hr, fun x hx a₁ a₂ h1 h2 h3 h4 =>
    ⟨p1cr_reg10 (h x hx) hβ κ h1 h2, p1cr_reg01 (h x hx) hβ κ h3 h4⟩⟩

end GWMemoir
