import GWMemoir.P1NP312Aut
import GWMemoir.P1NP312Coord
import GWMemoir.P1NDens

/-!
# The object map of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` is injective

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69) and
Definition 3.9 (p. 70), for Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`,
for the object map `p1nfObj` of the chart at a centre `u_c` of a stratum `D_{ij}`
(`GWMemoir.P1NFamObj`).

By `p1np_iso` (`GWMemoir.P1NP312Aut`) an isomorphism of two objects forces equal gluing
parameters and equal maps.  Here the maps determine the points of `O`.

* Over `a = 0` the map is `M_c ∘ exp_{u₀}(η)`; `M_c` is injective and the local addition
  `p1NLoc` is injective on every tangent space, so `η = η'`.
* Over `a ≠ 0` the map is `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹`, so the glued maps
  `⊕_a exp_{u₀}(η)`, `⊕_a exp_{u₀}(η')` agree.  Away from the neck this is `exp_{u₀}(η)` on the
  two cores.  On the disc `‖φ‖ < 1` it is `φ⁻¹(b φ + nodeSec_G ζ)`, `ζ` the reading of `η` at the
  node, so the glued functions `⊕_a ζ`, `⊕_a ζ'` agree on `Z_a`; with the core condition
  `π_a η = η`, `π_a η' = η'` the node pairs agree (`p1np_coord`), i.e. `η = η'` on the two discs.

A point of `E_{u₀}` is the tuple of the representatives of its section (`secRep_unique`).

## Main statements

* `p1np_map0_inj`: `M_c ∘ exp_{u₀}(η) = M_c ∘ exp_{u₀}(η')` implies `η = η'`;
* **`p1np_eta_eq_sa`**: equal glued maps and the core condition imply `η = η'`, for the standard
  neck charts with shifts `s₀ⱼ = 1`;
* **`p1np_inj`**: `p1nfObj s h x ≅ p1nfObj s h x'` implies `x = x'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The local addition and the maps over `a = 0` -/

/-- The local addition `p1NLoc` is injective on every tangent space. -/
theorem p1np_ex_inj {q : S2} {v v' : E2} (h : p1NLoc.ex ⟨q, v⟩ = p1NLoc.ex ⟨q, v'⟩) : v = v' := by
  have h2 : p1NLocInv q (p1NLocEx ⟨q, v⟩) = p1NLocInv q (p1NLocEx ⟨q, v'⟩) :=
    congrArg (p1NLocInv q) h
  rwa [p1NLocInv_ex, p1NLocInv_ex] at h2

/-- `exp_{u₀}(η)(y)` determines `η(y)`. -/
theorem p1np_pre_inj {η η' : Section E2 twoSpheres} {y : twoSpheres.S}
    (h : p1NPre p1NLoc η y = p1NPre p1NLoc η' y) : η y = η' y :=
  p1np_ex_inj h

/-- **The map over `a = 0` determines the section**. -/
theorem p1np_map0_inj (c : p1Conf3) {η η' : Section E2 twoSpheres}
    (h : p1NMap0 p1NLoc c η = p1NMap0 p1NLoc c η') : η = η' :=
  funext fun y => p1np_pre_inj (p1Mob_injective c (congrFun h y))

/-! ## 2. The glued map -/

section Glued

variable {β : ℝ → ℝ} {a : ℂ} {d : ℝ} {η η' : Section E2 twoSpheres} {ζ ζ' : twoSpheres.S → E2}

/-- **The map over `a ≠ 0` determines the glued map** `⊕_a exp_{u₀}(η)`. -/
theorem p1np_gl_of_mapSa (c : p1Conf3) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (h : p1NMapSa p1NLoc c β a η = p1NMapSa p1NLoc c β a η') (y : S2) :
    p1NGl β a (p1NPre p1NLoc η) y = p1NGl β a (p1NPre p1NLoc η') y := by
  have e := congrFun h (nodeSa_mob (nodeSa_c a) y)
  simp only [p1NMapSa, Function.comp_apply,
    nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)] at e
  exact p1Mob_injective c e

lemma p1np_norm_phi_symm (w : ℂ) :
    ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)‖ = 2 * ‖w‖ := by
  rw [p1ng_norm_phi (nodeSa_chi_symm_ne w), nodeSa_chi_chi_symm]

lemma p1np_phi_ep_lt {s : ℝ} (hs : 0 ≤ s) (t : S1) :
    ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (nodeU_ep (s, t)))‖ < 1 := by
  rw [p1np_norm_phi_symm, nodeU_norm_ep]
  have h1 : Real.exp (-2 * Real.pi * (s + 1)) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have := p1np_exp_lt_half
  linarith

/-- **Equal glued maps have equal glued sections on the disc `‖φ‖ < 1`**. -/
theorem p1np_G_eq (hN : P1NGluNeck 1 d η ζ) (hN' : P1NGluNeck 1 d η' ζ')
    (hgl : ∀ y, p1NGl β a (p1NPre p1NLoc η) y = p1NGl β a (p1NPre p1NLoc η') y) {y : S2}
    (hy : y ≠ -pt 2) (hρ : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < 1) :
    nodeSec_G β a ζ y = nodeSec_G β a ζ' y := by
  have e := hgl y
  rw [p1NGl_eq_neck p1NLoc_affine hN β a hy hρ, p1NGl_eq_neck p1NLoc_affine hN' β a hy hρ] at e
  have e2 := congrArg (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)) e
  rw [PartialEquiv.right_inv _ (by rw [S2_target]; trivial),
    PartialEquiv.right_inv _ (by rw [S2_target]; trivial)] at e2
  exact add_left_cancel e2

/-- The glued function on `Z_a` is the glued section at `χ⁻¹(e^{-2π(s + 1 + it)})`. -/
theorem p1np_glue_eq (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (ζ : twoSpheres.S → E2) (z : Zcyl (glLength a)) :
    glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks ζ) z =
      nodeSec_G β a ζ (nodeU_chart.symm (nodeU_ep (z.1.1, z.2))) := by
  have h1 := nodeSec_glued_eq hβ ha0 ha (0 : E2) ζ (Sum.inr z)
  rw [memoir_glued_neck_node, nodeSec_exp, nodeSa_Phi_cyl, zero_add, zero_add] at h1
  exact h1

/-- On the core of the ghost sphere the section is the glued section at `χ⁻¹(c(a) σ₁)`. -/
theorem p1np_ghost_core (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (ζ : twoSpheres.S → E2) {p : S2} (hp : ¬ nodeSa_disc p) :
    ζ (Sum.inr p) = nodeSec_G β a ζ (nodeU_chart.symm (nodeSa_c a * sig p)) := by
  have h1 := nodeSec_glued_eq hβ ha0 ha (0 : E2) ζ (Sum.inl (nodeSa_core2 p hp))
  rw [nodeSa_Phi_core2] at h1
  change (0 : E2) + ζ (Sum.inr p : S22) = _ at h1
  rwa [zero_add, zero_add] at h1

/-- The change of the charts of `S²` from `y` to `e₂` is injective on `T_yS²`, `y ≠ -e₂`. -/
lemma p1np_tcc_inj {y : S2} (hy : y ≠ -pt 2) {v v' : E2}
    (h : tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y v =
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y v') : v = v' := by
  have hmem : y ∈ ((extChartAt 𝓘(ℝ, E2) y).source ∩ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source) ∩
      (extChartAt 𝓘(ℝ, E2) y).source :=
    ⟨⟨mem_extChartAt_source y, p1ng_mem_source hy⟩, mem_extChartAt_source y⟩
  have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y) h
  rwa [tangentCoordChange_comp hmem, tangentCoordChange_comp hmem,
    tangentCoordChange_self (mem_extChartAt_source y),
    tangentCoordChange_self (mem_extChartAt_source y)] at h2

end Glued

/-! ## 3. Equal glued maps over `a ≠ 0` -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **Equal glued maps and the core condition determine the section**, for the standard neck
charts with shifts `s₀ⱼ = 1`: if `(a, v)`, `(a, v')` (`0 < |a| < 1/2`) satisfy the core condition
`SaK`, `v`, `v'` represent in the atlas at `u₀` continuous sections `η`, `η'` with matching
values and readings `ζ`, `ζ'` at the node (`P1NGluNeck`, `ρ = 1`), and
`⊕_a exp_{u₀}(η) = ⊕_a exp_{u₀}(η')`, then `η = η'`. -/
theorem p1np_eta_eq_sa (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {v v' : (blocks A δ h0 hmono) 0} (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaK A δ h0 hmono hβ a v') {η η' : Section E2 twoSpheres}
    (hc : IsContSection p1NFold η) (hc' : IsContSection p1NFold η')
    (hm : IsMatchingSection twoSpheres η) (hm' : IsMatchingSection twoSpheres η')
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (hr' : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η' v')
    {d : ℝ} {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck 1 d η ζ) (hN' : P1NGluNeck 1 d η' ζ')
    (hgl : ∀ y, p1NGl β a (p1NPre p1NLoc η) y = p1NGl β a (p1NPre p1NLoc η') y) : η = η' := by
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  have hR4 := four_lt_glLength ha0 ha
  have hpi := Real.pi_pos
  have hhalf := p1np_exp_lt_half
  have hnode : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ twoSpheres.nodes := rfl
  have hnx : nodeU_x ∈ twoSpheres.nodalPts := ⟨_, hnode, Sym2.mem_mk_left _ _⟩
  -- the cut-off is `1` on the two discs
  have hholX : A.hol (glNodeX A) = nodeChart (Sum.inl (pt 2)) := by rw [hA, glNodeX_spec]
  have hholY : A.hol (glNodeY A) = nodeChart (Sum.inr (pt 2)) := by rw [hA, glNodeY_spec]
  have hχx : ∀ p : HalfP, χ (nodeU_stdDisks.σx p) = 1 := by
    rintro ⟨⟨s, hs⟩, τ⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    rw [saU_σx s hs t, ← hholX]
    exact hχ.neck _ _ (by rw [h1]; change (1 : ℝ) ≤ s + 1; linarith [show (0 : ℝ) ≤ s from hs])
  have hχy : ∀ p : HalfN, χ (nodeU_stdDisks.σy p) = 1 := by
    rintro ⟨⟨s, hs⟩, τ⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    rw [saU_σy s hs t, ← hholY]
    exact hχ.neck _ _ (by rw [h1]; change (1 : ℝ) ≤ -s + 1; linarith [show s ≤ (0 : ℝ) from hs])
  -- `χ Γ⁻¹ η` is the reading `ζ` on the two discs
  have hX : ∀ (η : Section E2 twoSpheres) (ζ : twoSpheres.S → E2), P1NGluNeck 1 d η ζ →
      ∀ p : HalfP, p1ndDown χ η (nodeU_stdDisks.σx p) = ζ (nodeU_stdDisks.σx p) := by
    intro η ζ hN p
    have e : nodeU_stdDisks.σx p = (Sum.inl (nodeU_chart.symm (nodeU_ep (p.1.1, p.2))) : S22) :=
      rfl
    rw [p1ndDown, hχx p, one_smul, e,
      hN.main _ (nodeSa_chi_symm_ne _) (p1np_phi_ep_lt p.1.2 p.2)]
    rfl
  have hY : ∀ (η : Section E2 twoSpheres) (ζ : twoSpheres.S → E2), P1NGluNeck 1 d η ζ →
      ∀ p : HalfN, p1ndDown χ η (nodeU_stdDisks.σy p) = ζ (nodeU_stdDisks.σy p) := by
    intro η ζ hN p
    have e : nodeU_stdDisks.σy p =
        (Sum.inr (nodeU_chart.symm (nodeU_ep (-p.1.1, -p.2))) : S22) := rfl
    rw [p1ndDown, hχy p, one_smul, e, hN.ghost]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hpair : ∀ (η : Section E2 twoSpheres) (ζ : twoSpheres.S → E2), P1NGluNeck 1 d η ζ →
      nodeU_pair nodeU_stdDisks (p1ndDown χ η) = nodeU_pair nodeU_stdDisks ζ := fun η ζ hN =>
    Prod.ext (funext fun p => hX η ζ hN p) (funext fun p => hY η ζ hN p)
  -- the sections along the constant map
  have hmd : ∀ η : Section E2 twoSpheres, IsMatchingSection twoSpheres η →
      IsMatchingSection twoSpheres (p1ndDown χ η) := by
    intro η hm x y hxy
    rw [p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_left x y⟩,
      p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_right x y⟩]
    exact hm x y hxy
  have hg : glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks (p1ndDown χ η)) =
      glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks (p1ndDown χ η')) := by
    rw [hpair η ζ hN, hpair η' ζ' hN']
    funext z
    rw [p1np_glue_eq hβ ha0 ha, p1np_glue_eq hβ ha0 ha]
    exact p1np_G_eq hN hN' hgl (nodeSa_chi_symm_ne _) (p1np_phi_ep_lt z.1.2.1 z.2)
  have hKd : SaK A δ h0 hmono hβ a (p1ndThDown hχ δ h0 hmono hχs 0 v) := hK
  have hKd' : SaK A δ h0 hmono hβ a (p1ndThDown hχ δ h0 hmono hχs 0 v') := hK'
  have H := p1np_coord hβ hA h1 ha0 ha hKd hKd' (p1ndDown_cont hχs.continuous hχ hc)
    (p1ndDown_cont hχs.continuous hχ hc') (hmd η hm) (hmd η' hm')
    (p1ndDown_isRep hχ hA δ h0 hmono hχs hr) (p1ndDown_isRep hχ hA δ h0 hmono hχs hr') hg
  have hnode' : η nodeU_x = η' nodeU_x := by
    have e : p1ndDown χ η nodeU_x = p1ndDown χ η' nodeU_x :=
      (Module.finBasis ℝ E2).ext_elem fun k => by
        simpa only [Module.Basis.coord_apply] using (H k).1
    rwa [p1ndDown_nodal hχ η hnx, p1ndDown_nodal hχ η' hnx] at e
  funext z
  rcases nodeU_stdDisks.cases z with hz | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases nodeSa_core_cases ⟨z, hz⟩ with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · obtain rfl : z = (Sum.inl p : S22) := congrArg Subtype.val e
      apply p1np_pre_inj
      have hfar : p = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) <
          ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) p‖ := by
        rcases (nodeSa_not_disc_iff p).1 hp with h | ⟨hn, hlt⟩
        · exact Or.inl h
        · refine Or.inr ?_
          rw [p1ng_norm_phi hn]
          have : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
            Real.exp_le_exp.2 (by nlinarith)
          linarith
      exact ((p1NGl_of_far hβ a _ hfar).symm.trans (hgl p)).trans (p1NGl_of_far hβ a _ hfar)
    · obtain rfl : z = (Sum.inr p : S22) := congrArg Subtype.val e
      rw [← hN.ghost p, ← hN'.ghost p, p1np_ghost_core hβ ha0 ha ζ hp,
        p1np_ghost_core hβ ha0 ha ζ' hp]
      refine p1np_G_eq hN hN' hgl (nodeSa_chi_symm_ne _) ?_
      rw [p1np_norm_phi_symm]
      have h2 := nodeSa_norm_core2 a hp
      have h3 : Real.exp (-2 * Real.pi * (glLength a + 1)) ≤ Real.exp (-(2 * Real.pi)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
  · exact hnode'
  · exact (hm _ _ hnode).symm.trans (hnode'.trans (hm' _ _ hnode))
  · obtain ⟨⟨s, hs⟩, τ⟩ := p
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    have h : p1ndDown χ η (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)) =
        p1ndDown χ η' (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)) :=
      (Module.finBasis ℝ E2).ext_elem fun k => by
        simpa only [Module.Basis.coord_apply] using (H k).2.1 s hs t
    rw [← saU_σx s hs t, hX η ζ hN, hX η' ζ' hN'] at h
    have e : nodeU_stdDisks.σx (⟨s, hs⟩, (t : S1)) =
        (Sum.inl (nodeU_chart.symm (nodeU_ep (s, (t : S1)))) : S22) := rfl
    rw [e, hN.main _ (nodeSa_chi_symm_ne _) (p1np_phi_ep_lt hs _),
      hN'.main _ (nodeSa_chi_symm_ne _) (p1np_phi_ep_lt hs _)] at h
    rw [e]
    exact p1np_tcc_inj (nodeSa_chi_symm_ne _) h
  · obtain ⟨⟨s, hs⟩, τ⟩ := p
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : S1) = τ := QuotientAddGroup.mk_surjective τ
    have h : p1ndDown χ η (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-s + 1, -t)) =
        p1ndDown χ η' (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-s + 1, -t)) :=
      (Module.finBasis ℝ E2).ext_elem fun k => by
        simpa only [Module.Basis.coord_apply] using (H k).2.2 s hs t
    rw [← saU_σy s hs t, hY η ζ hN, hY η' ζ' hN'] at h
    have e : nodeU_stdDisks.σy (⟨s, hs⟩, (t : S1)) =
        (Sum.inr (nodeU_chart.symm (nodeU_ep (-s, -(t : S1)))) : S22) := rfl
    rw [e, hN.ghost, hN'.ghost] at h
    rw [e]
    exact h

end Eta

/-! ## 4. The object map -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- The points of the splicing core over `a ≠ 0` satisfy the core condition `SaK`. -/
lemma p1np_saK {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < saA1 hG) (v : (p1NEuSc hA δ h0 hmono hD) 0)
    (hv : p1NProj hA δ h0 hmono hD hG hσ hβ a v = v) : SaK A δ h0 hmono hβ a v.1 := by
  intro k
  rw [piSc_of_mem hβ ⟨ha0, saA1_half hG h⟩]
  exact (Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2
    ((p1NProj_eq_self_iff hA δ h0 hmono hD hG hσ hβ ha0 h v).1 hv k)

variable (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r)

/-- **A point of `O` is determined by its gluing parameter and its section**. -/
lemma p1np_pt_eq (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha : x.1.1 = x'.1.1)
    (hη : p1NEta hA δ h0 hmono hD x.1.2 = p1NEta hA δ h0 hmono hD x'.1.2) : x = x' := by
  have hr := (p1NEta_spec hA δ h0 hmono hD x.1.2).2.2.1
  have hr' : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1NEta hA δ h0 hmono hD x.1.2) x'.1.2.1 :=
    hη ▸ (p1NEta_spec hA δ h0 hmono hD x'.1.2).2.2.1
  have e1 : x.1.2.1 = x'.1.2.1 := secRep_unique (A := p1NAtlas A hA) hr hr'
  have e2 : x.1.2 = x'.1.2 := Subtype.ext e1
  have e : x.1 = x'.1 := Prod.ext ha e2
  exact Subtype.ext e

include hS in
/-- **Proposition 3.12 for the chart at a ghost bubble, the object map is injective up to
isomorphism**: if `p1nfObj s h x ≅ p1nfObj s h x'` then `x = x'`, for the standard neck charts
with shifts `s₀ⱼ = 1` and a radius with `P1NPSig`. -/
theorem p1np_inj (h1 : ∀ j, A.s0 j = 1) (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (f : (p1nfObj s h x).Iso (p1nfObj s h x')) : x = x' := by
  obtain ⟨ha, hz, hne⟩ := p1np_iso s h hS x x' f
  refine p1np_pt_eq x x' ha ?_
  by_cases ha0 : x.1.1 = 0
  · exact p1np_map0_inj c (hz ha0)
  · have hmem := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2
    have hmem' := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x'.2
    have hhalf := saA1_half hG hmem.1
    obtain ⟨ζ, hN⟩ := (h.glu x.1.2 (p1np_norm_lt x)).neck
    obtain ⟨ζ', hN'⟩ := (h.glu x'.1.2 (p1np_norm_lt x')).neck
    have hK := p1np_saK (hσ := hσ) (hβ := hβ) ha0 hmem.1 x.1.2 hmem.2.1
    have hK' : SaK A δ h0 hmono hβ x.1.1 x'.1.2.1 := by
      rw [ha]
      exact p1np_saK (hσ := hσ) (hβ := hβ) (ha ▸ ha0) hmem'.1 x'.1.2 hmem'.2.1
    obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x.1.2
    obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD x'.1.2
    exact p1np_eta_eq_sa hA δ h0 hmono hβ h1 ha0 hhalf hK hK' hc hc' hm hm' hr hr' hN hN'
      (p1np_gl_of_mapSa c ha0 hhalf (hne ha0))

include hS in
/-- **Two isomorphisms between objects of the chart are equal**: there is at most one
isomorphism `p1nfObj s h x → p1nfObj s h x'`. -/
theorem p1np_iso_eq (h1 : ∀ j, A.s0 j = 1) (x x' : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (f g : (p1nfObj s h x).Iso (p1nfObj s h x')) : f = g := by
  obtain rfl := p1np_inj s h hS h1 x x' f
  rw [p1np_aut s h hS x f, p1np_aut s h hS x g]

end Obj

end GWMemoir
