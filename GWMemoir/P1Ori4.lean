import GWMemoir.P1Ori1
import GWMemoir.P1Mob9

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the linearization at the nodal zeros over
the gluing parameter `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Theorem 4.6 (p. 101) and Proposition 4.25 (p. 121); read through the 2021 book, Definition 3.1.4
and Proposition 3.1.5 (fillings).

On a nodal chart of a family (`N_{s,j}`, `T_j`, `C_{s,j}`) the Cauchy–Riemann section is
`x ↦ f′(L x)` with `f′ = ntFillG C hcap e` the filled section of a tree chart and `L` a linear
change of coordinates (`ℓ ⊕ ι` on `N_{s,j}`, the projection forgetting the cross-ratio on `T_j`,
`(a₁, a₂) ↦ ![a₁, a₂]` on `C_{s,j}`).  At a smooth point `e` of the chart, the chart of the
bundle re-centred at `e` has `C = E₀` and the filling `v ↦ g(v + e)`
(`GWMemoir.p1gb12_fillerIndex`), whose linearization at `0` is `Df′(L e) ∘ L`.  The conclusions
of step 7 (`NTFinMainOf`) contain the transversality of `f′` at its zeros over the gluing
parameter `0` near the centre (Proposition 4.25 and `D f′(0)` onto, `GWMemoir.nt_transversal`):
there is `ρ > 0` such that `Df′(z)` is onto at every zero `z = (0, η)` with `‖η‖ < ρ`.

## Main results

* **`p1ori4_fillerOnto`** (generic): for the bundle `p1bgBundle` over a retract of `V ⊕ W` with a
  section `x ↦ (x, g x)`, `v ↦ g(v + e)` with onto linearization at `0` gives a surjective
  filling (`T4zmFillerOnto`) at the smooth point `e`;
* `P1Ori4Near C hcap e ρ`: `Df′(z)` onto at the smooth zeros `z = (0, η)`, `‖η‖ < ρ`;
  **`p1ori4_near_of_main`**: some `ρ > 0` from `NTFinMainOf`, and `p1ori4_near_mono`;
* **`p1ori4N_onto`**, **`p1ori4T_onto`**, **`p1ori4C_onto`**: on `N_{s,j}`, `T_j`, `C_{s,j}`,
  at a smooth zero over the gluing parameter `0` whose section has norm below `ρ`, a surjective
  filling of the section of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A surjective filling on the bundle `p1bgBundle` -/

section Gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}
  (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
  {g : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

/-- **A surjective filling of the section `x ↦ (x, g x)` at a smooth point `e`**: in the chart
re-centred at `e` (`C = E₀`, no corner coordinates) the filling is `v ↦ g(v + e)`; if its
linearization at `0` is onto, `T4zmFillerOnto` holds at `e`. -/
theorem p1ori4_fillerOnto (hg : IsScSmooth D.r.U g)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e)
    (x₀ : ULift.{1} O) (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet)
    (hs : x₀.down.1 ∈ (parDom V W).smooth → Surjective (scDeriv
      ((fun v => v + x₀.down.1) ⁻¹' D.r.U) (fun v => g (v + x₀.down.1)) 0)) :
    T4zmFillerOnto (p1bgBundle hO o₀ D) (p1bgSec hgK) x₀ := by
  obtain ⟨⟨e, heO⟩⟩ := x₀
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have he : e ∈ (parDom V W).smooth := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  have hfv := p1bg_isFilledVersion hO o₀ he hgK hg heO (hpt e heO he)
  have hUeq := p1bg_Ue_eq D hO o₀ he
  refine ⟨p1bgCe D hO o₀ he, (isChart_p1bgChart hO o₀ D).recentre _ _ _ he,
    MChart.mem_recentre_source (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he
      (mem_univ _) rfl,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) e,
    p1bg_zero_mem_Ue hO o₀ he heO, fun v : (parDom V W) 0 => g (v + e),
    hfv.isFilling2021 (p1bg_zero_mem_O hO o₀ he heO), hfv.1, ?_⟩
  change Surjective (scDeriv (p1bgUe D hO o₀ he) (fun v : (parDom V W) 0 => g (v + e)) 0)
  rw [hUeq]
  exact hs he

end Gen

/-! ## 2. Transversality of the filled section of a tree chart over `a = 0` near the centre -/

section Near

variable {m : ℕ} {T : SphTree m} {c : NTCentre T}

/-- **`Df′` is onto at the smooth zeros `(0, η)` with `‖η‖ < ρ`**, for the filled section
`f′ = ntFillG C hcap e` on the domain of step 7. -/
def P1Ori4Near (C : NTChart T c) (hcap : NTNodeDiscs c)
    (e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0) (ρ : ℝ) : Prop :=
  ∀ (hgs : IsScSmooth (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
      (ntFillG C hcap e))
    (x : (parDom (Fin T.k → ℂ) (ntEuSc C)) 1)
    (hx : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).lvlSet
      (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) 1)
    (hs : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).smoothLvl 1),
    (parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x ∈ parH (Fin T.k → ℂ) (ntEuSc C) →
    ‖(parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x‖ < ρ →
    ntFillG C hcap e ((parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x) = 0 →
    Surjective (derivOpAt hgs hx hs 0)

variable {C : NTChart T c} {hcap : NTNodeDiscs c}
  {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}

/-- **`P1Ori4Near` for some `ρ > 0` from the conclusions of step 7.** -/
theorem p1ori4_near_of_main {n : ℤ} {dk dK : ℕ}
    (h : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) : ∃ ρ > 0, P1Ori4Near C hcap e ρ := by
  obtain ⟨-, -, hgs₀, -, -, -, ρ, hρ, H⟩ := h
  refine ⟨ρ, hρ, fun hgs x hx hs hH hr h0 => ?_⟩
  obtain ⟨x', hx', hs', hxx, hsurj, -⟩ := H _ ((ScBanach.mem_lvlSet ..).1 hx) hH hr h0
  obtain rfl : x' = x := (parDom (Fin T.k → ℂ) (ntEuSc C)).toBase_injective 1 hxx
  exact hsurj

/-- `P1Ori4Near` for a smaller radius. -/
theorem p1ori4_near_mono {ρ ρ' : ℝ} (h : P1Ori4Near C hcap e ρ) (hle : ρ' ≤ ρ) :
    P1Ori4Near C hcap e ρ' :=
  fun hgs x hx hs hH hr h0 => h hgs x hx hs hH (hr.trans_le hle) h0

end Near

/-! ## 3. The ghost-bubble charts `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D)

/-- **The linearization of the translate of the section of `N_{s,j}` is onto** at a smooth zero
`e = (0, η)` with `‖η‖ < ρ`: it is `Df′(L e) ∘ L` (as in `GWMemoir.p1gb12_idx`), `L e = (0, ιη)`
with `‖ιη‖ = ‖η‖`, and `Df′(L e)` is onto by `P1Ori4Near`. -/
theorem p1ori4N_transl_onto {ρ : ℝ}
    (hρ : P1Ori4Near F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) ρ) (s : Fin 3) (j : Fin nN)
    (e : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0)
    (heO : e ∈ p1gb10O D s j)
    (he : e ∈ (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)).smooth)
    (ha0 : e.1 = 0) (hr : ‖e.2‖ < ρ) (h0 : p1gb10G F e = 0) :
    Surjective (scDeriv ((fun v => v + e) ⁻¹' (p1gb10DB F s j).r.U)
      (fun v => p1gb10G F (v + e)) 0) := by
  set L := p1gtPar p1gb8ℓ (p1gb10ι F) with hLdef
  set DB := p1b3DB F.C ntNodeDiscs_centre2 (F.hrR s j) with hDBdef
  set f := ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) with hfdef
  obtain ⟨-, ⟨hgs, -, -, -, -, -⟩, -⟩ := F.hmain fun _ => ntcE_smooth F.C
  have hU : IsOpen DB.r.U := DB.isOpen
  have hU' : IsOpen (L 0 ⁻¹' DB.r.U) := p1gt_isOpen L hU
  have hsubPP := p1b3_U_sub F.C ntNodeDiscs_centre2 (F.hrR s j)
  have hfU : IsScSmooth DB.r.U f := hgs.of_subset DB.r.isScDomain hsubPP
  have hg' : IsScSmooth (L 0 ⁻¹' DB.r.U) (f ∘ L 0) := p1gt_isScSmooth L hU hfU
  have hgt : IsScSmooth ((fun v => v + e) ⁻¹' (L 0 ⁻¹' DB.r.U)) fun v => (f ∘ L 0) (v + e) :=
    p1b4_isScSmooth_transl hU' he hg'
  have heU : e ∈ L 0 ⁻¹' DB.r.U := by
    have : e ∈ (p1gb10DB F s j).r.retract := by
      rw [(p1gb10DB F s j).retract_eq]; exact heO
    exact (p1gb10DB F s j).r.retract_subset this
  have hx0 : (0 : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 1) ∈
      (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)).lvlSet
        ((fun v => v + e) ⁻¹' (L 0 ⁻¹' DB.r.U)) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + e ∈ L 0 ⁻¹' DB.r.U
    rw [zero_add]; exact heU
  have e1 := p1b4_scDeriv_transl hU' hU' subset_rfl he hg'.isSc1 hgt.isSc1 hx0
  have hy' := p1b4_mem_transl subset_rfl he hx0
  have e2 := p1gt_scDeriv L hU hfU.isSc1 hy'
  have hyU := (p1gt_mem_lvlSet L).1 hy'
  have e3 := scDeriv_eqOn_of_subset DB.r.isScDomain hsubPP hgs.isSc1 hyU
  have hyPP : L 1 (0 + ncMap_lift he 1) ∈
      (parDom (Fin sphTree2.k → ℂ) (ntEuSc F.C)).lvlSet
        (ppDom (Fin sphTree2.k → ℂ) (ntEuSc F.C) (ntA0 F.C)
          {x | ‖x‖ < ntIdxRad F.C ntNodeDiscs_centre2}) 1 :=
    (ScBanach.mem_lvlSet ..).2 (hsubPP ((ScBanach.mem_lvlSet ..).1 hyU))
  have hys : L 1 (0 + ncMap_lift he 1) ∈ (parDom (Fin sphTree2.k → ℂ) (ntEuSc F.C)).smoothLvl 1 :=
    (p1gt_mem_smoothLvl L).1
      (ncMap_smoothLvl_add he (parDom ℂ _).zero_mem_smoothLvl_one)
  have key : scDeriv ((fun v => v + e) ⁻¹' (p1gb10DB F s j).r.U)
      (fun v => p1gb10G F (v + e)) 0 =
      ((derivOpAt hgs hyPP hys).comp L.toScOperator) 0 := by
    change scDeriv ((fun v => v + e) ⁻¹' (L 0 ⁻¹' DB.r.U)) (fun v => (f ∘ L 0) (v + e)) 0 = _
    rw [e1, e2, e3, ← derivOpAt_zero hgs hyPP hys]
    rfl
  have hb : (parDom (Fin sphTree2.k → ℂ) (ntEuSc F.C)).toBase 1 (L 1 (0 + ncMap_lift he 1)) =
      ((0 : Fin sphTree2.k → ℂ), p1gb10ι F 0 e.2) := by
    rw [L.toBase_comm, map_add, map_zero, zero_add, ncMap_toBase_lift]
    exact p1bz_L_zero F e ha0
  have hT : Surjective (derivOpAt hgs hyPP hys 0) := by
    refine hρ hgs _ hyPP hys ?_ ?_ ?_ <;> rw [hb]
    · exact Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    · rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), p1bz_norm]
      exact hr
    · rw [← p1bz_L_zero F e ha0]
      exact h0
  rw [key]
  intro w
  obtain ⟨u, hu⟩ := hT w
  refine ⟨(L 0).symm u, ?_⟩
  change derivOpAt hgs hyPP hys 0 (L 0 ((L 0).symm u)) = w
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hu

variable (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **A surjective filling at the smooth zeros of `N_{s,j}` over `a = 0`** with `‖η‖ < ρ`. -/
theorem p1ori4N_onto {ρ : ℝ}
    (hρ : P1Ori4Near F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) ρ) (s : Fin 3) (j : Fin nN)
    (x : (p1gbΨ D In h322 (.N s j)).O) (hx : x ∈ (p1gbΨ D In h322 (.N s j)).P.smoothSet)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < ρ) (h0 : p1gb10g F In h322 s j x = 0) :
    T4zmFillerOnto (p1gb10B F In h322 s j).B
      (fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z)) x := by
  rw [p1gbN_sec_eq]
  refine p1ori4_fillerOnto _ _ (p1gb10DB F s j) (p1gb10_hgK F s j) (p1gb10_prop_4_7 F s j).1
    (p1gb10_point F s j) x hx fun he => ?_
  exact p1ori4N_transl_onto F hρ s j x.down.1 x.down.2 he ha0 hr
    ((p1gb13_g_eq_zero_iff F In h322 s j x).1 h0)

end N

/-! ## 4. The charts `T_j` at `D₁₂₃` -/

section TGen

variable (C : NTChart sphTree2 ntCentre2) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀)
  (ρ : ℝ) (hcap : NTNodeDiscs ntCentre2) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)
  (hΛb : ∀ κ ∈ Λ₀, ‖κ - κ₀‖ < 1)
  {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}

include hκ in
/-- **The linearization of the translate of the section of `O_T` is onto** at a smooth zero
`y = (λ, 0, η)` with `‖η‖ < ρ'`: it is `q ↦ Df′(0, η)(pr q)` (`GWMemoir.p1trc_derivOpAt`), and
`Df′(0, η)` is onto by `P1Ori4Near`. -/
theorem p1ori4T_transl_onto {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) {ρ' : ℝ}
    (hρ : P1Ori4Near C hcap e ρ') (y : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0)
    (hyO : y ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ)
    (he : y ∈ (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).smooth) (ha0 : y.1.2 = 0)
    (hr : ‖y.2‖ < ρ') (h0 : ntFillG C hcap e (parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 y) = 0) :
    Surjective (scDeriv ((fun v => v + y) ⁻¹' (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U)
      (fun v => p1bcTG C hcap e (v + y)) 0) := by
  obtain ⟨hgs, -, -, -, -, -⟩ := p1bcT_props C hΛ hκ hcap hmain
  obtain ⟨-, ⟨hgs₀, -⟩, -⟩ := hmain
  set U := (p1bcTDB C hΛ ρ hcap hrR hΛb).r.U with hUdef
  have hU : IsOpen U := (p1bcTDB C hΛ ρ hcap hrR hΛb).isOpen
  have hU₀ := p1trcDom_isOpen (κ₀ := κ₀) (ntFin_isOpen C hcap) hΛ
  have hsub := p1bcT_U_sub C hΛ ρ hcap hrR hΛb
  have hg : IsScSmooth U (p1bcTG C hcap e) :=
    hgs.of_subset (p1bcTDB C hΛ ρ hcap hrR hΛb).r.isScDomain hsub
  have hgt : IsScSmooth ((fun v => v + y) ⁻¹' U) fun v => p1bcTG C hcap e (v + y) :=
    p1b4_isScSmooth_transl hU he hg
  have hyU : y ∈ U := by
    have : y ∈ (p1bcTDB C hΛ ρ hcap hrR hΛb).r.retract := by
      rw [(p1bcTDB C hΛ ρ hcap hrR hΛb).retract_eq]; exact hyO
    exact (p1bcTDB C hΛ ρ hcap hrR hΛb).r.retract_subset this
  have hx0 : (0 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 1) ∈
      (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).lvlSet ((fun v => v + y) ⁻¹' U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + y ∈ U
    rw [zero_add]; exact hyU
  have e1 := p1b4_scDeriv_transl hU₀ hU hsub he hgs.isSc1 hgt.isSc1 hx0
  have hyPP := p1b4_mem_transl hsub he hx0
  have hys := ncMap_smoothLvl_add he
    (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).zero_mem_smoothLvl_one
  have key : scDeriv ((fun v => v + y) ⁻¹' U) (fun v => p1bcTG C hcap e (v + y)) 0 =
      (derivOpAt hgs hyPP hys) 0 := by
    rw [e1, derivOpAt_zero hgs hyPP hys]
  have hb : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).toBase 1
      (parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 1 (0 + ncMap_lift he 1)) =
      parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 y := by
    rw [(parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C)).toBase_comm, map_add, map_zero, zero_add,
      ncMap_toBase_lift]
  have hpy : parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 0 y = ((0 : Fin sphTree2.k → ℂ), y.2) := by
    rw [parPr_apply, ha0]
  have hT := hρ hgs₀ (parPr ℂ (Fin sphTree2.k → ℂ) (ntEuSc C) 1 (0 + ncMap_lift he 1))
    (nt_mem_lvlSet_pr.1 ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)).lvlSet_mono
      p1trcDom_sub 1 hyPP)) (nt_mem_smoothLvl_pr hys)
    (by rw [hb, hpy]; exact Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩)
    (by rw [hb, hpy, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; exact hr)
    (by rw [hb]; exact h0)
  rw [key]
  intro w
  obtain ⟨q', hq'⟩ := hT w
  refine ⟨(((0 : ℂ), q'.1), q'.2), ?_⟩
  exact (p1trc_derivOpAt (ntFin_isOpen C hcap) hΛ hgs₀ hgs hyPP hys _).trans hq'

end TGen

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **A surjective filling at the smooth zeros of `T_j` over `a = 0`** with `‖η‖ < ρ`. -/
theorem p1ori4T_onto {ρ : ℝ}
    (hρ : P1Ori4Near D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT) ρ) (j : Fin nT)
    (x : (p1gbΨ D In h322 (.T j)).O) (hx : x ∈ (p1gbΨ D In h322 (.T j)).P.smoothSet)
    (ha0 : x.down.1.1.2 p1nbJ = 0) (hr : ‖x.down.1.2‖ < ρ) (h0 : p1bcTg TF In h322 j x = 0) :
    T4zmFillerOnto (p1bcTB TF In h322 j).B
      (fun z => (p1bcTB TF In h322 j).lift z (p1bcTg TF In h322 j z)) x := by
  rw [p1bcT_sec_eq]
  refine p1ori4_fillerOnto _ _ (p1bcTDBj TF j) (p1bcT_hgKj TF j) (p1bcT_prop_4_7j TF j).1
    (p1bcT_pointj TF j) x hx fun he => ?_
  have ha : x.down.1.1.2 = 0 := funext fun k => by rw [p1nb_fin_eq k]; exact ha0
  exact p1ori4T_transl_onto D.CT (D.hΛo j) (D.hκT j) (D.ρT j) ntNodeDiscs_centre2 (TF.hrT j)
    (TF.hΛ j) (TF.hmain fun _ => ntcE_smooth D.CT) hρ x.down.1 x.down.2 he ha hr
    ((p1bwT_g_iff TF In h322 j x).1 h0)

end T

/-! ## 5. The corner charts `C_{s,j}` over `(a₁, a₂) = 0` -/

section CGen

variable (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3) {r : ℝ}
  (hrR : r ≤ ntIdxRad C hcap)
  {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}

/-- **The linearization of the translate of the section of `O_C` is onto** at a smooth zero
`y = ((0, 0), η)` with `‖η‖ < ρ`: it is `Df′(L y) ∘ L` (as in `GWMemoir.p1bcC_idx`),
`L y = (0, η)`, and `Df′(0, η)` is onto by `P1Ori4Near`. -/
theorem p1ori4C_transl_onto {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) {ρ : ℝ}
    (hρ : P1Ori4Near C hcap e ρ) (y : (parDom (ℂ × ℂ) (ntEuSc C)) 0)
    (hyO : y ∈ p1cuO C isCutoff_stdCutoff r) (he : y ∈ (parDom (ℂ × ℂ) (ntEuSc C)).smooth)
    (ha0 : y.1 = 0) (hr : ‖y.2‖ < ρ) (h0 : p1bcCG C hcap e y = 0) :
    Surjective (scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
      (fun v => p1bcCG C hcap e (v + y)) 0) := by
  set L := p1bcCL C with hLdef
  set DB := p1bcCRes C hcap hrR with hDBdef
  set f := ntFillG C hcap e with hfdef
  obtain ⟨-, ⟨hgs, -, -, -, -, -⟩, -⟩ := hmain
  have hU : IsOpen DB.r.U := DB.isOpen
  have hU' : IsOpen (L 0 ⁻¹' DB.r.U) := p1gt_isOpen L hU
  have hsubPP := p1bcC_res_U_sub C hcap hrR
  have hfU : IsScSmooth DB.r.U f := hgs.of_subset DB.r.isScDomain hsubPP
  have hg' : IsScSmooth (L 0 ⁻¹' DB.r.U) (f ∘ L 0) := p1gt_isScSmooth L hU hfU
  have hgt : IsScSmooth ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) fun v => (f ∘ L 0) (v + y) :=
    p1b4_isScSmooth_transl hU' he hg'
  have heU : y ∈ L 0 ⁻¹' DB.r.U := by
    have : y ∈ (p1bcCDB C hcap hrR).r.retract := by
      rw [(p1bcCDB C hcap hrR).retract_eq]; exact hyO
    exact (p1bcCDB C hcap hrR).r.retract_subset this
  have hx0 : (0 : (parDom (ℂ × ℂ) (ntEuSc C)) 1) ∈
      (parDom (ℂ × ℂ) (ntEuSc C)).lvlSet ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + y ∈ L 0 ⁻¹' DB.r.U
    rw [zero_add]; exact heU
  have e1 := p1b4_scDeriv_transl hU' hU' subset_rfl he hg'.isSc1 hgt.isSc1 hx0
  have hy' := p1b4_mem_transl subset_rfl he hx0
  have e2 := p1gt_scDeriv L hU hfU.isSc1 hy'
  have hyU := (p1gt_mem_lvlSet L).1 hy'
  have e3 := scDeriv_eqOn_of_subset DB.r.isScDomain hsubPP hgs.isSc1 hyU
  have hyPP : L 1 (0 + ncMap_lift he 1) ∈
      (parDom (Fin chain3.k → ℂ) (ntEuSc C)).lvlSet
        (ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) 1 :=
    (ScBanach.mem_lvlSet ..).2 (hsubPP ((ScBanach.mem_lvlSet ..).1 hyU))
  have hys : L 1 (0 + ncMap_lift he 1) ∈ (parDom (Fin chain3.k → ℂ) (ntEuSc C)).smoothLvl 1 :=
    (p1gt_mem_smoothLvl L).1 (ncMap_smoothLvl_add he (parDom (ℂ × ℂ) _).zero_mem_smoothLvl_one)
  have key : scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
      (fun v => p1bcCG C hcap e (v + y)) 0 =
      ((derivOpAt hgs hyPP hys).comp L.toScOperator) 0 := by
    change scDeriv ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) (fun v => (f ∘ L 0) (v + y)) 0 = _
    rw [e1, e2, e3, ← derivOpAt_zero hgs hyPP hys]
    rfl
  have hL0 : L 0 y = ((0 : Fin chain3.k → ℂ), y.2) := by
    rw [hLdef, p1gtPar_apply, ha0, map_zero]
    rfl
  have hb : (parDom (Fin chain3.k → ℂ) (ntEuSc C)).toBase 1 (L 1 (0 + ncMap_lift he 1)) =
      ((0 : Fin chain3.k → ℂ), y.2) := by
    rw [L.toBase_comm, map_add, map_zero, zero_add, ncMap_toBase_lift]
    exact hL0
  have hT : Surjective (derivOpAt hgs hyPP hys 0) := by
    refine hρ hgs _ hyPP hys ?_ ?_ ?_ <;> rw [hb]
    · exact Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    · rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact hr
    · rw [← hL0]
      exact h0
  rw [key]
  intro w
  obtain ⟨u, hu⟩ := hT w
  refine ⟨(L 0).symm u, ?_⟩
  change derivOpAt hgs hyPP hys 0 (L 0 ((L 0).symm u)) = w
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hu

end CGen

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **A surjective filling at the smooth zeros of `C_{s,j}` over `(a₁, a₂) = 0`** with
`‖η‖ < ρ`. -/
theorem p1ori4C_onto {ρ : ℝ}
    (hρ : P1Ori4Near D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) ρ) (s : Fin 3) (j : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (hx : x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < ρ) (h0 : p1bcCg CF In h322 s j x = 0) :
    T4zmFillerOnto (p1bcCB CF In h322 s j).B
      (fun z => (p1bcCB CF In h322 s j).lift z (p1bcCg CF In h322 s j z)) x := by
  rw [p1bcC_sec_eq]
  refine p1ori4_fillerOnto _ _ (p1bcCDBj CF s j) (p1bcC_hgKj CF s j) (p1bcC_prop_4_7j CF s j).1
    (p1bcC_pointj CF s j) x hx fun he => ?_
  exact p1ori4C_transl_onto D.CC ntNodeDiscs_centre3 (CF.hrC s j)
    (CF.hmain fun _ => ntcE_smooth D.CC) hρ x.down.1 x.down.2 he ha0 hr
    ((p1bwC_g_iff CF In h322 s j x).1 h0)

end C

end GWMemoir
