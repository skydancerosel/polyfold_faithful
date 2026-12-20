import GWMemoir.P1BunG10

/-!
# The filling index `6` on the ghost-bubble charts `N_{s,j}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101: the
index of the Cauchy–Riemann section is `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k = 6` for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`) and Proposition 4.23 (p. 118), read through the 2021 book, Definitions
3.1.4 (filled versions) and 3.1.16.

For the bundle `p1bgBundle` over a retract `O` of `V ⊕ W` with a section `x ↦ (x, g x)`
(`GWMemoir.P1BunN2Gen`), the chart re-centred at a smooth point `e` of `O` and the filling
`v ↦ g(v + e)` of `GWMemoir.p1bg_chartProps` give a filling index:

* **`p1gb12_fillerIndex`**: if the linearization at `0` of `v ↦ g(v + e)` is Fredholm of index
  `i` at every smooth point `e` of `O`, then `Index46FFillerIndex` holds with `i` at every smooth
  point.

On the ghost-bubble chart `N_{s,j}` of a family fitting a tree chart (`P1GBNFit`,
`GWMemoir.P1BunG10`), `g = f′ ∘ L` with `L = ℓ ⊕ ι` an sc-isomorphism, and the linearization of
`v ↦ g(v + e)` at `0` is `Df′(L e) ∘ L` (`GWMemoir.p1b4_scDeriv_transl`,
`GWMemoir.p1gt_scDeriv`); `Df′` at the smooth points of the domain of step 7 is sc-Fredholm of
index `6` (`P1NCProps` in `NTFinMainOf … 6 6 4`), and composing with `L` keeps the index
(`GWMemoir.p1gt_isScFredholm_comp`):

* `p1gb12_idx`: the linearization of the translate is Fredholm of index `6` at every smooth
  point of `O_{N_{s,j}}`;
* **`p1gb12_hfi`**: the field `hfi` of `P1GBNodal` on `N_{s,j}` for the data `p1gb10B`,
  `p1gb10g`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The filling index of `p1bgBundle` -/

section Gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}
  (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (D : P1BgBase O Φ)
  {g : (parDom V W) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

/-- **The filling index of the section `x ↦ (x, g x)`** at every smooth point: the index of the
linearization at `0` of the filling `v ↦ g(v + e)` in the chart re-centred at `e`. -/
theorem p1gb12_fillerIndex (hg : IsScSmooth D.r.U g)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e) {i : ℤ}
    (hidx : ∀ e ∈ O, e ∈ (parDom V W).smooth →
      (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0) = i)
    (x₀ : ULift.{1} O) (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet) :
    Index46FFillerIndex (p1bgBundle hO o₀ D) (p1bgSec hgK) x₀ i := by
  obtain ⟨⟨e, heO⟩⟩ := x₀
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have he : e ∈ (parDom V W).smooth := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  have hfv := p1bg_isFilledVersion hO o₀ he hgK hg heO (hpt e heO he)
  have hUeq := p1bg_Ue_eq D hO o₀ he
  obtain ⟨hF, hi⟩ := hidx e heO he
  refine ⟨p1bgCe D hO o₀ he, (isChart_p1bgChart hO o₀ D).recentre _ _ _ he,
    MChart.mem_recentre_source (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he
      (mem_univ _) rfl,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_zero_mem_Ue hO o₀ he heO, fun v : (parDom V W) 0 => g (v + e),
    hfv.isFilling2021 (p1bg_zero_mem_O hO o₀ he heO), hfv.1, ?_⟩
  change (scDeriv (p1bgUe D hO o₀ he) (fun v : (parDom V W) 0 => g (v + e)) 0).IsFredholm ∧
    fredholmIndex (scDeriv (p1bgUe D hO o₀ he) (fun v : (parDom V W) 0 => g (v + e)) 0) = i
  rw [hUeq]
  exact ⟨hF, hi⟩

end Gen

/-! ## 2. The index on `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D)

/-- **The linearization of the translate of the section of `N_{s,j}` is Fredholm of index `6`**
at every smooth point of `O_{N_{s,j}}`. -/
theorem p1gb12_idx (s : Fin 3) (j : Fin nN) :
    ∀ e ∈ p1gb10O D s j,
      e ∈ (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)).smooth →
      (scDeriv ((fun v => v + e) ⁻¹' (p1gb10DB F s j).r.U)
          (fun v => p1gb10G F (v + e)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + e) ⁻¹' (p1gb10DB F s j).r.U)
          (fun v => p1gb10G F (v + e)) 0) = 6 := by
  intro e heO he
  set L := p1gtPar p1gb8ℓ (p1gb10ι F) with hLdef
  set DB := p1b3DB F.C ntNodeDiscs_centre2 (F.hrR s j) with hDBdef
  set f := ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) with hfdef
  obtain ⟨-, ⟨hgs, -, -, -, -, hidx⟩, -⟩ := F.hmain fun _ => ntcE_smooth F.C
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
  obtain ⟨hT, hTi⟩ := hidx _ hyPP hys
  obtain ⟨hT', hTi'⟩ := p1gt_isScFredholm_comp L hT
  have key : scDeriv ((fun v => v + e) ⁻¹' (p1gb10DB F s j).r.U)
      (fun v => p1gb10G F (v + e)) 0 =
      ((derivOpAt hgs hyPP hys).comp L.toScOperator) 0 := by
    change scDeriv ((fun v => v + e) ⁻¹' (L 0 ⁻¹' DB.r.U)) (fun v => (f ∘ L 0) (v + e)) 0 = _
    rw [e1, e2, e3, ← derivOpAt_zero hgs hyPP hys]
    rfl
  rw [key]
  refine ⟨(isScFredholm_iff.1 hT').1, ?_⟩
  change scIndex ((derivOpAt hgs hyPP hys).comp L.toScOperator) = 6
  rw [hTi', hTi]

variable (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The field `hfi` of `P1GBNodal` on `N_{s,j}`**: the filling index `6` at every smooth
point. -/
theorem p1gb12_hfi (s : Fin 3) (j : Fin nN) :
    ∀ x ∈ (p1gbΨ D In h322 (.N s j)).P.smoothSet,
      Index46FFillerIndex (p1gb10B F In h322 s j).B
        (fun z => (p1gb10B F In h322 s j).lift z (p1gb10g F In h322 s j z)) x 6 := by
  intro x hx
  rw [p1gbN_sec_eq]
  exact p1gb12_fillerIndex _ _ (p1gb10DB F s j) (p1gb10_hgK F s j)
    (p1gb10_prop_4_7 F s j).1 (p1gb10_point F s j) (p1gb12_idx F s j) x hx

end N

end GWMemoir
