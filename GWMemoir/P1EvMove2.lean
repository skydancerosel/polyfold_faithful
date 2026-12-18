import GWMemoir.P1EvMove

/-!
# The evaluation at the moving marked point of the charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth), on the charts `C : NTChart sphTree2 ntCentre2` at the stratum
`D₁₂₃` of `M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1TripEv`): the marked point `4` of `p1TripMarked l κ` is
`p1teGhostPt l κ = inr χ⁻¹(lκ)` on the ghost, and it moves with `κ = κ₀ + λ ∈ Λ₀`.

## Where the moving point lies

For every chart at `ntCentre2` and every `κ` with `P1TripLam l κ` (`e^{-2π} < |lκ|`):

* the moving point is not a nodal point (`p1em2_ghost_ne_endPt`: `χ⁻¹(w) ≠ e₂` for `w ≠ 0`);
* it does not lie on a neck: the neck charts are the standard ones (`C.hA`), the ghost one is
  `χ` lifted to the ghost, and a point `χ⁻¹(e^{-2π(s+it)})` of the neck has
  `|lκ| = e^{-2πs} ≤ e^{-2π}` since `s ≥ s₀ + 1 ≥ 2` (`p1em2_ghost_ne_polar`);
* so, by the covering property of the atlas, it lies in the disc `discD` of a disc chart
  (`p1em2_ghost_disc`).

Near such a `κ₁` the strip coordinate `q(κ) = placeInv(φᵢ(χ⁻¹(lκ)))` of the moving point is
`C^∞` (`p1em2_contDiffAt_Q`: `χ⁻¹`, the inclusion of the ghost and the chart of `S` are smooth),
and `c = e₂` on the ghost; so `GWMemoir.p1em_mov_isScSmooth` applies on a neighbourhood of
`κ₁` (`p1em2_local`), and sc-smoothness is local (`IsScSmooth.of_locally`).

## Main results

* **`p1te_movSc`**: for every chart at `ntCentre2`, every `l`, every open
  `Λ₀ ⊆ {κ | P1TripLam l κ}`, `κ₀` and open `U`: `P1TripEvMovSc C Λ₀ κ₀ U (p1teGhostPt l)`;
  `p1te_movSc_ex`: the same after `ex` at `e₂`.
* **`p1te_D123_sc`**: on the chart domain, the evaluations at all five marked points of
  `p1TripMarked l κ`, and the evaluations of the maps `ex(c(zᵢ), η_x(zᵢ))`, are sc-smooth.
* **`p1te_witness_sc`**: at `l = 1`, `κ₀ = −1`, `Λ₀ = {|κ + 1| < 1/2}` (which contains `−1`):
  a chart with the Cauchy–Riemann conclusions of `GWMemoir.p1trc_main_D123` on whose domain the
  five evaluations are sc-smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Where the moving point lies -/

section Where

variable (C : NTChart sphTree2 ntCentre2)

lemma p1em2_ghost_eq (l κ : ℂ) :
    p1teGhostPt l κ = NTSph.comp 1 1 (nodeU_chart.symm (l * κ)) := rfl

lemma p1em2_lk_ne {l κ : ℂ} (h : P1TripLam l κ) : l * κ ≠ 0 := fun h0 => by
  have := h.2.2.2
  rw [h0, norm_zero] at this
  linarith [Real.exp_pos (-2 * Real.pi)]

/-- The nodal points of `sphTree2` are `inl e₂` and `inr e₂`. -/
lemma p1em2_node_cases (j : Fin C.A.nn) :
    C.A.node j = sphTree2.endPt (0, true) ∨ C.A.node j = sphTree2.endPt (1, true) := by
  obtain ⟨q, hq, hj⟩ := C.A.node_nodal j
  have hq' : q = s(Sum.inl (pt 2), Sum.inr (pt 2)) := by
    have h : q ∈ sphTree2.nodeSet := hq
    rw [sphTree2_nodeSet] at h
    exact h
  subst hq'
  rcases Sym2.mem_iff.1 hj with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **The moving point is not a nodal point.** -/
lemma p1em2_ghost_ne_endPt {l κ : ℂ} (h : P1TripLam l κ) (b : Fin 2) :
    p1teGhostPt l κ ≠ sphTree2.endPt (b, true) := fun e => by
  have e' := (NTSph.comp_inj (k := 1) (v := 1) (v' := b) (z := nodeU_chart.symm (l * κ))
    (z' := ntSignPt true)).1 e
  exact p1td_chi_symm_ne_pt2 (p1em2_lk_ne h) e'.2

/-- **The moving point does not lie on a neck.** -/
lemma p1em2_ghost_ne_polar {l κ : ℂ} (h : P1TripLam l κ) (j : Fin C.A.nn) {p : ℝ × ℝ}
    (hp : C.A.s0 j + 1 ≤ p.1) : p1teGhostPt l κ ≠ sphTree2.X.polar (C.A.hol j) p := fun e => by
  have e1 : p1teGhostPt l κ = (sphTree2.nodeChart (C.A.node j)).symm (expPolar p) := by
    rw [e, NodalSurface.polar_eq, C.hA j]
  rcases p1em2_node_cases C j with hn | hn <;>
    rw [hn, SphTree.nodeChart_endPt, NTSph.liftChart_symm, Function.comp_apply] at e1
  · have e2 := (NTSph.comp_inj (k := 1) (v := 1) (v' := 0) (z := nodeU_chart.symm (l * κ))
      (z' := (ntSgnHol true).symm (expPolar p))).1 e1
    exact absurd e2.1 (by decide)
  · have e2 := (NTSph.comp_inj (k := 1) (v := 1) (v' := 1) (z := nodeU_chart.symm (l * κ))
      (z' := (ntSgnHol true).symm (expPolar p))).1 e1
    have e3 : l * κ = expPolar p := nodeU_chart_symm_injective e2.2
    have hn := congrArg norm e3
    rw [norm_expPolar] at hn
    have hs := C.hs0 j
    have hle : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-2 * Real.pi) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith [h.2.2.2]

/-- **The moving point lies in the disc `discD` of a disc chart of `C.A`.** -/
theorem p1em2_ghost_disc {l κ : ℂ} (h : P1TripLam l κ) :
    ∃ i, ∃ p ∈ discD, p1teGhostPt l κ = p1emPt C i p := by
  rcases C.A.cover (p1teGhostPt l κ) with ⟨i, p, hp, e⟩ | ⟨j, e | ⟨p, hp, e⟩⟩
  · exact ⟨i, p, mem_discD_of_core hp, e⟩
  · rcases p1em2_node_cases C j with hn | hn <;> rw [hn] at e
    exacts [absurd e (p1em2_ghost_ne_endPt h 0), absurd e (p1em2_ghost_ne_endPt h 1)]
  · exact absurd e (p1em2_ghost_ne_polar C h j hp)

end Where

/-! ## 2. The strip coordinate of the moving point -/

section Coord

variable (C : NTChart sphTree2 ntCentre2)

/-- **The moving point is a smooth function of `κ`.** -/
theorem p1em2_contMDiff_ghost (l : ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (p1teGhostPt l) :=
  (NTSph.contMDiff_comp 1 1).comp
    ((ntSgnHol_contMDiff_symm true).comp (contDiff_const.mul contDiff_id).contMDiff)

lemma p1em2_contDiff_placeInv (c : sphTree2.X.S) (ε : ℝ) :
    ContDiff ℝ ∞ (placeInv (X := sphTree2.X) c ε) := by
  unfold placeInv
  have hs : ContDiff ℝ ∞ fun w : E2 => ε⁻¹ • (w - extChartAt 𝓘(ℝ, E2) c c) :=
    (contDiff_id.sub contDiff_const).const_smul ε⁻¹
  exact ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp hs).prodMk
    (((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp hs).add contDiff_const)

/-- **The strip coordinate of the moving point in the disc `i`.** -/
def p1em2Q (i : Fin C.A.nd) (l κ : ℂ) : ℝ × ℝ :=
  placeInv (X := sphTree2.X) (C.A.center i) (C.A.ε i)
    (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1teGhostPt l κ))

/-- **The strip coordinate is `C^∞`** where the moving point lies in the chart of the disc. -/
theorem p1em2_contDiffAt_Q (i : Fin C.A.nd) (l : ℂ) {κ : ℂ}
    (hκ : p1teGhostPt l κ ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source) :
    ContDiffAt ℝ ∞ (p1em2Q C i l) κ := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞
      (fun κ => extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1teGhostPt l κ)) κ :=
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hκ)).comp κ
      (p1em2_contMDiff_ghost l κ)
  exact (p1em2_contDiff_placeInv _ _).contDiffAt.comp κ (contMDiffAt_iff_contDiffAt.1 h1)

/-- **The moving point is the point of the disc at its strip coordinate.** -/
lemma p1em2_Q_spec (i : Fin C.A.nd) (l : ℂ) {κ : ℂ}
    (hκ : p1teGhostPt l κ ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source) :
    p1teGhostPt l κ = p1emPt C i (p1em2Q C i l κ) := by
  change _ = (extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm
    (sphTree2.X.place (C.A.center i) (C.A.ε i) (p1em2Q C i l κ))
  rw [p1em2Q, place_placeInv _ (C.A.ε_pos i).ne', (extChartAt _ _).left_inv hκ]

end Coord

/-! ## 3. The named input -/

section Main

variable (C : NTChart sphTree2 ntCentre2)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Near every parameter, the moving evaluation is sc-smooth.** -/
theorem p1em2_local (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ})
    (κ₀ : ℂ) {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) {κ₁ : ℂ} (hκ₁ : κ₁ ∈ Λ₀) :
    ∃ Λ₁ ⊆ Λ₀, IsOpen Λ₁ ∧ κ₁ ∈ Λ₁ ∧ P1TripEvMovSc C Λ₁ κ₀ U (p1teGhostPt l) := by
  obtain ⟨i, p, hp, e⟩ := p1em2_ghost_disc C (hΛl hκ₁)
  set S := (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source
  have htgt := (C.A.disc_chart i p hp).1
  have hκ₁S : p1teGhostPt l κ₁ ∈ S := by
    rw [e]
    exact (extChartAt _ _).map_target htgt
  have hq₁ : p1em2Q C i l κ₁ = p := by
    rw [p1em2Q, e]
    change placeInv (X := sphTree2.X) (C.A.center i) (C.A.ε i) (extChartAt 𝓘(ℝ, E2) (C.A.center i)
      ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm
        (sphTree2.X.place (C.A.center i) (C.A.ε i) p))) = p
    rw [(extChartAt _ _).right_inv htgt, placeInv_place _ (C.A.ε_pos i).ne']
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_discD p hp
  set N := p1teGhostPt l ⁻¹' S
  have hN : IsOpen N := (isOpen_extChartAt_source _).preimage (p1em2_contMDiff_ghost l).continuous
  have hqc : ContinuousOn (p1em2Q C i l) N := fun κ hκ =>
    (p1em2_contDiffAt_Q C i l hκ).continuousAt.continuousWithinAt
  set Λ₁ := Λ₀ ∩ (N ∩ p1em2Q C i l ⁻¹' ball p (ρ / 2))
  have hΛ₁ : IsOpen Λ₁ := hΛ.inter (hqc.isOpen_inter_preimage hN isOpen_ball)
  refine ⟨Λ₁, inter_subset_left, hΛ₁, ⟨hκ₁, hκ₁S, ?_⟩, ?_⟩
  · change p1em2Q C i l κ₁ ∈ ball p (ρ / 2)
    rw [hq₁]
    exact mem_ball_self (half_pos hρ)
  refine p1em_mov_isScSmooth C i hΛ₁ κ₀ hU (q := p1em2Q C i l)
    (fun κ hκ => (p1em2_contDiffAt_Q C i l hκ.2.1).contDiffWithinAt) (half_pos hρ)
    (fun κ hκ => hκ.2.2) ?_ (fun κ hκ => p1em2_Q_spec C i l hκ.2.1) (b := pt 2)
    (fun κ _ => p1teGhost_fold _ (p1teGhostPt_mem l κ))
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact hball

/-- **The named input `P1TripEvMovSc` holds at `D₁₂₃`**: for every chart at `ntCentre2`, every
`l`, every open `Λ₀ ⊆ {κ | P1TripLam l κ}`, `κ₀` and open `U`, the evaluation at the moving
marked point `χ⁻¹(lκ)`, `(λ, a, x) ↦ η_x(χ⁻¹(l(κ₀ + λ)))`, is sc-smooth on
`p1trcDom Λ₀ κ₀ U`. -/
theorem p1te_movSc (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ})
    (κ₀ : ℂ) {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) :
    P1TripEvMovSc C Λ₀ κ₀ U (p1teGhostPt l) := by
  have hDom := p1trcDom_isScDomain (V := V) (κ₀ := κ₀) hU hΛ
  unfold P1TripEvMovSc
  refine IsScSmooth.of_locally hDom fun z hz => ?_
  obtain ⟨Λ₁, hsub, hΛ₁, hκ₁, h⟩ := p1em2_local C l hΛ hΛl κ₀ hU hz.1
  refine ⟨{z | κ₀ + z.1.1 ∈ Λ₁},
    hΛ₁.preimage (continuous_const.add (continuous_fst.comp continuous_fst)), hκ₁, ?_⟩
  have e : p1trcDom Λ₀ κ₀ U ∩ {z | κ₀ + z.1.1 ∈ Λ₁} = p1trcDom Λ₁ κ₀ U := by
    ext z
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hsub h1, h2⟩, h1⟩
  rw [e]
  exact h

/-- **After `ex`**: `(λ, a, x) ↦ ex(e₂, η_x(χ⁻¹(l(κ₀ + λ))))` is sc-smooth. -/
theorem p1te_movSc_ex (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ})
    (κ₀ : ℂ) {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) :
    IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
      (p1teMovEx C (pt 2) (p1teGhostPt l) κ₀) :=
  (p1te_movSc C l hΛ hΛl κ₀ hU).ex hU hΛ (pt 2)

/-- **The evaluations at `D₁₂₃` are sc-smooth**: on the domain `{κ₀ + λ ∈ Λ₀} × U` of a chart at
`ntCentre2` (`U` open, `Λ₀ ⊆ {κ | P1TripLam l κ}` open), the evaluations
`(λ, a, x) ↦ η_x(zᵢ(κ))` at the five marked points of `p1TripMarked l κ` are sc-smooth, and so
are the evaluations of the maps `ex(c(zᵢ), η_x(zᵢ))` at the points `0, …, 3` and
`ex(e₂, η_x(z₄(κ)))` at the moving point. -/
theorem p1te_D123_sc (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀) (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ})
    (κ₀ : ℂ) {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) :
    (∀ i : Fin 5,
      IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const E2) (p1trcDom Λ₀ κ₀ U)
        (p1teMark C l i κ₀)) ∧
    (∀ i : Fin 4,
      IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
        (p1teFixEx C (p1TripMarked l 0 (Fin.castSucc i) : sphTree2.X.S))) ∧
    IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const E3) (p1trcDom Λ₀ κ₀ U)
      (p1teMovEx C (pt 2) (p1teGhostPt l) κ₀) := by
  obtain ⟨h1, -, -⟩ := p1te_D123 C (V := V) l hΛ κ₀ hU
  refine ⟨fun i => ?_, fun i => (h1 i).2, p1te_movSc_ex C l hΛ hΛl κ₀ hU⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact p1te_movSc C l hΛ hΛl κ₀ hU
  · exact (h1 j).1

/-! ## 4. The witness -/

/-- **The witness at `l = 1`, `κ₀ = −1`**: a chart at `D₁₂₃` (`sphTree2`, `ntCentre2`,
`σ = (e₀, e₁)`) whose section satisfies the Cauchy–Riemann conclusions of
`GWMemoir.p1trc_main_D123` (index `6`) on `Λ₀ = {|κ + 1| < 1/2}`, which contains `−1` and lies
in `{κ | P1TripLam 1 κ}`, and on whose domain the evaluations at the five marked points of
`p1TripMarked 1 κ`, the moving point `χ⁻¹(κ)` included, are sc-smooth. -/
theorem p1te_witness_sc :
    ∃ C : NTChart sphTree2 ntCentre2,
      (∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        P1TripCRMain (p1trcLam : Set ℂ) (-1)
          (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
          (ntFill C ntNodeDiscs_centre2 e)
          (p1trcDom_zero_mem_lvl p1trcLam_mem (ntFin_zero_mem C _)) (ntKerSp C) 6 6) ∧
      (-1 : ℂ) ∈ (p1trcLam : Set ℂ) ∧ (p1trcLam : Set ℂ) ⊆ {κ | P1TripLam 1 κ} ∧
      ∀ i : Fin 5,
        IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) (F := ScBanach.const E2)
          (p1trcDom (p1trcLam : Set ℂ) (-1) (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}))
          (p1teMark C 1 i (-1)) := by
  obtain ⟨C, -, -, -, -, -, -, H⟩ := p1trc_main_D123
  have hU := ntFin_isOpen C ntNodeDiscs_centre2
  have hl : (p1trcLam : Set ℂ) ⊆ {κ | P1TripLam 1 κ} := fun κ hκ => p1te_lam_one hκ
  exact ⟨C, fun he => (H he).2, p1trcLam_mem, hl,
    (p1te_D123_sc C 1 p1trcLam.isOpen hl (-1) hU).1⟩

end Main

end GWMemoir
