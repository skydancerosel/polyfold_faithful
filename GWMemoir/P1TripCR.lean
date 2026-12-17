import GWMemoir.NTFinEx
import GWMemoir.P1TripCRAbs

/-!
# The Cauchy–Riemann side of the charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at
the stratum `D₁₂₃` of `M̄₀,₃(ℙ¹, 1)`: a main sphere with the stabilization points `σ₁, σ₂` and
a node, and a ghost sphere with the three marked points, whose cross-ratio `κ` moves a marked
point.  The section space does not see the marked points (as in `GWMemoir.Torus4Base`), so the
filled section of the chart is `f_T(κ, a, x) = ntFill C e (a, x)`, independent of `κ`.

For a tree chart `C` at `NTCentre.std T {v₀} hmn` (the hypotheses of `GWMemoir.nt_main`) and an
open `Λ₀` of a finite-dimensional `Λ` with a centre `κ₀ ∈ Λ₀`, `GWMemoir.p1trc_main_abs` turns
the conclusions of `GWMemoir.nt_main` into those for `f_T` on
`{κ₀ + λ ∈ Λ₀} × {‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`, with the index
`(6 − 2s) + 2 T.k + dim Λ` and kernel at the centre `Λ ⊕ ℂ^{T.k} ⊕ ker D'`.

On `sphTree2` (the main sphere `0` with the node at `e₂`, the ghost sphere `1`) the
stabilization points are `σ₁ = e₀`, `σ₂ = e₁` of the main sphere: distinct, of height `0`, so
off the caps of height `19/25` around `±e₂`, and the main sphere carries the nodal point `e₂`
(the hypotheses of `GWMemoir.nt_exists_chart_main`).  With `s = 2`, `T.k = 1`: index
`(6 − 4) + 2 = 4`, `dim ker D' = 2`; with `Λ = ℂ` the index is `6` and the kernel at the
centre is `ℂ ⊕ ℂ ⊕ ker D'`, of dimension `2 + 2 + 2 = 6`.  The witness takes
`Λ₀ = {|κ + 1| < 1/2} ⊂ ℂ ∖ {0, 1}` and `κ₀ = −1`.

## Main results

* **`p1trc_nt_main`**: the conclusions `P1TripCRMain` for `f_T` on any tree chart with the
  hypotheses of `GWMemoir.nt_main`;
* **`p1trc_exists_chart_main`**: charts with `NTFinMain` and, for every `Λ₀ ∋ κ₀`,
  `P1TripCRMain` with the index `(6 − 2s) + 2 T.k + dim Λ`;
* `p1trcSig`: `σ = (e₀, e₁)` on the main sphere of `sphTree2`;
* **`p1trc_exists_chart_D123`**: the chart at `D₁₂₃`: `NTFinMain` with index `4`, kernel at the
  centre of dimension `4`, `dim ker D' = 2`; `P1TripCRMain` with the index `4 + dim Λ`;
* `p1trcLam`: `Λ₀ = {|κ + 1| < 1/2}`, open, `⊂ ℂ ∖ {0, 1}`, `−1 ∈ Λ₀`;
* **`p1trc_main_D123`**: the witness with `Λ = ℂ`: index `6`, kernel of dimension `6`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Trees -/

section Std

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The chart-level statement with a factor of moduli which does not enter the section**: at
the centre `NTCentre.std T {v₀} hmn` with `p1NLoc`, `s ≤ 3` and the point `e₂` of `v₀` nodal,
for smooth points `eⱼ`, an open `Λ₀ ⊆ Λ` and `κ₀ ∈ Λ₀`, the section
`f_T(λ, a, x) = ntFill C hcap e (a, x)` on `{κ₀ + λ ∈ Λ₀} × U` satisfies `P1TripCRMain` with the
index `(6 − 2s) + 2 T.k + dim Λ`: at the centre its linearization is onto with kernel
`Λ ⊕ ℂ^{T.k} ⊕ ker D'`, of dimension `dim Λ + 2 T.k + (6 − 2s)`. -/
theorem p1trc_nt_main {C : NTChart T (NTCentre.std T {v₀} hmn)}
    {hcap : NTNodeDiscs (NTCentre.std T {v₀} hmn)} (hL : C.L = p1NLoc) (hs : C.s ≤ 3)
    (hend : T.endPt (v₀, true) ∈ T.X.nodalPts)
    {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth)
    {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) {κ₀ : Λ} (hκ : κ₀ ∈ Λ₀) :
    P1TripCRMain Λ₀ κ₀ (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
      (ntFill C hcap e) (p1trcDom_zero_mem_lvl hκ (ntFin_zero_mem C hcap)) (ntKerSp C)
      (6 - 2 * (C.s : ℤ) + 2 * T.k + finrank ℝ Λ) (finrank ℝ Λ + 2 * T.k + (6 - 2 * C.s)) := by
  have := ntFin_finiteDimensional C
  obtain ⟨ι, ⟨I⟩⟩ := ntPtd_inputs C hcap nt_std_main_id
  have hc := nt_core hL hs hend I he fun v => ntPtz_Z1_std hL I v
  refine (p1trc_main_abs (ntFin_isOpen C hcap) (ntFin_zero_mem C hcap)
    (ntFin_fill_centre C hcap e) hc (ntFin_index C hs).symm
    (fun hgs p => by rw [ntFin_derivOpAt C hcap he hgs]; exact map_zero _)
    (fun hgs v => by rw [ntFin_derivOpAt C hcap he hgs]; exact LinearMap.mem_ker.symm)
    hΛ hκ).congr rfl ?_
  rw [ntFin_finrank, nt_finrank_ker C hs]

end Std

/-! ## 2. Charts -/

/-- **Charts on a tree with a factor of moduli which does not enter the section**: for `s ≤ 3`
injective stabilization points `σ` on the main component `v₀`, off the caps of height `19/25`,
with the point `e₂` of `v₀` nodal, there is a chart at `NTCentre.std T {v₀} hmn` with the local
addition `p1NLoc`, the weights `nodeWeights` and the stabilization points `σ`, with
`dim ker D' = 6 − 2s`, whose filled section satisfies, at every smooth point `e`, `NTFinMain`
with the index `(6 − 2s) + 2 T.k` and, for every open `Λ₀` of a finite-dimensional `Λ` and
`κ₀ ∈ Λ₀`, `P1TripCRMain` with the index `(6 − 2s) + 2 T.k + dim Λ`. -/
theorem p1trc_exists_chart_main {m : ℕ} (T : SphTree m) (v₀ : Fin (T.k + 1))
    (hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts)
    (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) {s : ℕ} (hs : s ≤ 3) (σ : Fin s → T.X.S)
    (hσinj : Injective σ) (hσmain : ∀ l, (NTSph.proj T.k (σ l)).1 = v₀)
    (hσcap : ∀ l vb, σ l ∉ ntCap T (19 / 25) vb) :
    ∃ C : NTChart T (NTCentre.std T {v₀} hmn), NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = s, C.σ = σ ∘ Fin.cast e) ∧
      finrank ℝ (ntKerSp C) = 6 - 2 * s ∧
      ∀ {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C (ntNodeDiscs_std {v₀} hmn) e (6 - 2 * (s : ℤ) + 2 * T.k)
          (2 * T.k + (6 - 2 * s)) (6 - 2 * s) ∧
        ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
          (Λ₀ : Set Λ), IsOpen Λ₀ → ∀ (κ₀ : Λ) (hκ : κ₀ ∈ Λ₀),
          P1TripCRMain Λ₀ κ₀
            (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C)
              {x | ‖x‖ < ntIdxRad C (ntNodeDiscs_std {v₀} hmn)})
            (ntFill C (ntNodeDiscs_std {v₀} hmn) e)
            (p1trcDom_zero_mem_lvl hκ (ntFin_zero_mem C _)) (ntKerSp C)
            (6 - 2 * (s : ℤ) + 2 * T.k + finrank ℝ Λ)
            (finrank ℝ Λ + 2 * T.k + (6 - 2 * s)) := by
  obtain ⟨C, hN, hL, hρ, hδ, hσ, hσC⟩ := nt_exists_chart T {v₀} hmn σ hσinj
    (fun l => Finset.mem_singleton.2 (hσmain l)) hσcap
  have hs' : C.s ≤ 3 := by rw [hσ]; exact hs
  refine ⟨C, hN, hL, hρ, hδ, ⟨hσ, hσC⟩, by rw [nt_finrank_ker C hs', hσ], fun he => ⟨?_, ?_⟩⟩
  · have h := nt_main_finMain (hcap := ntNodeDiscs_std {v₀} hmn) hL hs' hend he
    exact h.congr (by rw [hσ]) (by rw [hσ]) (by rw [hσ])
  · intro Λ _ _ _ Λ₀ hΛ κ₀ hκ
    exact (p1trc_nt_main (hcap := ntNodeDiscs_std {v₀} hmn) hL hs' hend he hΛ hκ).congr
      (by rw [hσ]) (by rw [hσ])

/-! ## 3. The chart at `D₁₂₃` on `sphTree2` -/

/-- The stabilization points `σ₁ = e₀`, `σ₂ = e₁` of the main sphere `0` of `sphTree2`. -/
def p1trcSig : Fin 2 → sphTree2.X.S := fun l => NTSph.comp sphTree2.k 0 (pt (Fin.castSucc l))

lemma p1trcSig_eq (l : Fin 2) : p1trcSig l = (Sum.inl (pt (Fin.castSucc l)) : S2 ⊕ S2) := rfl

lemma p1trcSig_inj : Injective p1trcSig := fun l l' hl => by
  obtain ⟨-, h2⟩ := NTSph.comp_inj.1 hl
  exact Fin.castSucc_injective _ (pt_injective h2)

lemma p1trcSig_main (l : Fin 2) : (NTSph.proj sphTree2.k (p1trcSig l)).1 = 0 := by
  simp [p1trcSig, NTSph.proj_comp]

/-- `e₀, e₁` have height `0`, so they lie off the caps of height `19/25`. -/
lemma p1trcSig_cap (l : Fin 2) (vb : Fin (sphTree2.k + 1) × Bool) :
    p1trcSig l ∉ ntCap sphTree2 (19 / 25) vb :=
  nt_comp_not_mem_ntCap (by
    rw [nt_pt_coe2 (fun h => absurd h (Fin.castSucc_ne_last l)), abs_zero]; norm_num) vb

/-- The point `e₂` of the main sphere of `sphTree2` is nodal. -/
lemma p1trc_endPt_nodal : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
  (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩

/-- **The chart at `D₁₂₃` on the Cauchy–Riemann side**: on `sphTree2` at `ntCentre2` with the
stabilization points `σ = (e₀, e₁)` of the main sphere, `dim ker D' = 2`; at every smooth point
`e` the filled section satisfies `NTFinMain` with the index `(6 − 4) + 2 = 4` and kernel at the
centre of dimension `4`, and for every open `Λ₀ ∋ κ₀` of a finite-dimensional `Λ` the section
`f_T(λ, a, x) = ntFill C e (a, x)` satisfies `P1TripCRMain` with the index `4 + dim Λ` and
kernel at the centre `Λ ⊕ ℂ ⊕ ker D'` of dimension `dim Λ + 4`. -/
theorem p1trc_exists_chart_D123 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧
      finrank ℝ (ntKerSp C) = 2 ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C ntNodeDiscs_centre2 e 4 4 2 ∧
        ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
          (Λ₀ : Set Λ), IsOpen Λ₀ → ∀ (κ₀ : Λ) (hκ : κ₀ ∈ Λ₀),
          P1TripCRMain Λ₀ κ₀
            (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
              {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
            (ntFill C ntNodeDiscs_centre2 e)
            (p1trcDom_zero_mem_lvl hκ (ntFin_zero_mem C _)) (ntKerSp C)
            (4 + finrank ℝ Λ) (finrank ℝ Λ + 4) := by
  obtain ⟨C, hN, hL, hρ, hδ, hσ, hK, H⟩ := p1trc_exists_chart_main sphTree2 0 _
    p1trc_endPt_nodal (le_of_lt (by norm_num : 2 < 3)) p1trcSig p1trcSig_inj p1trcSig_main
    p1trcSig_cap
  refine ⟨C, hN, hL, hρ, hδ, hσ, hK, fun he => ⟨(H he).1, fun Λ _ _ _ Λ₀ hΛ κ₀ hκ => ?_⟩⟩
  exact ((H he).2 Λ Λ₀ hΛ κ₀ hκ).congr (by rfl) (by rfl)

/-! ## 4. The witness -/

/-- The parameter set `Λ₀ = {|κ + 1| < 1/2}` of the cross-ratio. -/
def p1trcLam : TopologicalSpace.Opens ℂ := ⟨ball (-1) (1 / 2), isOpen_ball⟩

lemma p1trcLam_mem : (-1 : ℂ) ∈ p1trcLam := mem_ball_self (by norm_num)

/-- `Λ₀ ⊂ ℂ ∖ {0, 1}` (the hypothesis of `GWMemoir.torus4Dom`). -/
lemma p1trcLam_ne (κ : ℂ) (hκ : κ ∈ p1trcLam) : κ ≠ 0 ∧ κ ≠ 1 := by
  have h : ‖κ + 1‖ < 1 / 2 := by
    have := mem_ball.1 hκ
    rwa [dist_eq_norm, sub_neg_eq_add] at this
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0, zero_add, norm_one] at h; norm_num at h
  · rw [h1] at h
    norm_num at h

/-- **The chart at `D₁₂₃` on the Cauchy–Riemann side, with the cross-ratio**: on `sphTree2` at
`ntCentre2` with `σ = (e₀, e₁)`, for every smooth point `e`, the section
`f_T(κ, a, x) = ntFill C e (a, x)`, `κ = −1 + λ ∈ Λ₀ = {|κ + 1| < 1/2} ⊂ ℂ ∖ {0, 1}`, satisfies
`P1TripCRMain` with the index `(2 + 2) + 2 = 6`: its linearization at the centre is onto with
kernel `ℂ ⊕ ℂ ⊕ ker D'` of dimension `2 + 2 + 2 = 6`, and near the centre every zero on
`κ = −1, a = 0` is a smooth point at which the linearization is onto with kernel of dimension
`6`; and `NTFinMain` holds with index `4`, `dim ker D' = 2`. -/
theorem p1trc_main_D123 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧
      finrank ℝ (ntKerSp C) = 2 ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C ntNodeDiscs_centre2 e 4 4 2 ∧
        P1TripCRMain (p1trcLam : Set ℂ) (-1)
          (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
          (ntFill C ntNodeDiscs_centre2 e)
          (p1trcDom_zero_mem_lvl p1trcLam_mem (ntFin_zero_mem C _)) (ntKerSp C) 6 6 := by
  obtain ⟨C, hN, hL, hρ, hδ, hσ, hK, H⟩ := p1trc_exists_chart_D123
  refine ⟨C, hN, hL, hρ, hδ, hσ, hK, fun he => ⟨(H he).1, ?_⟩⟩
  refine ((H he).2 ℂ _ p1trcLam.isOpen (-1) p1trcLam_mem).congr ?_ ?_
  · rw [Complex.finrank_real_complex]; rfl
  · rw [Complex.finrank_real_complex]

/-- `e = 0` is a smooth point: the hypotheses of `p1trc_main_D123` on `e` are met. -/
example : ∃ C : NTChart sphTree2 ntCentre2,
    P1TripCRMain (p1trcLam : Set ℂ) (-1)
      (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
        {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2})
      (ntFill C ntNodeDiscs_centre2 (fun _ => 0))
      (p1trcDom_zero_mem_lvl p1trcLam_mem (ntFin_zero_mem C _)) (ntKerSp C) 6 6 := by
  obtain ⟨C, -, -, -, -, -, -, H⟩ := p1trc_main_D123
  exact ⟨C, (H fun _ => Submodule.zero_mem _).2⟩

end GWMemoir
