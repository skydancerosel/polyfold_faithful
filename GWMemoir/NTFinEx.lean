import GWMemoir.NTFin

/-!
# Charts on trees of spheres with the conclusions of step 7

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`; the
analogue of `GWMemoir.p1nca_step7` for charts on trees of round spheres
(`GWMemoir.nt_exists_chart`), from `GWMemoir.nt_main`.

`NTFinMain C hcap e n dk dK` bundles the conclusions of `GWMemoir.nt_main` with the index `n`, the
dimension `dk` of the kernel of the linearization at the centre and the dimension `dK` of
`ker D'`.

## Main results

* `nt_main_finMain`: `GWMemoir.nt_main` in the form `NTFinMain`, with `n = (6 − 2s) + 2 T.k`,
  `dk = 2 T.k + (6 − 2s)`, `dK = 6 − 2s`;
* **`nt_exists_chart_main`**: for `s ≤ 3` stabilization points on `v₀`, injective and away from
  the caps, with the point `e₂` of `v₀` nodal, there is a chart with `p1NLoc` and the weights
  `nodeWeights` whose filled section satisfies `NTFinMain` at every smooth point `e`;
* **`nt_main_sphTree2`**: the chart at `ntCentre2` with the stabilization point `inl e₁`; index
  `6`, kernel of dimension `6`, `dim ker D' = 4` (the numbers of `GWMemoir.p1nca_step7`);
* **`nt_main_chain3`**: the chart at `ntCentre3` with the stabilization points `e₀, e₁` of the
  first sphere and two gluing parameters; index `6`, kernel of dimension `6`, `dim ker D' = 2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

section Def

variable {m : ℕ} {T : SphTree m} {c : NTCentre T}

/-- **The conclusions of step 7 for the filled section of a tree chart**, with the index `n`,
the dimension `dk` of the kernel of the linearization at the centre and the dimension `dK` of
`ker D'`: `f̃(0, 0) = 0`; Propositions 4.7, 4.8, 4.23, 4.25 with index `n` on
`U = {‖a‖ < ntA0 C} × {‖x‖ < ntIdxRad C hcap}`; at the centre the linearization is sc-Fredholm
of index `n`, onto, with kernel `ℂ^{T.k} ⊕ ker D'` of dimension `dk`; near the centre every zero
of `f̃` on `a = 0` is a smooth point at which the linearization is onto with kernel of
dimension `dk`. -/
def NTFinMain (C : NTChart T c) (hcap : NTNodeDiscs c)
    (e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0) (n : ℤ)
    (dk dK : ℕ) : Prop :=
  ntFill C hcap e 0 = 0 ∧
  P1NCProps (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
    (ntFill C hcap e) (parA (Fin T.k → ℂ) (ntEuSc C)) (parH (Fin T.k → ℂ) (ntEuSc C)) n ∧
  ∃ hgs : IsScSmooth (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
      (ntFill C hcap e),
    IsScFredholm (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
      (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one) ∧
    scIndex (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
      (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one) = n ∧
    (Surjective (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0) ∧
      LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
          (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
          (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0) =
        (⊤ : Submodule ℝ (Fin T.k → ℂ)).prod
          (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) ∧
      finrank ℝ (LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
          (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
          (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = dk ∧
      finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = dK ∧
      (∀ v ∈ LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0),
        derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 ((0 : Fin T.k → ℂ), v) = 0) ∧
      ∀ a : Fin T.k → ℂ, derivOpAt hgs (ntFin_zero_mem_lvl C hcap)
        (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 (a, 0) = 0) ∧
    ∃ ρ > 0, ∀ z : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0,
      z ∈ ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap} →
      z ∈ parH (Fin T.k → ℂ) (ntEuSc C) → ‖z‖ < ρ → ntFill C hcap e z = 0 →
      ∃ (x : (parDom (Fin T.k → ℂ) (ntEuSc C)) 1)
        (hx : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).lvlSet
          (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) 1)
        (hs : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).smoothLvl 1),
        (parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x = z ∧
        Surjective (derivOpAt hgs hx hs 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 :
          (parDom (Fin T.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = dk

lemma NTFinMain.congr {C : NTChart T c} {hcap : NTNodeDiscs c}
    {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0} {n n' : ℤ}
    {dk dk' dK dK' : ℕ} (h : NTFinMain C hcap e n dk dK) (hn : n = n') (hk : dk = dk')
    (hK : dK = dK') : NTFinMain C hcap e n' dk' dK' := by
  subst hn hk hK; exact h

end Def

section Std

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}

/-- **`GWMemoir.nt_main` as `NTFinMain`**, with the index `(6 − 2s) + 2 T.k`. -/
theorem nt_main_finMain {C : NTChart T (NTCentre.std T {v₀} hmn)}
    {hcap : NTNodeDiscs (NTCentre.std T {v₀} hmn)} (hL : C.L = p1NLoc) (hs : C.s ≤ 3)
    (hend : T.endPt (v₀, true) ∈ T.X.nodalPts)
    {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}
    (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) :
    NTFinMain C hcap e (6 - 2 * (C.s : ℤ) + 2 * T.k) (2 * T.k + (6 - 2 * C.s))
      (6 - 2 * C.s) :=
  nt_main (hcap := hcap) hL hs hend he

/-- **Charts on a tree with the conclusions of step 7** (generalizing `GWMemoir.p1nca_step7`):
for `s ≤ 3` injective stabilization points `σ` on the main component `v₀`, away from the caps
of height `19/25`, with the point `e₂` of `v₀` nodal, there is a chart at
`NTCentre.std T {v₀} hmn` with neck charts smooth, the local addition `p1NLoc`, `ρ = 1`, the
weights `nodeWeights` and the stabilization points `σ`, whose filled section satisfies
`NTFinMain` with the index `(6 − 2s) + 2 T.k` at every smooth point `e`. -/
theorem nt_exists_chart_main (T : SphTree m) (v₀ : Fin (T.k + 1))
    (hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts)
    (hend : T.endPt (v₀, true) ∈ T.X.nodalPts) {s : ℕ} (hs : s ≤ 3) (σ : Fin s → T.X.S)
    (hσinj : Injective σ) (hσmain : ∀ l, (NTSph.proj T.k (σ l)).1 = v₀)
    (hσcap : ∀ l vb, σ l ∉ ntCap T (19 / 25) vb) :
    ∃ C : NTChart T (NTCentre.std T {v₀} hmn), NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = s, C.σ = σ ∘ Fin.cast e) ∧
      ∀ {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C (ntNodeDiscs_std {v₀} hmn) e (6 - 2 * (s : ℤ) + 2 * T.k)
          (2 * T.k + (6 - 2 * s)) (6 - 2 * s) := by
  obtain ⟨C, hN, hL, hρ, hδ, hσ, hσC⟩ := nt_exists_chart T {v₀} hmn σ hσinj
    (fun l => Finset.mem_singleton.2 (hσmain l)) hσcap
  refine ⟨C, hN, hL, hρ, hδ, ⟨hσ, hσC⟩, fun he => ?_⟩
  have h := nt_main_finMain (hcap := ntNodeDiscs_std {v₀} hmn) hL (by rw [hσ]; exact hs)
    hend he
  exact h.congr (by rw [hσ]) (by rw [hσ]) (by rw [hσ])

end Std

/-! ## Witnesses -/

/-- **Step 7 on `sphTree2`** (`twoSpheres` with one node, the ghost-bubble chart): the chart of
`GWMemoir.nt_exists_chart_sphTree2` at `ntCentre2` with the stabilization point `inl e₁`; for
every smooth point `e` the filled section satisfies `NTFinMain` with the index `6`, the kernel at
the centre of dimension `6` and `dim ker D' = 4`. -/
theorem nt_main_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C ntNodeDiscs_centre2 e 6 6 4 := by
  obtain ⟨C, hN, hL, hρ, hδ, hs, hσ⟩ := nt_exists_chart_sphTree2
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  refine ⟨C, hN, hL, hρ, hδ, ⟨hs, hσ⟩, fun he => ?_⟩
  have h := nt_main_finMain (C := C) (hcap := ntNodeDiscs_centre2) hL (by rw [hs]; norm_num)
    hend he
  refine h.congr ?_ ?_ ?_ <;> rw [hs] <;> rfl

/-- **Step 7 on the chain of three spheres** (two nodes, two gluing parameters): the chart of
`GWMemoir.nt_exists_chart_chain3` at `ntCentre3` with the stabilization points `e₀, e₁` of the
first sphere; for every smooth point `e` the filled section satisfies `NTFinMain` with the index
`6`, the kernel at the centre of dimension `6` and `dim ker D' = 2`. -/
theorem nt_main_chain3 :
    ∃ C : NTChart chain3 ntCentre3, NeckSmooth C.A ∧ C.L = p1NLoc ∧ C.ρ = 1 ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      ∀ {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C ntNodeDiscs_centre3 e 6 6 2 := by
  obtain ⟨C, hN, hL, hρ, hδ, hs, hσ⟩ := nt_exists_chart_chain3
  have hend : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
    (nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  refine ⟨C, hN, hL, hρ, hδ, ⟨hs, hσ⟩, fun he => ?_⟩
  have h := nt_main_finMain (C := C) (hcap := ntNodeDiscs_centre3) hL (by rw [hs]; norm_num)
    hend he
  refine h.congr ?_ ?_ ?_ <;> rw [hs] <;> rfl

/-- `e = 0` is a smooth point: the hypotheses of `nt_main_sphTree2`, `nt_main_chain3` on `e` are
met. -/
example : ∃ C : NTChart chain3 ntCentre3,
    NTFinMain C ntNodeDiscs_centre3 (fun _ => 0) 6 6 2 := by
  obtain ⟨C, -, -, -, -, -, H⟩ := nt_main_chain3
  exact ⟨C, H fun _ => Submodule.zero_mem _⟩

end GWMemoir
