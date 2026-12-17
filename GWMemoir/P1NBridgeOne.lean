import GWMemoir.P1NBridgeSplice
import GWMemoir.P1TripCR

/-!
# Tree charts on `sphTree2` with the necks starting at `s₀ = 1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68) and
Proposition 3.12 (p. 69), for genus `0`, `Q = ℙ¹ = S²`.  The ghost-bubble files of
Proposition 3.12 (`GWMemoir.p1np_coord`, `GWMemoir.p1np_inj`, `GWMemoir.p1npUnif`) take an atlas
whose necks start at `s₀ = 1`; the tree charts of `GWMemoir.nt_exists_chart` give `s₀ ≥ 1` only
(`s₀ = max(s₁, 1)` for a chosen `s₁`).  For the constant map `e₂` and the standard neck charts
(onto `ℂ`) the necks may start at `s₀ = 1`: the discs and the longer necks still cover.

* `p1nbOne A hA hs`: the atlas `A` with `s₀ = 1`;
* **`p1nb_exists_chart`**: `GWMemoir.nt_exists_chart` with `s₀ = 1`;
* **`p1nb_step7`**: the chart of `GWMemoir.ntInst_step7` (`σ = inl e₁`) with `s₀ = 1` and
  `E_c = E_{u₀}` for `ntA2 C`; `NTFinMain` with the index `6`;
* **`p1nb_D123`**: the chart of `GWMemoir.p1trc_exists_chart_D123` (`σ = (e₀, e₁)`) with
  `s₀ = 1`, `E_c ⊆ E_{u₀}` and `E_c = E_{u₀} ∩ {η(inl e₀) = 0}`; `NTFinMain` with the index `4`
  and `P1TripCRMain` with the index `4 + dim Λ`.

For these charts `ntA2 C` satisfies every atlas hypothesis of the ghost-bubble files: the
standard neck charts, `GlueCharts`, `P1NSigDisc`, `P1NDense` with the weights of `C`
(`GWMemoir.p1nb_isStdNeck`, `p1nb_glueCharts`, `p1nb_sigDisc`, `p1nb_dense`), and `s₀ = 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Necks starting at `s₀ = 1` -/

section One

variable {m : ℕ} {T : SphTree m}

/-- **The atlas with the necks starting at `s₀ = 1`**: for an atlas of the constant map `e₂`
with the standard neck charts and `s₀ ≥ 1`, the same discs and neck charts with `s₀ = 1` (the
neck charts are onto `ℂ` and the map is constant, so the necks may start earlier; the discs and
the longer necks still cover). -/
def p1nbOne (A : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2))) (hA : T.IsStdNeck A)
    (hs : ∀ j, 1 ≤ A.s0 j) : SectionAtlas (E := E2) T.X (fun _ => (pt 2 : S2)) where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart := A.disc_chart
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 _ := 1
  isHol := A.isHol
  neck_chart j p _ := ⟨by rw [hA j, T.nodeChart_target]; trivial, mem_extChartAt_source _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover y := by
    rcases A.cover y with h | ⟨j, h | ⟨p, hp, hy⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, Or.inl h⟩
    · exact Or.inr ⟨j, Or.inr ⟨p, by linarith [hs j], hy⟩⟩

/-- **The data of a nodal chart with the necks starting at `s₀ = 1`** exist at the centre
`NTCentre.std T main h`, with the local addition `p1NLoc`, the weights `nodeWeights` and given
stabilization points `σ`, distinct, on the main components and off the caps of height
`19/25` (`GWMemoir.nt_exists_chart` with `s₀ = 1`). -/
theorem p1nb_exists_chart (T : SphTree m) (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) {s : ℕ} (σ : Fin s → T.X.S)
    (hσinj : Injective σ) (hσmain : ∀ l, (NTSph.proj T.k (σ l)).1 ∈ main)
    (hσcap : ∀ l vb, σ l ∉ ntCap T (19 / 25) vb) :
    ∃ C : NTChart T (NTCentre.std T main h), (∀ j, C.A.s0 j = 1) ∧ NeckSmooth C.A ∧
      C.L = p1NLoc ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧ ∃ e : C.s = s, C.σ = σ ∘ Fin.cast e := by
  obtain ⟨A₀, hA₀, hinj, hav, hs⟩ := T.exists_ntGlue_atlas (E := E2) (pt 2 : S2)
  set A := p1nbOne A₀ hA₀ hs
  have hA : T.IsStdNeck A := hA₀
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun _ => le_rfl
  have hs' : ∀ j, 0 < A.s0 j := fun _ => one_pos
  obtain ⟨G, hK⟩ := T.exists_glueDataN_of_atlas hA hinj hav hs'
  obtain ⟨hw0, hwm, hw⟩ := nodeWeights_spec
  exact ⟨{
    A := A
    hA := hA
    hG := T.ntGlueCharts hA hinj hav hs'
    hs0 := hs1
    G := G
    hK := hK
    L := p1NLoc
    ρ := 1
    hL := p1NLoc_affine
    δ := nodeWeights
    hδ0 := hw0
    hmono := hwm
    hδ := hw
    s := s
    σ := σ
    hσinj := hσinj
    hσmain := hσmain
    hσdisc := fun l => nt_mem_disc_of_not_cap hA hs1 (by norm_num) (hσcap l)
    hσcap := hσcap
    hdisc := fun i p _ => ntStd_hdisc T main h _ _ p
    hcap := fun vb hn z hz => ntStd_hcap T main h vb hn z (by linarith) },
    fun _ => rfl, T.neckSmooth_of_isStdNeck hA, rfl, rfl, rfl, rfl, rfl⟩

end One

/-! ## 2. The ghost-bubble chart of step 7 -/

/-- **The chart of step 7 on `sphTree2` with `s₀ = 1`, read on `twoSpheres`**: at `ntCentre2`
(`= p1NFold`) with the stabilization point `inl e₁`, the necks start at `s₀ = 1`,
`E_c = E_{u₀}` for the atlas `ntA2 C` (which has the standard neck charts, `GlueCharts`,
`P1NSigDisc`, `P1NDense`: `p1nb_isStdNeck`, `p1nb_glueCharts`, `p1nb_sigDisc`, `p1nb_dense`),
and for every smooth point `e` the filled section satisfies `NTFinMain` with the index `6`, the
kernel at the centre of dimension `6` and `dim ker D' = 4` (the conclusions of
`GWMemoir.ntInst_step7`, through `GWMemoir.ntInst_main_of`). -/
theorem p1nb_step7 :
    ∃ C : NTChart sphTree2 ntCentre2, (∀ j, (ntA2 C).s0 j = 1) ∧ NeckSmooth C.A ∧
      C.L = p1NLoc ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧ (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMain C ntNodeDiscs_centre2 e 6 6 4 := by
  obtain ⟨C, h1, hN, hL, hρ, hδ, hs, hσ⟩ := p1nb_exists_chart sphTree2 {0} _ ntSig2
    (fun l l' _ => Subsingleton.elim l l') (fun l => by simp [ntSig2, NTSph.proj_comp])
    (fun l vb => nt_comp_not_mem_ntCap (by rw [nt_pt_coe2 (by decide), abs_zero]; norm_num) vb)
  have hend : sphTree2.endPt (0, true) ∈ sphTree2.X.nodalPts :=
    (nt_endPt_nodal_iff sphTree2 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have hσ1 : ∀ l, C.σ l = Sum.inl (pt 1) := fun l => by rw [hσ]; rfl
  refine ⟨C, h1, hN, hL, hρ, hδ, ⟨hs, hσ⟩,
    p1nb_ntEu_eq C (l₀ := Fin.cast hs.symm 0) hσ1, fun he => ?_⟩
  have h := nt_main_finMain (C := C) (hcap := ntNodeDiscs_centre2) hL (by rw [hs]; norm_num)
    hend he
  refine h.congr ?_ ?_ ?_ <;> rw [hs] <;> rfl

/-! ## 3. The chart at `D₁₂₃` -/

/-- **The chart at `D₁₂₃` on `sphTree2` with `s₀ = 1`, read on `twoSpheres`**: at `ntCentre2`
with the stabilization points `σ = (e₀, e₁)` of the main sphere, the necks start at `s₀ = 1`,
`E_c ⊆ E_{u₀}` for the atlas `ntA2 C`, and `E_c = E_{u₀} ∩ {η(inl e₀) = 0}`;
`dim ker D' = 2`; at every smooth point `e` the filled section satisfies `NTFinMain` with the
index `4`, and for every open `Λ₀ ∋ κ₀` of a finite-dimensional `Λ`, `P1TripCRMain` with the
index `4 + dim Λ` (the conclusions of `GWMemoir.p1trc_exists_chart_D123`). -/
theorem p1nb_D123 :
    ∃ C : NTChart sphTree2 ntCentre2, (∀ j, (ntA2 C).s0 j = 1) ∧ NeckSmooth C.A ∧
      C.L = p1NLoc ∧ C.ρ = 1 ∧ C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧ P1NBLe C ∧
      (∀ v, v ∈ ntEu C ↔ v ∈ p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono ∧
        ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
          IsRep (A := p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) (δ := C.δ) (h0 := C.h0)
            (hmono := C.hmono) η v ∧ η (Sum.inl (pt 0)) = 0) ∧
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
  obtain ⟨C, h1, hN, hL, hρ, hδ, hs, hσ⟩ := p1nb_exists_chart sphTree2 {0} _ p1trcSig
    p1trcSig_inj (fun l => Finset.mem_singleton.2 (p1trcSig_main l)) p1trcSig_cap
  have hs3 : C.s ≤ 3 := by rw [hs]; norm_num
  have hσv : ∀ l, C.σ l = Sum.inl (pt 1) ∨ C.σ l = Sum.inl (pt 0) := fun l => by
    rw [hσ]
    obtain ⟨l, hl⟩ := l
    change Sum.inl (pt (Fin.castSucc (Fin.cast hs ⟨l, hl⟩))) = _ ∨ Sum.inl (pt _) = _
    have : l < 2 := hs ▸ hl
    interval_cases l
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hσ1 : C.σ (Fin.cast hs.symm 1) = Sum.inl (pt 1) := by rw [hσ]; rfl
  have hσ0 : C.σ (Fin.cast hs.symm 0) = Sum.inl (pt 0) := by rw [hσ]; rfl
  have hle : P1NBLe C := fun v hv => p1nb_ntEu_le C hσ1 hv
  refine ⟨C, h1, hN, hL, hρ, hδ, ⟨hs, hσ⟩, hle,
    fun v => p1nb_mem_ntEu_iff_pt C ⟨_, hσ1⟩ hσv ⟨_, hσ0⟩,
    by rw [nt_finrank_ker C hs3, hs], fun he => ⟨?_, fun Λ _ _ _ Λ₀ hΛ κ₀ hκ => ?_⟩⟩
  · exact (nt_main_finMain (hcap := ntNodeDiscs_centre2) hL hs3 p1trc_endPt_nodal he).congr
      (by rw [hs]; rfl) (by rw [hs]; rfl) (by rw [hs])
  · have hk : sphTree2.k = 1 := rfl
    exact (p1trc_nt_main (hcap := ntNodeDiscs_centre2) hL hs3 p1trc_endPt_nodal he hΛ hκ).congr
      (by rw [hs, hk]; push_cast; ring) (by rw [hs, hk])

end GWMemoir
